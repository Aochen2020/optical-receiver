/*
 * app.js — camera capture, jsQR scanning, state machine and UI bindings.
 * All file reconstruction and verification is performed locally by protocol.js.
 */
import {
  inspectFrame,
  sameSession,
  FountainDecoder,
  verifyContainer,
  ProtocolError,
  humanBytes,
  formatDuration,
  toHex,
} from '../src/protocol.js';
import { prepareZXingModule, readBarcodes as readZxingBarcodes } from '../vendor/zxing/reader/index.js';

const $ = (id) => document.getElementById(id);
const RING_CIRCUMFERENCE = 2 * Math.PI * 66;
const SCAN_MAX_SIDE = 1280;
const ROI_RATIO = 0.96;
const LOCK_WINDOW_MS = 1800;
const ERROR_WINDOW_MS = 1800;

const els = {
  viewfinder: $('viewfinder'),
  video: $('camera'),
  signalChip: $('signal-chip'),
  signalText: $('signal-text'),
  torchBtn: $('torch-btn'),
  switchBtn: $('switch-btn'),
  cameraFootnote: $('camera-footnote'),
  viewIdle: $('view-idle'),
  viewScan: $('view-scan'),
  viewSuccess: $('view-success'),
  viewError: $('view-error'),
  startBtn: $('start-btn'),
  cancelBtn: $('cancel-btn'),
  againBtn: $('again-btn'),
  retryBtn: $('retry-btn'),
  errorBackBtn: $('error-back-btn'),
  sessionChip: $('session-chip'),
  sessionId: $('session-id'),
  ring: $('progress-ring'),
  ringValue: $('ring-value'),
  percentValue: $('percent-value'),
  scanStatus: $('scan-status'),
  scanTitle: $('scan-title'),
  scanSub: $('scan-sub'),
  liveDot: $('live-dot'),
  statBlocks: $('stat-blocks'),
  statK: $('stat-k'),
  statFrames: $('stat-frames'),
  statTime: $('stat-time'),
  progressNote: $('progress-note-text'),
  fileName: $('file-name'),
  fileSize: $('file-size'),
  fileType: $('file-type'),
  hashText: $('hash-text'),
  downloadSize: $('download-size'),
  downloadBtn: $('download-btn'),
  transferFacts: $('transfer-facts'),
  errorTitle: $('error-title'),
  errorDetail: $('error-detail'),
  srStatus: $('sr-status'),
};

const state = {
  mode: 'idle',
  token: 0,
  rafId: 0,
  uiTimer: 0,
  stream: null,
  videoTrack: null,
  devices: [],
  deviceIndex: -1,
  torchOn: false,
  torchSupported: false,
  switching: false,
  wakeLock: null,

  decoder: null,
  previewMeta: null,
  inconsistentHandled: false,
  uniqueFrames: 0,
  transferStartedAt: 0,
  cameraStartedAt: 0,
  lastValidAt: 0,
  lastInvalidAt: 0,
  lastUnrelatedAt: 0,
  lastVideoTime: -1,
  lastVideoWidth: 0,
  lastVideoHeight: 0,
  lastUiPaint: 0,
  lastNotice: '',
  engine: 'jsqr',

  completed: null,
  blobUrl: null,
  errorAction: 'fresh',
  lastErrorTitle: '',
};

const canvas = document.createElement('canvas');
const ctx = canvas.getContext('2d', { willReadFrequently: true });
let jsQR = typeof window.jsQR === 'function' ? window.jsQR : null;

/* -------------------------------------------------------------------------- */
/* QR engines                                                                 */
/* -------------------------------------------------------------------------- */

// zxing-wasm is the primary decoder: its C++ ZXing core is markedly more robust
// on dense, slightly rotated or slightly soft camera frames than a pure-JS
// decoder, and returns the raw binary bytes we need. Everything is vendored.
// jsQR is retained as an automatic in-browser fallback if WASM cannot start.
const params = new URLSearchParams(window.location.search);
const FORCE_JSQR = params.get('engine') === 'jsqr';
const HAS_WEBASSEMBLY = typeof WebAssembly === 'object' && typeof WebAssembly.instantiate === 'function';
const ZXING_OPTIONS = { formats: ['QRCode'], tryHarder: true, maxNumberOfSymbols: 1 };
let zxingInitPromise = null;

function initialiseZXing() {
  if (!HAS_WEBASSEMBLY || FORCE_JSQR) {
    state.engine = 'jsqr';
    return Promise.resolve();
  }
  state.engine = 'zxing';
  try {
    const wasmUrl = new URL('../vendor/zxing/zxing_reader.wasm', import.meta.url).href;
    const pending = prepareZXingModule({
      overrides: {
        locateFile: (file, prefix) => (/\.wasm($|\?)/.test(file) ? wasmUrl : prefix + file),
      },
    });
    zxingInitPromise = Promise.resolve(pending).catch(() => {
      state.engine = 'jsqr';
      state.lastNotice = 'zxing-init-failed';
    });
  } catch (_) {
    state.engine = 'jsqr';
    state.lastNotice = 'zxing-init-failed';
    zxingInitPromise = Promise.resolve();
  }
  return zxingInitPromise;
}

void initialiseZXing();

/* -------------------------------------------------------------------------- */
/* Small utilities                                                            */
/* -------------------------------------------------------------------------- */

function setText(el, text) {
  if (el && el.textContent !== text) el.textContent = text;
}

function announce(message) {
  if (!els.srStatus) return;
  els.srStatus.textContent = '';
  // A microtask gap makes repeated announcements noticeable to screen readers.
  Promise.resolve().then(() => { els.srStatus.textContent = message; });
}

function setFootnote(text) {
  setText(els.cameraFootnote, text);
}

function setSignal(text, tone) {
  setText(els.signalText, text);
  els.signalChip.classList.toggle('is-warn', tone === 'warn');
}

function revokeBlobUrl() {
  if (state.blobUrl) {
    URL.revokeObjectURL(state.blobUrl);
    state.blobUrl = null;
  }
}

/* -------------------------------------------------------------------------- */
/* Mode and static rendering                                                  */
/* -------------------------------------------------------------------------- */

const VIEW_BY_MODE = {
  idle: 'view-idle',
  starting: 'view-scan',
  scanning: 'view-scan',
  verifying: 'view-scan',
  success: 'view-success',
  error: 'view-error',
};

function setMode(mode) {
  state.mode = mode;
  els.viewfinder.dataset.mode = mode;
  const visible = VIEW_BY_MODE[mode];
  els.viewIdle.hidden = visible !== 'view-idle';
  els.viewScan.hidden = visible !== 'view-scan';
  els.viewSuccess.hidden = visible !== 'view-success';
  els.viewError.hidden = visible !== 'view-error';
  if (mode !== 'scanning' && mode !== 'verifying') {
    els.viewfinder.classList.remove('is-locked');
  }
}

function resetScanDisplay() {
  setStyleRing(0);
  setText(els.percentValue, '0');
  els.ring.setAttribute('aria-label', '还原进度 0%');
  setText(els.statBlocks, '0');
  setText(els.statK, '/ —');
  setText(els.statFrames, '0');
  setText(els.statTime, '00:00');
  els.sessionChip.hidden = true;
  setText(els.sessionId, '');
  setText(els.scanStatus, '正在启动摄像头');
  setText(els.scanTitle, '准备接收光码');
  setText(els.scanSub, '请在浏览器提示中允许使用摄像头。');
  setText(els.progressNote, '画面只在本机处理，不会离开你的设备。');
  setSignal('正在唤醒相机', '');
  els.liveDot.className = 'live-dot';
  els.viewfinder.classList.remove('is-locked');
  els.torchBtn.hidden = true;
  els.torchBtn.classList.remove('is-active');
  els.switchBtn.hidden = true;
  els.retryBtn.textContent = '重试';
}

function setStyleRing(progress) {
  const p = Math.min(1, Math.max(0, progress));
  els.ringValue.style.strokeDashoffset = String(RING_CIRCUMFERENCE * (1 - p));
}

function updateVerifyingUI() {
  const decoder = state.decoder;
  setText(els.scanStatus, '正在校验文件完整性');
  setText(els.scanTitle, '正在核对文件指纹…');
  setText(els.scanSub, '正在重新组装数据并计算 SHA-256，请稍候。');
  setText(els.progressNote, '校验通过后即可保存文件；校验失败时不会提供下载。');
  setSignal('正在校验完整性', '');
  els.liveDot.className = 'live-dot is-ok';
  if (decoder) {
    setStyleRing(1);
    setText(els.percentValue, '100');
    els.ring.setAttribute('aria-label', '还原进度 100%');
    setText(els.statBlocks, String(decoder.resolved));
    setText(els.statK, '/ ' + decoder.k);
    setText(els.statFrames, String(decoder.uniqueFrames));
  }
}

/* -------------------------------------------------------------------------- */
/* Camera lifecycle                                                           */
/* -------------------------------------------------------------------------- */

function buildConstraints(deviceId) {
  const video = {
    width: { ideal: 1920 },
    height: { ideal: 1080 },
    frameRate: { ideal: 30, max: 60 },
  };
  if (deviceId) video.deviceId = { exact: deviceId };
  else video.facingMode = { ideal: 'environment' };
  return { audio: false, video };
}

function releaseWakeLock() {
  const lock = state.wakeLock;
  state.wakeLock = null;
  if (lock) {
    try { Promise.resolve(lock.release()).catch(() => {}); } catch (_) { /* already gone */ }
  }
}

async function requestWakeLock() {
  if (state.mode !== 'scanning' && state.mode !== 'verifying') return;
  if (!('wakeLock' in navigator) || document.hidden) return;
  try {
    state.wakeLock = await navigator.wakeLock.request('screen');
    if (state.mode !== 'scanning' && state.mode !== 'verifying') releaseWakeLock();
  } catch (_) { /* non-fatal: the screen may dim normally */ }
}

/** Release every resource tied to an active or pending camera session. */
function releaseCamera() {
  state.token++;
  if (state.rafId) {
    cancelAnimationFrame(state.rafId);
    state.rafId = 0;
  }
  if (state.uiTimer) {
    clearInterval(state.uiTimer);
    state.uiTimer = 0;
  }
  releaseWakeLock();
  const stream = state.stream;
  state.stream = null;
  state.videoTrack = null;
  if (stream) {
    try { stream.getTracks().forEach((track) => track.stop()); } catch (_) { /* ignore */ }
  }
  try { els.video.pause(); } catch (_) { /* ignore */ }
  try { els.video.srcObject = null; } catch (_) { /* ignore */ }
  state.torchOn = false;
  state.torchSupported = false;
  state.switching = false;
  els.torchBtn.hidden = true;
  els.torchBtn.classList.remove('is-active');
  els.torchBtn.setAttribute('aria-pressed', 'false');
  els.switchBtn.hidden = true;
  els.viewfinder.classList.remove('is-locked');
}

function resetTransfer() {
  state.decoder = null;
  state.previewMeta = null;
  state.inconsistentHandled = false;
  state.uniqueFrames = 0;
  state.transferStartedAt = 0;
  state.lastValidAt = 0;
  state.lastInvalidAt = 0;
  state.lastUnrelatedAt = 0;
  state.lastVideoTime = -1;
  state.lastUiPaint = 0;
  state.lastNotice = '';
}

function clearCompleted() {
  revokeBlobUrl();
  state.completed = null;
}

function handleCameraFailure(err) {
  releaseCamera();
  resetTransfer();
  const name = err && err.name ? err.name : '';
  let title = '无法开启摄像头';
  let detail = '请检查摄像头是否可用，然后点击重试。';
  let action = 'fresh';
  if (name === 'NotAllowedError' || name === 'PermissionDeniedError' || name === 'SecurityError') {
    title = '摄像头权限未开启';
    detail = '请在浏览器地址栏的站点设置中允许使用摄像头，然后点击重试。如果当前是在微信等应用的内置浏览器中，建议改用系统浏览器打开本页。';
  } else if (name === 'NotFoundError' || name === 'DevicesNotFoundError') {
    title = '没有找到可用的摄像头';
    detail = '这台设备似乎没有连接摄像头。请确认设备带有可用的摄像头后重试。';
  } else if (name === 'NotReadableError' || name === 'TrackStartError' || name === 'AbortError') {
    title = '摄像头暂时无法使用';
    detail = '摄像头可能正被其他应用或标签页占用。请关闭占用摄像头的应用后重试。';
  } else if (name === 'OverconstrainedError' || name === 'ConstraintNotSatisfiedError') {
    title = '摄像头不支持所需的画面参数';
    detail = '可以尝试关闭其他使用摄像头的应用，或换一个浏览器后再试。';
  } else if (name === 'NotSupportedError' || name === 'InsecureContextError') {
    title = '当前环境无法调用摄像头';
    detail = '请使用最新版的 Chrome、Edge、Safari 或 Firefox，并通过 HTTPS 地址（或 localhost）打开本页。直接双击本地 HTML 文件通常无法使用摄像头。';
  } else if (name === 'TrackEndedError') {
    title = '摄像头连接中断';
    detail = '摄像头可能被系统或其他应用收回了控制权。点击重新接收即可再次开启。';
  } else if (err && err.message) {
    detail = '摄像头返回了错误：' + err.message + '。请点击重试，或换一个浏览器后再试。';
  }
  els.retryBtn.textContent = action === 'fresh' ? '重试' : '重新接收';
  els.errorTitle.textContent = title;
  els.errorDetail.textContent = detail;
  state.errorAction = action;
  state.lastErrorTitle = title;
  setFootnote('摄像头未在运行 · 只在你点击后开启');
  setMode('error');
  announce(title);
}

async function openCameraStream(token) {
  if (!navigator.mediaDevices || typeof navigator.mediaDevices.getUserMedia !== 'function') {
    throw new Error('浏览器不支持媒体设备接口');
  }
  try {
    return await navigator.mediaDevices.getUserMedia(buildConstraints(null));
  } catch (err) {
    // Some cameras reject optional resolution requests; fall back to a plain request.
    if (err && (err.name === 'OverconstrainedError' || err.name === 'ConstraintNotSatisfiedError')) {
      return navigator.mediaDevices.getUserMedia({ audio: false, video: true });
    }
    throw err;
  }
}

/**
 * Start a brand-new transfer. The camera is requested only from this explicit
 * user action (or a retry/receive-another click).
 */
async function startFreshScan() {
  if (state.mode === 'starting' || state.mode === 'scanning' || state.mode === 'verifying') return;
  clearCompleted();
  releaseCamera();
  resetTransfer();
  const token = ++state.token;
  resetScanDisplay();
  setMode('starting');

  if (!window.isSecureContext) {
    handleCameraFailure({ name: 'InsecureContextError' });
    return;
  }
  if (!navigator.mediaDevices || typeof navigator.mediaDevices.getUserMedia !== 'function') {
    handleCameraFailure({ name: 'NotSupportedError' });
    return;
  }
  if (!jsQR) jsQR = window.jsQR;
  if (state.engine === 'jsqr' && typeof jsQR !== 'function') {
    els.errorTitle.textContent = '解码组件未能加载';
    els.errorDetail.textContent = '请刷新页面重试，或确认 assets 与 vendor 目录完整上传。';
    els.retryBtn.textContent = '刷新页面';
    state.errorAction = 'reload';
    state.mode = 'error';
    els.viewfinder.dataset.mode = 'error';
    els.viewScan.hidden = true;
    els.viewError.hidden = false;
    return;
  }

  let stream;
  try {
    stream = await openCameraStream(token);
  } catch (err) {
    if (token !== state.token) return;
    handleCameraFailure(err);
    return;
  }
  if (token !== state.token) {
    stream.getTracks().forEach((track) => track.stop());
    return;
  }

  const track = stream.getVideoTracks()[0];
  if (!track) {
    stream.getTracks().forEach((t) => t.stop());
    handleCameraFailure({ name: 'NotFoundError' });
    return;
  }

  state.stream = stream;
  state.videoTrack = track;
  els.video.srcObject = stream;
  els.video.muted = true;
  els.video.playsInline = true;

  track.addEventListener('ended', () => {
    if (state.stream !== stream) return;
    if (state.mode === 'starting' || state.mode === 'scanning') {
      handleCameraFailure({ name: 'TrackEndedError' });
    }
  });

  try {
    await els.video.play();
  } catch (err) {
    if (token !== state.token) return;
    handleCameraFailure(err && err.name ? err : new Error('无法播放摄像头画面'));
    return;
  }
  if (token !== state.token || state.stream !== stream) return;

  state.cameraStartedAt = performance.now();
  state.lastVideoTime = -1;
  state.lastUiPaint = 0;
  els.videoTrack = track;
  setMode('scanning');
  setFootnote('摄像头已开启 · 画面只在本机实时处理');
  updateLiveUI(performance.now(), true);
  announce('摄像头已开启，请将发送端的动态二维码对准取景框。');

  // Enumerate only after permission is granted, so labels/deviceIds are usable.
  void refreshCameraCapabilities(token);
  void requestWakeLock();

  state.uiTimer = window.setInterval(() => {
    if (state.mode === 'scanning') updateLiveUI(performance.now());
  }, 200);

  scheduleFrame(token);
}

async function refreshCameraCapabilities(token) {
  if (!state.videoTrack) return;
  try {
    const all = await navigator.mediaDevices.enumerateDevices();
    if (token !== state.token || state.mode !== 'scanning') return;
    state.devices = all.filter((d) => d.kind === 'videoinput');
    const settings = state.videoTrack.getSettings ? state.videoTrack.getSettings() : {};
    state.deviceIndex = state.devices.findIndex((d) => d.deviceId === settings.deviceId);
    els.switchBtn.hidden = state.devices.length < 2;
    let caps = {};
    try { caps = state.videoTrack.getCapabilities ? state.videoTrack.getCapabilities() : {}; } catch (_) { caps = {}; }
    state.torchSupported = Boolean(caps && caps.torch);
    els.torchBtn.hidden = !state.torchSupported;
    els.torchBtn.setAttribute('aria-pressed', state.torchOn ? 'true' : 'false');
    els.torchBtn.classList.toggle('is-active', state.torchOn);
  } catch (_) {
    els.switchBtn.hidden = true;
    els.torchBtn.hidden = true;
  }
}

async function switchCamera() {
  if (state.switching || state.mode !== 'scanning' || !state.stream || !state.videoTrack) return;
  if (state.devices.length < 2) return;
  const token = state.token;
  const oldStream = state.stream;
  const nextIndex = (state.deviceIndex + 1 + state.devices.length) % state.devices.length;
  const next = state.devices[nextIndex];
  if (!next) return;
  state.switching = true;
  setSignal('正在切换镜头…', '');
  let nextStream = null;
  try {
    nextStream = await navigator.mediaDevices.getUserMedia(buildConstraints(next.deviceId));
    if (token !== state.token || state.mode !== 'scanning' || state.stream !== oldStream) {
      nextStream.getTracks().forEach((t) => t.stop());
      return;
    }
    const nextTrack = nextStream.getVideoTracks()[0];
    if (!nextTrack) throw new Error('未找到新的视频轨道');
    // Detach old stream first so its stop() cannot be mistaken for an unexpected end.
    state.stream = nextStream;
    state.videoTrack = nextTrack;
    state.torchOn = false;
    state.torchSupported = false;
    els.torchBtn.hidden = true;
    els.torchBtn.classList.remove('is-active');
    try { oldStream.getTracks().forEach((t) => t.stop()); } catch (_) { /* ignore */ }
    nextTrack.addEventListener('ended', () => {
      if (state.stream !== nextStream) return;
      if (state.mode === 'starting' || state.mode === 'scanning') {
        handleCameraFailure({ name: 'TrackEndedError' });
      }
    });
    els.video.srcObject = nextStream;
    await els.video.play();
    if (token !== state.token || state.stream !== nextStream) return;
    state.lastVideoTime = -1;
    state.lastVideoWidth = 0;
    state.lastVideoHeight = 0;
    await refreshCameraCapabilities(token);
    setSignal('镜头已切换', '');
  } catch (err) {
    if (nextStream) {
      try { nextStream.getTracks().forEach((t) => t.stop()); } catch (_) { /* ignore */ }
    }
    if (token === state.token && state.mode === 'scanning') {
      setSignal('该镜头无法开启，已保留当前镜头', 'warn');
      state.lastNotice = 'switch-failed';
    }
  } finally {
    state.switching = false;
  }
}

async function toggleTorch() {
  if (!state.torchSupported || !state.videoTrack) return;
  const next = !state.torchOn;
  try {
    await state.videoTrack.applyConstraints({ advanced: [{ torch: next }] });
    state.torchOn = next;
    els.torchBtn.classList.toggle('is-active', next);
    els.torchBtn.setAttribute('aria-pressed', next ? 'true' : 'false');
    els.torchBtn.title = next ? '关闭补光灯' : '打开补光灯';
  } catch (_) {
    setSignal('当前镜头无法控制补光灯', 'warn');
    state.lastNotice = 'torch-failed';
  }
}

function stopAndReturnIdle() {
  releaseCamera();
  clearCompleted();
  resetTransfer();
  setFootnote('摄像头只在你点击后开启');
  setMode('idle');
  announce('已停止扫描。');
}

/* -------------------------------------------------------------------------- */
/* Scanning loop                                                              */
/* -------------------------------------------------------------------------- */

function scheduleFrame(token) {
  if (token !== state.token || state.mode !== 'scanning') return;
  state.rafId = requestAnimationFrame(() => {
    scanTick(token).catch(() => {
      state.lastNotice = 'frame-error';
      scheduleFrame(token);
    });
  });
}

async function scanTick(token) {
  if (token !== state.token || state.mode !== 'scanning') return;
  const now = performance.now();
  updateLiveUI(now);

  const video = els.video;
  const vw = video.videoWidth || 0;
  const vh = video.videoHeight || 0;
  if (vw > 0 && vh > 0) {
    // Skip frames the camera has not refreshed yet; this saves CPU and battery.
    if (video.currentTime !== state.lastVideoTime || vw !== state.lastVideoWidth || vh !== state.lastVideoHeight) {
      state.lastVideoTime = video.currentTime;
      state.lastVideoWidth = vw;
      state.lastVideoHeight = vh;
      try {
        const minSide = Math.min(vw, vh);
        const sourceSide = Math.max(1, Math.min(minSide, Math.floor(minSide * ROI_RATIO)));
        const sx = Math.floor((vw - sourceSide) / 2);
        const sy = Math.floor((vh - sourceSide) / 2);
        const side = Math.min(SCAN_MAX_SIDE, sourceSide);
        if (canvas.width !== side) {
          canvas.width = side;
          canvas.height = side;
        }
        ctx.imageSmoothingEnabled = side !== sourceSide;
        if (ctx.imageSmoothingQuality) ctx.imageSmoothingQuality = 'high';
        ctx.drawImage(video, sx, sy, sourceSide, sourceSide, 0, 0, side, side);
        const image = ctx.getImageData(0, 0, side, side);
        let decodedBytes = null;

        if (state.engine === 'zxing') {
          if (zxingInitPromise) await zxingInitPromise;
          if (token !== state.token || state.mode !== 'scanning') return;
          if (state.engine === 'zxing') {
            try {
              const results = await readZxingBarcodes(image, ZXING_OPTIONS);
              if (token !== state.token || state.mode !== 'scanning') return;
              if (results && results.length > 0) {
                const first = results[0];
                if (first && first.isValid !== false && first.bytes && first.bytes.length) {
                  decodedBytes = first.bytes instanceof Uint8Array ? first.bytes : Uint8Array.from(first.bytes);
                }
              }
            } catch (_) {
              // If the WASM runtime cannot run in this browser, fall back to jsQR.
              state.engine = 'jsqr';
              state.lastNotice = 'zxing-runtime-failed';
            }
          }
        }

        if (!decodedBytes && state.engine === 'jsqr') {
          if (typeof jsQR !== 'function') jsQR = window.jsQR;
          if (typeof jsQR === 'function') {
            const decoded = jsQR(image.data, side, side, { inversionAttempts: 'dontInvert' });
            if (decoded && decoded.binaryData && decoded.binaryData.length) {
              decodedBytes = Uint8Array.from(decoded.binaryData);
            }
          }
        }

        if (decodedBytes) onQrBytes(decodedBytes, performance.now());
      } catch (_) {
        // A single bad frame should never tear down the transfer.
        state.lastNotice = 'frame-error';
      }
    }
  }
  scheduleFrame(token);
}

/* -------------------------------------------------------------------------- */
/* Protocol events and live stats                                             */
/* -------------------------------------------------------------------------- */

function beginDecoder(frame, now) {
  state.decoder = new FountainDecoder(frame);
  state.previewMeta = null;
  state.inconsistentHandled = false;
  state.uniqueFrames = 0;
  state.transferStartedAt = now;
  setText(els.sessionId, toHex(frame.transferId.slice(0, 4)).toUpperCase());
  els.sessionChip.hidden = false;
  setText(els.statK, '/ ' + state.decoder.k);
}

function onQrBytes(bytes, now) {
  if (state.mode !== 'scanning') return;
  const parsed = inspectFrame(bytes);
  if (!parsed.ok) {
    if (parsed.reason === 'not-dot2') {
      state.lastUnrelatedAt = now;
      state.lastInvalidAt = 0;
    } else {
      state.lastInvalidAt = now;
      state.lastUnrelatedAt = 0;
    }
    updateLiveUI(now, true);
    return;
  }
  const frame = parsed.frame;
  state.lastValidAt = now;

  if (!state.decoder || !sameSession(state.decoder, frame)) {
    // New transferId or changed transfer settings: the sender always restarts.
    beginDecoder(frame, now);
  }
  const decoder = state.decoder;
  if (decoder.complete) return;

  let result;
  try {
    result = decoder.addFrame(bytes, frame);
  } catch (err) {
    failTransfer(err);
    return;
  }
  state.uniqueFrames = decoder.uniqueFrames;

  if (result.inconsistent && !state.inconsistentHandled) {
    state.inconsistentHandled = true;
    failTransfer(new ProtocolError('INCONSISTENT', '数据块之间出现无法调和的矛盾'));
    return;
  }

  if (!state.previewMeta) {
    const preview = decoder.previewMetadata();
    if (preview) {
      state.previewMeta = preview;
      announce('已识别文件 ' + preview.name + '，正在接收。');
    }
  }

  updateLiveUI(now, true);

  if (decoder.complete) {
    void finishTransfer();
  }
}

function updateLiveUI(now, force) {
  if (state.mode !== 'scanning' && state.mode !== 'verifying') return;
  if (!force && now - state.lastUiPaint < 110) return;
  state.lastUiPaint = now;

  if (state.mode === 'verifying') {
    updateVerifyingUI();
    return;
  }

  const decoder = state.decoder;
  const total = decoder ? decoder.k : 0;
  const resolved = decoder ? decoder.resolved : 0;
  const percent = decoder ? Math.floor((resolved / total) * 100) : 0;
  setText(els.percentValue, String(percent));
  setStyleRing(decoder ? resolved / total : 0);
  els.ring.setAttribute('aria-label', '还原进度 ' + percent + '%');
  setText(els.statBlocks, String(resolved));
  setText(els.statK, decoder ? '/ ' + total : '/ —');
  setText(els.statFrames, String(decoder ? decoder.uniqueFrames : 0));

  const timerStart = state.transferStartedAt || state.cameraStartedAt || now;
  setText(els.statTime, formatDuration(now - timerStart));

  const cameraAge = now - state.cameraStartedAt;
  const sinceValid = state.lastValidAt ? now - state.lastValidAt : Infinity;
  const locked = state.lastValidAt > 0 && sinceValid <= LOCK_WINDOW_MS;
  const invalidRecent = state.lastInvalidAt > 0 && now - state.lastInvalidAt <= ERROR_WINDOW_MS;
  const unrelatedRecent = state.lastUnrelatedAt > 0 && now - state.lastUnrelatedAt <= ERROR_WINDOW_MS;

  els.viewfinder.classList.toggle('is-locked', locked);

  let chip;
  let tone = '';
  let live;
  let liveTone = '';
  let title;
  let sub;
  let note;

  if (locked) {
    chip = '已锁定光码';
    live = '已锁定光码 · 正在接收';
    liveTone = 'is-ok';
  } else if (invalidRecent) {
    chip = '帧校验异常';
    tone = 'warn';
    live = '二维码帧校验异常';
    liveTone = 'is-warn';
  } else if (unrelatedRecent) {
    chip = '检测到其他二维码';
    tone = 'warn';
    live = '这不是光码传输二维码';
    liveTone = 'is-warn';
  } else if (state.lastValidAt > 0) {
    chip = '等待光码重新出现';
    live = '信号暂断 · 等待二维码';
  } else if (cameraAge < 900) {
    chip = '唤起相机';
    live = '摄像头正在对焦';
  } else {
    chip = '正在寻找二维码';
    live = '正在搜索光码';
  }

  // Only surface the "not a compatible code" message for recent frames.
  if (!locked && (invalidRecent || unrelatedRecent)) {
    setSignal(chip, 'warn');
  } else {
    setSignal(chip, tone);
  }
  els.liveDot.className = 'live-dot' + (liveTone ? ' ' + liveTone : '');
  setText(els.scanStatus, live);

  if (state.previewMeta) {
    title = state.previewMeta.name;
    sub = '文件信息已还原，请保持二维码在取景框内，直至全部数据块接收完成。';
    note = '喷泉码会自动补齐镜头漏掉的帧，偶尔晃动或失焦无需重扫。';
  } else if (locked) {
    title = decoder ? '正在还原文件…' : '已识别光码，正在解析…';
    sub = decoder && resolved === 0
      ? '已捕获 ' + decoder.uniqueFrames + ' 帧，正在等待第一组可独立还原的数据块。'
      : '二维码信号稳定，更多数据块正在抵达。';
    note = decoder && resolved === 0
      ? '喷泉码正在收集彼此独立的方程，首批数据块还原后进度会快速增长。'
      : '喷泉码会自动补齐镜头漏掉的帧，偶尔晃动或失焦无需重扫。';
  } else if (invalidRecent) {
    title = decoder ? '正在等待有效的下一帧' : '二维码帧未通过校验';
    sub = '请调整手机与屏幕的距离，让二维码清晰、完整地落在取景框内。';
    note = '显示的是兼容的 DOT2 信号，但这一帧数据校验失败，通常是反光、模糊或拍到切换瞬间造成的。';
  } else if (unrelatedRecent) {
    title = decoder ? '请切回发送端的动态二维码' : '这个二维码不是传输信号';
    sub = '本页只接收发送端扩展生成的 DOT2 动态帧；普通网址二维码无法还原文件。';
    note = '请确认发送端显示的是正在流动的二维码，并将它完整放入取景框。';
  } else if (state.lastValidAt > 0) {
    title = decoder ? '信号暂时中断' : '等待光码重新出现';
    sub = '进度已为你保留。请重新对准发送端的二维码，保持画面稳定。';
    note = '无需重新开始，已还原的数据块仍然保存在当前页面内存中。';
  } else if (cameraAge > 6500) {
    title = '还没有识别到光码';
    sub = '让二维码尽量占满取景框，避开反光与强光直射；也可以适当调高屏幕亮度。';
    note = '识别较慢时，可在发送端把 bytes / frame 调低到 1465 或 1000，二维码会更稀疏、更容易识别。';
  } else {
    title = '等待光码出现';
    sub = '将发送端屏幕上的动态二维码放入取景框，保持画面稳定。';
    note = '画面只在本机处理；当二维码完整入镜后会自动开始还原。';
  }

  setText(els.scanTitle, title);
  setText(els.scanSub, sub);
  setText(els.progressNote, note);
}

/* -------------------------------------------------------------------------- */
/* Completion, verification and download                                      */
/* -------------------------------------------------------------------------- */

function stopCaptureOnly() {
  state.token++;
  if (state.rafId) {
    cancelAnimationFrame(state.rafId);
    state.rafId = 0;
  }
  if (state.uiTimer) {
    clearInterval(state.uiTimer);
    state.uiTimer = 0;
  }
  releaseWakeLock();
  const stream = state.stream;
  state.stream = null;
  state.videoTrack = null;
  if (stream) {
    try { stream.getTracks().forEach((track) => track.stop()); } catch (_) { /* ignore */ }
  }
  try { els.video.pause(); } catch (_) { /* ignore */ }
  try { els.video.srcObject = null; } catch (_) { /* ignore */ }
  state.torchOn = false;
  state.torchSupported = false;
  els.torchBtn.hidden = true;
  els.switchBtn.hidden = true;
  els.viewfinder.classList.remove('is-locked');
}

function shortenHash(hex) {
  return hex.slice(0, 12) + '…' + hex.slice(-8);
}

function renderSuccess(info) {
  setText(els.fileName, info.metadata.name);
  setText(els.fileSize, humanBytes(info.metadata.size));
  setText(els.fileType, info.metadata.type);
  els.fileType.title = '发送端声明的 MIME 类型（仅用于显示）';
  setText(els.hashText, shortenHash(info.sha256Hex));
  els.hashText.title = info.sha256Hex;
  setText(els.downloadSize, humanBytes(info.metadata.size));
  els.downloadBtn.href = info.blobUrl;
  els.downloadBtn.download = info.metadata.name;
  els.downloadBtn.setAttribute('aria-label', '保存文件 ' + info.metadata.name + '，' + humanBytes(info.metadata.size));
  setText(els.transferFacts, info.k + ' 块 · ' + info.frames + ' 帧 · ' + formatDuration(info.elapsedMs));
}

async function finishTransfer() {
  if (state.mode !== 'scanning' || !state.decoder || !state.decoder.complete) return;
  const decoder = state.decoder;
  const k = decoder.k;
  const frames = decoder.uniqueFrames;
  const elapsedMs = performance.now() - (state.transferStartedAt || performance.now());
  const expectedHash = decoder.containerSha256.slice();

  if (state.rafId) {
    cancelAnimationFrame(state.rafId);
    state.rafId = 0;
  }
  if (state.uiTimer) {
    clearInterval(state.uiTimer);
    state.uiTimer = 0;
  }
  setMode('verifying');
  updateVerifyingUI();

  // Give the browser a moment to paint the 100% / verifying state.
  await new Promise((resolve) => setTimeout(resolve, 30));

  try {
    const container = decoder.assembleContainer();
    const verified = await verifyContainer(container, expectedHash);
    // Detach large solver buffers as early as possible.
    state.decoder = null;
    const blob = new Blob([verified.fileBytes], { type: 'application/octet-stream' });
    const blobUrl = URL.createObjectURL(blob);
    revokeBlobUrl();
    state.blobUrl = blobUrl;
    const info = {
      metadata: verified.metadata,
      sha256Hex: verified.sha256Hex,
      blobUrl,
      k,
      frames,
      elapsedMs,
      solvedByGaussian: decoder.solvedByGaussian,
    };
    state.completed = info;
    stopCaptureOnly();
    setFootnote('传输完成 · 摄像头已关闭');
    setMode('success');
    renderSuccess(info);
    announce('文件 ' + info.metadata.name + ' 接收完成，完整性校验通过，可以保存。');
  } catch (err) {
    state.decoder = null;
    failTransfer(err);
  }
}

function failTransfer(err) {
  clearCompleted();
  stopCaptureOnly();
  resetTransfer();
  let title = '接收过程中出现异常';
  let detail = '本次接收已停止。请点击重新接收后再试一次。';
  if (err instanceof ProtocolError) {
    if (err.code === 'HASH_MISMATCH') {
      title = '文件完整性校验未通过';
      detail = '还原出的数据与发送端的 SHA-256 摘要不一致，文件可能在传输中出错。为安全起见，这份文件不会提供下载。请点击重新接收并重新扫码。';
    } else if (err.code === 'BAD_CONTAINER' || err.code === 'BAD_HASH') {
      title = '文件格式无法解析';
      detail = '还原出的数据不是有效的 DOF2 文件容器，或文件元数据不一致。请确认发送端是本扩展，并重新扫码。';
    } else if (err.code === 'HASH_UNAVAILABLE') {
      title = '无法校验文件完整性';
      detail = '当前浏览器没有提供 Web Crypto（SHA-256）能力，因此不会提供未经校验的文件。请通过 HTTPS 使用新版浏览器打开本页。';
    } else if (err.code === 'INCONSISTENT') {
      title = '数据块出现不一致';
      detail = '不同二维码帧之间出现了无法调和的矛盾，本次接收已安全停止。请点击重新接收后再试一次。';
    } else {
      detail = err.message || detail;
    }
  } else if (err && err.message) {
    detail = '还原文件时出现异常：' + err.message + '。为安全起见，请重新接收。';
  }
  els.retryBtn.textContent = '重新接收';
  els.errorTitle.textContent = title;
  els.errorDetail.textContent = detail;
  state.errorAction = 'fresh';
  state.lastErrorTitle = title;
  setFootnote('本次接收已停止 · 摄像头已关闭');
  setMode('error');
  announce(title);
}

/* -------------------------------------------------------------------------- */
/* Bindings                                                                   */
/* -------------------------------------------------------------------------- */

els.startBtn.addEventListener('click', () => { void startFreshScan(); });
els.cancelBtn.addEventListener('click', () => { stopAndReturnIdle(); });
els.againBtn.addEventListener('click', () => {
  clearCompleted();
  resetTransfer();
  setFootnote('摄像头只在你点击后开启');
  setMode('idle');
  void startFreshScan();
});
els.retryBtn.addEventListener('click', () => {
  if (state.errorAction === 'reload') {
    window.location.reload();
    return;
  }
  setFootnote('摄像头只在你点击后开启');
  setMode('idle');
  void startFreshScan();
});
els.errorBackBtn.addEventListener('click', () => {
  clearCompleted();
  resetTransfer();
  setFootnote('摄像头只在你点击后开启');
  setMode('idle');
});
els.torchBtn.addEventListener('click', () => { void toggleTorch(); });
els.switchBtn.addEventListener('click', () => { void switchCamera(); });

document.addEventListener('visibilitychange', () => {
  if (!document.hidden && state.mode === 'scanning') {
    state.lastVideoTime = -1;
    void requestWakeLock();
  }
});

window.addEventListener('pagehide', () => {
  releaseCamera();
  revokeBlobUrl();
});

// Initial paint.
resetScanDisplay();
setFootnote('摄像头只在你点击后开启');
setMode('idle');

// Optional automation hook, enabled only with ?selftest in the URL.
if (new URLSearchParams(window.location.search).has('selftest')) {
  window.__lumenSelfTest = {
    feedQrBytes(bytes) { onQrBytes(bytes instanceof Uint8Array ? bytes : Uint8Array.from(bytes), performance.now()); },
    snapshot() {
      return {
        mode: state.mode,
        resolved: state.decoder ? state.decoder.resolved : (state.completed ? state.completed.k : 0),
        k: state.decoder ? state.decoder.k : (state.completed ? state.completed.k : 0),
        uniqueFrames: state.decoder ? state.decoder.uniqueFrames : 0,
        preview: state.previewMeta,
        completed: state.completed ? {
          name: state.completed.metadata.name,
          size: state.completed.metadata.size,
          type: state.completed.metadata.type,
          hash: state.completed.sha256Hex,
          k: state.completed.k,
          frames: state.completed.frames,
          elapsedMs: state.completed.elapsedMs,
          blobUrl: state.completed.blobUrl,
        } : null,
        errorTitle: state.lastErrorTitle,
        errorDetail: els.errorDetail.textContent,
        scanStatus: els.scanStatus.textContent,
        scanTitle: els.scanTitle.textContent,
      };
    },
    ui: els,
    state,
  };
}
