/*
 * protocol.js — DOT2 / DOF2 receiver core
 *
 * Clean-room implementation of the receiver side of the optical transfer
 * format emitted by the Decimen Optical Transfer browser extension.
 * No network access, no third-party dependencies.
 */

export const PROTOCOL = Object.freeze({
  FRAME_MAGIC: 'DOT2',
  CONTAINER_MAGIC: 'DOF2',
  VERSION: 2,
  HEADER_LEN: 76,
  CRC_OFFSET: 72,
  MAX_BLOCK_LEN: 3072,
  MAX_CONTAINER_LEN: 26 * 1024 * 1024,
  MAX_FILE_LEN: 25 * 1024 * 1024,
  MAX_METADATA_LEN: 16 * 1024,
  MAX_BLOCKS: 65536,
});

export class ProtocolError extends Error {
  constructor(code, message) {
    super(message);
    this.name = 'ProtocolError';
    this.code = code;
  }
}

/* ------------------------------------------------------------------ */
/* CRC-32C and hashing helpers                                        */
/* ------------------------------------------------------------------ */

const CRC_TABLE = (() => {
  const table = new Uint32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let bit = 0; bit < 8; bit++) {
      c = c & 1 ? 0x82f63b78 ^ (c >>> 1) : c >>> 1;
    }
    table[n] = c >>> 0;
  }
  return table;
})();

function crcUpdate(crc, bytes, start, end) {
  let c = crc;
  for (let i = start; i < end; i++) {
    c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  }
  return c;
}

/** CRC-32C (Castagnoli), matching the sender's table-driven implementation. */
export function crc32c(bytes) {
  return (crcUpdate(0xffffffff, bytes, 0, bytes.length) ^ 0xffffffff) >>> 0;
}

export function toHex(bytes) {
  let s = '';
  for (let i = 0; i < bytes.length; i++) {
    s += bytes[i].toString(16).padStart(2, '0');
  }
  return s;
}

function bytesEqual(a, b) {
  if (a.length !== b.length) return false;
  let diff = 0;
  for (let i = 0; i < a.length; i++) diff |= a[i] ^ b[i];
  return diff === 0;
}

/* ------------------------------------------------------------------ */
/* Frame parsing                                                      */
/* ------------------------------------------------------------------ */

const MAGIC_DOT2 = [0x44, 0x4f, 0x54, 0x32];

/**
 * Validate a raw QR payload and return its DOT2 frame header.
 * Never throws for malformed scanner input.
 * @param {Uint8Array} bytes
 */
export function inspectFrame(bytes) {
  if (!(bytes instanceof Uint8Array) || bytes.length < 4 ||
      bytes[0] !== MAGIC_DOT2[0] || bytes[1] !== MAGIC_DOT2[1] ||
      bytes[2] !== MAGIC_DOT2[2] || bytes[3] !== MAGIC_DOT2[3]) {
    return { ok: false, reason: 'not-dot2' };
  }
  if (bytes.length < PROTOCOL.HEADER_LEN) {
    return { ok: false, reason: 'invalid', message: '帧长度不足' };
  }
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  const version = bytes[4];
  const flags = bytes[5];
  const headerLen = view.getUint16(6, true);
  if (version !== PROTOCOL.VERSION) {
    return { ok: false, reason: 'invalid', message: '不支持的协议版本 ' + version };
  }
  if (flags !== 0) return { ok: false, reason: 'invalid', message: '不支持的帧标志' };
  if (headerLen !== PROTOCOL.HEADER_LEN) {
    return { ok: false, reason: 'invalid', message: '帧头长度异常' };
  }

  const seq = view.getUint32(24, true);
  const k = view.getUint32(28, true);
  const blockLen = view.getUint16(32, true);
  const reserved = view.getUint16(34, true);
  const totalLen = view.getUint32(36, true);

  if (reserved !== 0) return { ok: false, reason: 'invalid', message: '保留字段非零' };
  if (blockLen < 1 || blockLen > PROTOCOL.MAX_BLOCK_LEN) {
    return { ok: false, reason: 'invalid', message: '数据块长度越界' };
  }
  if (bytes.length !== PROTOCOL.HEADER_LEN + blockLen) {
    return { ok: false, reason: 'invalid', message: '帧长度与帧头不符' };
  }
  if (k < 1 || k > PROTOCOL.MAX_BLOCKS) {
    return { ok: false, reason: 'invalid', message: '数据块数量越界' };
  }
  if (totalLen < 1 || totalLen > PROTOCOL.MAX_CONTAINER_LEN) {
    return { ok: false, reason: 'invalid', message: '数据总量越界' };
  }
  if (k !== Math.ceil(totalLen / blockLen)) {
    return { ok: false, reason: 'invalid', message: '分块参数不一致' };
  }

  // The stored checksum covers header bytes [0, 72) followed by the payload.
  let crc = crcUpdate(0xffffffff, bytes, 0, PROTOCOL.CRC_OFFSET);
  crc = crcUpdate(crc, bytes, PROTOCOL.HEADER_LEN, bytes.length);
  crc = (crc ^ 0xffffffff) >>> 0;
  if (crc !== view.getUint32(PROTOCOL.CRC_OFFSET, true)) {
    return { ok: false, reason: 'invalid', message: '帧校验失败' };
  }

  return {
    ok: true,
    frame: {
      version,
      flags,
      headerLen,
      transferId: bytes.slice(8, 24),
      seq,
      k,
      blockLen,
      reserved,
      totalLen,
      containerSha256: bytes.slice(40, 72),
    },
  };
}

export function sameSession(a, b) {
  return a.k === b.k &&
    a.blockLen === b.blockLen &&
    a.totalLen === b.totalLen &&
    bytesEqual(a.transferId, b.transferId) &&
    bytesEqual(a.containerSha256, b.containerSha256);
}

/* ------------------------------------------------------------------ */
/* Fountain (LT) code parameters — mirrors the sender exactly         */
/* ------------------------------------------------------------------ */

const LN2 = 0.6931471805599453;

// Harmonic number approximation H(t) used by the sender.
function harmonic(t) {
  let n = 0;
  let i = t;
  while (i >= 1.5) { i /= 2; n++; }
  while (i < 0.75) { i *= 2; n--; }
  const r = (i - 1) / (i + 1);
  const e = r * r;
  let o = r;
  let s = 0;
  for (let a = 1; a <= 21; a += 2) {
    s += o / a;
    o *= e;
  }
  return n * LN2 + 2 * s;
}

/**
 * Robust Soliton degree CDF. Must reproduce the sender's floating point
 * accumulation order because it determines the PRNG-selected degree.
 */
export function degreeCdf(k) {
  const cdf = new Float64Array(k);
  if (k === 1) { cdf[0] = 1; return cdf; }
  const spike = Math.max(1, 0.1 * harmonic(k / 0.5) * Math.sqrt(k));
  const pivot = Math.min(k, Math.ceil(k / spike));
  let sum = 0;
  for (let d = 1; d <= k; d++) {
    const rho = d === 1 ? 1 / k : 1 / (d * (d - 1));
    let tau = 0;
    if (d < pivot) tau = spike / (d * k);
    else if (d === pivot) tau = spike * Math.max(0, harmonic(spike / 0.5)) / k;
    sum += rho + tau;
    cdf[d - 1] = sum;
  }
  for (let d = 0; d < k; d++) cdf[d] /= sum;
  cdf[k - 1] = 1;
  return cdf;
}

function mixSeed(seed, seq) {
  let i = Math.imul((seed + 1) | 0, 2654435761) ^ ((seq + 2246822507) | 0);
  i = Math.imul(i ^ (i >>> 13), 3266489909);
  return (i ^ (i >>> 16)) | 0;
}

function createRng(state) {
  let n = state | 0;
  return () => {
    n = (n + 2654435769) | 0;
    let i = n ^ (n >>> 16);
    i = Math.imul(i, 569420461);
    i ^= i >>> 15;
    i = Math.imul(i, 1935289751);
    i ^= i >>> 15;
    return i >>> 0;
  };
}

/**
 * Source-block indices XORed into frame \`seq\`.
 * @returns {Uint32Array}
 */
export function generateIndices(k, cdf, seed, seq) {
  const rng = createRng(mixSeed(seed, seq));
  const target = rng() * 2 ** -32;
  let lo = 0;
  let hi = k - 1;
  while (lo < hi) {
    const mid = (lo + hi) >> 1;
    if (cdf[mid] >= target) hi = mid;
    else lo = mid + 1;
  }
  const degree = Math.min(k, lo + 1);

  if (degree > (k >> 3)) {
    const pool = new Uint32Array(k);
    for (let i = 0; i < k; i++) pool[i] = i;
    const out = new Uint32Array(degree);
    for (let f = 0; f < degree; f++) {
      const d = f + (rng() % (k - f));
      const tmp = pool[f];
      pool[f] = pool[d];
      pool[d] = tmp;
      out[f] = pool[f];
    }
    return out;
  }

  const picked = new Set();
  while (picked.size < degree) picked.add(rng() % k);
  return Uint32Array.from(picked);
}

/* ------------------------------------------------------------------ */
/* Fountain decoder                                                   */
/* ------------------------------------------------------------------ */

const GAUSS_MAX_UNKNOWN = 1536;

/**
 * Online solver for the random linear fountain stream.
 *
 * Most blocks are recovered by belief propagation (peeling): every incoming
 * frame is XORed with already-known blocks, and an equation with one unknown
 * resolves immediately. When only a small core remains, dense Gaussian
 * elimination over GF(2) finishes the system. Both stages operate on 32-bit
 * words and never need to keep raw frames or a dense k×k matrix.
 */
export class FountainDecoder {
  /** @param {ReturnType<typeof inspectFrame>['frame']} frame */
  constructor(frame) {
    this.k = frame.k;
    this.blockLen = frame.blockLen;
    this.totalLen = frame.totalLen;
    this.transferId = frame.transferId.slice();
    this.containerSha256 = frame.containerSha256.slice();
    this.seed = crc32c(this.transferId) | 0;
    this.cdf = degreeCdf(this.k);

    this.words = Math.ceil(this.blockLen / 4);
    this.stride = this.words * 4;

    // k source blocks, each zero-padded to a whole number of 32-bit words.
    this.blocks = new Uint32Array(this.k * this.words);
    this.recovered = new Uint8Array(this.k);
    this.resolved = 0;

    this.adj = new Array(this.k).fill(null);
    this.equations = [];
    this.activeCount = 0;
    this.seen = new Set();

    this.queue = [];
    this.queueHead = 0;

    this.inconsistent = false;
    this.solvedByGaussian = false;
    this._gaussAttempt = null;
    this._preview = undefined;
  }

  get complete() {
    return this.resolved === this.k;
  }

  get remaining() {
    return this.k - this.resolved;
  }

  get uniqueFrames() {
    return this.seen.size;
  }

  _xorBlock(dst, srcOffset) {
    const dstWords = this.words;
    const blocks = this.blocks;
    for (let w = 0; w < dstWords; w++) dst[w] ^= blocks[srcOffset + w];
  }

  _xorWords(dst, src) {
    for (let w = 0; w < this.words; w++) dst[w] ^= src[w];
  }

  _isZero(rhs) {
    for (let w = 0; w < rhs.length; w++) if (rhs[w] !== 0) return false;
    return true;
  }

  _resolve(v, rhs) {
    if (this.recovered[v]) return;
    this.blocks.set(rhs, v * this.words);
    this.recovered[v] = 1;
    this.resolved++;
    this.queue.push(v);
  }

  /** Propagate newly recovered blocks through every equation containing them. */
  _drain() {
    const words = this.words;
    while (this.queueHead < this.queue.length) {
      const v = this.queue[this.queueHead++];
      const list = this.adj[v];
      this.adj[v] = null;
      if (!list) continue;
      const blockOffset = v * words;
      for (let n = 0; n < list.length; n++) {
        const eq = this.equations[list[n]];
        if (!eq.active) continue;
        if (!eq.vars.delete(v)) continue;
        this._xorBlock(eq.rhs, blockOffset);
        if (eq.vars.size === 0) {
          const ok = this._isZero(eq.rhs);
          eq.active = false;
          eq.vars = null;
          eq.rhs = null;
          this.activeCount--;
          if (!ok) this.inconsistent = true;
        } else if (eq.vars.size === 1) {
          const w = eq.vars.values().next().value;
          const rhs = eq.rhs;
          eq.active = false;
          eq.vars = null;
          eq.rhs = null;
          this.activeCount--;
          this._resolve(w, rhs);
        }
      }
    }
    // All queued resolutions were processed. Drop the consumed queue storage.
    this.queue = [];
    this.queueHead = 0;
  }

  /**
   * Feed one complete, CRC-valid frame (76-byte header + payload).
   * @param {Uint8Array} bytes
   * @param {ReturnType<typeof inspectFrame>['frame']} frame
   */
  addFrame(bytes, frame) {
    if (this.complete) {
      return { status: 'complete', completed: true, inconsistent: this.inconsistent };
    }
    if (!sameSession(this, frame)) {
      throw new ProtocolError('SESSION_MISMATCH', '帧参数与当前接收会话不一致');
    }
    if (this.seen.has(frame.seq)) {
      return { status: 'duplicate', completed: this.complete, inconsistent: this.inconsistent };
    }
    this.seen.add(frame.seq);

    const rhs = new Uint32Array(this.words);
    new Uint8Array(rhs.buffer).set(
      bytes.subarray(PROTOCOL.HEADER_LEN, PROTOCOL.HEADER_LEN + this.blockLen)
    );

    const coefficients = generateIndices(this.k, this.cdf, this.seed, frame.seq);
    const unknown = [];
    const recovered = this.recovered;
    for (let i = 0; i < coefficients.length; i++) {
      const v = coefficients[i];
      if (recovered[v]) {
        const offset = v * this.words;
        for (let w = 0; w < this.words; w++) rhs[w] ^= this.blocks[offset + w];
      } else {
        unknown.push(v);
      }
    }

    let status = 'stored';
    if (unknown.length === 0) {
      status = 'redundant';
      if (!this._isZero(rhs)) this.inconsistent = true;
    } else if (unknown.length === 1) {
      status = 'resolved';
      this._resolve(unknown[0], rhs);
    } else {
      const eq = {
        id: this.equations.length,
        vars: new Set(unknown),
        rhs,
        active: true,
      };
      const id = this.equations.push(eq) - 1;
      this.activeCount++;
      for (let i = 0; i < unknown.length; i++) {
        const v = unknown[i];
        let list = this.adj[v];
        if (list === null) {
          list = [];
          this.adj[v] = list;
        }
        list.push(id);
      }
    }

    this._drain();

    if (!this.complete && !this.inconsistent) this._maybeGaussian();

    return {
      status: this.complete ? 'complete' : status,
      completed: this.complete,
      inconsistent: this.inconsistent,
    };
  }

  _maybeGaussian() {
    const unknowns = this.k - this.resolved;
    if (unknowns <= 0 || unknowns > GAUSS_MAX_UNKNOWN) return;
    if (this.activeCount < unknowns) return;
    const last = this._gaussAttempt;
    if (last && last.resolved === this.resolved) {
      const needed = Math.max(1, unknowns >> 5);
      if (this.activeCount - last.active < needed) return;
    }
    const ok = this._gaussianSolve(unknowns);
    if (!ok) this._gaussAttempt = { resolved: this.resolved, active: this.activeCount };
  }

  /**
   * Solve the residual system densely. Called only when the number of
   * unknowns is small enough for bit-packed rows. On failure to reach full
   * rank, the peeling state is left untouched.
   */
  _gaussianSolve(unknowns) {
    if (this.activeCount < unknowns) return false;

    const localOf = new Int32Array(this.k).fill(-1);
    const globalOf = new Int32Array(unknowns);
    let next = 0;
    for (let v = 0; v < this.k; v++) {
      if (!this.recovered[v]) {
        localOf[v] = next;
        globalOf[next] = v;
        next++;
      }
    }
    if (next !== unknowns) return false;

    const bitWords = (unknowns + 31) >>> 5;
    const pivotBits = new Array(unknowns).fill(null);
    const pivotRhs = new Array(unknowns).fill(null);
    let rank = 0;
    let inconsistent = false;

    for (let e = 0; e < this.equations.length; e++) {
      const eq = this.equations[e];
      if (!eq.active) continue;
      const row = new Uint32Array(bitWords);
      for (const v of eq.vars) {
        const col = localOf[v];
        row[col >>> 5] |= 1 << (col & 31);
      }
      const rhs = eq.rhs.slice();
      let startWord = 0;
      for (;;) {
        let p = -1;
        for (let wi = startWord; wi < bitWords; wi++) {
          const word = row[wi];
          if (word !== 0) {
            const lowest = word & -word;
            p = (wi << 5) + (31 - Math.clz32(lowest));
            break;
          }
        }
        if (p < 0) {
          if (!this._isZero(rhs)) inconsistent = true;
          break;
        }
        const pivot = pivotBits[p];
        if (pivot === null) {
          pivotBits[p] = row;
          pivotRhs[p] = rhs;
          rank++;
          break;
        }
        for (let wi = p >>> 5; wi < bitWords; wi++) row[wi] ^= pivot[wi];
        this._xorWords(rhs, pivotRhs[p]);
        startWord = p >>> 5;
      }
      if (rank === unknowns) break;
    }

    if (inconsistent) this.inconsistent = true;
    if (rank !== unknowns) return false;

    // Back-substitution from the highest pivot downwards. Every pivot row
    // contains its pivot as the lowest set bit, so all other terms are > p.
    const words = this.words;
    const blocks = this.blocks;
    for (let p = unknowns - 1; p >= 0; p--) {
      const rhs = pivotRhs[p];
      const bits = pivotBits[p];
      for (let wi = p >>> 5; wi < bitWords; wi++) {
        let word = bits[wi] >>> 0;
        while (word !== 0) {
          const lowest = word & -word;
          const b = 31 - Math.clz32(lowest);
          word ^= lowest;
          const j = (wi << 5) + b;
          if (j !== p) {
            const src = globalOf[j] * words;
            for (let w = 0; w < words; w++) rhs[w] ^= blocks[src + w];
          }
        }
      }
      const v = globalOf[p];
      blocks.set(rhs, v * words);
      this.recovered[v] = 1;
      this.resolved++;
    }

    // The residual linear system is fully solved; peeling state is obsolete.
    for (let e = 0; e < this.equations.length; e++) {
      const eq = this.equations[e];
      if (eq.active) {
        eq.active = false;
        eq.vars = null;
        eq.rhs = null;
      }
    }
    this.activeCount = 0;
    this.adj = new Array(this.k).fill(null);
    this.equations = [];
    this.queue = [];
    this.queueHead = 0;
    this.solvedByGaussian = true;
    this._gaussAttempt = null;
    return true;
  }

  /** Copy the first \`length\` bytes of the reassembled container. */
  _copyPrefix(length) {
    const out = new Uint8Array(length);
    const raw = new Uint8Array(this.blocks.buffer, this.blocks.byteOffset, this.blocks.byteLength);
    const stride = this.stride;
    for (let i = 0; i < this.k; i++) {
      const start = i * this.blockLen;
      if (start >= length) break;
      const take = Math.min(this.blockLen, length - start);
      out.set(raw.subarray(i * stride, i * stride + take), start);
    }
    return out;
  }

  /** Reassemble the complete DOF2 container once all source blocks exist. */
  assembleContainer() {
    if (!this.complete) throw new ProtocolError('INCOMPLETE', '数据尚未接收完整');
    return this._copyPrefix(this.totalLen);
  }

  /**
   * Once enough leading blocks are available, expose file metadata before
   * the rest of the transfer finishes. Returns null while not yet possible.
   */
  previewMetadata() {
    if (this._preview !== undefined) return this._preview;
    if (!this.recovered[0] || this.totalLen < 8) return null;
    const raw = new Uint8Array(this.blocks.buffer, this.blocks.byteOffset, this.blocks.byteLength);
    const dv = new DataView(raw.buffer, raw.byteOffset, raw.byteLength);
    if (raw[0] !== 0x44 || raw[1] !== 0x4f || raw[2] !== 0x46 || raw[3] !== 0x32) {
      this._preview = null;
      return null;
    }
    const metaLen = dv.getUint32(4, true);
    if (metaLen < 2 || metaLen > PROTOCOL.MAX_METADATA_LEN) {
      this._preview = null;
      return null;
    }
    const headerLen = 8 + metaLen;
    if (headerLen > this.totalLen) {
      this._preview = null;
      return null;
    }
    const lastBlock = Math.floor((headerLen - 1) / this.blockLen);
    for (let i = 0; i <= lastBlock; i++) {
      if (!this.recovered[i]) return null;
    }
    try {
      const prefix = this._copyPrefix(headerLen);
      const parsed = parseContainerHeader(prefix, this.totalLen);
      this._preview = parsed.metadata;
      return this._preview;
    } catch {
      this._preview = null;
      return null;
    }
  }
}

/* ------------------------------------------------------------------ */
/* DOF2 container parsing                                             */
/* ------------------------------------------------------------------ */

const MIME_RE = /^[a-z0-9][a-z0-9!#$&^_.+-]*\/[a-z0-9][a-z0-9!#$&^_.+-]*$/;

/** Defensive receiver-side filename cleanup; never trust metadata as a path. */
export function safeFilename(name) {
  if (typeof name !== 'string') return 'received-file.bin';
  let s;
  try { s = name.normalize('NFC'); } catch { s = name; }
  s = s.replace(/[\\/<>:"|?*\u0000-\u001f\u007f]/g, '_')
       .replace(/[. ]+$/g, '')
       .trim()
       .slice(0, 180);
  if (!s || s === '.' || s === '..') return 'received-file.bin';
  if (/^(con|prn|aux|nul|com[1-9]|lpt[1-9])(\.|$)/i.test(s)) s = '_' + s;
  return s;
}

/**
 * Parse DOF2 metadata from a byte prefix (or the full container).
 * @param {Uint8Array} prefix must include at least 8 + metaLen bytes
 * @param {number} totalLen expected total container length
 */
export function parseContainerHeader(prefix, totalLen) {
  if (prefix.length < 8) throw new ProtocolError('BAD_CONTAINER', '文件容器过短');
  if (prefix[0] !== 0x44 || prefix[1] !== 0x4f || prefix[2] !== 0x46 || prefix[3] !== 0x32) {
    throw new ProtocolError('BAD_CONTAINER', '文件容器标识无效');
  }
  const dv = new DataView(prefix.buffer, prefix.byteOffset, prefix.byteLength);
  const metaLen = dv.getUint32(4, true);
  if (metaLen < 2 || metaLen > PROTOCOL.MAX_METADATA_LEN) {
    throw new ProtocolError('BAD_CONTAINER', '文件元数据长度异常');
  }
  const headerLen = 8 + metaLen;
  if (headerLen > totalLen || prefix.length < headerLen) {
    throw new ProtocolError('BAD_CONTAINER', '文件元数据超出容器范围');
  }
  let meta;
  try {
    const json = new TextDecoder('utf-8', { fatal: true }).decode(prefix.subarray(8, headerLen));
    meta = JSON.parse(json);
  } catch {
    throw new ProtocolError('BAD_CONTAINER', '文件元数据无法解析');
  }
  if (!meta || typeof meta !== 'object' || Array.isArray(meta)) {
    throw new ProtocolError('BAD_CONTAINER', '文件元数据格式无效');
  }
  if (typeof meta.name !== 'string' || typeof meta.type !== 'string' ||
      !Number.isSafeInteger(meta.size) || meta.size < 0 || meta.size > PROTOCOL.MAX_FILE_LEN) {
    throw new ProtocolError('BAD_CONTAINER', '文件元数据字段无效');
  }
  if (headerLen + meta.size !== totalLen) {
    throw new ProtocolError('BAD_CONTAINER', '文件大小与容器不符');
  }
  if (headerLen + meta.size > PROTOCOL.MAX_CONTAINER_LEN) {
    throw new ProtocolError('BAD_CONTAINER', '文件超过支持的大小');
  }
  const rawType = meta.type.trim().toLowerCase();
  const type = MIME_RE.test(rawType) ? rawType : 'application/octet-stream';
  const lastModified = Number.isSafeInteger(meta.lastModified) && meta.lastModified >= 0
    ? meta.lastModified : 0;
  return {
    metaLen,
    headerLen,
    metadata: {
      name: safeFilename(meta.name),
      type,
      size: meta.size,
      lastModified,
    },
  };
}

/**
 * Verify SHA-256 over the full container and extract the original file bytes.
 * @param {Uint8Array} container
 * @param {Uint8Array} expectedHash 32 bytes from the DOT2 headers
 */
export async function verifyContainer(container, expectedHash) {
  const parsed = parseContainerHeader(container, container.length);
  if (!(expectedHash instanceof Uint8Array) || expectedHash.length !== 32) {
    throw new ProtocolError('BAD_HASH', '缺少有效的校验摘要');
  }
  let digest;
  try {
    digest = new Uint8Array(await crypto.subtle.digest('SHA-256', container));
  } catch {
    throw new ProtocolError('HASH_UNAVAILABLE', '当前浏览器无法计算完整性校验值');
  }
  if (!bytesEqual(digest, expectedHash)) {
    throw new ProtocolError('HASH_MISMATCH', 'SHA-256 完整性校验未通过');
  }
  return {
    metadata: parsed.metadata,
    fileOffset: parsed.headerLen,
    fileBytes: container.subarray(parsed.headerLen),
    sha256Hex: toHex(digest),
  };
}

export function humanBytes(n) {
  if (!Number.isFinite(n) || n < 0) return '—';
  if (n < 1024) return n + ' B';
  if (n < 1024 * 1024) return (n / 1024).toFixed(1) + ' KiB';
  return (n / (1024 * 1024)).toFixed(2) + ' MiB';
}

export function formatDuration(ms) {
  const total = Math.max(0, Math.floor(ms / 1000));
  const m = Math.floor(total / 60);
  const s = total % 60;
  return String(m).padStart(2, '0') + ':' + String(s).padStart(2, '0');
}
