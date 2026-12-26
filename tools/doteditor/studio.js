// motion.js
var identity = () => ({ x: 0, y: 0, scale: 100, angle: 0, alpha: 100 });
var frame = (image2, ms = 50) => ({ image: image2, ms, key: null });
var track = (name, frames) => ({
  name,
  frames,
  start: 0,
  visible: true,
  hold: false,
  blend: "source-over",
  glow: 0,
  trail: 0,
  base: identity()
});
function timing(frames) {
  const starts = [], keys = [];
  let length = 0;
  frames.forEach((f, i) => {
    starts.push(length);
    if (f.key) keys.push({ t: length, value: f.key });
    length += f.ms;
  });
  return { starts, length, keys };
}
function frameIndex(starts, t2) {
  let lo = 0, hi = starts.length;
  while (lo < hi) {
    const mid = lo + hi >>> 1;
    if (starts[mid] <= t2) lo = mid + 1;
    else hi = mid;
  }
  return lo - 1;
}
function pose(layer, clock2, t2) {
  const keys = clock2.keys;
  if (!keys.length) return layer.base;
  let left = { t: 0, value: layer.base };
  for (const right of keys) {
    if (t2 < right.t) {
      if (right.t === left.t) return right.value;
      const mix2 = Math.max(0, (t2 - left.t) / (right.t - left.t));
      const value = {};
      for (const k of Object.keys(layer.base))
        value[k] = left.value[k] + mix2 * (right.value[k] - left.value[k]);
      return value;
    }
    left = right;
  }
  return left.value;
}
function timeline(project) {
  const clocks = project.layers.map((l) => timing(l.frames));
  const end = Math.max(...project.layers.map((l, i) => l.start + clocks[i].length));
  return { clocks, end };
}
function exposures(project, line2) {
  const points2 = /* @__PURE__ */ new Set([0, line2.end]);
  const limit = 5e3;
  function mark(t2) {
    if (points2.size > limit)
      throw Error("書き出しは5000コマまでです。再生時間またはキーの間隔を短くしてください");
    points2.add(t2);
  }
  project.layers.forEach((l, i) => {
    if (!l.visible) return;
    const c = line2.clocks[i];
    mark(l.start + c.length);
    let previous2 = 0;
    for (const key of c.keys) {
      const steps = Math.ceil((key.t - previous2) / 34);
      for (let s = 1; s < steps; s++)
        mark(l.start + previous2 + Math.round((key.t - previous2) * s / steps));
      previous2 = key.t;
    }
    c.starts.forEach((t2) => mark(l.start + t2));
  });
  const sorted = [...points2].sort((a, b) => a - b);
  const cuts = [];
  for (let i = 0; i < sorted.length - 1; i++) {
    for (let t2 = sorted[i]; t2 < sorted[i + 1]; t2 += 6e4)
      cuts.push({ t: t2, ms: Math.min(6e4, sorted[i + 1] - t2) });
  }
  return cuts;
}
function gifExposures(cuts) {
  const merged = [];
  for (const c of cuts) {
    const last = merged.at(-1);
    if (last && last.ms < 20) last.ms += c.ms;
    else merged.push({ ...c });
  }
  if (merged.length > 1 && merged.at(-1).ms < 20) {
    const tail = merged.pop();
    merged.at(-1).ms += tail.ms;
  }
  return merged;
}
function makeCanvas(w, h) {
  if (typeof document === "undefined") return new OffscreenCanvas(w, h);
  const c = document.createElement("canvas");
  c.width = w;
  c.height = h;
  return c;
}
function copyImage(image2, w = image2.width, h = image2.height) {
  const c = makeCanvas(w, h), ctx3 = c.getContext("2d");
  ctx3.drawImage(image2, Math.floor((w - image2.width) / 2), Math.floor((h - image2.height) / 2));
  return c;
}
function stamp(ctx3, l, clock2, i, local2, gain) {
  const image2 = l.frames[i].image, v = pose(l, clock2, local2);
  ctx3.save();
  ctx3.globalCompositeOperation = l.blend;
  ctx3.globalAlpha = gain * v.alpha / 100;
  ctx3.translate(ctx3.canvas.width / 2 + v.x, ctx3.canvas.height / 2 + v.y);
  ctx3.rotate(v.angle * Math.PI / 180);
  ctx3.scale(v.scale / 100, v.scale / 100);
  if (l.glow) {
    ctx3.shadowBlur = l.glow;
    ctx3.shadowColor = "#ffb13e";
  }
  ctx3.drawImage(image2, -image2.width / 2, -image2.height / 2);
  ctx3.restore();
}
function composite(ctx3, project, line2, t2, onion = -1) {
  ctx3.clearRect(0, 0, ctx3.canvas.width, ctx3.canvas.height);
  ctx3.imageSmoothingEnabled = false;
  project.layers.forEach((l, n) => {
    const c = line2.clocks[n], local2 = t2 - l.start;
    if (!l.visible || local2 < 0 || !l.hold && local2 >= c.length) return;
    const i = frameIndex(c.starts, local2);
    for (let j = Math.min(i, l.trail); j > 0; j--) stamp(ctx3, l, c, i - j, c.starts[i - j], 0.48 ** j);
    stamp(ctx3, l, c, i, local2, 1);
    if (n === onion) {
      for (const p2 of [i - 1, i + 1]) if (l.frames[p2]) stamp(ctx3, l, c, p2, c.starts[p2], 0.26);
    }
  });
}

// codecs.js
/*! gifenc 1.0.3 and fflate 0.8.2
The MIT License (MIT)
Copyright (c) 2017 Matt DesLauriers

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND,
EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF
MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT.
IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM,
DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR
OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE
OR OTHER DEALINGS IN THE SOFTWARE.

MIT License

Copyright (c) 2023 Arjun Barrett

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.*/
var sn = Object.create;
var Ut = Object.defineProperty;
var fn = Object.getOwnPropertyDescriptor;
var ln = Object.getOwnPropertyNames;
var un = Object.getPrototypeOf;
var cn = Object.prototype.hasOwnProperty;
var hn = (t2, n) => () => (n || t2((n = { exports: {} }).exports, n), n.exports);
var vn = (t2, n, e, r) => {
  if (n && typeof n == "object" || typeof n == "function") for (let i of ln(n)) !cn.call(t2, i) && i !== e && Ut(t2, i, { get: () => n[i], enumerable: !(r = fn(n, i)) || r.enumerable });
  return t2;
};
var pn = (t2, n, e) => (e = t2 != null ? sn(un(t2)) : {}, vn(n || !t2 || !t2.__esModule ? Ut(e, "default", { value: t2, enumerable: true }) : e, t2));
var Rt = hn((vt) => {
  var Dt = Object.defineProperty, gn = (t2) => Dt(t2, "__esModule", { value: true }), yn = (t2, n) => {
    for (var e in n) Dt(t2, e, { get: n[e], enumerable: true });
  };
  gn(vt);
  yn(vt, { GIFEncoder: () => Ot, applyPalette: () => Cn, default: () => qn, nearestColor: () => Fn, nearestColorIndex: () => Zt, nearestColorIndexWithDistance: () => Pt, prequantize: () => Bn, quantize: () => dn, snapColorsToPalette: () => Un });
  var wn = { signature: "GIF", version: "89a", trailer: 59, extensionIntroducer: 33, applicationExtensionLabel: 255, graphicControlExtensionLabel: 249, imageSeparator: 44, signatureSize: 3, versionSize: 3, globalColorTableFlagMask: 128, colorResolutionMask: 112, sortFlagMask: 8, globalColorTableSizeMask: 7, applicationIdentifierSize: 8, applicationAuthCodeSize: 3, disposalMethodMask: 28, userInputFlagMask: 2, transparentColorFlagMask: 1, localColorTableFlagMask: 128, interlaceFlagMask: 64, idSortFlagMask: 32, localColorTableSizeMask: 7 };
  function Et(t2 = 256) {
    let n = 0, e = new Uint8Array(t2);
    return { get buffer() {
      return e.buffer;
    }, reset() {
      n = 0;
    }, bytesView() {
      return e.subarray(0, n);
    }, bytes() {
      return e.slice(0, n);
    }, writeByte(i) {
      r(n + 1), e[n] = i, n++;
    }, writeBytes(i, o = 0, a = i.length) {
      r(n + a);
      for (let s = 0; s < a; s++) e[n++] = i[s + o];
    }, writeBytesView(i, o = 0, a = i.byteLength) {
      r(n + a), e.set(i.subarray(o, o + a), n), n += a;
    } };
    function r(i) {
      var o = e.length;
      if (o >= i) return;
      var a = 1024 * 1024;
      i = Math.max(i, o * (o < a ? 2 : 1.125) >>> 0), o != 0 && (i = Math.max(i, 256));
      let s = e;
      e = new Uint8Array(i), n > 0 && e.set(s.subarray(0, n), 0);
    }
  }
  var ut = 12, Ft = 5003, xn = [0, 1, 3, 7, 15, 31, 63, 127, 255, 511, 1023, 2047, 4095, 8191, 16383, 32767, 65535];
  function zn(t2, n, e, r, i = Et(512), o = new Uint8Array(256), a = new Int32Array(Ft), s = new Int32Array(Ft)) {
    let c = a.length, u = Math.max(2, r);
    o.fill(0), s.fill(0), a.fill(-1);
    let f = 0, l = 0, h = u + 1, w = h, y = false, g = w, A = (1 << g) - 1, p2 = 1 << h - 1, S = p2 + 1, d = p2 + 2, x = 0, M = e[0], b = 0;
    for (let v = c; v < 65536; v *= 2) ++b;
    b = 8 - b, i.writeByte(u), m(p2);
    let z = e.length;
    for (let v = 1; v < z; v++) t: {
      let U = e[v], E = (U << ut) + M, C = U << b ^ M;
      if (a[C] === E) {
        M = s[C];
        break t;
      }
      let O = C === 0 ? 1 : c - C;
      for (; a[C] >= 0; ) if (C -= O, C < 0 && (C += c), a[C] === E) {
        M = s[C];
        break t;
      }
      m(M), M = U, d < 1 << ut ? (s[C] = d++, a[C] = E) : (a.fill(-1), d = p2 + 2, y = true, m(p2));
    }
    return m(M), m(S), i.writeByte(0), i.bytesView();
    function m(v) {
      for (f &= xn[l], l > 0 ? f |= v << l : f = v, l += g; l >= 8; ) o[x++] = f & 255, x >= 254 && (i.writeByte(x), i.writeBytesView(o, 0, x), x = 0), f >>= 8, l -= 8;
      if ((d > A || y) && (y ? (g = w, A = (1 << g) - 1, y = false) : (++g, A = g === ut ? 1 << g : (1 << g) - 1)), v == S) {
        for (; l > 0; ) o[x++] = f & 255, x >= 254 && (i.writeByte(x), i.writeBytesView(o, 0, x), x = 0), f >>= 8, l -= 8;
        x > 0 && (i.writeByte(x), i.writeBytesView(o, 0, x), x = 0);
      }
    }
  }
  var mn = zn;
  function kt(t2, n, e) {
    return t2 << 8 & 63488 | n << 2 & 992 | e >> 3;
  }
  function qt(t2, n, e, r) {
    return t2 >> 4 | n & 240 | (e & 240) << 4 | (r & 240) << 8;
  }
  function Gt(t2, n, e) {
    return t2 >> 4 << 8 | n & 240 | e >> 4;
  }
  function rt(t2, n, e) {
    return t2 < n ? n : t2 > e ? e : t2;
  }
  function J(t2) {
    return t2 * t2;
  }
  function bt(t2, n, e) {
    var r = 0, i = 1e100;
    let o = t2[n], a = o.cnt, s = o.ac, c = o.rc, u = o.gc, f = o.bc;
    for (var l = o.fw; l != 0; l = t2[l].fw) {
      let w = t2[l], y = w.cnt, g = a * y / (a + y);
      if (!(g >= i)) {
        var h = 0;
        e && (h += g * J(w.ac - s), h >= i) || (h += g * J(w.rc - c), !(h >= i) && (h += g * J(w.gc - u), !(h >= i) && (h += g * J(w.bc - f), !(h >= i) && (i = h, r = l))));
      }
    }
    o.err = i, o.nn = r;
  }
  function ct() {
    return { ac: 0, rc: 0, gc: 0, bc: 0, cnt: 0, nn: 0, fw: 0, bk: 0, tm: 0, mtm: 0, err: 0 };
  }
  function An(t2, n) {
    let e = n === "rgb444" ? 4096 : 65536, r = new Array(e), i = t2.length;
    if (n === "rgba4444") for (let o = 0; o < i; ++o) {
      let a = t2[o], s = a >> 24 & 255, c = a >> 16 & 255, u = a >> 8 & 255, f = a & 255, l = qt(f, u, c, s), h = l in r ? r[l] : r[l] = ct();
      h.rc += f, h.gc += u, h.bc += c, h.ac += s, h.cnt++;
    }
    else if (n === "rgb444") for (let o = 0; o < i; ++o) {
      let a = t2[o], s = a >> 16 & 255, c = a >> 8 & 255, u = a & 255, f = Gt(u, c, s), l = f in r ? r[f] : r[f] = ct();
      l.rc += u, l.gc += c, l.bc += s, l.cnt++;
    }
    else for (let o = 0; o < i; ++o) {
      let a = t2[o], s = a >> 16 & 255, c = a >> 8 & 255, u = a & 255, f = kt(u, c, s), l = f in r ? r[f] : r[f] = ct();
      l.rc += u, l.gc += c, l.bc += s, l.cnt++;
    }
    return r;
  }
  function dn(t2, n, e = {}) {
    let { format: r = "rgb565", clearAlpha: i = true, clearAlphaColor: o = 0, clearAlphaThreshold: a = 0, oneBitAlpha: s = false } = e;
    if (!t2 || !t2.buffer) throw new Error("quantize() expected RGBA Uint8Array data");
    if (!(t2 instanceof Uint8Array) && !(t2 instanceof Uint8ClampedArray)) throw new Error("quantize() expected RGBA Uint8Array data");
    let c = new Uint32Array(t2.buffer), u = e.useSqrt !== false, f = r === "rgba4444", l = An(c, r), h = l.length, w = h - 1, y = new Uint32Array(h + 1);
    for (var g = 0, p2 = 0; p2 < h; ++p2) {
      let F = l[p2];
      if (F != null) {
        var A = 1 / F.cnt;
        f && (F.ac *= A), F.rc *= A, F.gc *= A, F.bc *= A, l[g++] = F;
      }
    }
    J(n) / g < 0.022 && (u = false);
    for (var p2 = 0; p2 < g - 1; ++p2) l[p2].fw = p2 + 1, l[p2 + 1].bk = p2, u && (l[p2].cnt = Math.sqrt(l[p2].cnt));
    u && (l[p2].cnt = Math.sqrt(l[p2].cnt));
    var S, d, x;
    for (p2 = 0; p2 < g; ++p2) {
      bt(l, p2, false);
      var M = l[p2].err;
      for (d = ++y[0]; d > 1 && (x = d >> 1, !(l[S = y[x]].err <= M)); d = x) y[d] = S;
      y[d] = p2;
    }
    var b = g - n;
    for (p2 = 0; p2 < b; ) {
      for (var z; ; ) {
        var m = y[1];
        if (z = l[m], z.tm >= z.mtm && l[z.nn].mtm <= z.tm) break;
        z.mtm == w ? m = y[1] = y[y[0]--] : (bt(l, m, false), z.tm = p2);
        var M = l[m].err;
        for (d = 1; (x = d + d) <= y[0] && (x < y[0] && l[y[x]].err > l[y[x + 1]].err && x++, !(M <= l[S = y[x]].err)); d = x) y[d] = S;
        y[d] = m;
      }
      var v = l[z.nn], U = z.cnt, E = v.cnt, A = 1 / (U + E);
      f && (z.ac = A * (U * z.ac + E * v.ac)), z.rc = A * (U * z.rc + E * v.rc), z.gc = A * (U * z.gc + E * v.gc), z.bc = A * (U * z.bc + E * v.bc), z.cnt += v.cnt, z.mtm = ++p2, l[v.bk].fw = v.fw, l[v.fw].bk = v.bk, v.mtm = w;
    }
    let C = [];
    var O = 0;
    for (p2 = 0; ; ++O) {
      let q = rt(Math.round(l[p2].rc), 0, 255), F = rt(Math.round(l[p2].gc), 0, 255), G = rt(Math.round(l[p2].bc), 0, 255), I2 = 255;
      f && (I2 = rt(Math.round(l[p2].ac), 0, 255), s && (I2 = I2 <= (typeof s == "number" ? s : 127) ? 0 : 255), i && I2 <= a && (q = F = G = o, I2 = 0));
      let Z = f ? [q, F, G, I2] : [q, F, G];
      if (Mn(C, Z) || C.push(Z), (p2 = l[p2].fw) == 0) break;
    }
    return C;
  }
  function Mn(t2, n) {
    for (let e = 0; e < t2.length; e++) {
      let r = t2[e], i = r[0] === n[0] && r[1] === n[1] && r[2] === n[2], o = r.length >= 4 && n.length >= 4 ? r[3] === n[3] : true;
      if (i && o) return true;
    }
    return false;
  }
  function it(t2, n) {
    var e = 0, r;
    for (r = 0; r < t2.length; r++) {
      let i = t2[r] - n[r];
      e += i * i;
    }
    return e;
  }
  function et(t2, n) {
    return n > 1 ? Math.round(t2 / n) * n : t2;
  }
  function Bn(t2, { roundRGB: n = 5, roundAlpha: e = 10, oneBitAlpha: r = null } = {}) {
    let i = new Uint32Array(t2.buffer);
    for (let o = 0; o < i.length; o++) {
      let a = i[o], s = a >> 24 & 255, c = a >> 16 & 255, u = a >> 8 & 255, f = a & 255;
      s = et(s, e), r && (s = s <= (typeof r == "number" ? r : 127) ? 0 : 255), f = et(f, n), u = et(u, n), c = et(c, n), i[o] = s << 24 | c << 16 | u << 8 | f << 0;
    }
  }
  function Cn(t2, n, e = "rgb565") {
    if (!t2 || !t2.buffer) throw new Error("quantize() expected RGBA Uint8Array data");
    if (!(t2 instanceof Uint8Array) && !(t2 instanceof Uint8ClampedArray)) throw new Error("quantize() expected RGBA Uint8Array data");
    if (n.length > 256) throw new Error("applyPalette() only works with 256 colors or less");
    let r = new Uint32Array(t2.buffer), i = r.length, o = e === "rgb444" ? 4096 : 65536, a = new Uint8Array(i), s = new Array(o), c = e === "rgba4444";
    if (e === "rgba4444") for (let u = 0; u < i; u++) {
      let f = r[u], l = f >> 24 & 255, h = f >> 16 & 255, w = f >> 8 & 255, y = f & 255, g = qt(y, w, h, l), A = g in s ? s[g] : s[g] = In(y, w, h, l, n);
      a[u] = A;
    }
    else {
      let u = e === "rgb444" ? Gt : kt;
      for (let f = 0; f < i; f++) {
        let l = r[f], h = l >> 16 & 255, w = l >> 8 & 255, y = l & 255, g = u(y, w, h), A = g in s ? s[g] : s[g] = Sn(y, w, h, n);
        a[f] = A;
      }
    }
    return a;
  }
  function In(t2, n, e, r, i) {
    let o = 0, a = 1e100;
    for (let s = 0; s < i.length; s++) {
      let c = i[s], u = c[3], f = j(u - r);
      if (f > a) continue;
      let l = c[0];
      if (f += j(l - t2), f > a) continue;
      let h = c[1];
      if (f += j(h - n), f > a) continue;
      let w = c[2];
      f += j(w - e), !(f > a) && (a = f, o = s);
    }
    return o;
  }
  function Sn(t2, n, e, r) {
    let i = 0, o = 1e100;
    for (let a = 0; a < r.length; a++) {
      let s = r[a], c = s[0], u = j(c - t2);
      if (u > o) continue;
      let f = s[1];
      if (u += j(f - n), u > o) continue;
      let l = s[2];
      u += j(l - e), !(u > o) && (o = u, i = a);
    }
    return i;
  }
  function Un(t2, n, e = 5) {
    if (!t2.length || !n.length) return;
    let r = t2.map((a) => a.slice(0, 3)), i = e * e, o = t2[0].length;
    for (let a = 0; a < n.length; a++) {
      let s = n[a];
      s.length < o ? s = [s[0], s[1], s[2], 255] : s.length > o ? s = s.slice(0, 3) : s = s.slice();
      let c = Pt(r, s.slice(0, 3), it), u = c[0], f = c[1];
      f > 0 && f <= i && (t2[u] = s);
    }
  }
  function j(t2) {
    return t2 * t2;
  }
  function Zt(t2, n, e = it) {
    let r = 1 / 0, i = -1;
    for (let o = 0; o < t2.length; o++) {
      let a = t2[o], s = e(n, a);
      s < r && (r = s, i = o);
    }
    return i;
  }
  function Pt(t2, n, e = it) {
    let r = 1 / 0, i = -1;
    for (let o = 0; o < t2.length; o++) {
      let a = t2[o], s = e(n, a);
      s < r && (r = s, i = o);
    }
    return [i, r];
  }
  function Fn(t2, n, e = it) {
    return t2[Zt(t2, n, e)];
  }
  function Ot(t2 = {}) {
    let { initialCapacity: n = 4096, auto: e = true } = t2, r = Et(n), i = 5003, o = new Uint8Array(256), a = new Int32Array(i), s = new Int32Array(i), c = false;
    return { reset() {
      r.reset(), c = false;
    }, finish() {
      r.writeByte(wn.trailer);
    }, bytes() {
      return r.bytes();
    }, bytesView() {
      return r.bytesView();
    }, get buffer() {
      return r.buffer;
    }, get stream() {
      return r;
    }, writeHeader: u, writeFrame(f, l, h, w = {}) {
      let { transparent: y = false, transparentIndex: g = 0, delay: A = 0, palette: p2 = null, repeat: S = 0, colorDepth: d = 8, dispose: x = -1 } = w, M = false;
      if (e ? c || (M = true, u(), c = true) : M = !!w.first, l = Math.max(0, Math.floor(l)), h = Math.max(0, Math.floor(h)), M) {
        if (!p2) throw new Error("First frame must include a { palette } option");
        Tn(r, l, h, p2, d), Tt(r, p2), S >= 0 && Dn(r, S);
      }
      let b = Math.round(A / 10);
      bn(r, x, b, y, g);
      let z = !!p2 && !M;
      En(r, l, h, z ? p2 : null), z && Tt(r, p2), kn(r, f, l, h, d, o, a, s);
    } };
    function u() {
      Lt(r, "GIF89a");
    }
  }
  function bn(t2, n, e, r, i) {
    t2.writeByte(33), t2.writeByte(249), t2.writeByte(4), i < 0 && (i = 0, r = false);
    var o, a;
    r ? (o = 1, a = 2) : (o = 0, a = 0), n >= 0 && (a = n & 7), a <<= 2, t2.writeByte(0 | a | 0 | o), $6(t2, e), t2.writeByte(i || 0), t2.writeByte(0);
  }
  function Tn(t2, n, e, r, i = 8) {
    let s = ht(r.length) - 1, c = 128 | i - 1 << 4 | 0 | s, u = 0, f = 0;
    $6(t2, n), $6(t2, e), t2.writeBytes([c, u, f]);
  }
  function Dn(t2, n) {
    t2.writeByte(33), t2.writeByte(255), t2.writeByte(11), Lt(t2, "NETSCAPE2.0"), t2.writeByte(3), t2.writeByte(1), $6(t2, n), t2.writeByte(0);
  }
  function Tt(t2, n) {
    let e = 1 << ht(n.length);
    for (let r = 0; r < e; r++) {
      let i = [0, 0, 0];
      r < n.length && (i = n[r]), t2.writeByte(i[0]), t2.writeByte(i[1]), t2.writeByte(i[2]);
    }
  }
  function En(t2, n, e, r) {
    if (t2.writeByte(44), $6(t2, 0), $6(t2, 0), $6(t2, n), $6(t2, e), r) {
      let a = ht(r.length) - 1;
      t2.writeByte(128 | a);
    } else t2.writeByte(0);
  }
  function kn(t2, n, e, r, i = 8, o, a, s) {
    mn(e, r, n, i, t2, o, a, s);
  }
  function $6(t2, n) {
    t2.writeByte(n & 255), t2.writeByte(n >> 8 & 255);
  }
  function Lt(t2, n) {
    for (var e = 0; e < n.length; e++) t2.writeByte(n.charCodeAt(e));
  }
  function ht(t2) {
    return Math.max(Math.ceil(Math.log2(t2)), 1);
  }
  var qn = Ot;
});
var Mt = pn(Rt());
var D = Uint8Array;
var P = Uint16Array;
var mt = Int32Array;
var At = new D([0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0, 0, 0, 0]);
var dt = new D([0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 0, 0]);
var Vt = new D([16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15]);
var Yt = function(t2, n) {
  for (var e = new P(31), r = 0; r < 31; ++r) e[r] = n += 1 << t2[r - 1];
  for (var i = new mt(e[30]), r = 1; r < 30; ++r) for (var o = e[r]; o < e[r + 1]; ++o) i[o] = o - e[r] << 5 | r;
  return { b: e, r: i };
};
var Kt = Yt(At, 2);
var Gn = Kt.b;
var gt = Kt.r;
Gn[28] = 258, gt[258] = 28;
var Xt = Yt(dt, 0);
var _n = Xt.b;
var Ht = Xt.r;
var yt = new P(32768);
for (B = 0; B < 32768; ++B) H = (B & 43690) >> 1 | (B & 21845) << 1, H = (H & 52428) >> 2 | (H & 13107) << 2, H = (H & 61680) >> 4 | (H & 3855) << 4, yt[B] = ((H & 65280) >> 8 | (H & 255) << 8) >> 1;
var H;
var B;
var tt = function(t2, n, e) {
  for (var r = t2.length, i = 0, o = new P(n); i < r; ++i) t2[i] && ++o[t2[i] - 1];
  var a = new P(n);
  for (i = 1; i < n; ++i) a[i] = a[i - 1] + o[i - 1] << 1;
  var s;
  if (e) {
    s = new P(1 << n);
    var c = 15 - n;
    for (i = 0; i < r; ++i) if (t2[i]) for (var u = i << 4 | t2[i], f = n - t2[i], l = a[t2[i] - 1]++ << f, h = l | (1 << f) - 1; l <= h; ++l) s[yt[l] >> c] = u;
  } else for (s = new P(r), i = 0; i < r; ++i) t2[i] && (s[i] = yt[a[t2[i] - 1]++] >> 15 - t2[i]);
  return s;
};
var W = new D(288);
for (B = 0; B < 144; ++B) W[B] = 8;
var B;
for (B = 144; B < 256; ++B) W[B] = 9;
var B;
for (B = 256; B < 280; ++B) W[B] = 7;
var B;
for (B = 280; B < 288; ++B) W[B] = 8;
var B;
var ot = new D(32);
for (B = 0; B < 32; ++B) ot[B] = 5;
var B;
var Zn = tt(W, 9, 0);
var Pn = tt(ot, 5, 0);
var Jt = function(t2) {
  return (t2 + 7) / 8 | 0;
};
var Qt = function(t2, n, e) {
  return (n == null || n < 0) && (n = 0), (e == null || e > t2.length) && (e = t2.length), new D(t2.subarray(n, e));
};
var On = ["unexpected EOF", "invalid block type", "invalid length/literal", "invalid distance", "stream finished", "no stream handler", , "no callback", "invalid UTF-8 data", "extra field too long", "date not in range 1980-2099", "filename too long", "stream finishing", "invalid zip data"];
var at = function(t2, n, e) {
  var r = new Error(n || On[t2]);
  if (r.code = t2, Error.captureStackTrace && Error.captureStackTrace(r, at), !e) throw r;
  return r;
};
var N = function(t2, n, e) {
  e <<= n & 7;
  var r = n / 8 | 0;
  t2[r] |= e, t2[r + 1] |= e >> 8;
};
var Q = function(t2, n, e) {
  e <<= n & 7;
  var r = n / 8 | 0;
  t2[r] |= e, t2[r + 1] |= e >> 8, t2[r + 2] |= e >> 16;
};
var pt = function(t2, n) {
  for (var e = [], r = 0; r < t2.length; ++r) t2[r] && e.push({ s: r, f: t2[r] });
  var i = e.length, o = e.slice();
  if (!i) return { t: tn, l: 0 };
  if (i == 1) {
    var a = new D(e[0].s + 1);
    return a[e[0].s] = 1, { t: a, l: 1 };
  }
  e.sort(function(M, b) {
    return M.f - b.f;
  }), e.push({ s: -1, f: 25001 });
  var s = e[0], c = e[1], u = 0, f = 1, l = 2;
  for (e[0] = { s: -1, f: s.f + c.f, l: s, r: c }; f != i - 1; ) s = e[e[u].f < e[l].f ? u++ : l++], c = e[u != f && e[u].f < e[l].f ? u++ : l++], e[f++] = { s: -1, f: s.f + c.f, l: s, r: c };
  for (var h = o[0].s, r = 1; r < i; ++r) o[r].s > h && (h = o[r].s);
  var w = new P(h + 1), y = wt(e[f - 1], w, 0);
  if (y > n) {
    var r = 0, g = 0, A = y - n, p2 = 1 << A;
    for (o.sort(function(b, z) {
      return w[z.s] - w[b.s] || b.f - z.f;
    }); r < i; ++r) {
      var S = o[r].s;
      if (w[S] > n) g += p2 - (1 << y - w[S]), w[S] = n;
      else break;
    }
    for (g >>= A; g > 0; ) {
      var d = o[r].s;
      w[d] < n ? g -= 1 << n - w[d]++ - 1 : ++r;
    }
    for (; r >= 0 && g; --r) {
      var x = o[r].s;
      w[x] == n && (--w[x], ++g);
    }
    y = n;
  }
  return { t: new D(w), l: y };
};
var wt = function(t2, n, e) {
  return t2.s == -1 ? Math.max(wt(t2.l, n, e + 1), wt(t2.r, n, e + 1)) : n[t2.s] = e;
};
var Nt = function(t2) {
  for (var n = t2.length; n && !t2[--n]; ) ;
  for (var e = new P(++n), r = 0, i = t2[0], o = 1, a = function(c) {
    e[r++] = c;
  }, s = 1; s <= n; ++s) if (t2[s] == i && s != n) ++o;
  else {
    if (!i && o > 2) {
      for (; o > 138; o -= 138) a(32754);
      o > 2 && (a(o > 10 ? o - 11 << 5 | 28690 : o - 3 << 5 | 12305), o = 0);
    } else if (o > 3) {
      for (a(i), --o; o > 6; o -= 6) a(8304);
      o > 2 && (a(o - 3 << 5 | 8208), o = 0);
    }
    for (; o--; ) a(i);
    o = 1, i = t2[s];
  }
  return { c: e.subarray(0, r), n };
};
var _ = function(t2, n) {
  for (var e = 0, r = 0; r < n.length; ++r) e += t2[r] * n[r];
  return e;
};
var _t = function(t2, n, e) {
  var r = e.length, i = Jt(n + 2);
  t2[i] = r & 255, t2[i + 1] = r >> 8, t2[i + 2] = t2[i] ^ 255, t2[i + 3] = t2[i + 1] ^ 255;
  for (var o = 0; o < r; ++o) t2[i + o + 4] = e[o];
  return (i + 4 + r) * 8;
};
var $t = function(t2, n, e, r, i, o, a, s, c, u, f) {
  N(n, f++, e), ++i[256];
  for (var l = pt(i, 15), h = l.t, w = l.l, y = pt(o, 15), g = y.t, A = y.l, p2 = Nt(h), S = p2.c, d = p2.n, x = Nt(g), M = x.c, b = x.n, z = new P(19), m = 0; m < S.length; ++m) ++z[S[m] & 31];
  for (var m = 0; m < M.length; ++m) ++z[M[m] & 31];
  for (var v = pt(z, 7), U = v.t, E = v.l, C = 19; C > 4 && !U[Vt[C - 1]]; --C) ;
  var O = u + 5 << 3, q = _(i, W) + _(o, ot) + a, F = _(i, h) + _(o, g) + a + 14 + 3 * C + _(z, U) + 2 * z[16] + 3 * z[17] + 7 * z[18];
  if (c >= 0 && O <= q && O <= F) return _t(n, f, t2.subarray(c, c + u));
  var G, I2, Z, V;
  if (N(n, f, 1 + (F < q)), f += 2, F < q) {
    G = tt(h, w, 0), I2 = h, Z = tt(g, A, 0), V = g;
    var nt = tt(U, E, 0);
    N(n, f, d - 257), N(n, f + 5, b - 1), N(n, f + 10, C - 4), f += 14;
    for (var m = 0; m < C; ++m) N(n, f + 3 * m, U[Vt[m]]);
    f += 3 * C;
    for (var L = [S, M], X = 0; X < 2; ++X) for (var Y = L[X], m = 0; m < Y.length; ++m) {
      var R = Y[m] & 31;
      N(n, f, nt[R]), f += U[R], R > 15 && (N(n, f, Y[m] >> 5 & 127), f += Y[m] >> 12);
    }
  } else G = Zn, I2 = W, Z = Pn, V = ot;
  for (var m = 0; m < s; ++m) {
    var k = r[m];
    if (k > 255) {
      var R = k >> 18 & 31;
      Q(n, f, G[R + 257]), f += I2[R + 257], R > 7 && (N(n, f, k >> 23 & 31), f += At[R]);
      var K = k & 31;
      Q(n, f, Z[K]), f += V[K], K > 3 && (Q(n, f, k >> 5 & 8191), f += dt[K]);
    } else Q(n, f, G[k]), f += I2[k];
  }
  return Q(n, f, G[256]), f + I2[256];
};
var Ln = new mt([65540, 131080, 131088, 131104, 262176, 1048704, 1048832, 2114560, 2117632]);
var tn = new D(0);
var Rn = function(t2, n, e, r, i, o) {
  var a = o.z || t2.length, s = new D(r + a + 5 * (1 + Math.ceil(a / 7e3)) + i), c = s.subarray(r, s.length - i), u = o.l, f = (o.r || 0) & 7;
  if (n) {
    f && (c[0] = o.r >> 3);
    for (var l = Ln[n - 1], h = l >> 13, w = l & 8191, y = (1 << e) - 1, g = o.p || new P(32768), A = o.h || new P(y + 1), p2 = Math.ceil(e / 3), S = 2 * p2, d = function(lt) {
      return (t2[lt] ^ t2[lt + 1] << p2 ^ t2[lt + 2] << S) & y;
    }, x = new mt(25e3), M = new P(288), b = new P(32), z = 0, m = 0, v = o.i || 0, U = 0, E = o.w || 0, C = 0; v + 2 < a; ++v) {
      var O = d(v), q = v & 32767, F = A[O];
      if (g[q] = F, A[O] = q, E <= v) {
        var G = a - v;
        if ((z > 7e3 || U > 24576) && (G > 423 || !u)) {
          f = $t(t2, c, 0, x, M, b, m, U, C, v - C, f), U = z = m = 0, C = v;
          for (var I2 = 0; I2 < 286; ++I2) M[I2] = 0;
          for (var I2 = 0; I2 < 30; ++I2) b[I2] = 0;
        }
        var Z = 2, V = 0, nt = w, L = q - F & 32767;
        if (G > 2 && O == d(v - L)) for (var X = Math.min(h, G) - 1, Y = Math.min(32767, v), R = Math.min(258, G); L <= Y && --nt && q != F; ) {
          if (t2[v + Z] == t2[v + Z - L]) {
            for (var k = 0; k < R && t2[v + k] == t2[v + k - L]; ++k) ;
            if (k > Z) {
              if (Z = k, V = L, k > X) break;
              for (var K = Math.min(L, k - 2), Bt = 0, I2 = 0; I2 < K; ++I2) {
                var st = v - L + I2 & 32767, an = g[st], Ct = st - an & 32767;
                Ct > Bt && (Bt = Ct, F = st);
              }
            }
          }
          q = F, F = g[q], L += q - F & 32767;
        }
        if (V) {
          x[U++] = 268435456 | gt[Z] << 18 | Ht[V];
          var It = gt[Z] & 31, St = Ht[V] & 31;
          m += At[It] + dt[St], ++M[257 + It], ++b[St], E = v + Z, ++z;
        } else x[U++] = t2[v], ++M[t2[v]];
      }
    }
    for (v = Math.max(v, E); v < a; ++v) x[U++] = t2[v], ++M[t2[v]];
    f = $t(t2, c, u, x, M, b, m, U, C, v - C, f), u || (o.r = f & 7 | c[f / 8 | 0] << 3, f -= 7, o.h = A, o.p = g, o.i = v, o.w = E);
  } else {
    for (var v = o.w || 0; v < a + u; v += 65535) {
      var ft = v + 65535;
      ft >= a && (c[f / 8 | 0] = u, ft = a), f = _t(c, f + 1, t2.subarray(v, ft));
    }
    o.i = a;
  }
  return Qt(s, 0, r + Jt(f) + i);
};
var Vn = function() {
  for (var t2 = new Int32Array(256), n = 0; n < 256; ++n) {
    for (var e = n, r = 9; --r; ) e = (e & 1 && -306674912) ^ e >>> 1;
    t2[n] = e;
  }
  return t2;
}();
var Hn = function() {
  var t2 = -1;
  return { p: function(n) {
    for (var e = t2, r = 0; r < n.length; ++r) e = Vn[e & 255 ^ n[r]] ^ e >>> 8;
    t2 = e;
  }, d: function() {
    return ~t2;
  } };
};
var nn = function() {
  var t2 = 1, n = 0;
  return { p: function(e) {
    for (var r = t2, i = n, o = e.length | 0, a = 0; a != o; ) {
      for (var s = Math.min(a + 2655, o); a < s; ++a) i += r += e[a];
      r = (r & 65535) + 15 * (r >> 16), i = (i & 65535) + 15 * (i >> 16);
    }
    t2 = r, n = i;
  }, d: function() {
    return t2 %= 65521, n %= 65521, (t2 & 255) << 24 | (t2 & 65280) << 8 | (n & 255) << 8 | n >> 8;
  } };
};
var rn = function(t2, n, e, r, i) {
  if (!i && (i = { l: 1 }, n.dictionary)) {
    var o = n.dictionary.subarray(-32768), a = new D(o.length + t2.length);
    a.set(o), a.set(t2, o.length), t2 = a, i.w = o.length;
  }
  return Rn(t2, n.level == null ? 6 : n.level, n.mem == null ? i.l ? Math.ceil(Math.max(8, Math.min(13, Math.log(t2.length))) * 1.5) : 20 : 12 + n.mem, e, r, i);
};
var en = function(t2, n) {
  var e = {};
  for (var r in t2) e[r] = t2[r];
  for (var r in n) e[r] = n[r];
  return e;
};
var T = function(t2, n, e) {
  for (; e; ++n) t2[n] = e, e >>>= 8;
};
var Nn = function(t2, n) {
  var e = n.level, r = e == 0 ? 0 : e < 6 ? 1 : e == 9 ? 3 : 2;
  if (t2[0] = 120, t2[1] = r << 6 | (n.dictionary && 32), t2[1] |= 31 - (t2[0] << 8 | t2[1]) % 31, n.dictionary) {
    var i = nn();
    i.p(n.dictionary), T(t2, 2, i.d());
  }
};
function $n(t2, n) {
  return rn(t2, n || {}, 0, 0);
}
function jn(t2, n) {
  n || (n = {});
  var e = nn();
  e.p(t2);
  var r = rn(t2, n, n.dictionary ? 6 : 2, 4);
  return Nn(r, n), T(r, r.length - 4, e.d()), r;
}
var on = function(t2, n, e, r) {
  for (var i in t2) {
    var o = t2[i], a = n + i, s = r;
    Array.isArray(o) && (s = en(r, o[1]), o = o[0]), o instanceof D ? e[a] = [o, s] : (e[a += "/"] = [new D(0), s], on(o, a, e, r));
  }
};
var jt = typeof TextEncoder < "u" && new TextEncoder();
var Wn = typeof TextDecoder < "u" && new TextDecoder();
var Yn = 0;
try {
  Wn.decode(tn, { stream: true }), Yn = 1;
} catch {
}
function xt(t2, n) {
  if (n) {
    for (var e = new D(t2.length), r = 0; r < t2.length; ++r) e[r] = t2.charCodeAt(r);
    return e;
  }
  if (jt) return jt.encode(t2);
  for (var i = t2.length, o = new D(t2.length + (t2.length >> 1)), a = 0, s = function(f) {
    o[a++] = f;
  }, r = 0; r < i; ++r) {
    if (a + 5 > o.length) {
      var c = new D(a + 8 + (i - r << 1));
      c.set(o), o = c;
    }
    var u = t2.charCodeAt(r);
    u < 128 || n ? s(u) : u < 2048 ? (s(192 | u >> 6), s(128 | u & 63)) : u > 55295 && u < 57344 ? (u = 65536 + (u & 1047552) | t2.charCodeAt(++r) & 1023, s(240 | u >> 18), s(128 | u >> 12 & 63), s(128 | u >> 6 & 63), s(128 | u & 63)) : (s(224 | u >> 12), s(128 | u >> 6 & 63), s(128 | u & 63));
  }
  return Qt(o, 0, a);
}
var zt = function(t2) {
  var n = 0;
  if (t2) for (var e in t2) {
    var r = t2[e].length;
    r > 65535 && at(9), n += r + 4;
  }
  return n;
};
var Wt = function(t2, n, e, r, i, o, a, s) {
  var c = r.length, u = e.extra, f = s && s.length, l = zt(u);
  T(t2, n, a != null ? 33639248 : 67324752), n += 4, a != null && (t2[n++] = 20, t2[n++] = e.os), t2[n] = 20, n += 2, t2[n++] = e.flag << 1 | (o < 0 && 8), t2[n++] = i && 8, t2[n++] = e.compression & 255, t2[n++] = e.compression >> 8;
  var h = new Date(e.mtime == null ? Date.now() : e.mtime), w = h.getFullYear() - 1980;
  if ((w < 0 || w > 119) && at(10), T(t2, n, w << 25 | h.getMonth() + 1 << 21 | h.getDate() << 16 | h.getHours() << 11 | h.getMinutes() << 5 | h.getSeconds() >> 1), n += 4, o != -1 && (T(t2, n, e.crc), T(t2, n + 4, o < 0 ? -o - 2 : o), T(t2, n + 8, e.size)), T(t2, n + 12, c), T(t2, n + 14, l), n += 16, a != null && (T(t2, n, f), T(t2, n + 6, e.attrs), T(t2, n + 10, a), n += 14), t2.set(r, n), n += c, l) for (var y in u) {
    var g = u[y], A = g.length;
    T(t2, n, +y), T(t2, n + 2, A), t2.set(g, n + 4), n += 4 + A;
  }
  return f && (t2.set(s, n), n += f), n;
};
var Kn = function(t2, n, e, r, i) {
  T(t2, n, 101010256), T(t2, n + 8, e), T(t2, n + 10, e), T(t2, n + 12, r), T(t2, n + 16, i);
};
function Xn(t2, n) {
  n || (n = {});
  var e = {}, r = [];
  on(t2, "", e, n);
  var i = 0, o = 0;
  for (var a in e) {
    var s = e[a], c = s[0], u = s[1], f = u.level == 0 ? 0 : 8, l = xt(a), h = l.length, w = u.comment, y = w && xt(w), g = y && y.length, A = zt(u.extra);
    h > 65535 && at(11);
    var p2 = f ? $n(c, u) : c, S = p2.length, d = Hn();
    d.p(c), r.push(en(u, { size: c.length, crc: d.d(), c: p2, f: l, m: y, u: h != a.length || y && w.length != g, o: i, compression: f })), i += 30 + h + A + S, o += 76 + 2 * (h + A) + (g || 0) + S;
  }
  for (var x = new D(o + 22), M = i, b = o - i, z = 0; z < r.length; ++z) {
    var l = r[z];
    Wt(x, l.o, l, l.f, l.u, l.c.length);
    var m = 30 + l.f.length + zt(l.extra);
    x.set(l.c, l.o + m), Wt(x, i, l, l.f, l.u, l.c.length, l.o, l.m), i += 16 + m + (l.m ? l.m.length : 0);
  }
  return Kn(x, i, r.length, b, M), x;
}
var export_GIFEncoder = Mt.GIFEncoder;
var export_applyPalette = Mt.applyPalette;
var export_quantize = Mt.quantize;

// export.js
var formatHints = {
  gif: "背景透過・最大256色。半透明は二値化し、20ミリ秒未満のコマをまとめ、時間を10ミリ秒単位に丸めます。",
  apng: "半透明と発光を保ったアニメーション PNG。コマごとの時間を保持します。",
  webm: "黒背景・VP8 形式の動画を1回分書き出します。",
  png: "左上から横方向に並べた透過 PNG。空いたセルは透明になります。",
  phaser: "Phaser 3.90 用。透過 PNG、アトラス JSON、再生時間付きアニメーション JSON、使用例をまとめます。",
  pixi: "PixiJS 8 用。透過 PNG、スプライトシート JSON、コマの表示時間、使用例をまとめます。",
  js: "画像を埋め込んだ ES モジュール。play(canvas) で再生できます。",
  still: "現在の時刻に表示される全レイヤーの合成結果を透過 PNG にします。"
};
function download(blob, name) {
  const a = document.createElement("a");
  a.download = name;
  a.href = URL.createObjectURL(blob);
  document.body.append(a);
  a.click();
  a.remove();
  setTimeout(() => URL.revokeObjectURL(a.href), 6e4);
}
var png = (c) => new Promise(
  (resolve, reject) => c.toBlob((b) => b ? resolve(b) : reject(Error("PNG の生成に失敗しました")))
);
var bytes = (...list2) => Uint8Array.from(list2);
var u16 = (n) => bytes(n >>> 8, n);
var u32 = (n) => bytes(n >>> 24, n >>> 16, n >>> 8, n);
function join(...arrays) {
  const out2 = new Uint8Array(arrays.reduce((n, a) => n + a.length, 0));
  let i = 0;
  for (const a of arrays) {
    out2.set(a, i);
    i += a.length;
  }
  return out2;
}
var crcTable = Uint32Array.from({ length: 256 }, (_2, n) => {
  for (let i = 0; i < 8; i++) n = n >>> 1 ^ (n & 1 ? 3988292384 : 0);
  return n;
});
function chunk(type, ...data) {
  const body = join(xt(type), ...data);
  let crc = -1;
  for (const b of body) crc = crcTable[(crc ^ b) & 255] ^ crc >>> 8;
  return join(u32(body.length - 4), body, u32(~crc));
}
function apng(w, h, count2, loop) {
  const chunks = [
    bytes(137, 80, 78, 71, 13, 10, 26, 10),
    chunk("IHDR", u32(w), u32(h), bytes(8, 6, 0, 0, 0)),
    chunk("acTL", u32(count2), u32(loop ? 0 : 1))
  ];
  let seq = 0;
  return {
    add(rgba, ms) {
      chunks.push(
        chunk("fcTL", u32(seq++), u32(w), u32(h), u32(0), u32(0), u16(ms), u16(1e3), bytes(0, 0))
      );
      const stride = 4 * w, rows = new Uint8Array(h * (stride + 1));
      for (let y = 0; y < h; y++)
        rows.set(rgba.subarray(stride * y, stride * (y + 1)), (stride + 1) * y + 1);
      const data = jn(rows, { level: 6 });
      chunks.push(seq === 1 ? chunk("IDAT", data) : chunk("fdAT", u32(seq++), data));
    },
    finish() {
      return new Blob([...chunks, chunk("IEND")], { type: "image/apng" });
    }
  };
}
function gif(w, h, loop) {
  const gif2 = export_GIFEncoder();
  let carry = 0;
  return {
    add(data, ms) {
      const palette = export_quantize(data, 255, { format: "rgb565" }), indices = export_applyPalette(data, palette);
      palette.unshift([0, 0, 0]);
      for (let i = 0; i < indices.length; i++) indices[i] = data[i * 4 + 3] < 128 ? 0 : indices[i] + 1;
      const delay = Math.max(20, Math.round((ms + carry) / 10) * 10);
      carry = ms + carry - delay;
      gif2.writeFrame(indices, w, h, {
        palette,
        transparent: true,
        transparentIndex: 0,
        dispose: 2,
        delay,
        repeat: loop ? 0 : -1
      });
    },
    finish() {
      gif2.finish();
      return new Blob([gif2.bytes()], { type: "image/gif" });
    }
  };
}
function ebml(id, ...parts) {
  const tag = id > 16777215 ? u32(id) : id > 65535 ? u32(id).slice(1) : id > 255 ? u16(id) : bytes(id);
  const n = parts.reduce((sum, a) => sum + a.length, 0);
  const size = n < 127 ? bytes(n | 128) : n < 16383 ? u16(n | 16384) : n < 268435455 ? u32(n | 268435456) : join(bytes(8), u32(n));
  return join(tag, size, ...parts);
}
function webm(w, h, total) {
  const header = ebml(
    440786851,
    ebml(17030, bytes(1)),
    ebml(17143, bytes(1)),
    ebml(17138, bytes(4)),
    ebml(17139, bytes(8)),
    ebml(17026, xt("webm")),
    ebml(17031, bytes(2)),
    ebml(17029, bytes(2))
  );
  const time = new Uint8Array(8);
  new DataView(time.buffer).setFloat64(0, total);
  const info = ebml(
    357149030,
    ebml(2807729, u32(1e6)),
    ebml(17545, time),
    ebml(19840, xt("DotEditor")),
    ebml(22337, xt("DotEditor"))
  );
  const tracks = ebml(
    374648427,
    ebml(
      174,
      ebml(215, bytes(1)),
      ebml(29637, bytes(1)),
      ebml(131, bytes(1)),
      ebml(134, xt("V_VP8")),
      ebml(224, ebml(176, u16(w)), ebml(186, u16(h)))
    )
  );
  const clusters = [];
  return {
    async add(c, { t: t2, ms }) {
      const g = c.getContext("2d");
      g.save();
      g.globalCompositeOperation = "destination-over";
      g.fillStyle = "black";
      g.fillRect(0, 0, w, h);
      g.restore();
      const blob = await new Promise((resolve) => c.toBlob(resolve, "image/webp", 0.96));
      if (blob?.type !== "image/webp")
        throw Error("このブラウザでは WebM の作成に必要な WebP を利用できません");
      const raw = new Uint8Array(await blob.arrayBuffer()), view2 = new DataView(raw.buffer);
      for (let i = 12; i + 8 <= raw.length; ) {
        const length = view2.getUint32(i + 4, true);
        if (view2.getUint32(i) === 1448097824) {
          const block = ebml(161, bytes(129, 0, 0, 0), raw.subarray(i + 8, i + 8 + length));
          clusters.push(
            ebml(524531317, ebml(231, u32(t2)), ebml(160, block, ebml(155, u32(ms))))
          );
          return;
        }
        i += 8 + length + length % 2;
      }
      throw Error("VP8 データがありません。Chrome または Edge をお試しください");
    },
    finish() {
      return new Blob([header, ebml(408125543, info, tracks, ...clusters)], { type: "video/webm" });
    }
  };
}
function runtime(url, w, h, cols, durations, loop) {
  return `// import {play} from './effect.js'; const stop = await play(document.querySelector('canvas'));
export const durations = ${JSON.stringify(durations)};
export async function play(canvas,{loop=${loop},onEnd=()=>{}}={}){
 const image=new Image(); image.src='${url}'; await image.decode();
 const w=${w},h=${h},cols=${cols}; canvas.width=w;canvas.height=h;
 const ctx=canvas.getContext('2d');ctx.imageSmoothingEnabled=false;
 const total=durations.reduce((a,b)=>a+b,0),start=performance.now();
 let id;
 function tick(now){
  let t=Math.max(0,now-start),i=0;ctx.clearRect(0,0,w,h);
  if(!loop&&t>=total){onEnd();return}
  t%=total;
  while(i<durations.length-1&&t>=durations[i])t-=durations[i++];
  ctx.drawImage(image,(i%cols)*w,Math.floor(i/cols)*h,w,h,0,0,w,h);
  id=requestAnimationFrame(tick);
 }
 tick(start);
 return ()=>{cancelAnimationFrame(id);ctx.clearRect(0,0,w,h)};
}
`;
}
async function gameArchive(type, sheet, w, h, cols, cuts, loop) {
  const names = cuts.map((_2, i) => "fx_" + String(i).padStart(4, "0"));
  const frames = {};
  names.forEach(
    (key, i) => frames[key] = {
      frame: { x: i % cols * w, y: Math.floor(i / cols) * h, w, h },
      rotated: false,
      trimmed: false,
      spriteSourceSize: { x: 0, y: 0, w, h },
      sourceSize: { w, h },
      duration: cuts[i].ms
    }
  );
  const atlas = {
    frames,
    meta: {
      app: "DotEditor",
      version: "1.0",
      image: "effect.png",
      format: "RGBA8888",
      size: { w: sheet.width, h: sheet.height },
      scale: "1"
    }
  };
  const files = { "effect.png": new Uint8Array(await (await png(sheet)).arrayBuffer()) };
  const encode = (obj) => xt(JSON.stringify(obj, null, 2));
  if (type === "phaser") {
    const anim = {
      key: "effect",
      frames: names.map((frame2, i) => ({ key: "effect", frame: frame2, duration: cuts[i].ms })),
      frameRate: 1e3 * cuts.length / cuts.reduce((sum, e) => sum + e.ms, 0),
      repeat: loop ? -1 : 0,
      hideOnComplete: !loop
    };
    files["animation.json"] = encode({ anims: [anim] });
    files["example.js"] = xt(`// Phaser 3.90. Call these from your scene's preload and create.
export function preload(){
 this.load.atlas('effect','effect.png','atlas.json');
 this.load.animation('effect-anim','animation.json');
}
export function create(){
 return this.add.sprite(160,120,'effect','fx_0000').play('effect');
}`);
  } else {
    atlas.animations = { effect: names };
    atlas.meta.durations = cuts.map((c) => c.ms);
    atlas.meta.loop = loop;
    files["example.js"] = xt(`// PixiJS 8. Use the durations when constructing an AnimatedSprite.
export async function createEffect(PIXI,stage){
 const sheet=await PIXI.Assets.load('atlas.json');
 const frames=sheet.animations.effect.map((texture,i)=>({texture,time:sheet.data.meta.durations[i]}));
 const sprite=new PIXI.AnimatedSprite(frames);
 sprite.anchor.set(0.5);sprite.position.set(160,120);
 sprite.loop=sheet.data.meta.loop;
 sprite.onComplete=()=>{sprite.visible=false};
 stage.addChild(sprite);sprite.play();return sprite;
}`);
  }
  files["atlas.json"] = encode(atlas);
  return new Blob([Xn(files, { level: 0 })], { type: "application/zip" });
}
async function write(type, p2, line2, cuts, cols, t2, progress) {
  const { w, h, loop } = p2;
  const c = makeCanvas(w, h), ctx3 = c.getContext("2d", { willReadFrequently: true });
  if (type === "still") {
    composite(ctx3, p2, line2, t2);
    return { blob: await png(c), ext: "png" };
  }
  if (!p2.layers.some((l) => l.visible)) throw Error("表示するレイヤーを選んでください");
  if (cuts.length > 5e3 || cuts.length * w * h > 96e6)
    throw Error("出力する画像が大きすぎます。コマ数か出力サイズを減らしてください");
  const encoder = type === "webm" ? webm(w, h, line2.end) : type === "gif" ? gif(w, h, loop) : type === "apng" ? apng(w, h, cuts.length, loop) : null;
  const rows = Math.ceil(cuts.length / cols);
  if (!encoder && (cols * w > 16384 || rows * h > 16384 || cols * w * rows * h > 48e6))
    throw Error("シートが大きすぎます。列数か出力サイズを調整してください");
  const sheet = encoder ? null : makeCanvas(cols * w, rows * h);
  for (let i = 0; i < cuts.length; i++) {
    if (i % 8 === 0) {
      progress("書き出し中　" + (i + 1) + " / " + cuts.length);
      await new Promise((r) => setTimeout(r, 0));
    }
    const cut2 = cuts[i];
    composite(ctx3, p2, line2, cut2.t);
    if (type === "webm") await encoder.add(c, cut2);
    else if (encoder) encoder.add(ctx3.getImageData(0, 0, w, h).data, cut2.ms);
    else sheet.getContext("2d").drawImage(c, i % cols * w, Math.floor(i / cols) * h);
  }
  if (encoder) return { blob: encoder.finish(), ext: type };
  if (type === "png") return { blob: await png(sheet), ext: "png" };
  if (type === "js")
    return {
      blob: new Blob(
        [
          runtime(
            sheet.toDataURL(),
            w,
            h,
            cols,
            cuts.map((c2) => c2.ms),
            loop
          )
        ],
        { type: "text/javascript" }
      ),
      ext: "js"
    };
  return { blob: await gameArchive(type, sheet, w, h, cols, cuts, loop), ext: type + ".zip" };
}

// sketch-examples.js
var examples = [
  [
    "双星の螺旋",
    48,
    24,
    17,
    `// 星の尾を、古い位置から順に重ねる
int arms = param("星の数", 3, 1, 8);
float twist = param("巻き方", 1.15, 0.3, 2, 0.05);
color ice = picker("外側", #36DFFF);
color fire = picker("内側", #AB48FF);

void setup() {
  noStroke();
  blendMode(ADD);
}

void draw() {
  clear();
  translate(width/2, height/2);
  scale(min(width, height) / 180);
  rotate(TWO_PI * phase);
  randomSeed(seed);
  for (int a=0; a<arms; a++) {
    rotate(TWO_PI / arms);
    for (int i=110; i>=0; i--) {
      float t = i / 110;
      float r = 8 + 59 * pow(1-t, 1.6);
      float u = -TWO_PI * t * twist;
      float x = r*cos(u), y = r*sin(u);
      color c = lerpColor(fire, ice, 1-t);
      fill(c, 15);
      circle(x, y, 24 - 11*t);
      fill(c, 140 - 78*t);
      circle(x, y, 6 - 4*t);
      fill(c, random(80,240));
      circle(x+random(-10,10), y+random(-10,10),
             random(0.5, 2.5));
    }
    fill(255);
    ellipse(67, 0, 4, 30);
    ellipse(67, 0, 26, 4);
    circle(67, 0, 10);
  }
  fill(ice, 100);
  for (int r=36; r>0; r-=5) circle(0, 0, r);
  fill(255);
  circle(0, 0, 12);
}`
  ],
  [
    "花火",
    36,
    24,
    87,
    `// 乱数を巻き戻して、同じ火花の軌跡を描く
int sparks = param("火花", 78, 10, 170);
float gravity = param("重力", 22, 0, 40);
color a = picker("中心", #FFD956);
color b = picker("外周", #FF315F);

void draw() {
  clear();
  noStroke();
  blendMode(ADD);
  translate(width/2, height*0.45);
  scale(min(width, height) / 180);
  randomSeed(seed);
  for (int i=0; i<sparks; i++) {
    float angle = random(TWO_PI);
    float speed = random(20, 72);
    color c = lerpColor(a, b, speed/72);
    for (int j=0; j<10; j++) {
      float t = max(0, progress - j*0.012);
      float r = speed * (1-pow(1-t, 4));
      float x = cos(angle)*r;
      float y = sin(angle)*r + gravity*t*t;
      float f = (1-progress)*(1-j/10);
      fill(c, f*72);
      circle(x,y, 8*f);
      fill(lerpColor(c, #FFFFFF, f), f*255);
      circle(x,y, 3*f+0.5);
    }
  }
}`
  ],
  [
    "雷の樹",
    30,
    24,
    53,
    `// 枝ごとに角度をずらして再帰描画
int depth = param("分岐の深さ", 5, 2, 7);
float spread = param("開き", 0.5, 0.1, 1, 0.05);
color tint = picker("電光", #7253FF);

void branch(float len, int n) {
  float x=0, y=0;
  for (int k=1; k<=6; k++) {
    float u = random(-len/5, len/5);
    float v = -len * k/6;
    stroke(tint, 64);
    strokeWeight(2*n);
    line(x, y, u, v);
    stroke(lerpColor(tint, #FFFFFF, n/depth));
    strokeWeight(n*0.4);
    line(x, y, u, v);
    x=u; y=v;
  }
  if (n<=1) return;
  translate(x, y);
  for (int j=-1; j<=1; j+=2) {
    pushMatrix();
    rotate(j * random(0.4,1.4)*spread);
    branch(len*0.74, n-1);
    popMatrix();
  }
}

void draw() {
  clear();
  translate(width/2, height*0.90);
  scale(min(width,height)/190);
  randomSeed(seed + floor(frameIndex/3));
  blendMode(ADD);
  branch(48, depth);
}`
  ],
  [
    "星の噴水",
    60,
    30,
    271,
    `// setup で初期化した配列を次のコマに引き継ぐ
int n = param("粒子数", 108, 8, 220);
float g = param("重力", 0.15, 0.08, 0.3, 0.01);
color c = picker("水の色", #37BFFF);
float[] x = new float[n];
float[] y = new float[n];
float[] vx = new float[n];
float[] vy = new float[n];

void launch(int i) {
  x[i]=0; y[i]=0;
  vx[i]=random(-1.1,1.1);
  vy[i]=-sqrt(2*g*random(42,138));
}

void setup() {
  for(int i=0; i<n; i++) launch(i);
  blendMode(ADD);
  noStroke();
}

void draw() {
  clear();
  translate(width/2, height*0.915);
  scale(min(width,height)/185);
  for(int i=0; i<n; i++) {
    if (i>frameCount*6) continue;
    x[i]+=vx[i];
    y[i]+=vy[i];
    vy[i]+=g;
    if(y[i]>0) launch(i);
    fill(c,50);
    circle(x[i],y[i],9);
    fill(c,240);
    circle(x[i],y[i],4);
    fill(255);
    circle(x[i],y[i],2);
  }
}`
  ],
  [
    "焔のゆらぎ",
    36,
    24,
    73,
    `// なめらかなノイズで火の輪郭を揺らす
float sway=param("揺らぎ", 23, 0, 38);
int columns=param("細かさ", 44, 12, 72);
color edge=picker("炎", #FF391A);
color core=picker("芯", #FFE843);

void draw() {
  clear();
  noStroke();
  translate(width/2,height*0.86);
  scale(min(width,height)/180);
  float a=TWO_PI*phase;
  for(int j=0; j<7; j++) {
    float k=j/7;
    fill(lerpColor(edge, core, k), 130+100*k);
    beginShape();
    for(int i=0; i<=columns; i++) {
      float u=i/columns;
      float n=noise(u*7, cos(a)+j*0.2, sin(a));
      float h=sin(PI*u)*(70+88*n)*(1-k);
      float wind=noise(h/36,cos(a),sin(a));
      vertex((u-0.5)*96*(1-k*0.65)
          + (wind-0.5)*sway*h/54, -h);
    }
    vertex(0,12-10*k);
    endShape(CLOSE);
  }
}`
  ],
  [
    "星環の魔法陣",
    60,
    30,
    203,
    `// 多角形の頂点を飛ばしながら結ぶ
int n=param("頂点", 9, 5, 17);
int skip=param("飛ばす数", 3, 1, 6);
color ring=picker("外輪", #FFAC37);
color gem=picker("結晶", #26FFF4);

void draw() {
  clear();
  translate(width/2,height/2);
  scale(min(width,height)/182);
  rotate(phase*TWO_PI);
  noFill();
  blendMode(ADD);
  strokeWeight(1.4);
  stroke(ring);
  glow(ring, 5);
  circle(0,0,156);
  circle(0,0,138);
  circle(0,0,68);
  for(int i=0;i<72;i++) {
    rotate(TWO_PI/72);
    line(0,72,0, i%3==0 ? 78 : 74);
  }
  for(int i=0;i<n;i++) {
    rotate(TWO_PI/n);
    float a=TWO_PI*skip/n;
    stroke(ring);
    line(64,0,64*cos(a),64*sin(a));
    stroke(gem);
    quad(54,0,64,-4,74,0,64,4);
  }
  rotate(-phase*TWO_PI*2);
  glow(gem, 8);
  for(int i=0;i<6;i++) {
    rotate(PI/3);
    triangle(0,0,24,-6,24,6);
  }
}`
  ],
  [
    "誘爆",
    36,
    24,
    73,
    `// 元の15コマの爆発を配置して時間をずらす
int count=param("爆発の数", 8, 2, 20);
float radius=param("広がり", 42, 0, 54);
float sizePx=param("大きさ", 78, 26, 100);

void draw() {
  clear();
  randomSeed(seed);
  translate(width/2,height/2);
  scale(min(width,height)/192);
  for(int i=0; i<count; i++) {
    float a=TWO_PI*i/count;
    float r=radius*random(0.52,1);
    float start=0.54*i/count;
    explosion(r*cos(a), r*sin(a), sizePx,
              (progress-start)/0.42);
  }
  explosion(0, 0, 1.5*sizePx, (progress-0.4)/0.6);
}`
  ],
  [
    "基本の円",
    36,
    24,
    1,
    `// 半径を変えて動きを確認
float r = param("半径", 40, 0, 54);
color c = picker("色", #FFAE54);

void setup() {
  noStroke();
  fill(c);
}

void draw() {
  clear();
  translate(width/2, height/2);
  rotate(TWO_PI * phase);
  circle(r, 0, 16);
}`
  ],
  [
    "新規スケッチ",
    24,
    20,
    1,
    `void setup() {
  noStroke();
}

void draw() {
  clear();
  fill(255);
  circle(width/2, height/2, 24);
}`
  ]
].map(([name, count2, fps, seed, code]) => ({ name, code, count: count2, fps, seed, w: 128, h: 128, values: {} }));

// sketch.js
var $ = (id) => document.getElementById(id);
var format = "// DotEditor.sketch ";
var settings = { skW: "w", skH: "h", skCount: "count", skFps: "fps", skSeed: "seed" };
function validateSketch(r) {
  if (!r || typeof r.code !== "string" || r.code.length > 5e4 || ![r.w, r.h, r.count, r.seed].every(Number.isInteger) || !Number.isFinite(r.fps) || r.fps < 1 || r.fps > 120 || r.w < 1 || r.w > 1024 || r.h < 1 || r.h > 1024 || r.count < 1 || r.count > 300 || r.w * r.h * r.count > 16e6 || r.seed < 0 || r.seed > 4294967295)
    throw Error("スケッチの長さ、画像サイズ、コマ数、fps またはシードを確認してください");
  const entries = Object.entries(r.values || {});
  if (entries.length > 12 || entries.some(
    ([k, v]) => k.length > 24 || !Number.isFinite(v) && !(typeof v === "string" && /^#[a-f0-9]{6}$/i.test(v))
  ))
    throw Error("パラメータの形式が不正です");
  return {
    name: String(r.name || "スケッチ").slice(0, 64),
    code: r.code,
    values: Object.fromEntries(entries),
    w: r.w,
    h: r.h,
    count: r.count,
    fps: r.fps,
    seed: r.seed
  };
}
function layerFrom({ recipe, frames }) {
  const ms = (i) => Math.round(1e3 * i / recipe.fps);
  const layer = track(
    recipe.name,
    frames.map((pixels, i) => {
      const c = makeCanvas(recipe.w, recipe.h);
      c.getContext("2d").putImageData(pixels, 0, 0);
      return frame(c, ms(i + 1) - ms(i));
    })
  );
  layer.sketch = recipe;
  return layer;
}
function workerForSketch() {
  const inline = $("skWorker");
  if (!inline) return new Worker("worker.js", { type: "module" });
  const url = URL.createObjectURL(new Blob([inline.textContent], { type: "text/javascript" }));
  try {
    return new Worker(url);
  } finally {
    URL.revokeObjectURL(url);
  }
}
function highlight() {
  highlightCode("sk");
}
function highlightCode(prefix) {
  const code = $(prefix + "Code").value;
  const html = code.replace(
    /\/\/[^\n]*|\/\*[\s\S]*?(?:\*\/|$)|"(?:\\.|[^"\\\n])*"|\'(?:\\.|[^\'\\\n])*\'|#[\da-fA-F]{6}|\b(?:void|int|float|double|boolean|color|String|if|else|while|for|return|new|break|continue|true|false|let|const|function)\b|\b[A-Za-z_]\w*(?=\s*\()|\b\d+(?:\.\d+)?|[<>&]/g,
    (token) => {
      if (token === "&") return "&amp;";
      if (token === "<") return "&lt;";
      if (token === ">") return "&gt;";
      const kind = token[0] === "/" ? "comment" : /^[#"']/.test(token) ? "string" : /^\d/.test(token) ? "number" : /^(void|int|float|double|boolean|color|String|if|else|while|for|return|new|break|continue|true|false|let|const|function)$/.test(
        token
      ) ? "type" : "call";
      const escaped = token.replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;");
      return '<span class="' + kind + '">' + escaped + "</span>";
    }
  );
  $(prefix + "Highlight").innerHTML = html + "\n";
  $(prefix + "Lines").textContent = code.split("\n").map((v, i) => i + 1).join("\n") + "\n";
  syncCode(prefix);
}
function syncScroll() {
  syncCode("sk");
}
function syncCode(prefix) {
  const text = $(prefix + "Code"), pre = $(prefix + "Highlight");
  pre.style.width = text.clientWidth + "px";
  pre.style.height = text.clientHeight + "px";
  pre.scrollTop = $(prefix + "Lines").scrollTop = text.scrollTop;
  pre.scrollLeft = text.scrollLeft;
}
function message(text, state = "") {
  $("skMessage").textContent = text;
  $("skMessage").dataset.state = state;
}
function installSketch({ source: source2, pause: pause2, icon: icon2, current: current2, commit, openNodes }) {
  const dlg = $("sketch"), code = $("skCode"), list2 = $("skExamples"), apply = $("skApply");
  const view2 = $("skView"), g = view2.getContext("2d"), slider = $("skSeek"), target2 = $("skTarget");
  const drafts = /* @__PURE__ */ new Map(), originals = /* @__PURE__ */ new Map(), history = /* @__PURE__ */ new WeakMap();
  let key = "0", fields = {}, worker, serial2 = 0, delay, timeout, result, raf, playing2 = true, frameNo = 0, startTime = 0;
  let fileId = 0, lastExample = "0", shape = "", editing, resetBackup;
  function allowReset(backup = null) {
    resetBackup = backup;
    $("skReset").textContent = backup ? "元に戻す" : "リセット";
    $("skReset").title = backup ? "リセット前のコードと設定に戻す" : "このスケッチの初期状態に戻す";
  }
  function showStatus() {
    if (!result || apply.disabled) return;
    const { count: count2, fps } = result.recipe;
    const hint = target2.value === "update" ? "再生成すると手描きの修正も置き換わります" : "Ctrl + Enter で再実行";
    message(count2 + " コマ生成　" + fps + " fps　／　" + hint, "ok");
  }
  target2.onchange = showStatus;
  function option(id, r, title = r.name) {
    originals.set(id, r);
    list2.add(new Option(title, id));
  }
  examples.forEach((r, i) => option(String(i), r));
  function cancel() {
    serial2++;
    clearTimeout(delay);
    clearTimeout(timeout);
    worker?.terminate();
    worker = null;
  }
  function showFrame(i) {
    if (!result) return;
    const { frames } = result;
    frameNo = (i + frames.length) % frames.length;
    g.putImageData(frames[frameNo], 0, 0);
    slider.value = frameNo;
    $("skFrame").textContent = frameNo + 1 + " / " + frames.length;
  }
  function animate(now) {
    if (!dlg.open || !playing2 || !result) return;
    const i = Math.floor((now - startTime) * result.recipe.fps / 1e3) % result.frames.length;
    if (i !== frameNo) showFrame(i);
    raf = requestAnimationFrame(animate);
  }
  function play(on3) {
    playing2 = on3;
    const btn = $("skPlay");
    btn.title = on3 ? "一時停止" : "再生";
    icon2(btn, on3 ? "pause" : "play");
    cancelAnimationFrame(raf);
    if (on3 && result) {
      startTime = performance.now() - frameNo * 1e3 / result.recipe.fps;
      raf = requestAnimationFrame(animate);
    }
  }
  $("skPlay").onclick = () => play(!playing2);
  $("skPrev").onclick = () => {
    play(false);
    showFrame(frameNo - 1);
  };
  $("skNext").onclick = () => {
    play(false);
    showFrame(frameNo + 1);
  };
  slider.oninput = () => {
    play(false);
    showFrame(+slider.value);
  };
  $("skBg").onclick = () => {
    const stage = $("skStage");
    stage.className = { "": "check", check: "light", light: "" }[stage.className];
  };
  function rebuild(controls) {
    const signature = JSON.stringify(controls.map(({ value, ...rest }) => rest));
    const box = $("skFields");
    if (shape === signature) {
      for (const [i, f] of controls.entries()) {
        for (const el2 of box.children[i].querySelectorAll("input"))
          if (el2 !== document.activeElement) el2.value = f.value;
      }
      return;
    }
    shape = signature;
    box.replaceChildren();
    if (!controls.length) {
      const hint = document.createElement("p");
      hint.textContent = "param() や picker() を書くと調整項目がここに表示されます。";
      hint.style.gridColumn = "1 / -1";
      box.append(hint);
    }
    for (const { key: key2, type, value, lo, hi, step } of controls) {
      const label = document.createElement("label"), name = document.createElement("span");
      name.textContent = key2;
      label.append(name);
      box.append(label);
      const make = (kind) => {
        const input = document.createElement("input");
        input.type = kind;
        input.setAttribute("aria-label", key2 + (kind === "number" ? "の値" : ""));
        if (type === "range") Object.assign(input, { min: lo, max: hi, step });
        input.value = value;
        label.append(input);
        input.oninput = () => {
          if (!input.validity.valid || input.value === "") return;
          fields[key2] = kind === "color" ? input.value : +input.value;
          for (const other of label.querySelectorAll("input"))
            if (other !== input) other.value = input.value;
          changed(110);
        };
        if (kind === "number")
          input.onchange = () => {
            input.value = fields[key2] ?? value;
          };
      };
      make(type);
      if (type === "range") make("number");
    }
  }
  function read2() {
    const r = { name: originals.get(key).name, code: code.value, values: { ...fields } };
    for (const [id, k] of Object.entries(settings)) r[k] = $(id).valueAsNumber;
    return r;
  }
  function run() {
    cancel();
    const job = serial2;
    apply.disabled = true;
    message("生成中…");
    const failed = (text) => {
      if (job !== serial2) return;
      cancel();
      message(text, "error");
    };
    try {
      const recipe = validateSketch(read2());
      worker = workerForSketch();
      timeout = setTimeout(
        () => failed("処理が長いため中止しました。描画回数を減らしてください。"),
        8e3
      );
      worker.onerror = (e) => {
        e.preventDefault();
        failed(e.message || "描画を開始できませんでした");
      };
      worker.onmessage = ({ data }) => {
        if (job !== serial2) return;
        if (data.error) return failed(data.error);
        if (data.preview) {
          view2.width = data.preview.width;
          view2.height = data.preview.height;
          g.putImageData(data.preview, 0, 0);
          rebuild(data.fields);
          return;
        }
        cancel();
        const r = data.recipe;
        fields = Object.assign(/* @__PURE__ */ Object.create(null), r.values);
        rebuild(data.fields);
        $("skW").value = r.w;
        $("skH").value = r.h;
        $("skFps").value = r.fps;
        view2.width = r.w;
        view2.height = r.h;
        result = data;
        slider.max = r.count - 1;
        showFrame(playing2 ? 0 : Math.min(frameNo, r.count - 1));
        play(playing2);
        $("skTime").textContent = r.w + " × " + r.h + " px　" + (r.count / r.fps).toFixed(2) + " 秒";
        apply.disabled = false;
        showStatus();
      };
      createImageBitmap(source2).then((burst2) => {
        if (job !== serial2) {
          burst2.close();
          return;
        }
        worker.postMessage({ recipe, burst: burst2, preview: !result }, [burst2]);
      }).catch((e) => failed(e.message));
    } catch (e) {
      failed(e.message);
    }
  }
  function changed(ms = 360) {
    allowReset();
    cancel();
    apply.disabled = true;
    if ($("skAuto").checked) {
      message("変更を反映中…");
      delay = setTimeout(run, ms);
    } else message("未実行の変更があります。実行ボタンか Ctrl + Enter で反映します。");
  }
  function guide(on3) {
    $("skCodeTab").setAttribute("aria-pressed", !on3);
    $("skGuideTab").setAttribute("aria-pressed", on3);
    $("skGuide").hidden = !on3;
    $("skEditor").hidden = on3;
    if (!on3) syncScroll();
  }
  function remember2() {
    drafts.set(key, read2());
  }
  function select(id, reset = false) {
    allowReset();
    cancelAnimationFrame(raf);
    result = null;
    $("skTime").textContent = $("skFrame").textContent = "";
    slider.value = slider.max = 0;
    key = list2.value = id;
    if (id !== "layer") lastExample = id;
    if (reset) drafts.delete(id);
    const r = drafts.get(id) || originals.get(id);
    fields = Object.assign(/* @__PURE__ */ Object.create(null), r.values);
    for (const [el2, k] of Object.entries(settings)) $(el2).value = r[k];
    code.value = r.code;
    code.scrollTop = code.scrollLeft = 0;
    shape = "";
    $("skFields").replaceChildren();
    guide(false);
    highlight();
    frameNo = 0;
    run();
  }
  function open() {
    pause2();
    const recipe = editing = current2().sketch;
    list2.querySelector("option[value=layer]")?.remove();
    drafts.delete("layer");
    if (recipe) {
      option("layer", recipe, "編集中 · " + current2().name);
      if (history.has(recipe)) drafts.set("layer", history.get(recipe));
    }
    target2.querySelector("[value=update]").disabled = !recipe;
    target2.value = recipe ? "update" : "new";
    dlg.showModal();
    dlg.scrollTop = 0;
    play(!matchMedia("(prefers-reduced-motion: reduce)").matches);
    select(recipe ? "layer" : lastExample);
  }
  $("showSketch").onclick = open;
  $("skNodes").onclick = () => {
    try {
      const recipe = validateSketch(read2());
      openNodes(recipe);
      dlg.close();
    } catch (e) {
      message(e.message, "error");
    }
  };
  $("gallerySketch").onclick = () => {
    $("gallery").close();
    open();
  };
  dlg.addEventListener("close", () => {
    remember2();
    if (editing && drafts.has("layer")) history.set(editing, drafts.get("layer"));
    cancel();
    cancelAnimationFrame(raf);
    result = null;
    g.clearRect(0, 0, view2.width, view2.height);
  });
  list2.onchange = () => {
    remember2();
    if (target2.value === "update" && list2.value !== "layer") target2.value = "add";
    if (list2.value === "layer") target2.value = "update";
    select(list2.value);
  };
  $("skRun").onclick = run;
  $("skAuto").onchange = () => {
    if ($("skAuto").checked) run();
    else if (apply.disabled && !worker) changed();
  };
  $("skGuideTab").onclick = () => guide(true);
  $("skCodeTab").onclick = () => guide(false);
  $("skReset").onclick = () => {
    if (resetBackup) {
      drafts.set(key, resetBackup);
      select(key);
    } else {
      const old = read2();
      select(key, true);
      allowReset(old);
    }
  };
  $("skShuffle").onclick = () => {
    $("skSeed").value = Math.floor(Math.random() * 1e6);
    changed(0);
  };
  for (const id of Object.keys(settings)) $(id).oninput = () => changed(200);
  code.oninput = () => {
    highlight();
    changed();
  };
  code.onscroll = syncScroll;
  new ResizeObserver(syncScroll).observe(code);
  code.onkeydown = (e) => {
    if (e.key === "Tab" && !e.shiftKey) {
      e.preventDefault();
      code.setRangeText("  ", code.selectionStart, code.selectionEnd, "end");
      code.oninput();
    }
  };
  dlg.onkeydown = (e) => {
    if (!(e.ctrlKey || e.metaKey)) return;
    if (e.key === "Enter") {
      e.preventDefault();
      run();
    }
    if (e.key.toLowerCase() === "s") {
      e.preventDefault();
      $("skSave").click();
    }
  };
  $("skMessage").onclick = () => {
    const line2 = parseInt($("skMessage").textContent);
    if (!line2 || $("skMessage").dataset.state !== "error") return;
    guide(false);
    code.focus();
    const lines = code.value.split("\n");
    const from = lines.slice(0, line2 - 1).reduce((n, s) => n + s.length + 1, 0);
    code.setSelectionRange(from, from + (lines[line2 - 1]?.length || 0));
    code.scrollTop = Math.max(0, line2 - 4) * parseFloat(getComputedStyle(code).lineHeight);
  };
  $("skSave").onclick = () => {
    try {
      const { code: code2, ...meta } = validateSketch(read2());
      download(
        new Blob([format + JSON.stringify(meta) + "\n" + code2], { type: "text/plain;charset=utf-8" }),
        meta.name + ".pde"
      );
    } catch (e) {
      message(e.message, "error");
    }
  };
  $("skOpen").onclick = () => {
    $("skFile").value = "";
    $("skFile").click();
  };
  $("skFile").onchange = async () => {
    const file = $("skFile").files[0];
    if (!file) return;
    try {
      if (file.size > 25e4) throw Error("スケッチのファイルが大きすぎます");
      const text = (await file.text()).replace(/\r\n?/g, "\n");
      const end = text.indexOf("\n"), hasHeader = end >= 0 && text.startsWith(format);
      const meta = hasHeader ? JSON.parse(text.slice(format.length, end)) : { ...examples.at(-1), name: file.name.replace(/\.\w+$/, "") };
      const r = validateSketch({ ...meta, code: hasHeader ? text.slice(end + 1) : text });
      if (!dlg.open) return;
      remember2();
      const id = "file" + ++fileId;
      option(id, r, "読込 · " + r.name);
      if (target2.value === "update") target2.value = "add";
      select(id);
    } catch (e) {
      message("読み込めませんでした。" + e.message, "error");
    }
  };
  apply.onclick = () => {
    if (apply.disabled || !result) return;
    try {
      commit(layerFrom(result), target2.value);
      if (editing && target2.value === "update") {
        history.delete(editing);
        editing = null;
      }
      dlg.close();
    } catch (e) {
      message(e.message, "error");
    }
  };
  if (document.body.hasAttribute("data-sketch") || location.hash === "#sketch") open();
}

// sketch-language.js
var types = new Set(
  "void float double int boolean color String char long let const var function".split(" ")
);
function tokenize(source2) {
  const tokens = [];
  const pattern = /\s+|\/\/[^\n]*|\/\*[\s\S]*?\*\/|"(?:\\.|[^"\\\n])*"|'(?:\\.|[^'\\\n])*'|#[\da-fA-F]{6}\b|(?:\d+\.?\d*|\.\d+)(?:e[+-]?\d+)?[fF]?|[\p{L}_$][\p{L}\p{N}_$]*|==|!=|<=|>=|\+\+|--|\+=|-=|\*=|\/=|%=|&&|\|\||./guy;
  let line2 = 1;
  for (const [value] of source2.matchAll(pattern)) {
    if (!/^\s|^\/\/|^\/\*/.test(value)) tokens.push({ value, line: line2 });
    line2 += value.split("\n").length - 1;
  }
  tokens.push({ value: "", line: line2 });
  return tokens;
}

// spells.js
var { sin, cos, PI, sqrt, floor, abs, max, min, pow } = Math;
var tau = 2 * PI;
var clamp = (x) => max(0, min(1, x));
var phase = (t2, a, b) => clamp((t2 - a) / (b - a));
var ease = (x) => 1 - (1 - clamp(x)) ** 3;
var env = (t2, a, b, c, d) => phase(t2, a, b) * (1 - phase(t2, c, d));
var mix = (a, b, t2) => a + (b - a) * t2;
var white = "#fffef1";
function rnd(i, j = 0) {
  let x = Math.imul(i + 983, 374761393) ^ Math.imul(j + 89, 668265263);
  x = Math.imul(x ^ x >>> 13, 1274126177);
  return ((x ^ x >>> 16) >>> 0) / 4294967296;
}
function local(g, x, y, angle, alpha, fn2) {
  if (alpha <= 0) return;
  g.save();
  g.globalAlpha *= clamp(alpha);
  g.translate(x, y);
  g.rotate(angle);
  fn2();
  g.restore();
}
function path(g, points2, color2, width = 0, alpha = 1) {
  if (!points2.length || alpha <= 0) return;
  const a = g.globalAlpha;
  g.globalAlpha *= clamp(alpha);
  g.beginPath();
  g.moveTo(...points2[0]);
  for (let i = 1; i < points2.length; i++) g.lineTo(...points2[i]);
  if (width) {
    g.strokeStyle = color2;
    g.lineWidth = width;
    g.stroke();
  } else {
    g.fillStyle = color2;
    g.fill();
  }
  g.globalAlpha = a;
}
function orb(g, x, y, r, color2, alpha = 1, ry = r) {
  if (r <= 0 || ry <= 0 || alpha <= 0) return;
  const a = g.globalAlpha;
  g.globalAlpha *= clamp(alpha);
  g.fillStyle = color2;
  g.beginPath();
  g.ellipse(x, y, r, ry, 0, 0, tau);
  g.fill();
  g.globalAlpha = a;
}
function halo(g, x, y, r, color2, amount = 1, ry = r) {
  if (r <= 0 || ry <= 0 || amount <= 0) return;
  local(g, x, y, 0, amount, () => {
    g.scale(1, ry / r);
    const c = g.createRadialGradient(0, 0, 0, 0, 0, r);
    c.addColorStop(0, color2);
    c.addColorStop(0.35, color2 + "92");
    c.addColorStop(1, color2 + "00");
    g.fillStyle = c;
    g.fillRect(-r, -r, 2 * r, 2 * r);
  });
}
function ring(g, x, y, r, ry, color2, width = 1, alpha = 1, from = 0, to = tau) {
  if (r <= 0 || ry <= 0 || alpha <= 0 || width <= 0) return;
  const a = g.globalAlpha;
  g.globalAlpha *= clamp(alpha);
  g.strokeStyle = color2;
  g.lineWidth = width;
  g.beginPath();
  g.ellipse(x, y, r, ry, 0, from, to);
  g.stroke();
  g.globalAlpha = a;
}
function star(g, x, y, r, color2, angle = 0, alpha = 1) {
  if (r <= 0.3) return;
  local(g, x, y, angle, alpha, () => {
    halo(g, 0, 0, r * 1.2, color2, 0.66);
    for (const [s, c] of [
      [1, color2],
      [0.72, white]
    ]) {
      path(
        g,
        [
          [0, -r * s],
          [r * 0.16 * s, -r * 0.15 * s],
          [r * 0.8 * s, 0],
          [r * 0.16 * s, r * 0.15 * s],
          [0, r * s],
          [-r * 0.16 * s, r * 0.15 * s],
          [-r * 0.8 * s, 0],
          [-r * 0.16 * s, -r * 0.15 * s]
        ],
        c
      );
    }
  });
}
function facet(g, x, y, w, h, a, c, d, opacity = 1) {
  local(g, x, y, a, opacity, () => {
    path(
      g,
      [
        [0, -h],
        [w, 0],
        [0, h],
        [-w, 0]
      ],
      c
    );
    path(
      g,
      [
        [0, -h],
        [w, 0],
        [0, h]
      ],
      d
    );
    path(
      g,
      [
        [0, -h],
        [-w, 0],
        [0, h * 0.12]
      ],
      white,
      0,
      0.75
    );
  });
}
function burst(g, x, y, u, r, count2, colors, gravity2 = 0, flat = 1) {
  if (u <= 0 || u >= 1) return;
  for (let i = 0; i < count2; i++) {
    const a = rnd(i, 4) * tau, d = (0.32 + 0.68 * rnd(i)) * r, life = clamp(u / (0.56 + 0.44 * rnd(i, 2)));
    const at2 = (t2) => [
      x + d * cos(a) * (1 - (1 - t2) ** 2),
      y + flat * d * sin(a) * (1 - (1 - t2) ** 2) + gravity2 * t2 * t2
    ];
    const [xx, yy] = at2(life), c = colors[i % colors.length];
    path(
      g,
      [at2(max(0, life - 0.025 - rnd(i, 6) * 0.12)), [xx, yy]],
      c,
      0.6 + 1.6 * rnd(i, 1),
      1 - life ** 2
    );
    if (i % 4 === 0) star(g, xx, yy, 4 * (1 - life), c, a);
  }
}
function streak(g, x, y, a, len, w, pal, amount = 1) {
  local(g, x, y, a, amount, () => {
    for (let i = 0; i < pal.length; i++) {
      let r = w * pow(0.48, i);
      path(
        g,
        [
          [-len, 0],
          [-0.2 * len, -r],
          [len, 0],
          [0.15 * len, r]
        ],
        pal[i]
      );
    }
  });
}
function prop(g, atlas, id, x, y, size, angle, alpha) {
  local(g, x, y, angle, alpha, () => {
    g.imageSmoothingEnabled = true;
    g.imageSmoothingQuality = "high";
    g.drawImage(atlas, id % 2 * 192, floor(id / 2) * 192, 192, 192, -size / 2, -size / 2, size, size);
  });
}
var blue = ["#284cff", "#179bff", "#63edff", white];
var gold = ["#ff5611", "#ffa125", "#ffe85a", white];
var violet = ["#6121eb", "#ae55ff", "#ff9afd", white];
var mint = ["#09ac83", "#46ffc5", "#c7ff79", white];
function crescent([back, g, dust2], t2) {
  const u = phase(t2, 0.04, 0.74), a = env(t2, 0, 0.16, 0.52, 0.81);
  const start2 = -2.85 + 4.85 * phase(u, 0.35, 1) ** 1.55, end = -2.85 + 4.85 * ease(u * 1.54);
  local(g, -3, 3, -0.69, a, () => {
    for (let j = 0; j < 4; j++) {
      const outer = [], inner = [];
      for (let k = 0; k <= 55; k++) {
        const f = k / 55, b = mix(start2, end, f), w = sin(f * PI) ** 0.75 * (1 + 0.32 * f);
        const point2 = (r) => [cos(b) * r, sin(b) * r * 0.63];
        outer.push(point2(51 + (j === 0 ? 4 : 0) * w));
        inner.push(point2(51 - [22, 16, 10, 4][j] * w));
      }
      path(g, outer.concat(inner.reverse()), blue[j]);
    }
    for (let j = 0; j < 3; j++)
      ring(
        g,
        0,
        0,
        56 - j * 10,
        35 - j * 6,
        blue[2],
        1 - j * 0.22,
        0.86,
        start2 + j * 0.23,
        max(start2 + j * 0.23, end - 0.3 * j)
      );
    star(g, 51 * cos(end), 32 * sin(end), 13, "#33cfff", end);
  });
  halo(back, 0, 0, 54, "#0877ff", a * 0.55);
  const hit2 = env(t2, 0.17, 0.24, 0.29, 0.56);
  streak(dust2, 1, 1, -0.66, 62, 4, blue, hit2);
  star(dust2, 1, 1, 23 * hit2, "#87faff", 0.28);
  burst(dust2, 2, 2, phase(t2, 0.2, 0.93), 60, 33, blue, 8, 0.85);
}
function cross([b, g, d], t2) {
  const red = ["#970538", "#ff185c", "#ff9f51", white];
  for (let j = 0; j < 2; j++) {
    const u = phase(t2, 0.03 + j * 0.21, 0.62 + j * 0.21), a2 = env(u, 0, 0.2, 0.39, 1);
    local(g, 0, 0, j ? 0.77 : -0.77, a2, () => {
      const x = -64 + 128 * ease(u * 2.6);
      for (let k = 0; k < 13; k++) {
        const y = (rnd(k, j) - 0.5) * 25;
        path(
          g,
          [
            [x - 110 * rnd(k, 5), y],
            [x, y * 0.32]
          ],
          red[k % 3],
          rnd(k, 7) * 2,
          0.7
        );
      }
      streak(g, min(0, x), 0, 0, min(68, x + 64), 10 * (1 - u * u), red);
      star(g, x, 0, 13, "#ff3341", 0.5);
    });
  }
  const a = env(t2, 0.23, 0.31, 0.39, 0.8);
  halo(b, 0, 0, 52, "#ec002d", a);
  for (let i = 0; i < 11; i++) streak(d, 0, 0, i * 2.4, 36 * rnd(i) * a, 2 * a, red);
  ring(b, 0, 0, 50 * ease(phase(t2, 0.31, 0.72)), 44 * ease(phase(t2, 0.31, 0.72)), "#ff435a", 2 * a, a);
  star(d, 0, 0, 26 * a, "#ffce89", 0.12);
  burst(d, 0, 0, phase(t2, 0.29, 0.96), 61, 53, red, 15);
}
function lightning([b, g, d], t2, i) {
  const u = phase(t2, 0.09, 0.27), a = env(t2, 0.04, 0.2, 0.39, 0.76);
  const flicker = i === 8 || i === 12 ? 0.52 : 1;
  const seed = floor(i / 3);
  const pts = [[8, -57]];
  for (let k = 1; k < 10; k++)
    pts.push([sin(k * 2.1 + seed) * 7 + (rnd(k, seed + 18) - 0.5) * 25, -57 + k * 9.2]);
  pts.push([0, 35]);
  const drawBolt = (list2, w) => {
    for (const [sz, c, opacity] of [
      [9, "#6035ff", 0.36],
      [4.8, "#996bff", 0.9],
      [2.45, "#ffed67", 1],
      [1.15, white, 1]
    ])
      path(g, list2, c, w * sz, opacity * a * flicker);
  };
  for (let k = 1; k < 10 * u; k += 2) {
    const branch = [pts[k]], dir = k % 4 === 1 ? 1 : -1;
    for (let n = 1; n < 6; n++)
      branch.push([pts[k][0] + dir * (n * 6 + rnd(n, k) * 9), pts[k][1] + n * 5 + rnd(n, seed) * 10]);
    drawBolt(branch, 0.38);
  }
  drawBolt(pts.slice(0, 1 + Math.ceil(10 * u)), 1.35);
  halo(b, 0, -9, 34, "#6422ff", a, 56);
  halo(b, 0, 33, 46, "#ffc33b", a, 13);
  const h = env(t2, 0.22, 0.27, 0.37, 0.73);
  star(d, 0, 34, h * 27, "#ffd400", 0.02);
  streak(d, 0, 35, 0, 53, 6, gold, h);
  const r = ease(phase(t2, 0.22, 0.89)) * 53;
  ring(b, 0, 35, r, r * 0.22, "#fbb7ff", 2 * (1 - t2), h);
  burst(d, 0, 32, phase(t2, 0.21, 0.96), 61, 45, gold, 8, 0.6);
}
function ice([b, g, d], t2) {
  const f = env(t2, 0.07, 0.21, 0.62, 0.86);
  halo(b, 0, 23, 53, "#008fff", f, 22);
  for (let i = 0; i < 4; i++) ring(b, 0, 36, 45 - i * 5, 13 - i * 1.5, blue[i], 1, f);
  const pillars = [
    [-27, -0.5, 43, 8],
    [28, 0.46, 48, 10],
    [-16, -0.24, 65, 11],
    [14, 0.3, 69, 10],
    [0, 0, 88, 14]
  ];
  pillars.forEach(([x, angle, h, w], j) => {
    const k = ease(phase(t2, 0.04 + j * 0.05, 0.31 + j * 0.05)), s = phase(t2, 0.56 + j * 0.02, 0.8 + j * 0.02);
    local(g, x, 36, angle, 1 - s, () => {
      const len = h * k * (1 - 0.3 * s);
      if (len <= 2) return;
      g.scale(k, k);
      const peak = [0, -len], l = [-w, -len * 0.72], r = [w, -len * 0.66], m = [w * 0.28, -len * 0.54], foot = [0, 3];
      path(g, [l, peak, r, [w * 0.75, -2], foot, [-w * 0.6, -2]], "#2aa6fb");
      path(g, [l, m, foot, [-w * 0.6, -2]], "#2960d9");
      path(g, [m, peak, r, [w * 0.75, -2], foot], "#5edfff");
      path(g, [peak, l, m], "#c0fcff");
      path(g, [r, m, peak], white);
      path(g, [m, [w * 0.75, -2], foot], "#2396ff");
      path(g, [l, peak, r, [w * 0.75, -2]], white, 1.2);
      path(g, [l, m, foot], "#bbfaff", 1);
      if (t2 > 0.48)
        path(g, [l, [4, -len * 0.48], [-4, -len * 0.35], [w * 0.72, -len * 0.26]], white, 1.2);
      star(g, 0, -len, 4 + 3 * sin(j + 25 * t2), "#c4fcff");
    });
  });
  const u = phase(t2, 0.54, 0.98);
  for (let i = 0; i < 49; i++) {
    const x = (rnd(i) - 0.5) * (42 + 69 * ease(u)), y = 22 - rnd(i, 2) * 56 - 36 * u + 57 * u * u;
    if (i < 20 && t2 < 0.6) star(d, x, y, 5 * rnd(i, 7) * f, "#7effff", 0.2 + t2);
    if (u > 0)
      facet(
        d,
        x,
        y,
        (1 + 3 * rnd(i)) * (1 - u),
        8 * (1 - u),
        u * 8 + i,
        "#98faff",
        "#3661e5",
        1 - u * u
      );
  }
}
function noise(x, y) {
  const i = floor(x), j = floor(y), a = x - i, b = y - j;
  return mix(mix(rnd(i, j), rnd(i + 1, j), a), mix(rnd(i, j + 1), rnd(i + 1, j + 1), a), b);
}
function fire([b, g, d], t2) {
  const a = env(t2, 0, 0.17, 0.5, 0.98), height = 86 * ease(phase(t2, 0, 0.47)), y0 = 44 - 52 * phase(t2, 0.65, 1);
  halo(b, 0, -1, 52, "#ff3406", a * 0.7, 58);
  const pal = ["#ba183b", "#ff3810", "#ff7210", "#ffb41b", "#fff65f", "#fffcd9"];
  const pixels = g.createImageData(128, 128);
  const colors = pal.map((c) => parseInt(c.slice(1), 16));
  for (let y = 0; y < 128; y++)
    for (let x = 0; x < 128; x++) {
      const z = (y0 + 64 - y) / max(1, height), r = x - 64;
      if (z < -0.08 || z > 1.2) continue;
      const nx = (r + sin(z * 10 - t2 * 20) * z * 11) / 10, ny = z * 4 - t2 * 8;
      const heat = 1.3 - z * 0.78 - abs(nx) * (0.35 + 0.08 * z) - pow(abs(r) / 39, 4) * 0.75 + (noise(nx * 0.72, ny) - 0.5) * 1.09 + (noise(nx * 2, ny * 2) - 0.5) * 0.42 + (noise(nx * 4, ny * 5) - 0.5) * 0.22;
      if (heat < 0.08) continue;
      const offset = (x + y * 128) * 4, c = colors[min(5, floor(heat * 5.3))];
      pixels.data[offset] = c >> 16;
      pixels.data[offset + 1] = c >> 8 & 255;
      pixels.data[offset + 2] = c & 255;
      pixels.data[offset + 3] = 255 * a * clamp((1.2 - z) * 6) * clamp((z + 0.08 - abs(r) * 3e-3) * 12) * clamp(heat * 5);
    }
  g.putImageData(pixels, 0, 0);
  halo(d, 0, y0 - 3, 46, "#ff9a16", a, 10);
  for (let i = 0; i < 63; i++) {
    const u = (t2 * 1.58 + rnd(i)) % 1, x = sin(i * 7 + u * 3) * (0.3 + rnd(i, 2)) * (18 + u * 25);
    streak(
      d,
      x,
      42 - 99 * u,
      -1.5 + 0.25 * sin(i),
      rnd(i) * 5 + 1,
      rnd(i, 3) * 1.4 + 0.55,
      gold,
      a * sin(u * PI)
    );
  }
}
function water([b, g, d], t2) {
  const u = phase(t2, 0.06, 0.89), v = sin(PI * u) ** 0.8, f = env(t2, 0, 0.12, 0.71, 0.99);
  for (let i = 0; i < 4; i++) {
    const r = phase(t2, i * 0.1, 0.81 + i * 0.06) * 56;
    ring(b, 0, 27, r, r * 0.32, blue[i], 1.5, f * (1 - r / 58));
  }
  halo(b, 0, 18, 54, "#028dff", f, 33);
  for (let j = 0; j < 2; j++) {
    const edge = [], bottom = [];
    for (let k = 0; k <= 70; k++) {
      const a = PI * (j + k / 70), r = 14 + 34 * ease(u);
      const h = (25 + 22 * pow(0.5 + 0.5 * cos(7 * a + 0.8), 4) + sin(3 * a) * 7) * v;
      edge.push([cos(a) * r, 25 + sin(a) * r * 0.29 - h]);
      bottom.push([cos(a) * r * 0.71, 28 + sin(a) * r * 0.21]);
    }
    path(g, edge.concat(bottom.reverse()), j ? "#156ada" : "#2fcfff", 0, f * 0.85);
    path(g, edge, "#0dafff", 6, f);
    path(g, edge, "#77faff", 3.1, f);
    path(g, edge, white, 1, f);
    for (let k = 1; k < 69; k += 4) path(g, [edge[k], bottom[70 - k]], "#a2faff", 1, 0.48 * f);
  }
  for (let i = 0; i < 43; i++) {
    const w = phase(t2, 0.04 + rnd(i, 9) * 0.25, 0.78 + rnd(i, 11) * 0.21);
    const x = (rnd(i) - 0.5) * (26 + 86 * ease(w)), y = 26 - (28 + 54 * rnd(i, 8)) * 4 * w * (1 - w);
    const r = (1.1 + 2.7 * rnd(i, 1)) * sin(w * PI);
    local(d, x, y, -0.1 + x * 0.02, 1, () => {
      orb(d, 0, 0, r, "#1182ff", 1, r * 1.5);
      orb(d, 0, -r * 0.3, 0.73 * r, "#54f3ff", 1, r);
      orb(d, -0.15 * r, -r * 0.7, r * 0.48, white);
    });
  }
}
function wind([b, g, d], t2) {
  const f = env(t2, 0, 0.23, 0.68, 0.985);
  halo(b, 0, -4, 42, "#18b893", f * 0.54, 54);
  for (let j = 0; j < 10; j++) {
    const edge = [], lower = [];
    for (let k = 0; k <= 42; k++) {
      const n = k / 42, v = (j + n * 1.45) / 11.5, ang = 18 * t2 + v * 23 + j * 0.38;
      const r = (8 + 42 * v) * (0.55 + 0.45 * f), x = sin(7 * v - 8 * t2) * 7 + r * cos(ang), y = 42 - 82 * v + sin(ang) * r * 0.31;
      edge.push([x, y]);
      lower.push([x, y + (3 + j * 0.42) * sin(n * PI)]);
    }
    path(g, edge.concat(lower.reverse()), j % 2 ? "#3bdec9" : "#94fa81", 0, 0.8 * f);
    path(g, edge, j % 2 ? white : "#c1ffae", 1.3, f);
  }
  for (let i = 0; i < 36; i++) {
    const u = (rnd(i) + 1.12 * t2) % 1, ang = i + u * 13, x = (18 + u * 38) * cos(ang), y = 50 - u * 92 + 8 * sin(ang);
    local(d, x, y, ang + 1, f * sin(u * PI), () => {
      const h = 2 + 4 * rnd(i, 2);
      path(
        d,
        [
          [-h, 0],
          [0, -h * 0.52],
          [h, 0],
          [0, h * 0.35]
        ],
        i % 3 ? "#7fee3b" : "#f8e85b"
      );
      path(
        d,
        [
          [-h, 0],
          [0, -h * 0.52],
          [h, 0]
        ],
        "#e3ffd1"
      );
    });
  }
}
function meteor([b, g, d, blast], t2, i, assets) {
  const u = phase(t2, 0, 0.5), a = env(t2, 0, 0.09, 0.46, 0.54);
  const point2 = (p2) => [-36 + 48 * p2, -36 + 63 * p2 * p2];
  const [x, y] = point2(u);
  for (let k = 28; k >= 0; k--) {
    const v = k / 28, [xx, yy] = point2(max(0, u - v * 0.55));
    const r2 = 18 * (1 - v * 0.86), dx = sin(k + 18 * t2) * r2 * 0.6;
    halo(b, xx, yy, r2 * 1.8, "#ff3300", a * 0.52);
    orb(b, xx + dx, yy, r2, gold[floor(2.4 * (1 - v))], a * (1 - v * 0.72));
    if (k % 2 === 0) streak(d, xx + sin(k) * 23, yy + cos(k) * 17, 0.97, 7, 1.8, gold, a);
  }
  prop(g, assets.icons, 2, x, y, 47, t2 * 6.3, a);
  const j = i - 10;
  if (j >= 0 && j < 15) {
    local(blast, 7, 14, 0, env(t2, 0.4, 0.48, 0.82, 1), () => {
      blast.imageSmoothingEnabled = false;
      blast.drawImage(assets.burst, j % 5 * 128, floor(j / 5) * 128, 128, 128, -50, -50, 100, 100);
    });
  }
  burst(d, 7, 26, phase(t2, 0.46, 1), 57, 47, gold, 9, 0.71);
  const r = phase(t2, 0.44, 0.82) * 55;
  ring(d, 6, 32, r, r * 0.26, "#ffce66", 2, 1 - r / 55);
}
function seal(g, x, y, r, tilt, a, color2, alpha, points2 = 6) {
  local(g, x, y, 0, alpha, () => {
    g.scale(1, tilt);
    g.rotate(a);
    const pos = (k, m) => [cos(k) * m, sin(k) * m];
    for (const s of [1, 0.94, 0.75]) ring(g, 0, 0, r * s, r * s, color2, 1.2);
    for (let j = 0; j < points2 * 4; j++) {
      local(g, ...pos(j * PI / (points2 * 2), r * 0.845), j * PI / (points2 * 2), 1, () => {
        if (j % 2)
          path(
            g,
            [
              [-2, -2],
              [2, 0],
              [-2, 2]
            ],
            color2,
            1.2
          );
        else {
          path(
            g,
            [
              [-3, 0],
              [3, 0]
            ],
            white,
            1.6
          );
          path(
            g,
            [
              [0, -2],
              [0, 2]
            ],
            color2,
            1
          );
        }
      });
    }
    for (let n = 0; n < points2; n++) {
      const angle = tau * n / points2;
      path(g, [pos(angle, 0.73 * r), pos(angle + tau * 2 / points2, 0.73 * r)], color2, 1.15);
      orb(g, ...pos(angle, 0.74 * r), 1.9, white);
    }
  });
}
function heal([b, g, d], t2) {
  const f = env(t2, 0, 0.22, 0.67, 1);
  seal(b, 0, 33, 43, 0.31, 2 * t2, "#6fffaa", f);
  halo(b, 0, 8, 35, "#00e77d", f, 49);
  for (let j = 0; j < 14; j++) {
    const x = cos(j * 2.3) * 31, h = (20 + 67 * rnd(j)) * f;
    streak(b, x, 33 - h / 2, PI / 2, h / 2, 1.4, mint, f * (0.5 + 0.5 * sin(j + t2 * 10)));
  }
  for (let k = 0; k < 2; k++) {
    const edge = [], inside = [];
    for (let i = 0; i <= 60; i++) {
      const s = i / 60, y = 35 - 79 * s, q = k * PI + s * 6 + 8 * t2, r = 31 + 6 * sin(4 * s);
      edge.push([r * sin(q), y + cos(q) * 6]);
      inside.push([(r - 4) * sin(q), y + cos(q) * 6 + 4 * sin(s * PI)]);
    }
    path(g, edge.concat(inside.reverse()), k ? "#4fffc8" : "#a4fa40", 0, 0.75 * f);
    path(g, edge, "#ddffbe", 1.2, f);
  }
  for (let i = 0; i < 19; i++) {
    const u = (t2 * 1.2 + rnd(i, 3)) % 1, x = 42 * sin(7 * i + u * 0.9), y = 40 - 87 * u;
    star(d, x, y, 6 * sin(u * PI) * f, "#d0ff65", 0.12);
  }
  for (let i = 0; i < 5; i++) {
    const u = phase(t2, 0.04 + i * 0.087, 0.72 + i * 0.067), x = [0, 23, -24, 11, -10][i], y = 27 - 64 * u;
    local(d, x, y, 0, sin(PI * u), () => {
      const r = (i ? 6.2 : 12) * sin(PI * u) ** 0.48;
      halo(d, 0, 0, r * 2.4, "#26ef8a");
      for (const [w, c] of [
        [r + 1.3, "#07d471"],
        [r, "#a6ff99"],
        [r * 0.78, white]
      ]) {
        d.fillStyle = c;
        d.fillRect(-w / 3, -w, 2 * w / 3, w * 2);
        d.fillRect(-w, -w / 3, w * 2, w * 2 / 3);
      }
    });
  }
}
function shield([b, g, d], t2) {
  const f = env(t2, 0, 0.23, 0.74, 1), r = (0.32 + 0.68 * ease(t2 * 4)) * 46;
  halo(b, 0, 1, 60, "#0879fe", 0.66 * f);
  orb(b, 0, 0, r, "#153586", 0.4 * f);
  const strike = phase(t2, 0.33, 0.88);
  for (let y = -3; y <= 3; y++)
    for (let x = -3; x <= 3; x++) {
      const xx = x * 16 + y % 2 * 8, yy = y * 13.87, h = Math.hypot(xx, yy);
      if (h > 52) continue;
      const verts = [];
      for (let n = 0; n <= 6; n++) {
        const a2 = tau * n / 6 + PI / 6, x0 = xx + cos(a2) * 9.25, y0 = yy + sin(a2) * 9.25;
        const dist = Math.max(1e-4, Math.hypot(x0, y0));
        const scale = r * sin(dist / 42) / dist;
        verts.push([x0 * scale, y0 * scale]);
      }
      const wave = clamp(1 - abs(Math.hypot(xx + 16, yy + 14) - strike * 90) / 16);
      const m = env(t2, h / 400, 0.13 + h / 400, 0.72 + h / 370, 0.86 + h / 400);
      path(g, verts, wave > 0.45 ? "#adffff" : "#267aff", 0, m * (0.17 + wave * 0.68));
      path(g, verts, "#4feaff", 1 + 1.5 * wave, m * 0.84);
    }
  for (const [s, color2, w] of [
    [1.02, "#416bff", 3],
    [1, "#a0fbff", 2],
    [0.95, "#46dcff", 1]
  ]) {
    ring(g, 0, 0, r * s, r * s, color2, w, f);
  }
  ring(d, 0, 0, r - 3, r - 3, white, 2.2, f, 3.54 + t2, 4.42 + t2);
  const a = env(t2, 0.25, 0.36, 0.4, 0.62);
  streak(d, -32, -32, 0.79, 34, 5, blue, a);
  star(d, -15, -13, 22 * a, "#aaeaff", 0.3);
  burst(d, -15, -13, phase(t2, 0.34, 0.85), 42, 25, blue, 5);
}
function poison([b, g, d], t2, i, assets) {
  const f = env(t2, 0, 0.2, 0.64, 1);
  for (let k = 0; k < 26; k++) {
    const u2 = (rnd(k) + t2 * 0.87) % 1, x = sin(u2 * 6 + k * 13) * (12 + 29 * rnd(k, 2)), y2 = 32 - 67 * u2;
    const r = (9 + 11 * rnd(k, 3)) * sin(u2 * PI);
    halo(b, x, y2, r * 1.6, k % 2 ? "#aa25ff" : "#52078d", f * 0.85);
  }
  const u = phase(t2, 0.08, 0.85);
  const y = 26 - 38 * ease(u * 2.3) + 4 * sin(t2 * 10);
  prop(
    g,
    assets.icons,
    1,
    0,
    y,
    71 * (0.5 + 0.5 * ease(u * 3)),
    0.06 * sin(8 * t2),
    env(t2, 0.06, 0.26, 0.64, 0.87)
  );
  for (let k = 0; k < 21; k++) {
    const s = (t2 * 1.36 + rnd(k, 9)) % 1, x = (k % 2 ? 1 : -1) * (23 + 23 * rnd(k) + sin(k * 16 + s * 3) * 6), yy = 43 - 91 * s;
    const r = (2 + 6 * rnd(k, 11)) * sin(s * PI) ** 0.4;
    const c = k % 3 ? "#b160ff" : "#9dff38";
    orb(d, x, yy, r, c, 0.24 * f);
    ring(d, x, yy, r, r, c, 1.1, f);
    orb(d, x - r * 0.32, yy - r * 0.42, r * 0.22, white, f);
  }
  ring(b, 0, 33, 35, 8, "#73fa3e", 1.2, f);
  for (let k = 0; k < 9; k++)
    orb(d, cos(k * 7) * 28, 32 + sin(k) * 5, (1 + sin(k + t2 * 20)) * 2, "#b4ff44", f);
}
function rebirth([b, g, d], t2, i, assets) {
  const a = env(t2, 0.03, 0.22, 0.68, 1), h = phase(t2, 0.36, 0.9);
  halo(b, 0, 14, 39, "#ffbf2a", a, 52);
  for (let j = 0; j < 17; j++) {
    const x2 = (rnd(j, 5) - 0.5) * 85, y2 = 28 - (20 + 54 * rnd(j, 4)) * h;
    streak(b, x2, y2, PI / 2, 30 * a, rnd(j) * 3, gold, a * 0.74);
  }
  for (let k = 0; k < 3; k++) {
    const u = phase(t2, 0.21 + k * 0.08, 0.76 + k * 0.08);
    ring(b, 0, 37 - 21 * u, 45 * ease(u), 9 * ease(u), "#ffe78a", 1.6, sin(u * PI));
  }
  for (let j of [-1, 1]) {
    for (let n = 0; n < 7; n++) {
      const u = phase(t2, 0.31 + n * 0.021, 0.69 + n * 0.023), ang = (0.32 + 0.117 * n) * u;
      const x2 = j * (9 + (1 - n * 0.095) * 31 * ease(u)), y2 = 20 - (36 - n * 5) * ease(u) - 11 * sin(ang);
      local(g, x2, y2, 0, sin(PI * u) * 0.86, () => {
        g.scale(j, 1);
        prop(g, assets.icons, 3, 0, 0, 39 - n * 2, 0.18 * n - 0.51, 1);
      });
    }
  }
  const x = -11 * sin(7 * t2), y = -44 + 79 * phase(t2, 0, 0.55) - 62 * ease(phase(t2, 0.56, 1));
  prop(d, assets.icons, 3, x, y, 48 + 9 * cos(6 * t2), -0.5 + 0.64 * sin(11 * t2), a);
  star(d, 0, 24, 27 * env(t2, 0.43, 0.54, 0.59, 0.76), "#fffcb9");
  for (let k = 0; k < 28; k++) {
    const u = (rnd(k, 5) + t2) % 1;
    star(
      d,
      sin(k * 21 + u * 2) * 44,
      45 - u * 95,
      (3 + rnd(k, 6) * 4) * sin(PI * u) * a,
      "#fff5a3",
      0.05
    );
  }
}
function sword([b, g, d], t2, i, assets) {
  const f = env(t2, 0.01, 0.15, 0.76, 0.99), descent = phase(t2, 0.2, 0.42) ** 2;
  const y = -18 + 19 * descent;
  halo(b, 0, -5, 43, "#ffaf13", f, 57);
  seal(b, 0, 40, 48, 0.28, t2 * 2, "#ffd644", env(t2, 0.23, 0.42, 0.74, 0.98));
  for (let j = 0; j < 9; j++) {
    const x = 24 * sin(j * 4), h = env(t2, 0.18 + rnd(j) * 0.18, 0.47, 0.51 + rnd(j) * 0.1, 0.91);
    streak(b, x, -3, PI / 2, 53, 1.8, gold, h * 0.85);
  }
  prop(g, assets.icons, 0, 0, y, 78 + 7 * descent, 0, f);
  star(d, 0, y - 15, 9 + 3 * sin(20 * t2), "#5be9ff", 0.4, f);
  const hit2 = env(t2, 0.37, 0.43, 0.49, 0.74);
  star(d, 0, 37, 28 * hit2, "#ffdf33", 0.2);
  streak(d, 0, 39, 0, 57, 8, gold, hit2);
  for (let k = 0; k < 44; k++) {
    const u = phase(t2, 0.39, 0.77 + 0.21 * rnd(k)), x = (rnd(k, 2) - 0.5) * 110 * ease(u), yy = 39 - 4 * u * (1 - u) * rnd(k, 9) * 80;
    streak(d, x, yy, 1.58 + x / 110, 7 * (1 - u), 1.6, gold, sin(PI * u));
  }
}
function blossom([b, g, d], t2) {
  const f = env(t2, 0, 0.21, 0.64, 1);
  halo(b, 0, 0, 49, "#fc4998", 0.55 * f);
  for (let k = 0; k < 3; k++)
    local(b, 0, 0, -0.56 + k * 0.24, f, () => {
      const a = k * 2 + t2 * 5;
      ring(b, 0, 0, 52 - k * 4, 24 + k * 6, "#fe5f9d", 2, 0.8, a, a + PI * 1.4);
      ring(b, 0, 0, 54 - k * 4, 26 + k * 6, "#ffd7ef", 1, 0.96, a, a + PI * 0.95);
    });
  function petal(c, x, y, r, a, color2, opacity = 1, fold = 1) {
    local(c, x, y, a, opacity, () => {
      c.scale(r * fold, r);
      path(
        c,
        [
          [0, 0],
          [-0.4, -0.45],
          [-0.37, -0.86],
          [-0.16, -1],
          [0, -0.83],
          [0.18, -1],
          [0.39, -0.8],
          [0.38, -0.48]
        ],
        color2
      );
      path(
        c,
        [
          [0, 0],
          [0.06, -0.68],
          [0.18, -1],
          [0.39, -0.8],
          [0.38, -0.48]
        ],
        "#ffcde5",
        0,
        0.9
      );
      path(
        c,
        [
          [0, 0],
          [-0.25, -0.37],
          [0, -0.68],
          [0.06, -0.34]
        ],
        "#fff6cd",
        0,
        0.82
      );
    });
  }
  const s = env(t2, 0.13, 0.35, 0.52, 0.75);
  for (let i = 0; i < 5; i++) petal(g, 0, 0, (21 + 11 * s) * s, t2 * 2 + i * tau / 5, "#ff79ae", s);
  for (let i = 0; i < 40; i++) {
    const v = phase(t2, 0.28 + 0.14 * rnd(i), 0.83 + 0.17 * rnd(i)), a = i * 2.4 + v * 2 + 3 * t2;
    const dist = 52 * (1 - ease(t2 * 3.1)) + 14 + 37 * ease(v);
    const x = cos(a) * dist, y = sin(a) * dist * 0.84 - x * 0.28;
    const alpha = env(t2, 0, 0.19, 0.75, 0.995);
    petal(i % 3 ? b : d, x, y, 5 + 9 * rnd(i, 6), a + 9 * t2, "#ff5494", alpha, sin(11 * t2 + i));
    if (i % 3 === 0) star(d, x, y, 4 * alpha, "#fcbbf3", a);
  }
  star(d, 0, 0, 13 * s, "#fff6ba", t2);
}
function gate([b, g, d], t2) {
  const a = env(t2, 0.01, 0.25, 0.78, 1), r = 54 * ease(phase(t2, 0, 0.32)) * (1 - phase(t2, 0.77, 1) ** 2);
  halo(b, 0, 0, 57, "#039cad", a * 0.51);
  orb(b, 0, 0, r * 0.72, "#052650", a * 0.81);
  seal(g, 0, 0, r, 1, t2 * 1.33, "#4bfffa", a);
  seal(g, 0, 0, r * 0.68, 1, -2.1 * t2, "#ffc755", a, 8);
  for (let k = 0; k < 8; k++) {
    const h = t2 * 1.33 + k * PI / 4, x = cos(h) * r * 0.93, y = sin(h) * r * 0.93;
    facet(d, x, y, 3, 6, h + PI / 2, "#fff685", "#ff801e", a);
  }
  for (let k = 0; k < 40; k++) {
    const u = (t2 * 1.5 + rnd(k)) % 1, v = k * 11.74 + 4 * t2 + u;
    const r0 = 33 * (1 - u);
    orb(b, r0 * cos(v), r0 * sin(v), 0.7 + 0.9 * rnd(k, 9), "#a7fbff", sin(u * PI) * a);
  }
  const q = env(t2, 0.13, 0.39, 0.64, 0.93);
  halo(d, 0, 0, 17 * q, "#68fff6", q, 49);
  streak(d, 0, 0, PI / 2, 58 * q, 4, blue, q);
  star(d, 0, 0, 19 * q, "#b6ffff", t2 * PI);
}
function voidStar([b, g, d], t2) {
  const f = env(t2, 0, 0.25, 0.68, 1), size = 15 * f;
  halo(b, 0, 0, 58, "#6320d9", f * 0.8);
  for (let n = 0; n < 63; n++) {
    const u = (t2 * 1.5 + rnd(n)) % 1, r = 55 - 43 * u, a = n * 2 + 2 * t2 + u ** 3 * 3;
    const pts = [];
    for (let i = 0; i < 8; i++) {
      const az = a - 0.05 * i * u, r0 = r + i * 0.5;
      pts.push([r0 * cos(az), r0 * sin(az) * 0.89]);
    }
    path(b, pts, violet[n % 4], 0.4 + 0.86 * rnd(n, 8), sin(u * PI) * f);
  }
  for (let j = 0; j < 9; j++) {
    const a = 9 * t2 + j * 2.4, r = size * (1 + j * 0.075);
    ring(b, 0, 0, r, r, violet[j % 4], 1.6, f, a, a + 4.2);
  }
  halo(g, 0, 0, 30 * f, "#fa79ff", f);
  orb(g, 0, 0, size, "#080015");
  ring(g, 0, 0, size, size, "#ffd1ff", 1.6, f);
  local(d, 0, 0, -0.38 + 0.16 * sin(6 * t2), f, () => {
    for (let k = 0; k < 14; k++) {
      const r = (26 + 1.98 * k) * f, a = (t2 * (6 - k * 0.2) + k * 2.4) % tau;
      ring(d, 0, 0, r, r * 0.26, violet[k % 4], 1.3, 0.8, a, a + 1.95);
      ring(d, 0, 0, r, r * 0.26, k % 2 ? "#c055ff" : "#ff92ce", 1.5, 0.42, 0, PI);
    }
    star(d, 39 * f, 0, 9 * f, "#ff9fe0", t2);
  });
  const last = env(t2, 0.75, 0.86, 0.88, 1);
  streak(d, 0, 0, 0, 55 * last, 4, violet, last);
  star(d, 0, 0, 18 * last, "#ffefff", 0.15);
}
var spells = [
  ["moon", "蒼月斬", "青い残光", "三日月の刃", "斬撃の火花", crescent, 8],
  ["cross", "紅蓮十字", "衝撃波", "二連斬り", "交差の閃光", cross, 9],
  ["bolt", "天雷", "地面の反射", "枝分かれする雷", "着弾の火花", lightning, 7],
  ["ice", "氷晶破", "氷の波紋", "氷の柱", "砕けた結晶", ice, 13],
  ["fire", "火柱", "熱気", "炎の流れ", "火の粉", fire, 11],
  ["water", "水の王冠", "水面の波紋", "水の壁", "水滴", water, 10],
  ["wind", "木枯らし", "風の光", "つむじ風", "舞い上がる葉", wind, 9],
  ["meteor", "隕石落下", "炎の尾", "隕石", "火花と衝撃波", meteor, 9],
  ["heal", "治癒", "光の泉", "光の螺旋", "回復の光", heal, 12],
  ["guard", "魔法障壁", "防壁の光", "六角形の結界", "着弾の光", shield, 9],
  ["poison", "猛毒", "毒霧", "魔物の髑髏", "毒の泡", poison, 10],
  ["rise", "蘇生", "光の柱", "両翼", "天使の羽根", rebirth, 13],
  ["sword", "聖剣降臨", "召喚陣", "聖剣", "地面の火花", sword, 11],
  ["sakura", "桜吹雪", "花の渦", "桜の花", "散る花びら", blossom, 10],
  ["gate", "星の門", "星の渦", "二重魔法陣", "星の光", gate, 12],
  ["void", "重力崩壊", "吸い込まれる星", "重力の核", "光の円盤", voidStar, 12]
].map(([id, name, back, core, front, draw2, peak]) => ({
  id,
  name,
  names: id === "meteor" ? [back, core, front, "着弾の爆発"] : [back, core, front],
  draw: draw2,
  peak
}));
var mask = () => {
  const c = makeCanvas(128, 128), g = c.getContext("2d");
  const ramp2 = g.createLinearGradient(0, 0, 128, 0);
  for (const [stop, alpha] of [
    [0, 0],
    [2, 0],
    [8, 1],
    [120, 1],
    [126, 0],
    [128, 0]
  ])
    ramp2.addColorStop(stop / 128, "rgba(0,0,0," + alpha + ")");
  g.fillStyle = ramp2;
  g.fillRect(0, 0, 128, 128);
  g.globalCompositeOperation = "destination-in";
  g.translate(128, 0);
  g.rotate(PI / 2);
  g.fillRect(0, 0, 128, 128);
  return c;
};
var border;
function spellFrame(spec, i, assets) {
  border ?? (border = mask());
  const contexts = spec.names.map(() => {
    const g = makeCanvas(128, 128).getContext("2d", { willReadFrequently: true });
    g.translate(64, 64);
    g.lineJoin = "round";
    return g;
  });
  spec.draw(contexts, (i + 0.5) / 24, i, assets);
  return contexts.map((g) => {
    g.globalCompositeOperation = "destination-in";
    g.drawImage(border, -64, -64);
    g.globalCompositeOperation = "source-over";
    g.resetTransform();
    return g.canvas;
  });
}
function spellProject(spec, assets) {
  const layers = spec.names.map((name) => track(name, []));
  for (let i = 0; i < 24; i++)
    spellFrame(spec, i, assets).forEach((c, n) => layers[n].frames.push(frame(c, 50)));
  return { title: spec.name, w: 128, h: 128, cols: 6, loop: true, layers };
}

// node-model.js
var types2 = {
  number: ["数値", "#b7c5dc"],
  vector: ["ベクトル", "#a58bff"],
  color: ["色", "#ffd265"],
  points: ["点群", "#55ddb4"],
  image: ["画像", "#68c7ff"],
  flag: ["真偽", "#ff8daf"],
  list: ["数列", "#ff975c"]
};
var num = (value = 0, min4 = -1e4, max4 = 1e4, step = 0.1) => ({ type: "number", value, min: min4, max: max4, step });
var count = (v, max4 = 2048) => num(v, 1, max4, 1);
var color = (value = "#69edff") => ({ type: "color", value });
var vec = (x = 0, y = 0) => ({ type: "vector", value: [x, y] });
var flag = (value = false) => ({ type: "flag", value });
var choice = (...options) => ({ type: "option", options, value: options[0] });
var points = { type: "points" };
var image = { type: "image" };
var list = { type: "list" };
var node = (name, category, inputs, outputs) => ({ name, category, inputs, outputs });
var P2 = { 点群: "points" };
var I = { 画像: "image" };
var N2 = { 値: "number" };
var categories = {
  入力: "#3b647d",
  計算: "#65558a",
  ジオメトリ: "#28685d",
  描画: "#815331",
  合成: "#874564",
  コード: "#4c5791",
  出力: "#784147"
};
var library = {
  time: node(
    "シーン時間",
    "入力",
    {},
    { 周期: "number", 進行度: "number", 秒: "number", コマ: "number", 角度: "number" }
  ),
  value: node("数値", "入力", { 値: num(1) }, N2),
  color: node("色", "入力", { 色: color("#ff9761") }, { 色: "color" }),
  vector: node("ベクトル", "入力", { X: num(), Y: num() }, { 位置: "vector" }),
  random: node(
    "乱数列",
    "入力",
    { 個数: count(48), 最小: num(), 最大: num(1), 種: num(0, 0, 1e6, 1) },
    { 数列: "list" }
  ),
  math: node(
    "数式",
    "計算",
    {
      演算: choice(
        "乗算",
        "加算",
        "減算",
        "除算",
        "累乗",
        "最小",
        "最大",
        "余り",
        "正弦",
        "余弦",
        "絶対値"
      ),
      A: num(1),
      B: num(2)
    },
    N2
  ),
  wave: node("波形", "計算", { 周期: num(), 周波数: num(2), 振幅: num(6), 中心: num(12), 位相: num() }, N2),
  compare: node(
    "比較",
    "計算",
    { A: num(), 条件: choice("より大きい", "より小さい", "等しい"), B: num(0.5) },
    { 結果: "flag" }
  ),
  choose: node("切り替え", "計算", { 条件: flag(), オン: num(1), オフ: num(0) }, N2),
  mix: node(
    "色の補間",
    "計算",
    { 始点: color("#2cefff"), 終点: color("#fd51bd"), 割合: num(0.5, 0, 1, 0.01) },
    { 色: "color" }
  ),
  split: node("ベクトル分離", "計算", { 位置: vec() }, { X: "number", Y: "number", 長さ: "number" }),
  ring: node("円周に配置", "ジオメトリ", { 個数: count(12), 半径: num(42), 角度: num(), 中心: vec() }, P2),
  grid: node("格子", "ジオメトリ", { 列: count(9, 64), 行: count(9, 64), 間隔: vec(11, 11) }, P2),
  line: node("直線", "ジオメトリ", { 始点: vec(-50, 0), 終点: vec(50, 0), 個数: count(20) }, P2),
  scatter: node("点を散布", "ジオメトリ", { 個数: count(72), 半径: num(52), 種: num(0, 0, 1e6, 1) }, P2),
  transform: node(
    "点を変形",
    "ジオメトリ",
    { 点群: points, 移動: vec(), 倍率: num(1, -100, 100, 0.01), 角度: num() },
    P2
  ),
  warp: node("ゆらぎ", "ジオメトリ", { 点群: points, 強さ: num(6), 周波数: num(0.7), 位相: num() }, P2),
  join: node("点群を結合", "ジオメトリ", { 点群A: points, 点群B: points }, P2),
  scale: node("サイズを設定", "ジオメトリ", { 点群: points, 倍率列: list }, P2),
  paint: node(
    "点に図形を配置",
    "描画",
    {
      点群: points,
      色: color(),
      直径: num(9, 0, 4096, 0.5),
      形: choice("星", "円", "菱形", "四角", "十字", "リング"),
      角度: num(),
      発光: num(5, 0, 64, 0.5)
    },
    I
  ),
  path: node(
    "点を結ぶ",
    "描画",
    {
      点群: points,
      色: color("#708cff"),
      太さ: num(1.4, 0.1, 100, 0.1),
      閉じる: flag(true),
      発光: num(4, 0, 64, 0.5)
    },
    I
  ),
  instance: node(
    "点に画像を配置",
    "描画",
    { 点群: points, 原画: image, 幅: num(24, 0, 4096, 1), 角度: num() },
    I
  ),
  plume: node(
    "炎と煙を描画",
    "描画",
    {
      点群: points,
      熱量列: { ...list, fallback: [] },
      半径: num(12, 0, 1024, 0.5),
      炎色: color("#ff510d"),
      煙色: color("#53495c"),
      熱量: num(1, 0, 3, 0.05),
      乱れ: num(1, 0, 2, 0.01),
      濃度: num(1, 0, 1, 0.05)
    },
    I
  ),
  burst: node("爆発シート", "描画", { 進行度: num(0.36, 0, 1, 0.01), 大きさ: num(94, 0, 4096, 1) }, I),
  spell: node(
    "エフェクト素材",
    "描画",
    {
      素材: choice(...spells.map((s) => s.name)),
      自動再生: flag(true),
      進行度: num(0.4, 0, 1, 0.01),
      大きさ: num(128, 1, 4096, 1)
    },
    { 画像: "image", 背面: "image", 本体: "image", 前面: "image" }
  ),
  blend: node(
    "画像を合成",
    "合成",
    {
      背景: image,
      前景: image,
      方法: choice("加算", "通常", "スクリーン", "乗算", "マスク"),
      不透明度: num(1, 0, 1, 0.01)
    },
    I
  ),
  move: node(
    "画像を変形",
    "合成",
    {
      画像: image,
      移動: vec(),
      倍率: num(1, -100, 100, 0.01),
      角度: num(),
      不透明度: num(1, 0, 1, 0.01)
    },
    I
  ),
  script: node("スクリプト", "コード", {}, I),
  output: node("エフェクト出力", "出力", { 画像: image }, {})
};
var outputCalls = {
  outNumber: "number",
  outPoint: "points",
  outVector: "vector",
  outColor: "color",
  outImage: "image",
  outFlag: "flag",
  outList: "list"
};
var inputCalls = {
  inNumber: "number",
  inColor: "color",
  inX: "vector",
  inY: "vector",
  inFlag: "flag",
  pointCount: "points",
  pointX: "points",
  pointY: "points",
  pointSize: "points",
  inImage: "image",
  listSize: "list",
  listValue: "list",
  param: "number",
  picker: "color"
};
var inputsByType = { number: num(), color: color(), flag: flag(), vector: vec(), points, image, list };
var defaultScript = `// 点群、色、数値を別々の端子に出す
void draw() {
  clear();
  float r = inNumber("半径");
  for (int i=0; i<10; i++) {
    float a = TWO_PI*(phase+i/10);
    outPoint("軌道", r*cos(a), r*sin(a));
  }
  outColor("光", #56EFFF);
  outNumber("大きさ", 7+3*sin(TWO_PI*phase));
}`;
function scriptPorts(code) {
  const inputs = /* @__PURE__ */ Object.create(null), outputs = Object.assign(/* @__PURE__ */ Object.create(null), I);
  const tokens = tokenize(code);
  for (let i = 0; i < tokens.length - 2; i++) {
    const { value: fn2, line: line2 } = tokens[i];
    const out2 = Object.hasOwn(outputCalls, fn2);
    if (!out2 && !Object.hasOwn(inputCalls, fn2) || tokens[i + 1].value !== "(") continue;
    const word = tokens[i + 2].value;
    if (!/^("[^"\\]{1,24}"|'[^'\\]{1,24}')$/.test(word)) {
      if (fn2 === "param" || fn2 === "picker") continue;
      throw Error(line2 + " 行目　端子名は引用符で囲んだ1〜24文字にしてください");
    }
    const key = word.slice(1, -1);
    if (!key.trim() || ["__proto__", "constructor", "prototype"].includes(key) || out2 && key === "画像")
      throw Error(line2 + " 行目　別の端子名を使ってください");
    const type = (out2 ? outputCalls : inputCalls)[fn2];
    if (out2) {
      if (outputs[key] && outputs[key] !== type) throw Error(key + " の出力型が重複しています");
      outputs[key] = type;
    } else {
      if (inputs[key] && inputs[key].type !== type) throw Error(key + " の入力型が重複しています");
      if (inputs[key]) continue;
      let info = inputsByType[type];
      if (fn2 === "param" || fn2 === "picker") {
        const values = [];
        let k = i + 3;
        while (tokens[k]?.value === ",") {
          k++;
          let v = tokens[k++]?.value;
          if (v === "-") v = "-" + tokens[k++]?.value;
          values.push(v);
        }
        if (tokens[k]?.value !== ")") continue;
        if (fn2 === "picker") {
          const hex = values[0]?.replace(/["']/g, "");
          if (!/^#[a-f\d]{6}$/i.test(hex)) continue;
          info = color(hex);
        } else {
          const [v, lo, hi, step = 1] = values.map(Number);
          if (![v, lo, hi, step].every(Number.isFinite) || lo >= hi || step <= 0) continue;
          info = num(v, lo, hi, step);
        }
      }
      inputs[key] = info;
    }
  }
  if (Object.keys(inputs).length > 24 || Object.keys(outputs).length > 24)
    throw Error("入出力は各24端子までです");
  return { ...library.script, inputs, outputs };
}
var schema = (n) => n.kind === "script" ? scriptPorts(n.code) : library[n.kind];
function makeNode(id, kind, x, y, values = {}, code = defaultScript) {
  const n = { id, kind, x, y, values: {} };
  if (kind === "script") n.code = code;
  for (const [k, s] of Object.entries(schema(n).inputs)) {
    if (s.value !== void 0) n.values[k] = Object.hasOwn(values, k) ? values[k] : s.value;
  }
  if (kind === "script" && code === defaultScript && !Object.hasOwn(values, "半径")) n.values.半径 = 40;
  return n;
}
function validateValue(s, v) {
  switch (s.type) {
    case "option":
      return s.options.includes(v);
    case "number":
      return Number.isFinite(v) && v >= s.min && v <= s.max;
    case "color":
      return typeof v === "string" && /^#[0-9a-f]{6}$/i.test(v);
    case "vector":
      return Array.isArray(v) && v.length === 2 && v.every(Number.isFinite);
    case "flag":
      return typeof v === "boolean";
    default:
      return false;
  }
}
function plan(graph) {
  const nodes = new Map(graph.nodes.map((n) => [n.id, n]));
  const specs = new Map(graph.nodes.map((n) => [n.id, schema(n)]));
  const links = new Map(graph.nodes.map((n) => [n.id, /* @__PURE__ */ new Map()]));
  for (const link of graph.links) {
    if (!Array.isArray(link) || link.length !== 4) throw Error("接続データが不正です");
    const [a, from, b, to] = link, source2 = specs.get(a)?.outputs, inputs = specs.get(b)?.inputs;
    if (!source2 || !inputs || typeof from !== "string" || typeof to !== "string" || !Object.hasOwn(source2, from) || !Object.hasOwn(inputs, to))
      throw Error("接続先の端子が見つかりません");
    const kind = source2[from], expected = inputs[to].type;
    if (kind !== expected)
      throw Error(types2[kind][0] + " → " + (types2[expected]?.[0] || "設定") + " は接続できません");
    if (links.get(b).has(to)) throw Error("入力は1本ずつ接続してください");
    links.get(b).set(to, [a, from]);
  }
  const order = [], seen = /* @__PURE__ */ new Set(), stack = /* @__PURE__ */ new Set();
  function visit(id) {
    if (stack.has(id)) throw Error("循環する接続はできません");
    if (seen.has(id)) return;
    stack.add(id);
    for (const [a] of links.get(id).values()) visit(a);
    stack.delete(id);
    seen.add(id);
    order.push(nodes.get(id));
  }
  const sinks = graph.nodes.filter((n) => n.kind === "output");
  if (sinks.length !== 1) throw Error("エフェクト出力は1つ必要です");
  visit(sinks[0].id);
  const active = order.slice();
  for (const n of graph.nodes) visit(n.id);
  return { active, links, specs };
}
function validateGraph(g) {
  if (!g || g.version !== 1 || typeof g.name !== "string" || g.name.length > 64 || ![g.w, g.h, g.count, g.seed].every(Number.isInteger) || !Number.isFinite(g.fps) || g.fps < 1 || g.fps > 120 || g.w < 1 || g.h < 1 || g.w > 1024 || g.h > 1024 || g.count < 1 || g.count > 300 || g.w * g.h * g.count > 16e6 || g.seed < 0 || g.seed > 4294967295)
    throw Error("幅と高さは1〜1024、合計1600万画素、1〜300コマ、1〜120 fpsで指定してください");
  if (!Array.isArray(g.nodes) || g.nodes.length > 100 || !Array.isArray(g.links) || g.links.length > 400)
    throw Error("100ノード、400接続以内で作成してください");
  const ids = /* @__PURE__ */ new Set();
  const nodes = g.nodes.map((n) => {
    if (!n || !Object.hasOwn(library, n.kind) || typeof n.kind !== "string" || !Number.isSafeInteger(n.id) || ids.has(n.id) || ![n.x, n.y].every((x) => Number.isFinite(x) && Math.abs(x) < 1e5) || !n.values || typeof n.values !== "object" || n.kind === "script" && (typeof n.code !== "string" || n.code.length > 5e4))
      throw Error("ノードの形式が不正です");
    ids.add(n.id);
    const clean = makeNode(n.id, n.kind, n.x, n.y, n.values, n.code);
    const { inputs } = schema(clean);
    for (const [key, v] of Object.entries(clean.values)) {
      if (!validateValue(inputs[key], v)) throw Error(key + " の設定を確認してください");
    }
    return clean;
  });
  const graph = {
    version: 1,
    name: g.name,
    w: g.w,
    h: g.h,
    count: g.count,
    fps: g.fps,
    seed: g.seed,
    nodes,
    links: g.links
  };
  plan(graph);
  return graph;
}
function connect(g, link) {
  const links = g.links.filter((l) => l[2] !== link[2] || l[3] !== link[3]);
  links.push(link);
  plan({ ...g, links });
  g.links = links;
}
function editScript(g, id, code, values = null) {
  const index2 = g.nodes.findIndex((n) => n.id === id), old = g.nodes[index2];
  const next = makeNode(id, "script", old.x, old.y, {}, code);
  const before = schema(old), after = schema(next);
  for (const [k, v] of Object.entries(values || old.values)) {
    if (after.inputs[k] && validateValue(after.inputs[k], v)) next.values[k] = v;
  }
  g.nodes[index2] = next;
  g.links = g.links.filter(
    ([a, k, b, p2]) => (a !== id || before.outputs[k] === after.outputs[k]) && (b !== id || before.inputs[p2].type === after.inputs[p2]?.type)
  );
}

// grid.js
function integer(value, name, { positive = false } = {}) {
  if (!Number.isInteger(value) || (positive ? value <= 0 : value < 0)) {
    throw new TypeError(`${name} must be a ${positive ? "positive" : "non-negative"} integer`);
  }
  return value;
}
function sliceImageGrid({
  imageWidth,
  imageHeight,
  tileWidth,
  tileHeight = tileWidth,
  offsetX = 0,
  offsetY = 0,
  margin = 0,
  spacingX = 0,
  spacingY = spacingX,
  columns,
  rows
} = {}) {
  integer(imageWidth, "imageWidth", { positive: true });
  integer(imageHeight, "imageHeight", { positive: true });
  integer(tileWidth, "tileWidth", { positive: true });
  integer(tileHeight, "tileHeight", { positive: true });
  for (const [name, value] of Object.entries({ offsetX, offsetY, margin, spacingX, spacingY }))
    integer(value, name);
  const startX = offsetX + margin;
  const startY = offsetY + margin;
  const availableWidth = imageWidth - startX - margin;
  const availableHeight = imageHeight - startY - margin;
  const autoColumns = availableWidth < tileWidth ? 0 : Math.floor((availableWidth + spacingX) / (tileWidth + spacingX));
  const autoRows = availableHeight < tileHeight ? 0 : Math.floor((availableHeight + spacingY) / (tileHeight + spacingY));
  if (columns !== void 0) integer(columns, "columns", { positive: true });
  if (rows !== void 0) integer(rows, "rows", { positive: true });
  const columnCount = columns ?? autoColumns;
  const rowCount = rows ?? autoRows;
  if (columnCount > autoColumns || rowCount > autoRows)
    throw new RangeError("Requested slice grid exceeds image bounds");
  const slices = [];
  for (let row = 0; row < rowCount; row++) {
    for (let column2 = 0; column2 < columnCount; column2++) {
      slices.push({
        index: row * columnCount + column2,
        column: column2,
        row,
        rect: {
          x: startX + column2 * (tileWidth + spacingX),
          y: startY + row * (tileHeight + spacingY),
          w: tileWidth,
          h: tileHeight
        }
      });
    }
  }
  return { columns: columnCount, rows: rowCount, slices };
}
function classifySliceTransparency(slices, { imageWidth, imageHeight, pixels } = {}) {
  integer(imageWidth, "imageWidth", { positive: true });
  integer(imageHeight, "imageHeight", { positive: true });
  if (!Array.isArray(slices)) throw new TypeError("slices must be an array");
  if (!(pixels instanceof Uint8Array || pixels instanceof Uint8ClampedArray) || pixels.length !== imageWidth * imageHeight * 4) {
    throw new TypeError("pixels must contain exactly imageWidth × imageHeight RGBA bytes");
  }
  return slices.map((slice) => {
    const rect = slice.rect;
    integer(rect?.x, "rect.x");
    integer(rect?.y, "rect.y");
    integer(rect?.w, "rect.w", { positive: true });
    integer(rect?.h, "rect.h", { positive: true });
    if (rect.x + rect.w > imageWidth || rect.y + rect.h > imageHeight)
      throw new RangeError("Slice exceeds image bounds");
    let transparent = true;
    for (let y = rect.y; y < rect.y + rect.h && transparent; y++) {
      for (let x = rect.x; x < rect.x + rect.w; x++) {
        if (pixels[(y * imageWidth + x) * 4 + 3] !== 0) {
          transparent = false;
          break;
        }
      }
    }
    return { ...slice, transparent };
  });
}
function detectGrid(width, height, pixels) {
  function gcd(a, b) {
    return b ? gcd(b, a % b) : a;
  }
  const common4 = gcd(width, height);
  const xs = new Uint8Array(width), ys = new Uint8Array(height);
  for (let y = 0, i = 3; y < height; y++)
    for (let x = 0; x < width; x++, i += 4) {
      if (pixels[i] > 12) xs[x] = ys[y] = 1;
    }
  function candidates(axis) {
    const sizes2 = [axis.length];
    for (let count2 = 2; count2 <= Math.min(64, axis.length); count2++) {
      if (axis.length % count2) continue;
      const w = axis.length / count2;
      let ok = true;
      for (let start2 = 0; start2 < axis.length; start2 += w) {
        if (start2 && axis[start2] && axis[start2 - 1] || !axis.subarray(start2, start2 + w).includes(1)) {
          ok = false;
          break;
        }
      }
      if (ok) sizes2.push(w);
    }
    return sizes2;
  }
  const xx = candidates(xs), yy = candidates(ys);
  const square = xx.filter((n) => yy.includes(n)).at(-1);
  if (square && (square < width || square < height)) return [square, square];
  if (xx.length > 1 || yy.length > 1) return [xx.at(-1), yy.at(-1)];
  if (common4 >= 8 && width * height / common4 ** 2 <= 128) return [common4, common4];
  return [width, height];
}

// project.js
var $2 = (id) => document.getElementById(id);
function integer2(n, min4 = 1, max4 = 4096) {
  if (!Number.isInteger(n) || n < min4 || n > max4)
    throw Error(min4 + "〜" + max4 + " の整数で指定してください");
  return n;
}
function checkSize(w, h, n = 1) {
  integer2(w, 1, 8192);
  integer2(h, 1, 8192);
  integer2(n, 1, 2e3);
  if (w * h * n > 32e6) throw Error("合計3200万画素以内の素材を選んでください");
}
async function readImage(src) {
  const img = new Image();
  img.src = src;
  await img.decode();
  checkSize(img.width, img.height);
  return img;
}
function split(image2, cells, ms) {
  return cells.map(({ rect: { w, h, x, y } }) => {
    const c = makeCanvas(w, h);
    c.getContext("2d").drawImage(image2, x, y, w, h, 0, 0, w, h);
    return frame(c, ms);
  });
}
function sample(image2, chain2 = false) {
  const { slices } = sliceImageGrid({
    imageWidth: image2.width,
    imageHeight: image2.height,
    tileWidth: 128,
    tileHeight: 128
  });
  const frames = split(image2, slices, 50);
  const single = { title: "爆発", w: 128, h: 128, loop: true, cols: 5, layers: [track("爆発", frames)] };
  if (!chain2) return single;
  const layers = [
    [-51, -17, 75, 0],
    [47, 17, 87, 160],
    [0, -5, 112, 320]
  ].map(([x, y, scale, start2], n) => {
    const layer = track(
      "爆発 " + (n + 1),
      frames.map((f) => ({ ...f }))
    );
    Object.assign(layer, { start: start2, blend: "lighter", glow: 4 });
    Object.assign(layer.base, { x, y, scale });
    layer.frames[0].key = { ...layer.base };
    layer.frames[14].key = { ...layer.base, y: y - 14, angle: n === 1 ? -25 : 16, alpha: 40 };
    return layer;
  });
  return { title: "連鎖爆発", w: 224, h: 192, cols: 6, layers, loop: true };
}
function serialize(p2) {
  const indices = /* @__PURE__ */ new Map(), images = [];
  const layers = p2.layers.map((l) => ({
    ...l,
    frames: l.frames.map((f) => {
      if (!indices.has(f.image)) {
        const src = f.image.toDataURL("image/png");
        if (!src.startsWith("data:image/png")) throw Error("画像が大きすぎます");
        indices.set(f.image, images.length);
        images.push(src);
      }
      return { ...f, image: indices.get(f.image) };
    })
  }));
  return JSON.stringify({ ...p2, format: "DotEditor.motion", version: 1, layers, images });
}
function checkPose(v) {
  const result = identity();
  for (const k of Object.keys(result)) {
    if (!Number.isFinite(v?.[k]) || Math.abs(v[k]) > 1e4) throw Error("変形の値が不正です");
    result[k] = v[k];
  }
  if (result.scale < 1 || result.alpha < 0 || result.alpha > 100) throw Error("倍率・不透明度が不正です");
  return result;
}
async function restore(file) {
  if (file.size > 15e7) throw Error("プロジェクトの容量が大きすぎます");
  const p2 = JSON.parse(await file.text());
  if (p2.format !== "DotEditor.motion" || p2.version !== 1 || !Array.isArray(p2.layers) || !Array.isArray(p2.images))
    throw Error("DotEditor のアニメーション保存データを選んでください");
  integer2(p2.layers.length, 1, 256);
  integer2(p2.images.length, 1, 12e3);
  const images = [];
  let area = 0;
  for (const url of p2.images) {
    if (typeof url !== "string" || !url.startsWith("data:image/png;base64,"))
      throw Error("PNG データが不正です");
    const img = await readImage(url);
    area += img.width * img.height;
    if (area > 64e6) throw Error("画像の合計が6400万画素を超えています");
    images.push(copyImage(img));
  }
  const layers = p2.layers.map((l) => {
    if (!Array.isArray(l.frames) || !["source-over", "lighter", "screen", "multiply"].includes(l.blend))
      throw Error("レイヤーの形式が不正です");
    integer2(l.frames.length, 1, 2e3);
    const frames = l.frames.map((f) => ({
      image: images[integer2(f.image, 0, images.length - 1)],
      ms: integer2(f.ms, 1, 6e4),
      key: f.key ? checkPose(f.key) : null
    }));
    return {
      name: String(l.name).slice(0, 80),
      ...l.graph ? { graph: validateGraph(l.graph) } : l.sketch ? { sketch: validateSketch(l.sketch) } : {},
      frames,
      visible: !!l.visible,
      hold: !!l.hold,
      base: checkPose(l.base),
      blend: l.blend,
      start: integer2(l.start, 0, 6e4),
      glow: integer2(l.glow, 0, 50),
      trail: integer2(l.trail, 0, 8)
    };
  });
  return {
    title: String(p2.title).slice(0, 64),
    w: integer2(p2.w),
    h: integer2(p2.h),
    cols: integer2(p2.cols, 1, 2e3),
    loop: !!p2.loop,
    layers
  };
}
function setupImport({ commit, replace: replace2 }) {
  const dlg = $2("openDialog"), error = dlg.querySelector(".error");
  let images = [], pixels, cells, cols, name, ticket = 0;
  function open(target2 = "new") {
    $2("target").value = target2;
    $2("openTitle").textContent = {
      layer: "レイヤーを追加",
      append: "コマを追加",
      new: "素材・プロジェクトを開く"
    }[target2];
    $2("files").value = "";
    $2("source").hidden = true;
    error.textContent = "";
    $2("apply").disabled = true;
    $2("skip").checked = false;
    dlg.showModal();
  }
  function preview() {
    const image2 = images[0];
    if (!image2) return;
    const w = image2.width, h = image2.height, kind = $2("kind").value;
    $2("gridOptions").hidden = kind !== "sheet";
    const scale = Math.min(1, 800 / w, 500 / h), c = $2("sheet");
    c.width = Math.max(1, Math.round(w * scale));
    c.height = Math.max(1, Math.round(h * scale));
    const ctx3 = c.getContext("2d");
    ctx3.drawImage(image2, 0, 0, c.width, c.height);
    $2("apply").disabled = true;
    error.textContent = "";
    $2("splitInfo").textContent = "";
    try {
      let fw = w, fh = h, count2 = images.length;
      cols = Math.ceil(Math.sqrt(count2));
      if (kind === "sheet") {
        const numbers = ["cellW", "cellH", "marginX", "marginY", "gapX", "gapY"].map(
          (id, i) => integer2($2(id).valueAsNumber, i < 2 ? 1 : 0, 8192)
        );
        const [a, b, mx, my, gx, gy] = numbers;
        const counts = $2("gridMode").value === "count";
        fw = counts ? (w - 2 * mx + gx) / a - gx : a;
        fh = counts ? (h - 2 * my + gy) / b - gy : b;
        if (!Number.isInteger(fw) || !Number.isInteger(fh) || fw < 1 || fh < 1)
          throw Error("割り切れません。列数・行数か余白を調整してください");
        const nx = Math.floor((w - 2 * mx + gx) / (fw + gx)), ny = Math.floor((h - 2 * my + gy) / (fh + gy));
        if (nx < 1 || ny < 1) throw Error("コマが画像に収まりません");
        checkSize(fw, fh, nx * ny);
        const options = {
          imageWidth: w,
          imageHeight: h,
          tileWidth: fw,
          tileHeight: fh,
          spacingX: gx,
          spacingY: gy,
          offsetX: mx,
          offsetY: my,
          columns: nx,
          rows: ny
        };
        cols = nx;
        cells = sliceImageGrid(options).slices;
        if ($2("skip").checked)
          cells = classifySliceTransparency(cells, { ...options, pixels }).filter(
            (s) => !s.transparent
          );
        count2 = cells.length;
        if (!count2) throw Error("透明でないコマがありません");
        ctx3.strokeStyle = "#ffaf55";
        for (const { rect: r } of cells)
          ctx3.strokeRect(r.x * scale + 0.5, r.y * scale + 0.5, r.w * scale - 1, r.h * scale - 1);
        $2("splitInfo").textContent = nx + " 列 × " + ny + " 行　";
        if ((w - 2 * mx + gx) % (fw + gx) || (h - 2 * my + gy) % (fh + gy))
          $2("splitInfo").textContent += "端の余りは除外　";
      } else if (kind === "sequence") {
        fw = Math.max(...images.map((im) => im.width));
        fh = Math.max(...images.map((im) => im.height));
      }
      integer2(fw);
      integer2(fh);
      checkSize(fw, fh, count2);
      $2("splitInfo").textContent += fw + " × " + fh + " px　" + count2 + " コマ";
      $2("apply").disabled = false;
    } catch (e) {
      error.textContent = e.message;
    }
  }
  function gridLabels() {
    const count2 = $2("gridMode").value === "count";
    $2("labelW").textContent = count2 ? "列数" : "幅";
    $2("labelH").textContent = count2 ? "行数" : "高さ";
  }
  function detect() {
    const img = images[0];
    [$2("cellW").value, $2("cellH").value] = detectGrid(img.width, img.height, pixels);
    for (const id of ["marginX", "marginY", "gapX", "gapY"]) $2(id).value = 0;
    $2("gridMode").value = "size";
    gridLabels();
    preview();
  }
  function show(list2, title) {
    name = title;
    images = list2;
    const single = images.length === 1;
    $2("source").hidden = false;
    $2("fileName").textContent = single ? name : name + " ほか " + (images.length - 1) + " 枚（番号順）";
    $2("kind").value = single ? "sheet" : "sequence";
    $2("kind").disabled = !single;
    $2("kind").querySelector("[value=sequence]").disabled = single;
    if (single) {
      const c = copyImage(images[0]);
      pixels = c.getContext("2d").getImageData(0, 0, c.width, c.height).data;
      detect();
    } else preview();
  }
  async function read2(input) {
    const files = Array.from(input).sort((a, b) => a.name.localeCompare(b.name, "ja", { numeric: true }));
    if (!files.length) return;
    const run = ++ticket;
    $2("source").hidden = true;
    $2("apply").disabled = true;
    error.textContent = "読み込み中…";
    try {
      if (files.length === 1 && /\.json$/i.test(files[0].name)) {
        const p2 = await restore(files[0]);
        if (run !== ticket) return;
        dlg.close();
        replace2(p2);
        return;
      }
      integer2(files.length, 1, 2e3);
      const list2 = [];
      let area = 0;
      for (const f of files) {
        if (!/\.(png|webp|jpe?g)$/i.test(f.name)) throw Error("PNG・WebP・JPEG を選んでください");
        const url = URL.createObjectURL(f);
        try {
          const img = await readImage(url);
          if (run !== ticket) return;
          area += img.width * img.height;
          if (area > 32e6) throw Error("素材が大きすぎます");
          list2.push(img);
        } finally {
          URL.revokeObjectURL(url);
        }
      }
      show(list2, files[0].name.replace(/\.[^.]+$/, ""));
    } catch (e) {
      if (run === ticket) error.textContent = e.message;
    }
  }
  dlg.onclose = () => {
    ticket++;
    images = [];
    pixels = null;
    cells = null;
  };
  $2("files").onchange = (e) => read2(e.target.files);
  window.addEventListener("dragover", (e) => {
    if (e.dataTransfer.types.includes("Files")) e.preventDefault();
  });
  window.addEventListener("drop", (e) => {
    if (!e.dataTransfer.files.length) return;
    e.preventDefault();
    if (!dlg.open) {
      if (document.querySelector("dialog[open]")) return;
      open();
    }
    read2(e.dataTransfer.files);
  });
  $2("gridMode").onchange = () => {
    const img = images[0];
    for (const [size, axis, margin, gap] of [
      ["cellW", img.width, "marginX", "gapX"],
      ["cellH", img.height, "marginY", "gapY"]
    ]) {
      const g = +$2(gap).value, available = axis - 2 * $2(margin).value + g, old = +$2(size).value;
      $2(size).value = Math.max(
        1,
        Math.floor($2("gridMode").value === "count" ? available / (old + g) : available / old - g)
      );
    }
    gridLabels();
    preview();
  };
  $2("detect").onclick = detect;
  $2("kind").onchange = preview;
  $2("gridOptions").oninput = (e) => {
    if (e.target.id !== "gridMode") preview();
  };
  $2("apply").onclick = () => {
    try {
      const ms = integer2($2("interval").valueAsNumber, 1, 6e4);
      const frames = $2("kind").value === "sheet" ? split(images[0], cells, ms) : images.map((im) => frame(copyImage(im), ms));
      commit(track(name.slice(0, 80), frames), cols, $2("target").value);
      dlg.close();
    } catch (e) {
      error.textContent = e.message;
    }
  };
  return { open, show };
}

// gallery.js
var icons;
async function spellIcons() {
  return icons ?? (icons = await readImage("samples/Spell-objects.png"));
}
function installGallery(burst2, pause2, choose, notice2) {
  const button = document.getElementById("showSpells");
  const dlg = document.getElementById("gallery");
  const cards = document.getElementById("spellCards");
  const freeze = document.getElementById("freeze");
  const assets = { burst: burst2 };
  let running = !matchMedia("(prefers-reduced-motion: reduce)").matches, request2 = 0, origin = 0, elapsed = 0;
  const items = spells.map((spec) => {
    const card = document.createElement("button"), canvas = makeCanvas(128, 128);
    const label = document.createElement("span");
    label.textContent = spec.name;
    card.dataset.fx = spec.id;
    card.append(canvas, label);
    cards.append(card);
    card.onclick = () => {
      dlg.close();
      choose(spellProject(spec, assets));
    };
    return { spec, g: canvas.getContext("2d"), cache: [], last: -1 };
  });
  function show(item, i) {
    if (item.last === i) return;
    if (!item.cache[i]) {
      const g = makeCanvas(128, 128).getContext("2d", { willReadFrequently: true });
      for (const c of spellFrame(item.spec, i, assets)) g.drawImage(c, 0, 0);
      item.cache[i] = g.canvas;
    }
    item.g.clearRect(0, 0, 128, 128);
    item.g.drawImage(item.cache[i], 0, 0);
    item.last = i;
  }
  function tick2(now) {
    if (!dlg.open || !running) return;
    elapsed = Math.max(0, now - origin);
    const t2 = Math.floor(elapsed / 50);
    items.forEach((item, n) => {
      const delay = 8 + n * 7 % 24;
      show(item, (item.spec.peak + Math.max(0, t2 - delay)) % 24);
    });
    request2 = requestAnimationFrame(tick2);
  }
  function play() {
    cancelAnimationFrame(request2);
    freeze.textContent = running ? "一時停止" : "まとめて再生";
    if (running) {
      origin = performance.now() - elapsed;
      request2 = requestAnimationFrame(tick2);
    }
  }
  freeze.onclick = () => {
    running = !running;
    play();
  };
  dlg.addEventListener("close", () => cancelAnimationFrame(request2));
  button.onclick = async () => {
    pause2();
    button.disabled = true;
    try {
      assets.icons ?? (assets.icons = await spellIcons());
      elapsed = 0;
      items.forEach((item) => show(item, item.spec.peak));
      dlg.showModal();
      play();
    } catch (e) {
      notice2("素材の読み込みに失敗しました。" + e.message);
    } finally {
      button.disabled = false;
    }
  };
  if (document.body.hasAttribute("data-gallery") || location.hash === "#effects") button.click();
}

// quick-strikes.js
var common = `
color ink, light=#FFFFFF;
float weight, t, end, after;
float unit(float q){return constrain(q,0,1);}
float out(float q){return 1-sq(1-unit(q));}

// A four-point glint, or a short tapered impulse along a local axis.
void glint(float x,float y,float r,float a,color c){
  if(r<.3)return;
  push(); translate(x,y); rotate(a); fill(c);
  beginShape();
  for(int i=0;i<8;i++){
    float d=i%2==0?r:r*.21;
    vertex(cos(i*QUARTER_PI)*d,sin(i*QUARTER_PI)*d);
  }
  endShape(CLOSE); pop();
}
void pointRay(float x,float y,float a,float start,float tip,float w,color c){
  if(w<.13 || tip<=start)return;
  push(); translate(x,y); rotate(a); fill(c);
  float m=lerp(start,tip,.30);
  quad(start,0,m,-w,tip,0,m,w); pop();
}
`;
var blade = `
void sweep(float ax,float ay,float bx,float by,float cx,float cy,
           float head,float tail,float w,color edge,color core){
  float h=unit(head), l=unit(tail);
  if(h<=l || w<=.18)return;
  for(int pass=0;pass<2;pass++){
    fill(pass==0?edge:core);
    beginShape();
    for(int k=0;k<50;k++){
      float v=(k<25?k:49-k)/24;
      float q=lerp(l,h,v), d=1-q;
      float x=d*d*ax+2*d*q*bx+q*q*cx;
      float y=d*d*ay+2*d*q*by+q*q*cy;
      float dx=d*(bx-ax)+q*(cx-bx),dy=d*(by-ay)+q*(cy-by);
      float profile=4*v*(1-v)*(.50+.88*v);
      float side=k<25?-.42:(pass==0?.58:.21);
      float m=side*w*profile/max(.01,mag(dx,dy));
      vertex(x-dy*m,y+dx*m);
    }
    endShape(CLOSE);
  }
}
`;
var slashes = [
  // name, hint, colour, frames, contact frame, hold, recoil x/y, sketch
  [
    "抜き一閃",
    "横一線に抜き切る",
    "#62EEFF",
    12,
    2,
    1,
    1,
    0,
    `
  float h=out((t+.4)/3), cut=sq(after);
  float w=weight*(1-after)*(t<2?2+2*t:6);
  sweep(-59,3,-1,-1,59,-4,h,cut,w,ink,light);
  float p=unit(1-abs(t-2)/3);
  glint(lerp(-56,42,h),-3,15*p,.16,ink);
  glint(lerp(-56,42,h),-3,10*p,.16,light);`
  ],
  [
    "青月",
    "刃の腹を大きく見せる",
    "#3086FF",
    18,
    4,
    2,
    0.8,
    0.65,
    `
  float h=out((t+.36)/6), l=pow(after,1.6);
  float w=weight*(1-sq(after))*out((t+1)/5);
  sweep(-48,-35,46,-49,40,44,h,l,21*w,ink,light);
  sweep(-27,-38,46,-50,46,24,h-.10,l+.08,2.5*w,ink,ink);`
  ],
  [
    "逆薙ぎ",
    "下からすくい上げる",
    "#34EDA7",
    16,
    3,
    2,
    0.68,
    -0.87,
    `
  float h=out((t+.65)/5), l=out(after*.73)*1.1;
  float w=weight*out((t+1)/3)*(1-after);
  sweep(-55,13,10,53,37,-48,h,l,15*w,ink,light);
  if(t>=3)pointRay(12,5,-.93,8+32*after,46,2*w,light);`
  ],
  [
    "真っ二つ",
    "重い縦斬りを一度止める",
    "#FF493C",
    18,
    3,
    3,
    0,
    1,
    `
  float h=unit(.08+.22*t+.022*sq(t)), l=out(after);
  float w=weight*(1-after)*out((t+.25)/3);
  sweep(-3,-59,-1,-26,2,59,h,l,19*w,ink,light);
  if(t>=3){
    for(int i=-1;i<=1;i+=2)
      pointRay(2,20,HALF_PI-i*.57,5+30*l,35,3*w,ink);
  }`
  ],
  [
    "燕折り",
    "先端で角度を変えて返す",
    "#FFAD31",
    20,
    6,
    2,
    -1,
    0.27,
    `
  float h=out((t+.4)/3.6), r=out((t-3.2)/3.6);
  float l=out(unit((t-4)/7)), v=weight*(1-after);
  sweep(-41,-37,13,-21,49,-6,h,l,10*v*(1-l),ink,light);
  sweep(49,-6,25,30,-53,26,r,sq(after),14*v*r,ink,light);
  glint(48,-6,10*unit(1-abs(t-3.5)/2),0,light);`
  ],
  [
    "円抜き",
    "一周して弧がほどける",
    "#45E2DC",
    21,
    5,
    1,
    -1,
    0,
    `
  float h=out((t+.4)/8),len=5.84*h*(1-sq(after));
  float turn=-1.85+TAU*h+.96*after;
  for(int b=0;b<2;b++){
    fill(b==0?ink:light);
    beginShape();
    for(int k=0;k<98;k++){
      float q=(k<=48?k:97-k)/48;
      float a=turn-q*len;
      float w=(k<=48?0:(b==0?17:10))*weight;
      float radius=45-9*q-w*sq(sin(PI*pow(q,.65)))*(1-after);
      vertex(radius*cos(a),radius*sin(a));
    }
    endShape(CLOSE);
  }`
  ],
  [
    "二枚刃",
    "二筋がわずかにずれて走る",
    "#AC88FF",
    16,
    4,
    1,
    -0.65,
    0.85,
    `
  for(int i=0;i<2;i++){
    float h=out((t+.5-i*1.6)/4), l=unit((t-4-i)/(end-4-i));
    float d=i*15;
    sweep(28+d,-49+i*10,5+d,2,-49+d,35+i*10,h,l,(12-3*i)*weight*(1-l)*h,ink,light);
  }`
  ],
  [
    "刺突",
    "細い穂先が一気に伸びる",
    "#FFE162",
    13,
    2,
    2,
    1,
    -0.06,
    `
  rotate(-.13);
  float h=unit((t+.5)/3), l=out(after);
  float tip=-45+103*h,base=lerp(-55,tip,l);
  float w=weight*11*h*(1-after);
  fill(ink);quad(base,0,tip-26*h*(1-l),-w,tip,0,tip-26*h*(1-l),w);
  fill(light);quad(base,0,lerp(base,tip,.66),-w*.54,tip,0,lerp(base,tip,.66),w*.54);
  if(t>=2)for(int s=-1;s<=1;s+=2)
    pointRay(14,0,s*.5+PI,3+32*l,38,2.5*(1-l),ink);`
  ],
  [
    "交差斬",
    "一太刀目を残して交差",
    "#FF5577",
    21,
    7,
    2,
    -0.8,
    0.8,
    `
  float a=out((t+.3)/4), b=out((t-4)/3.6);
  float w=weight*(1-after);
  sweep(-42,-42,14,-1,39,43,a,sq(after),a*w*(14-7*b),ink,light);
  sweep(44,-39,9,6,-43,42,b,sq(after),b*w*15,ink,light);
  glint(4,2,13*unit(1-abs(t-7)/3),0,light);`
  ],
  [
    "影鎌",
    "黒い鎌が内側へ巻き込む",
    "#F159FF",
    22,
    5,
    3,
    0.84,
    -0.66,
    `
  float h=out((t+.58)/7), l=sq(after);
  float w=weight*(1-after)*out((t+1)/5);
  sweep(43,34,-84,35,-17,-54,h,l,24*w,ink,#180E32);
  sweep(40,36,-94,36,-17,-54,h,l,3.5*w,light,light);
  if(t>3)glint(-29,7,14*unit(1-abs(t-5)/4),-.17,light);`
  ]
];
var punch = `
void snap(float x,float y,int n,float a,float radius,float waist,float aspect,color c){
  if(radius<.25)return;
  push();translate(x,y);rotate(a);scale(1,aspect);
  for(int layer=0;layer<2;layer++){
    fill(layer==0?c:light);
    beginShape();
    for(int i=0;i<2*n;i++){
      float angle=i*PI/n;
      float d=i%2==0?(.89+.11*cos(i*2.3)):waist;
      float r=d*radius*(layer==0?1:.64);
      vertex(r*cos(angle),r*sin(angle));
    }
    endShape(CLOSE);
  }
  pop();
}
void ring(float x,float y,float r,float width,float aspect,color c){
  if(width<.18 || r<1)return;
  push();translate(x,y);scale(1,aspect);noFill();stroke(c);
  strokeWeight(width);circle(0,0,2*r);pop();
}
`;
var hits = [
  [
    "小突き",
    "小さく鋭い一発",
    "#FFB521",
    12,
    1,
    1,
    0.66,
    0,
    `
  float q=out(after), v=unit(.32+t);
  snap(0,0,4,-.27,30*v*weight*(1-q),.27,1,ink);
  for(int i=0;i<4;i++)
    pointRay(0,0,-.27+i*HALF_PI,7+33*q,41*v,2.7*(1-after),i%2==0?ink:light);`
  ],
  [
    "弾き",
    "芯が消えて輪だけが残る",
    "#40CEFF",
    16,
    2,
    1,
    0.52,
    -0.43,
    `
  float q=out(after), r=9+36*q;
  if(t>=2)ring(0,0,r,8*weight*(1-q),1,ink);
  glint(0,0,37*out((t+.4)/2.4)*(1-q),.12,light);
  if(t>=2)for(int i=0;i<4;i++)
    pointRay(0,0,QUARTER_PI+i*HALF_PI,8+42*q,32+18*q,2.8*(1-after),ink);`
  ],
  [
    "打ち抜き",
    "打点が右へ突き抜ける",
    "#FF7444",
    15,
    2,
    2,
    1,
    0,
    `
  float u=out((t+.4)/2.4), q=out(after);
  float x=-29+37*u+24*q;
  for(int i=-1;i<=1;i++)
    pointRay(x,0,PI+i*.22,5+41*q,22+34*u,3.5*(1-after),i==0?light:ink);
  snap(x,0,6,0,38*weight*(1-q)*u,.39,1.14,ink);
  if(t>=2)for(int i=-1;i<=1;i+=2)
    pointRay(x,0,i*.54,8+17*q,26,4*(1-after),ink);`
  ],
  [
    "鉄槌",
    "真下へ潰して横に逃がす",
    "#FF9933",
    21,
    4,
    3,
    0,
    1,
    `
  float q=out(after), v=unit((t+.6)/4.4);
  float y=-37+54*sq(v);
  pointRay(0,y,-HALF_PI,54*q,16+38*v,9*weight*(1-q),ink);
  pointRay(0,y,-HALF_PI,54*q,16+38*v,4*weight*(1-q),light);
  if(t>=4){
    snap(0,17,6,.02,46*(1-q),.45,.52,ink);
    ring(0,19,13+40*q,6*weight*(1-q),.22,light);
    for(int s=-1;s<=1;s+=2)
      pointRay(0,17,-HALF_PI+s*1.04,8+40*q,52,5*(1-after),ink);
  }`
  ],
  [
    "芯砕き",
    "重い一発、短い静止",
    "#FF3D38",
    20,
    2,
    4,
    1,
    -0.2,
    `
  float q=out(after), r=unit((t+.5)/2.5);
  if(t<2){fill(ink);circle(0,0,24*r);}
  snap(0,0,7,-.27,min(60,53*weight)*(1-q)*r,.36,1,ink);
  if(t>=2){
    for(int j=0;j<5;j++)
      pointRay(0,0,j*TAU/5+.21,18+38*q,55,4.5*(1-after),ink);
    glint(0,0,37*(1-q),.35,light);
  }`
  ],
  [
    "かち上げ",
    "縦に伸びながら跳ねる",
    "#FFD040",
    17,
    3,
    2,
    0.24,
    -1,
    `
  float q=out(after), v=out((t+.3)/3.3);
  float y=32-39*v-26*q;
  pointRay(0,y,HALF_PI+.17,4+46*q,16+35*v,10*weight*(1-q),ink);
  pointRay(0,y,HALF_PI+.17,4+46*q,16+35*v,4*(1-q),light);
  snap(0,y,5,-HALF_PI,34*weight*v*(1-q),.37,.87,ink);
  if(t>=3)for(int s=-1;s<=1;s+=2)
    pointRay(s*18,12,-HALF_PI+s*.24,-22+50*q,26+19*q,3*(1-q),ink);`
  ],
  [
    "受け流し",
    "硬い面から火花が返る",
    "#5BFBDD",
    16,
    2,
    2,
    -0.52,
    0.05,
    `
  float q=out(after),u=out((t+.3)/2.3);
  push();translate(5-23*(1-u),0);rotate(.23);
  float h=51*u*(1-sq(after));
  fill(ink);quad(-6,0,0,-h,2,0,0,h);
  fill(light);quad(-3,0,0,-h,1,0,0,h);
  pop();
  if(t>=2)for(int j=-1;j<=1;j++){
    float a=PI+.23+j*.81;
    pointRay(4,0,a,49*q,53,5.5*weight*(1-after),j==0?light:ink);
  }
  glint(4,0,18*u*(1-q),.22,light);`
  ],
  [
    "ワンツー",
    "小さく当てて深く入れる",
    "#FF806A",
    22,
    8,
    2,
    1,
    -0.25,
    `
  float first=unit((t-1)/8), q=out(after);
  snap(-16,-10,5,-.24,33*weight*unit(t+.35)*(1-out(first)),.31,1,#FFD966);
  for(int i=0;i<3;i++)
    pointRay(-16,-10,i*TAU/3,33*out(first),34,3*(1-first),#FFD966);
  if(t>5){
    float v=out((t-5)/3);
    snap(11,5,6,.34,42*weight*(1-q)*v,.34,1,ink);
    for(int j=0;j<4;j++)
      pointRay(11,5,j*HALF_PI+.33,5+42*q,47*v,3*(1-after),ink);
  }`
  ],
  [
    "砕け散り",
    "四片が回転して飛ぶ",
    "#8F9EFF",
    20,
    3,
    2,
    0.8,
    0.6,
    `
  float q=out(after), s=out((t+.5)/3.5);
  for(int i=0;i<4;i++){
    push();rotate(QUARTER_PI+i*HALF_PI);
    translate((13+33*q)*s,0);rotate((i%2==0?1:-1)*q*1.3);
    float w=weight*14*s*(1-after);
    fill(ink);quad(-w,0,-w*.2,-w*.81,w,0,0,w*.81);
    fill(light);triangle(-w,0,-w*.2,-w*.81,w,0);
    pop();
  }
  glint(0,0,44*s*(1-q),.02,light);`
  ],
  [
    "寸勁",
    "一点から左右に圧が走る",
    "#FFCB47",
    19,
    2,
    3,
    1,
    0,
    `
  float q=out(after);
  if(t<2){ring(0,0,19-7*t,3,1,ink);glint(0,0,5+2*t,0,light);}
  else{
    float w=weight*(1-q);
    fill(light);circle(0,0,26*(1-q));
    for(int i=0;i<2;i++){
      push();rotate(i*PI);
      pointRay(0,0,0,48*q,56,6*w,light);
      pointRay(0,0,.17,38*q,39,2*w,ink);
      pointRay(0,0,-.17,38*q,39,2*w,ink);
      pop();
    }
    ring(0,0,16+29*q,5*weight*pow(1-q,.72),1-.57*q,ink);
  }`
  ]
];
var firstContact = { 交差斬: 2, ワンツー: 1 };
var quickPoses = {};
function makeStrikes(graphOf2) {
  function build2(helpers5, [name, hint, color2, count2, contact, stop, dx, dy, body]) {
    const code = common + helpers5 + `
void draw(){
  clear(); noStroke();
  ink=picker("主色",${color2});
  weight=param("太さ",100,55,125)/100;
  float rotation=param("角度",0,-180,180);
  float hold=param("止め",${stop},0,5);
  float clock=progress*${count2 - 1};
  float hit=${contact};
  if(abs(clock-hit)<.00001)clock=hit;
  end=${count2 - 1 - stop};
  after=unit((clock-hit-hold)/(${count2 - 1}-hit-hold));
  t=clock<hit ? clock : hit+after*(end-hit);
  if(progress>=1)return;
  translate(width/2,height/2);
  scale(min(width,height)/128);
  rotate(radians(rotation));
  ${body.trim()}
}`;
    const g = graphOf2(
      name,
      [
        ["script", 0, 0, {}, code],
        ["output", 270, 42]
      ],
      [[1, "画像", 2, "画像"]],
      count2
    );
    g.fps = 60;
    quickPoses[name] = [contact, hint, stop, dx, dy, firstContact[name]];
    return g;
  }
  return {
    quickSlash: slashes.map((item) => build2(blade, item)),
    quickHit: hits.map((item) => build2(punch, item))
  };
}

// blast-forms.js
var fragments = `// 爆心から尾を引く火片。それぞれの着火時刻と冷却速度をずらす
  int count=int(param("破片数",13,6,21));
  float radius=param("飛距離",53,28,55);
  puff(0,0,26*ease(.24+t*5)*pow(1-t,.84),1.6-t*2.48);
  for(int i=0;i<count;i++){
    float a=(i+random(-.35,.35))*TWO_PI/count;
    float d=random(.65,1)*radius;
    float speed=random(1.13,1.72);
    float size=random(4,9);
    for(int j=0;j<9;j++){
      float u=sat(t*speed-j*.038);
      float h=1-j/10;
      if(u<=0)continue;
      float x=d*ease(u*1.49)*cos(a);
      float y=d*ease(u*1.49)*sin(a)+10*u*u;
      puff(x,y,size*sqrt(1-u)*h,1.48-1.37*u-.122*j);
      if(j==0){
        noStroke();fill(255,255*(1-u));circle(x,y,size*(1-u));
      }
    }
  }
  sparks(0,0,t,74,57,5,c,185);
  flash(0,0,25*sat(1-t*5),c);`;
var ground = `// 着弾直後に地面を押し広げ、炎の間から土塊が跳ね上がる
  float reach=param("噴き上げ",73,38,83);
  int rubble=int(param("土塊",36,6,44));
  float u=ease(t*3);
  puff(0,31,21*(1-t),1.6-2.5*t);
  for(int i=0;i<33;i++){
    float a=random(-1,1);
    float b=sat(t*random(1.07,1.72));
    float x=a*44*u, y=35-u*reach*random(.35,1)*(1-.93*abs(a));
    for(int k=0;k<4;k++){
      float f=1-.22*k;
      puff(x*f,35+(y-35)*f,(8+4*f)*sqrt(1-b),1.27-1.9*b+.09*k);
    }
  }
  for(int j=0;j<rubble;j++){
    float q=sat(t*random(1,2));
    float x=53*random(-1,1)*q;
    float y=36-4*random(25,reach+9)*q*(1-q);
    float s=random(1.2,4)*sqrt(1-q);
    if(q>=1)continue;
    push();translate(x,y);rotate(j+q*9);noStroke();
    fill(#452D26);quad(-s,-s,1.4*s,0,s,s,-s,1.1*s);
    fill(#FFBC69);triangle(-s,-s,s,0,-s,0);pop();
  }
  push();translate(0,33);scale(1,.43);
  flash(0,0,26*sat(1-3*t),c);pop();`;
var double = `// 最初の火球の外側で二段目が一斉に爆発
  float delay=param("再爆発",.31,.16,.48,.01);
  int count=int(param("外周の爆心",7,4,10));
  for(int k=0;k<=count;k++){
    float a=TWO_PI*k/count+.22;
    float q=k==0?t/.68:(t-delay)/(.99-delay);
    if(q<0 || q>=1)continue;
    float d=k==0?0:18+18*ease(q*2.1);
    float x=d*cos(a),y=d*sin(a);
    float r=k==0?30:16;
    puff(x,y,r*ease(.24+4*q)*sqrt(1-q),1.74-2.47*q);
    for(int i=0;i<10;i++){
      float f=i*TWO_PI/10;
      float dist=r*ease(q*3)*random(.55,.99);
      puff(x+dist*cos(f),y+dist*sin(f)-6*q,r*.53*sqrt(1-q),random(.91,1.32)-1.47*q);
    }
    flash(x,y,r*.66*sat(1-3*q),c);
  }
  sparks(0,0,t,59,53,5,c,66);`;
var rolling = `// 横へ走る爆風。後方に高温の芯と低い煙の尾が残る
  float spread=param("開き",.51,.15,.72,.01);
  float speed=param("初速",2.2,1.3,3,.1);
  float x= -39+77*ease(t*speed);
  for(int j=0;j<57;j++){
    float s=random(.05,1);
    float q=sat(t*random(1.04,1.38));
    float a=random(-spread,spread);
    float d=(x+39)*s;
    puff(-38+d*cos(a),d*sin(a)-q*9,random(6,16)*pow(1-q,.56),.96+.65*s-q*1.8);
  }
  for(int i=0;i<21;i++){
    float h=random(.57,1.17),y=(x+39)*random(-spread,spread);
    float p=-39+(x+39)*h;
    stroke(c,220*sat(1-1.4*t));strokeWeight(random(.5,2));
    line(p,y,p-24*ease(t*5),y*.76);
  }
  puff(x,0,22*ease(.26+4*t)*(1-t),1.57-t*2);
  flash(-34,0,12*sat(1-4*t),c);`;
var shell = `// 中心から急膨張した火球の殻が、ドーナツ状に裂ける
  float radius=param("爆炎半径",44,26,46);
  float split=param("破裂時刻",.23,.13,.4,.01);
  float u=sat((t-split)/(1-split));
  float r=radius*ease(t*2.4);
  puff(0,0,34*ease(.2+t*5)*sat(1-u*5),1.74-2.9*t);
  for(int i=0;i<42;i++){
    float a=i*TWO_PI/42;
    float d=r*random(.88,1.08);
    float s=pow(sat(1-u*random(1,1.77)),.58);
    float size=12+9*sat(1-4*u);
    puff(d*cos(a),d*sin(a),size*s,random(.94,1.4)-1.4*u);
  }
  noFill();strokeWeight(1.6);stroke(c,190*sat(1-t*1.8));
  circle(0,0,120*ease(t*2.1));
  sparks(0,0,t,49,59,1,c,29);flash(0,0,22*sat(1-t*6),c);`;
var aerial = `// 上空から飛来する光点が中央で炸裂。残り火は弧を描いて落下
  float hit=param("着火時刻",.22,.1,.35,.01);
  int trails=int(param("火の尾",12,5,16));
  float q=sat(t/hit);
  for(int k=0;k<10;k++){
    float a=max(0,q-.037*k);
    puff(-42+42*a,-52+43*a,4*(1-k*.08)*sat(1-3*(t-hit)),1.43-.098*k-2*(t-hit));
  }
  float age=sat((t-hit)/(1-hit));
  if(t<hit) flash(-42+42*q,-52+43*q,5,c);
  else{
    puff(0,-9,28*ease(.28+age*6)*(1-age),1.61-2.4*age);
    for(int j=0;j<trails;j++){
      float vx=random(-52,52),vy=random(-43,-15);
      for(int i=0;i<10;i++){
        float u=sat(age-i*.019);
        if(u<=0)continue;
        puff(vx*ease(1.29*u),-9+vy*ease(1.7*u)+82*u*u,
             (8-.64*i)*sqrt(1-u),1.4-.096*i-1.01*u);
      }
    }
    sparks(0,-9,age,55,53,19,c,40);
    flash(0,-9,25*sat(1-5*age),c);
  }`;
var fuel = `// 油煙を左右に巻き上げ、下に濃い炎を残す
  int count=int(param("火球の数",28,12,42));
  float lift=param("吹き上がり",31,13,35);
  for(int j=0;j<count;j++){
    float s=random(-1,1);
    float q=sat((t-random(0,.095))*random(1.14,1.44));
    float a=4*q+abs(s)*2;
    float d=ease(q*3.5);
    float x=35*s*d+sin(a)*8*s;
    float y=18-d*(lift*random(.5,1.15)+14*(1-abs(s)))+11*cos(a);
    float r=random(14,23)*ease(q*5)*pow(1-q,.34);
    puff(x,y,r,random(.98,1.3)-q*1.63);
    puff(x,22-(31-y)*.46,r*.79,1.28-q*1.13);
  }
  for(int k=0;k<26;k++){
    float a=TWO_PI*k/26;
    float r=49*ease(2.95*t);
    puff(r*cos(a),27+11*sin(a),random(6,11)*sqrt(1-t),1.18-2.4*t);
  }
  sparks(0,14,t,62,48,5,c,47);
  flash(0,17,22*sat(1-t*4),c);`;
var blastForms = [
  ["破片爆発", fragments, "#ff5c07", "#4b4259", "#FFD781", 1.18, "加算", 13, "火片が尾を引いて飛散"],
  ["地表爆発", ground, "#ff5415", "#765347", "#FFB14E", 1.12, "通常", 13, "土塊と爆炎を噴き上げる"],
  ["二段爆発", double, "#ff4909", "#503b50", "#FFE158", 1.03, "加算", 22, "外周で一斉に誘爆"],
  ["横向き爆発", rolling, "#ff3814", "#70464a", "#FFBB53", 1.06, "加算", 15, "右へ走る爆風と煙"],
  ["爆炎の殻", shell, "#ff750b", "#6d4144", "#FFD876", 1.24, "加算", 18, "膨らんだ火球が裂ける"],
  ["空中炸裂", aerial, "#ff440d", "#675862", "#FFA049", 0.98, "加算", 25, "飛来して炸裂、火の雨"],
  ["油槽爆発", fuel, "#ff3603", "#453a43", "#FF9936", 1.34, "加算", 17, "巻き上がる炎と油煙"]
];

// node-explosions.js
var common2 = `float[] heat = new float[384];
int used = 0;
float unit = 1;
float sat(float x){return constrain(x,0,1);}
float ease(float t){return 1-sq(1-sat(t));}

void puff(float x,float y,float r,float h){
  if(r<.35 || used>=384)return;
  outPoint("噴煙",x*unit,y*unit,r*unit);
  heat[used]=max(0,h);
  used++;
}

// 発光する芯と横に伸びる閃光
void flash(float x,float y,float r,color c){
  if(r<.25)return;
  push();
  translate(x,y);noStroke();blendMode(ADD);
  for(int i=8;i>0;i--){
    fill(c,17);circle(0,0,r*i*.48);
  }
  glow(c,4);
  fill(c,200);ellipse(0,0,4*r,.24*r);
  fill(255);circle(0,0,r*.85);
  quad(-2.1*r,0,0,-r*.12,2.1*r,0,0,r*.12);
  quad(0,-r*1.2,-r*.1,0,0,r*1.2,r*.1,0);
  pop();
}
`;
var streaks = `// 一粒ごとに初速と寿命を固定。空気抵抗で減速させ、重力で落とす
void sparks(float x,float y,float age,int count,float reach,float gravity,color c,int key){
  randomSeed(seed+key);
  push();
  blendMode(ADD);noFill();
  for(int i=0;i<count;i++){
    float a=random(TWO_PI),d=random(.46,1)*reach;
    float u=sat(age*random(1.06,1.94));
    float v=max(0,u-random(.03,.17)*(1-u));
    float vx=d*cos(a),vy=d*sin(a);
    float px=x+vx*ease(u),py=y+vy*ease(u)+gravity*u*u;
    float w=random(.65,2.3);
    if(u>=1 || age<=0)continue;
    strokeWeight(w*(1-u)+.2);stroke(c,235*(1-u));
    line(x+vx*ease(v),y+vy*ease(v)+gravity*v*v,px,py);
    stroke(#FFF7CA,255*(1-u*u));point(px,py);
  }
  pop();
}
`;
var fireball = `// 中央の白熱部が先に燃え尽き、周囲に火の塊と黒煙が残る
  int count=int(param("火の塊",19,6,32));
  float lift=param("煙の上昇",14,0,22);
  float spread=ease(t*2.5);
  float core=31*ease(.14+t*4)*sat(1.48-2*t);
  puff(0,-lift*t,core,1.95-2.8*t);
  for(int i=0;i<count;i++){
    float a=TWO_PI*i/count+random(-.24,.24);
    float u=sat((t-random(0,.085))*random(1.03,1.48));
    float d=spread*random(17,36);
    float r=random(16,26)*ease(u*4.1)*pow(1-u,.49);
    float x=d*cos(a)+u*3*cos(3*a);
    float y=d*sin(a)*.88-lift*t;
    puff(x,y,r,random(1.05,1.62)-1.65*u);
    puff(x*.86+5*sin(i),y*.9-4,r*.61,1.36-2*u);
  }
  sparks(0,0,t,66,58,11,c,133);
  flash(0,0,26*sat(1-t*4.6),c);`;
var ring2 = `// 薄い衝撃波が炎の輪を追い越す。中心はくり抜いたままにする
  int count=int(param("環の粒数",38,16,60));
  float thickness=param("環の太さ",11,4,14);
  float r=4+44*ease(t*1.55);
  for(int i=0;i<count;i++){
    float a=TWO_PI*i/count+.31*t;
    float d=r+random(-2.2,2.2);
    float u=sat(t*random(1.06,1.62));
    float h=1.28-u*1.24+random(-.16,.16);
    puff(d*cos(a),d*sin(a),thickness*random(.52,1.25)*pow(1-u,.57),h);
  }
  noFill();blendMode(ADD);
  for(int k=0;k<3;k++){
    float q=sat((t-.035*k)*1.8);
    float size=10+109*ease(q);
    stroke(c,255*(1-q));strokeWeight(2.5*(1-q)+.25);circle(0,0,size);
    stroke(255,228*(1-q));strokeWeight(.8);circle(0,0,size-2);
  }
  sparks(0,0,t,44,60,0,c,455);
  flash(0,0,25*sat(1-t*6),c);`;
var column = `// 地面の裂け目から断続的に吹き上がる火柱
  int jets=int(param("噴出口",5,1,7));
  float power=param("噴出高度",92,55,96);
  for(int k=0;k<jets;k++){
    float side=(k-(jets-1)*.5)/max(1,(jets-1)*.5);
    for(int j=0;j<11;j++){
      float u=(t-.032*j-.082*abs(side)-random(0,.034))/.56;
      float a=random(-.08,.08)+side*.38;
      float d=power*random(.82,1)*(1-.4*abs(side))*ease(u*1.17);
      float size=random(8,16)*(1-.45*abs(side));
      if(u<=0 || u>=1)continue;
      float x=side*9+a*d+4*sin(7*u+k*2);
      float y=46-d;
      puff(x,y,size*pow(sin(PI*pow(u,.63)),.65),1.11-1.32*u+.09*cos(k));
    }
  }
  // 炎の足元を一つにつなぎ、地表に沿って土煙を広げる
  puff(0,38,14*sat(1.6-t*2.7),1.21-1.25*t);
  for(int j=0;j<22;j++){
    float a=random(TWO_PI),u=sat(t*random(1.05,1.8));
    float r=ease(u*2)*47;
    puff(r*cos(a),45+5*sin(a)-u*9,random(6,11)*(1-u),.94-1.8*u);
  }
  for(int i=0;i<58;i++){
    float u=sat((t-random(0,.19))*random(1.35,2));
    float x=random(-55,55)*u,y=43-4*random(20,92)*u*(1-u);
    stroke(c,245*sin(PI*u));strokeWeight(random(.55,1.7));
    line(x,y,x*.93,y+9*(1-2*u));
  }
  push();translate(0,43);scale(1,.37);
  flash(0,0,23*sat(1-t*2.2),c);pop();`;
var chain = `// 導火線に沿って左から右へ。各爆心の時刻と火花の種を別にする
  int count=int(param("連鎖数",5,3,8));
  float delay=param("点火間隔",.14,.04,.16,.01);
  for(int k=0;k<count;k++){
    randomSeed(seed+47*k);
    float p=k/(count-1);
    float span=min(.62,delay*(count-1));
    float u=(t-p*span)/(1-span);
    float x=-40+80*p,y=17*cos(k*2.72)+random(-5,5);
    if(u<0 || u>=1)continue;
    float radius=.96+.35*sin(p*PI);
    puff(x,y-u*6,13*radius*(1-u),1.45-2.1*u);
    for(int i=0;i<12;i++){
      float a=i*TWO_PI/12;
      float d=radius*random(6,14)*ease(2.3*u);
      float r=radius*random(8,13)*ease(.17+4*u)*sqrt(1-u);
      puff(x+d*cos(a),y+d*sin(a)-10*u,r,random(1.02,1.4)-1.68*u);
    }
    sparks(x,y,u,27,22,5,c,81*k);
    flash(x,y,11*sat(1-u*3),c);
  }`;
var mushroom = `// 柱の上端を巻き込みながら笠を広げ、地面には低い砂煙を残す
  float rise=param("雲の高さ",80,52,85);
  float top=42-rise*ease(t*1.6);
  float wide=param("笠の幅",35,18,39)*ease(t*2.35);
  float fade=pow(sat((1-t)*3.1),.72);
  for(int i=0;i<22;i++){
    float f=i/21;
    float x=sin(f*13-6*t)*(2+4*f)+random(-4,4);
    float y=lerp(44,top,f);
    puff(x,y,random(6,11)*fade*(1+.31*cos(f*6)),1.2-t*2-.47*(1-f));
  }
  puff(0,top+1,19*fade*ease(.22+5*t),1.3-1.9*t);
  for(int i=0;i<48;i++){
    float a=TWO_PI*i/48;
    float u=sat(t*random(1,1.29));
    float roll=a-3*t;
    float x=wide*cos(a)*random(.82,1.08);
    float y=top+7*sin(a)+6*abs(cos(a))+3*cos(roll);
    float r=random(10,18)*ease(.12+t*5)*pow(sat((1-u)*2.3),.6);
    puff(x,y,r,1.32-1.87*t+.21*sin(a)+random(-.17,.21));
  }
  for(int i=0;i<24;i++){
    float x=(i/23-.5)*97*ease(t*2.9);
    puff(x,43+random(-3,4)-9*t,random(5,12)*fade,1.06-t*2.66);
  }
  float u=sat(t*1.72);
  noFill();stroke(c,200*(1-u));strokeWeight(1.9);
  ellipse(0,45,118*ease(u),25*ease(u));
  sparks(0,35,t,34,29,0,c,185);
  push();translate(0,40);scale(1,.45);
  flash(0,0,22*sat(1-t*5),c);pop();`;
var lightning2 = `// 稲妻は太い放電路から細い枝へ。放電路を数コマずつ保持
  int branches=int(param("放電路",9,4,16));
  float reach=param("放電距離",56,32,58);
  float u=ease(.1+t*4);
  float r=(7+17*u)*(1-t);
  for(int i=0;i<14;i++){
    float a=TWO_PI*i/14;
    puff(.65*r*cos(a),.65*r*sin(a),r*random(.38,.75),1.1-1.25*t);
  }
  puff(0,0,r,1.38-t*1.6);
  blendMode(ADD);
  for(int k=0;k<branches;k++){
    randomSeed(seed+k*37);
    float a=TWO_PI*k/branches+random(-.2,.2);
    float len=reach*random(.63,1)*u;
    float power=pow(sat(1-t*random(1.03,1.62)),.6);
    randomSeed(seed+k*107+floor(frameIndex/3)*43);
    push();rotate(a+.24*t);
    for(int pass=0;pass<2;pass++){
      randomSeed(seed+71*k+131*floor(frameIndex/3));
      float x=0,y=0;
      strokeWeight(pass==0?3.2:1);
      stroke(pass==0?c:#F8FFFF,power*(pass==0?141:255));
      for(int j=1;j<=11;j++){
        float nx=len*j/11,ny=sin(PI*j/12)*random(-9,9);
        line(x,y,nx,ny);
        if(j==6 || j==8){
          float dy=random(-15,15);
          line(x,y,x+5,y+dy*.64);
          line(x+5,y+dy*.64,x+4,y+dy);
          line(x+4,y+dy,x+15,y+dy*1.16);
        }
        x=nx;y=ny;
      }
    }
    pop();
  }
  noFill();strokeWeight(1.4);stroke(#B5FCFF,255*(1-t));
  circle(0,0,r*2.18);
  flash(0,0,19*pow(1-t,2)*(.82+.18*sin(37*t)),c);`;
var ice2 = `// 結晶を放射状に飛ばす。回転で変わる投影幅で面の明暗を切り替える
  int count=int(param("破片数",22,10,38));
  float size=param("結晶の長さ",22,8,29);
  for(int i=0;i<17;i++){
    float a=TWO_PI*i/17, d=random(9,34)*ease(t*2);
    puff(d*cos(a),d*sin(a),random(9,21)*sat(1-1.74*t),.93-t*1.24);
  }
  for(int k=0;k<count;k++){
    float a=(k+random(-.4,.4))*TWO_PI/count;
    float u=sat(t*random(1.02,1.49));
    float d=random(23,43)*ease(u*1.62);
    float spin=random(-1.8,1.8);
    float len=random(.5,1.04)*size*pow(1-u,.68);
    float face=cos(u*7+4*k);
    float w=len*(.12+.14*abs(face));
    if(len<.1)continue;
    push();translate(d*cos(a),d*sin(a)+17*u*u);
    rotate(a+spin*u);
    noStroke();
    fill(#1361CE);quad(-len*.48,0,-len*.08,-w,len*.89,0,0,w);
    fill(lerpColor(#217EEA,c,.45+.44*face));
    triangle(-len*.05,-w,len*.89,0,0,0);
    fill(lerpColor(c,#FFFFFF,.51-.48*face));triangle(0,0,len*.89,0,0,w);
    fill(#E9FFFF);triangle(-len*.48,0,0,0,0,-w);
    stroke(#D3FFFF,200*(1-u));strokeWeight(.86);
    line(0,-w,len*.89,0);
    pop();
  }
  sparks(0,0,t,70,55,6,c,48);
  flash(0,0,23*sat(1-t*3.2),c);`;
var fireworks = `// 昇り玉の軌跡。開いた火の玉を複数の過去時刻で描いて尾を引く
  int count=int(param("光の筋",48,18,70));
  float gravity=param("垂れ下がり",21,4,23);
  color second=picker("内輪の色",#62DAFF);
  float q=sat(t/.15);
  float y=53-62*ease(q);
  if(t<.19){
    stroke(c,224*sat((.19-t)*18));strokeWeight(2);line(0,y,0,y+min(57-y,19));
    flash(0,y,3,c);
  }
  float age=(t-.15)/.85;
  if(age>=0){
    for(int i=0;i<12;i++){
      float a=i*TWO_PI/12;
      float r=random(0,14)*ease(age*3);
      puff(r*cos(a),-9+r*sin(a)-age*13,random(6,15)*sat(1-age*3),.95-age*2.5);
    }
    blendMode(ADD);noStroke();
    for(int k=0;k<count;k++){
      float a=TWO_PI*(k+random(-.32,.32))/count;
      float d=random(44,55);
      if(k%4==0)d*=.55;
      float u=age*random(1.19,1.47);
      float fall=gravity*random(.68,1);
      color trail=lerpColor(k%4==0?second:c,#FFF280,random(.02,.47));
      float px=0,py=0;
      boolean tail=false;
      for(int j=16;j>=0;j--){
        float v=u-.019*j;
        if(v<0 || v>=1)continue;
        float f=(1-j/17)*sat((1-v)*3);
        float x=d*ease(v*1.12)*cos(a);
        float z=-9+d*ease(v*1.12)*sin(a)+fall*v*v;
        if(tail){
          stroke(trail,150*f);strokeWeight(1.36*f);
          line(px,py,x,z);noStroke();
        }
        px=x;py=z;tail=true;
        fill(trail,122*f);circle(x,z,.75+1.45*f);
        if(j==0){
          fill(255,250*f);circle(x,z,2*f);
          if(k%3==0)flash(x,z,f*(1.64+1.06*cos(32*t+k)),trail);
        }
      }
    }
    flash(0,-9,17*sat(1-4*age),c);
  }`;
var gravity = `// 先に光を吸い込み、中心がつぶれた瞬間に円盤を解放
  int arms=int(param("渦の腕",5,3,8));
  float spin=param("回転",1.2,.3,2,.1);
  float u=sat(t/.46),v=sat((t-.46)/.54);
  float hole=18*pow(sin(PI*u),.57);
  float wave=49*ease(v);
  for(int j=0;j<34;j++){
    float a=TWO_PI*j/34+u*3;
    float d=hole+wave+random(-2,2);
    float r=(5+7*sat(u*1.9))*(1-v);
    puff(d*cos(a),d*sin(a),r,random(.57,1.06)+.65*v-1.22*v*v);
  }
  push();rotate(-.32);
  noFill();blendMode(ADD);
  for(int k=0;k<arms;k++){
    float a=TWO_PI*k/arms+u*spin*TWO_PI;
    float x=0,y=0;
    for(int j=0;j<=32;j++){
      float f=j/32;
      float d=(1-f)*(58-hole)*sqrt(1-u)+hole+wave;
      float b=a+f*2.58+v*3;
      float px=cos(b)*d,py=sin(b)*d*.66;
      stroke(lerpColor(c,#FFFFFF,f*.68),230*sin(PI*f)*(1-u));
      strokeWeight(1+3*f);
      if(j>0)line(x,y,px,py);
      x=px;y=py;
    }
  }
  strokeWeight(1.4);stroke(#F0D5FF,255*(1-v));
  ellipse(0,0,2*wave,2*wave);
  if(hole>.1){
    blendMode(BLEND);
    fill(#070419);glow(c,6);stroke(#FFCCFF);
    circle(0,0,2*hole);
    noFill();stroke(c);strokeWeight(2.6);
    arc(0,0,hole*5.4,hole*1.11,-.6,PI+.6);
    stroke(255);strokeWeight(1.2);
    arc(0,0,hole*5.4,hole*1.15,-.3,PI+.22);
  }
  pop();
  sparks(0,0,v,57,60,0,c,91);
  flash(0,0,26*sat(1-abs(t-.46)*7),c);`;
var venom = `// 毒液が破裂して飛び散り、細かな泡が上昇しながら弾ける
  int drops=int(param("飛び散る粒",27,8,38));
  float lift=param("泡の上昇",33,12,39);
  for(int i=0;i<24;i++){
    float a=random(TWO_PI),u=sat(t*random(1.01,1.65));
    float d=random(8,34)*ease(2*u);
    float r=random(9,19)*ease(.18+u*6)*pow(1-u,.44);
    puff(d*cos(a),8+d*sin(a)*.87-lift*u*.65,r,random(.65,1.15)-.91*u);
  }
  for(int j=0;j<drops;j++){
    float u=sat(t*random(1.06,1.7));
    float a=TWO_PI*j/drops, d=random(30,57);
    float x=cos(a)*d*ease(u*1.52),y=9+sin(a)*d*.64*ease(1.86*u)-64*u*(1-u)+21*u*u;
    float r=random(1,5)*pow(1-u,.65);
    noStroke();fill(#327D20);
    circle(x,y,2*r+1.15*(1-u));
    fill(c);circle(x-.2*r,y-.23*r,r*1.67);
    fill(#F8FFC8);circle(x-r*.39,y-r*.55,r*.65);
    if(j%2==0 && u<.6){
      stroke(c,200*(1-u/.6));strokeWeight(.86*r);line(x,y,x*.79,y*.79);
    }
  }
  for(int i=0;i<19;i++){
    float u=sat((t-random(.08,.39))*random(1.7,2.1));
    float x=random(-42,42)+3*sin(i+9*u),y=random(2,32)-lift*u;
    float r=random(3,9)*pow(sin(u*PI),.64);
    if(r<.1)continue;
    fill(#0C351B,145);stroke(c);strokeWeight(1.3);circle(x,y,2*r);
    noFill();stroke(#F5FFC6);strokeWeight(1);arc(x,y,r*1.32,r*1.32,PI+.17,4.8);
  }
  flash(0,7,19*sat(1-5*t),c);`;
function sketch(body, accent) {
  return common2 + (body.includes("sparks(") ? streaks : "") + `
void draw(){
  clear();
  randomSeed(seed);
  used=0;
  float t=progress;
  unit=min(width,height)/128*param("規模",100,25,120)/100;
  color c=picker("閃光色",${accent});
  translate(width/2,height/2);
  scale(unit);
  blendMode(BLEND);
  noStroke();noFill();
  ${body}

  // 炎の濃度と前景を同時にフェードアウト
  outList("温度",heat);
  outNumber("余韻",sat((1-t)*7));
}`;
}
var presets = [
  ...blastForms,
  ["火球炸裂", fireball, "#ff5414", "#504855", "#FFAD38", 1.14, "通常", 11, "白熱する芯と黒煙"],
  ["環状衝撃波", ring2, "#ff870c", "#8c5050", "#FFD36A", 0.87, "加算", 14, "先行する光の輪"],
  ["火柱噴出", column, "#ff340e", "#50333c", "#FFAC19", 1.12, "加算", 17, "噴き上がる炎と火の粉"],
  ["連鎖爆破", chain, "#ff5809", "#674764", "#FFE354", 1, "加算", 17, "時間差で次々と点火"],
  ["きのこ雲", mushroom, "#ff6a13", "#655461", "#FFB849", 0.95, "加算", 18, "上昇する笠と砂煙"],
  ["雷電炸裂", lightning2, "#2948ff", "#35295d", "#438AFF", 1.13, "加算", 12, "枝分かれする放電"],
  ["氷晶破砕", ice2, "#2498fa", "#397ba5", "#7BFAFF", 0.73, "通常", 14, "回転しながら飛ぶ結晶"],
  ["星屑花火", fireworks, "#ec3981", "#562f60", "#FF298A", 0.92, "加算", 25, "昇り玉と二重の花"],
  ["重力崩壊", gravity, "#9f27fa", "#442455", "#CD52FF", 0.85, "通常", 13, "吸い込みから反発へ"],
  ["毒液破裂", venom, "#6bc612", "#325539", "#BAFF36", 1.14, "通常", 14, "飛び散る液滴と気泡"]
];
var plumePoses = Object.fromEntries(
  presets.map(([name, , , , , , , frame2, hint]) => [name, [frame2, hint]])
);
function plumeGraphs(graphOf2) {
  return presets.map(([name, body, fire2, smoke, accent, rough, mode2]) => {
    const graph = graphOf2(
      name,
      [
        ["script", 0, 20, {}, sketch(body, accent)],
        ["plume", 267, 221, { 炎色: fire2, 煙色: smoke, 半径: 1, 乱れ: rough }],
        ["blend", 552, 0, { 方法: mode2 }],
        ["output", 813, 36]
      ],
      [
        [1, "噴煙", 2, "点群"],
        [1, "温度", 2, "熱量列"],
        [1, "余韻", 2, "濃度"],
        [2, "画像", 3, "背景"],
        [1, "画像", 3, "前景"],
        [1, "余韻", 3, "不透明度"],
        [3, "画像", 4, "画像"]
      ],
      48
    );
    graph.fps = 30;
    return graph;
  });
}

// effects-lightning.js
var helpers = `
// 放電路に垂直な方向へ中間点をずらし、数コマごとに枝を張り替える
void arcBolt(float x,float y,float a,float b,float w,float zig,int key){
  if(w<.08)return;
  float len=dist(x,y,a,b);
  if(len<1)return;
  float nx=(y-b)/len,ny=(a-x)/len;
  int count=max(4,int(len/5));
  push();blendMode(ADD);noFill();
  for(int pass=0;pass<3;pass++){
    randomSeed(seed+key*371+43*floor(frameIndex/3));
    float px=x,py=y;
    stroke(pass==2?#F9FFFF:C,pass==0?51:(pass==1?182:244));
    strokeWeight(w*(pass==0?5:(pass==1?2.2:.83)));
    for(int i=1;i<=count;i++){
      float f=i/count;
      float off=random(-zig,zig)*pow(sin(PI*f),.48);
      float q=lerp(x,a,f)+nx*off,r=lerp(y,b,f)+ny*off;
      line(px,py,q,r);
      if(i%5==2 && i<count-1 && pass>0){
        float s=(random(1)>.5?1:-1)*zig;
        float u=q+s*nx+ny*4,v=r+s*ny-nx*4;
        strokeWeight(.44*w);
        line(q,r,u,v);line(u,v,u+nx*s*.78-ny*1.5,v+ny*s*.78+nx*1.5);
        strokeWeight(w*(pass==1?2.2:.83));
      }
      px=q;py=r;
    }
  }
  pop();
  dotLight(a,b,w*.61);
}
`;
var presets2 = [
  [
    "落雷",
    "#427aff",
    13,
    "上空から分岐して着地",
    `// 本流の先端が地面に届いたところで光る
  float w=param("雷の太さ",2.9,1,5);
  float u=ease(T*5);
  float y=-51+93*u;
  float p=.71+.29*sin(34*T);
  arcBolt(10,-51,-6,y,w*p,4+8*u,3);
  if(T>.06)arcBolt(8,-24,36,lerp(-24,13,u),1.36*p,7,1);
  if(T>.09)arcBolt(-8,3,-42,lerp(3,33,u),1.15*p,6,8);
  if(T>.15){
    flare(-6,42,13*p);
    noFill();stroke(C,192);strokeWeight(1.4);ellipse(-6,43,72*p,9);
    for(int j=0;j<18;j++){
      float v=(T*2+j/18)%1;
      dotLight(-6+38*sin(54*j)*v,43-14*sin(PI*v),1-v);
    }
  }`
  ],
  [
    "双極放電",
    "#00CFFF",
    19,
    "二極の間を飛ぶ火花",
    `// 両側の電極から中央へ
  int n=int(param("放電本数",4,1,6));
  float d=47*ease(.25+T*4);
  for(int j=0;j<n;j++){
    float y=22*sin(T*13+TWO_PI*j/n);
    arcBolt(-d,0,0,y,1.1,7,j);
    arcBolt(0,y,d,0,1.1,7,20+j);
  }
  for(int s=-1;s<=1;s+=2){
    flare(s*d,0,8+sin(19*T));
    noFill();stroke(C,177);strokeWeight(1.4);ellipse(s*d,0,14,46);
  }`
  ],
  [
    "連鎖電撃",
    "#D682FF",
    25,
    "標的を順番に伝導",
    `// 一つ前の着点から次の着点へ
  int n=int(param("中継点",5,3,7));
  float px=-51,py=30;
  for(int i=1;i<=n;i++){
    float u=sat(T*2.2*n-i+1);
    float x=102*i/n-51,y=(i%2==0?1:-1)*(25+9*sin(i*4));
    if(u>0){
      arcBolt(px,py,lerp(px,x,u),lerp(py,y,u),1.77,6,i*9);
      flare(px,py,5+2*sin(18*T-i));
      if(i==n)flare(x,y,6);
    }
    px=x;py=y;
  }`
  ],
  [
    "電磁環",
    "#548FFF",
    19,
    "輪の上を走る稲妻",
    `// 輪の受け渡し点を回転
  float radius=param("半径",41,20,46)*ease(.21+T*3);
  for(int j=0;j<10;j++){
    float a=T*2.9+TWO_PI*j/10,b=a+TWO_PI/10;
    arcBolt(radius*cos(a),radius*sin(a),radius*cos(b),radius*sin(b),1.6,7,j);
    if(j%2==0)flare(radius*cos(a),radius*sin(a),5);
  }
  noFill();stroke(C,125);strokeWeight(1.2);
  circle(0,0,2*radius-8);circle(0,0,2*radius+7);`
  ],
  [
    "球電",
    "#709FFF",
    15,
    "球面に沿うアーク",
    `// 球面上を滑る経線と中心核
  int n=int(param("経線",7,3,10));
  float r=36+4*cos(T*16);
  noStroke();
  for(int i=1;i<=7;i++){fill(C,17);circle(0,0,r*i*.29);}
  for(int i=0;i<n;i++){
    float a=T*6+i*TWO_PI/n;
    float x=r*cos(a),y=8*sin(a);
    arcBolt(0,-r,x,y,1+.46*sin(a),4.4,i);
    arcBolt(x,y,0,r,1+.46*sin(a),4.4,i+20);
  }
  noFill();stroke(C);strokeWeight(1.7);circle(0,0,2*r);
  flare(0,0,10+4*sin(13*T));`
  ],
  [
    "雷の檻",
    "#9A6EFF",
    20,
    "円周を囲む電柱",
    `// 手前と奥で太さを変える
  int n=int(param("電柱数",6,3,9));
  for(int s=-1;s<=1;s+=2){
    noFill();stroke(C);strokeWeight(2);ellipse(0,s*36,84,22);
  }
  for(int k=0;k<n;k++){
    float a=T*3.2+k*TWO_PI/n;
    float x=42*cos(a),z=sin(a);
    arcBolt(x,-36+11*z,x,36+11*z,1.5+.58*z,6,k);
    flare(x,36+11*z,4);
  }`
  ],
  [
    "昇雷",
    "#FFBB24",
    18,
    "地を走り上方へ放電",
    `// 地面の裂け目から扇状に逆放電
  int n=int(param("枝数",6,3,9));
  float u=ease(T*3);
  for(int j=0;j<n;j++){
    float a=j/(n-1)-.5;
    float y=42-u*(91-53*abs(a)+6*sin(j));
    arcBolt(0,42,91*a*u,y,1.54,6+3*cos(j),j);
  }
  arcBolt(-52,43,52,43,1.66,4,15);
  flare(0,42,13);`
  ],
  [
    "螺旋雷",
    "#1FFFC6",
    23,
    "絡み合う二本の放電",
    `// 二重らせんの節点を結ぶ
  float turns=param("巻き数",1.6,.7,3,.1);
  for(int side=-1;side<=1;side+=2){
    for(int i=0;i<14;i++){
      float a=turns*TWO_PI*i/14+T*11;
      float b=a+turns*TWO_PI/14;
      arcBolt(side*25*cos(a),7*i-49,side*25*cos(b),7*i-42,1.38+.5*side*sin(a),3.4,i+18*side);
    }
  }
  flare(0,0,7);`
  ],
  [
    "雷雲連撃",
    "#678EFF",
    21,
    "雲から落ちる複数の雷",
    `// 雲底の各放電に短い時間差をつける
  int n=int(param("雷の数",5,3,7));
  noStroke();
  for(int i=0;i<23;i++){
    float x=41*sin(i*8+T),y=-33+6*cos(4*i+T*3);
    fill(lerpColor(#1F2258,C,.27+.24*cos(i+T*13)),222);circle(x,y,19+9*sin(i));
  }
  for(int k=0;k<n;k++){
    float f=(k/(n-1)-.5)*81;
    float u=sat((T-.057*k)*1.62);
    if(u<=0 || u>=1)continue;
    float y=-24+67*ease(4*u);
    arcBolt(f,-33,f+5*cos(k),y,.45+1.8*sin(PI*u),6,k+1);
    flare(f+5*cos(k),y,6*sin(PI*u));
  }`
  ]
];
var lightning3 = { helpers, presets: presets2 };

// effects-frost.js
var helpers2 = `
// 幾つかの面を持つ氷の柱。角度が0のとき上に伸びる
void prism(float x,float y,float a,float r,float w,float light){
  if(r<.15)return;
  push();translate(x,y);rotate(a);
  noStroke();fill(#143579);
  quad(0,0,-w,-.24*r,0,-r,w,-.19*r);
  fill(lerpColor(#1857C8,C,.46+.24*light));
  triangle(0,0,-w,-.24*r,0,-r);
  fill(lerpColor(C,#FFFFFF,.62-.24*light));
  triangle(0,-.11*r,0,-r,w,-.19*r);
  fill(#528EFF,211);triangle(0,0,-w,-.24*r,w,-.19*r);
  fill(255,174);triangle(0,-.67*r,-.62*w,-.38*r,.54*w,-.49*r);
  stroke(#D9FFFF,202);strokeWeight(.84);
  line(-w,-.24*r,0,-r);line(0,-r,w,-.19*r);
  pop();
}
void snow(float wind,int count){
  randomSeed(seed+87);
  for(int i=0;i<count;i++){
    float u=(random(1)+T*random(.6,1.43))%1;
    float x=random(-46,46)+wind*(u-.5)+sin(i+u*6)*4;
    dotLight(x,-53+106*u,random(.29,1.17)*sin(PI*u));
  }
}
`;
var presets3 = [
  [
    "氷柱落とし",
    "#61DFFF",
    17,
    "上空から鋭い氷柱が落下",
    `// 長い氷柱が時間差で落下し、地表で割れる
  int n=int(param("氷柱数",7,3,10));
  for(int i=0;i<n;i++){
    float x=90*i/(n-1)-45;
    float q=sat((T-.05*i)*1.6);
    float r=random(24,53)*sat((1-q)*6);
    float y=-52+98*sat(q*q*2.3);
    prism(x,max(-54,y-r),PI,min(r,54+y),7,cos(i));
    if(q>.64)flare(x,45,6*sat((1-q)*5));
  }
  snow(8,49);`
  ],
  [
    "氷の壁",
    "#46C9F7",
    25,
    "足元から氷壁がせり出す",
    `// 中央の結晶から左右へ隆起
  int n=int(param("柱の数",9,4,12));
  for(int j=0;j<n;j++){
    float f=2*j/(n-1)-1;
    float q=ease(3.4*T-abs(f)*.85);
    float h=q*(81-32*abs(f)+9*cos(5*j));
    prism(f*41,43-.13*h,.17*f,h,12,sin(7*j));
    prism(f*43,44,.31*f,h*.46,10,cos(j));
  }
  noFill();stroke(C,164);ellipse(0,42,114,18);
  snow(-9,38);`
  ],
  [
    "霜の六花",
    "#70EAFF",
    29,
    "枝分かれして育つ霜",
    `// 六本の主枝に、成長の遅い側枝を付ける
  int n=int(param("枝の段数",6,3,8));
  float r=50*ease(T*1.6);
  push();rotate(T*.58);
  for(int i=0;i<6;i++){
    rotate(PI/3);
    strokeWeight(3.4);stroke(C);glow(C,4);line(0,0,0,-r);
    strokeWeight(1.04);stroke(255);line(0,0,0,-r);
    for(int j=0;j<n;j++){
      float d=7+j*38/n;
      float h=(15-8*j/n)*sat((r-d)/10);
      if(h<=0)continue;
      for(int s=-1;s<=1;s+=2){
        strokeWeight(1.62);stroke(#BFFFFF);line(0,-d,s*h,-d-h);
        line(.56*s*h,-d-.56*h,s*h,-d-h*.52);
      }
    }
    prism(0,0,0,r*.67,6,.21);
  }
  pop();snow(0,24);flare(0,0,6);`
  ],
  [
    "吹雪の渦",
    "#8CEBFF",
    20,
    "雪片を巻き上げる旋風",
    `// 高さごとに渦半径と奥行きを変える
  float speed=param("風速",2.5,1,5,.1);
  for(int i=0;i<10;i++){
    float u=(i/10+T)%1;
    float y=47-89*u,r=9+36*u;
    float a=T*speed*6+i;
    noFill();strokeWeight(1+3*sin(PI*u));
    stroke(C,169*sin(PI*u));arc(0,y,2*r,15,a,a+4.81);
    stroke(255,233*sin(PI*u));strokeWeight(1);
    arc(0,y-3,2*r,15,a+.3,a+3.7);
    prism(r*cos(a),y+6*sin(a),a+.61,11,3,sin(a));
  }
  snow(13,74);`
  ],
  [
    "凍結球",
    "#288FFF",
    21,
    "球面を走る氷の亀裂",
    `// 内側から凍り、ひびが外へ伝わる
  float r=param("球の半径",39,22,46)*ease(T*4+.12);
  noStroke();fill(#173470);circle(0,0,2*r);
  for(int j=0;j<18;j++){
    float a=TWO_PI*j/18,b=TWO_PI*(j+1)/18;
    float x=r*cos(a),y=r*sin(a);
    fill(lerpColor(#183878,C,.42+.31*sin(j*4+T*5)));
    triangle(0,0,x,y,r*cos(b),r*sin(b));
  }
  for(int k=0;k<7;k++){
    push();rotate(k*TAU/7);
    float px=0,py=0;
    for(int j=1;j<=6;j++){
      float q=sat(2*T-j*.082);
      float x=random(-5,5)*q,y=-r*(j/6)*q;
      stroke(255,201);strokeWeight(1.26);line(px,py,x,y);
      line(x,y,x+5*q,y+q*3);px=x;py=y;
    }
    pop();
  }
  noFill();strokeWeight(2);stroke(#C3FFFF);glow(C,6);
  circle(0,0,2*r);arc(0,0,r*1.72,r*1.72,3.6,4.44);
  glow(0,0);snow(0,23);`
  ],
  [
    "冷気の息",
    "#75E6FF",
    22,
    "扇状に広がる氷霧",
    `// 風下ほど流線間隔が広がる
  int n=int(param("流線",26,10,39));
  for(int k=0;k<n;k++){
    float u=(T*1.4+random(1))%1;
    float s=random(-1,1),x=-51+u*98,y=s*46*pow(u,1.25);
    noFill();strokeWeight(1+5*u);
    stroke(C,126*sin(PI*u));bezier(-47,0,-17,y*.04,x-14,y*1.16,x,y);
    prism(x,y,1.57+s*.5,9*sin(PI*u),2,cos(k));
    dotLight(x,y,sin(PI*u));
  }
  flare(-48,0,7);`
  ],
  [
    "氷輪の花",
    "#6CCFFF",
    23,
    "二層の氷刃が開く",
    `// 内外で逆向きに回転
  int n=int(param("花弁",12,6,16));
  for(int i=0;i<n;i++){
    float a=TWO_PI*i/n;
    prism(0,0,a+T*1.3,(45+7*cos(i*3))*ease(T*3),9,cos(a));
  }
  for(int j=0;j<6;j++)prism(0,0,PI*j/3-T,30*ease(3*T-.43),6,-1);
  flare(0,0,8);snow(0,31);`
  ],
  [
    "凍土の波",
    "#46D6F7",
    24,
    "地表を走る凍結前線",
    `// 氷の波紋が通った場所に杭を残す
  int n=int(param("氷の杭",16,8,22));
  float r=52*ease(T*1.47);
  noFill();stroke(C);strokeWeight(2);ellipse(0,17,2*r,r*.86);
  for(int i=0;i<n;i++){
    float a=TAU*i/n;
    float q=ease((T-i*.018)*2.2);
    float x=r*.87*cos(a),y=18+r*.42*sin(a);
    prism(x,y,.22*cos(a),random(17,41)*q,6,cos(4*a));
    dotLight(x,y,q*.89);
  }
  prism(0,22,.06,70*ease(T*3),14,.3);snow(0,18);`
  ],
  [
    "霰の群れ",
    "#86EBFF",
    26,
    "氷粒が斜めに降り注ぐ",
    `// 角張った粒と斜めの尾
  int n=int(param("霰の数",32,10,48));
  for(int j=0;j<n;j++){
    float u=(random(1)+T*random(.9,2.1))%1;
    float x=random(-34,34)+17-34*u, y=-51+98*u;
    float r=random(2,7)*sin(PI*u);
    stroke(C,159*sin(PI*u));strokeWeight(r*.57);line(x,y,x+4*r*.36,y-r*4);
    prism(x,y+r,0,2*r,r*.74,cos(j));dotLight(x,y,r*.076);
  }
  snow(-20,28);`
  ]
];
var frost = { helpers: helpers2, presets: presets3 };

// effects-slash.js
var helpers3 = `
// 二次曲線の接線から法線を求め、刃先と消えていく尾の間に帯を作る
void blade(float x,float y,float hx,float hy,float ex,float ey,float width,float age,color tint){
  if(age<=0 || age>=1)return;
  float head=ease(age*2.33);
  float tail=sq(sat((age-.30)/.70));
  float size=width*pow(sin(PI*pow(age,.71)),.73);
  push();noStroke();
  for(int pass=0;pass<4;pass++){
    float left=pass==0?-.64:(pass==1?-.46:(pass==2?.05:-.92));
    float right=pass==0?.52:(pass==1?.43:(pass==2?.33:-.86));
    if(pass==0){glow(tint,6);fill(tint,127);}
    if(pass==1){glow(0,0);fill(tint,213);}
    if(pass==2)fill(#FFFFFF,253);
    if(pass==3)fill(tint,211);
    beginShape();
    for(int k=0;k<42;k++){
      float f=k<=20?k/20:(41-k)/20;
      float q=lerp(tail,head,f);
      float px=lerp(lerp(x,hx,q),lerp(hx,ex,q),q);
      float py=lerp(lerp(y,hy,q),lerp(hy,ey,q),q);
      float vx=lerp(hx-x,ex-hx,q),vy=lerp(hy-y,ey-hy,q);
      float m=size*pow(sin(PI*f),.72)*(.47+.85*f)*(k<=20?left:right)/max(1,mag(vx,vy));
      vertex(px-vy*m,py+vx*m);
    }
    endShape(CLOSE);
  }
  pop();
}
void chips(float angle,float t){
  for(int i=0;i<25;i++){
    float q=sat((t-random(0,.24))*random(1.03,1.57));
    float f=random(-1,1)*46,h=random(-33,33)*q;
    float x=cos(angle)*f-h*sin(angle);
    float y=sin(angle)*f+h*cos(angle);
    dotLight(x,y,random(.3,1.2)*sin(PI*q));
  }
}
`;
var presets4 = [
  [
    "袈裟斬り",
    "#34C5FF",
    18,
    "肩口から斜めに一閃",
    `// 斜めに切り下ろし、刃の後ろに細い残像を残す
  float bend=param("反り",39,4,52);
  blade(-49,-47,bend,-bend,47,49,19,T+.035,C);
  blade(-39,-49,bend+9,-bend,50,34,3,T-.032,#B4FAFF);
  chips(.77,T);`
  ],
  [
    "水平一文字",
    "#FF9C29",
    16,
    "横に走る居合い抜き",
    `// 一瞬で引き抜いた刃の先を光らせる
  float y=param("高さ",0,-24,24);
  blade(-58,y+6,8,y-11,59,y-3,11,T+.05,C);
  blade(-47,y+12,15,y,46,y+6,2.6,T-.06,#FF482A);
  flare(-48+93*ease(2.31*T),y-3,8*sat(1-T));
  chips(0,T);`
  ],
  [
    "十字斬り",
    "#FF4579",
    21,
    "二太刀が時間差で交差",
    `// 二撃目が一撃目を横切る
  float delay=param("二撃目",.19,.09,.38,.01);
  blade(-46,-47,6,-8,46,46,13,T+.02,C);
  blade(46,-46,-8,-7,-46,46,16,(T-delay)/(1-delay),#FFD96D);
  flare(0,-4,12*sat(1-abs(T-delay-.19)*5));
  chips(T>delay?-.78:.78,T);`
  ],
  [
    "三連爪",
    "#C171FF",
    21,
    "三本の爪が平行に走る",
    `// 三筋の爪痕の長さと間隔をずらす
  float gap=param("間隔",14,8,17);
  for(int k=-1;k<=1;k++){
    float f=k*gap*.71;
    blade(-41+f,40+f,-44+f,-41+f,42+f,-38+f,11-abs(k)*2,T-k*.05,C);
  }
  chips(-.78,T);`
  ],
  [
    "円月斬",
    "#12E9C4",
    26,
    "全周を切り払う回転",
    `// 刃先の角度に合わせて軌跡を巻き取る
  float r=param("半径",40,24,44);
  float a=ease(1.39*T)*TAU*1.32;
  float length=5.68*sat(2*T+.11)*sat((1-T)*2.37);
  push();rotate(a);
  for(int j=0;j<3;j++){
    noStroke();fill(j==0?C:(j==1?#E4FFFF:C),j==2?157:242);
    if(j==0)glow(C,5);else glow(0,0);
    beginShape();
    for(int k=0;k<98;k++){
      float f=k<49?k/48:(97-k)/48;
      float b=-length*f;
      float w=sin(PI*pow(f,.58))*(j==0?16:(j==1?6:1.8));
      float d=r+(j==2?9:0)+(k<49?2:-w);
      vertex(d*cos(b),d*sin(b));
    }
    endShape(CLOSE);
  }
  pop();
  for(int i=0;i<21;i++){
    float b=a-random(.12,5.6),d=r+random(-15,12);
    dotLight(d*cos(b),d*sin(b),random(.4,1.4)*sin(PI*T));
  }`
  ],
  [
    "斬り上げ",
    "#84EE5E",
    19,
    "下から反り上がる曲線",
    `// 下端からすくい、鋭く振り上げる
  float h=param("軌道の深さ",67,36,77);
  blade(-52,16,46,h,28,-56,23,T+.04,C);
  blade(-37,27,53,49,37,-47,5,T-.065,#FFFA8B);
  chips(-.88,T);`
  ],
  [
    "唐竹割り",
    "#FF342F",
    16,
    "真上から縦に振り下ろす",
    `// 厚い刃を振り下ろし左右に火花を散らす
  float w=param("刃幅",21,8,27);
  blade(0,-59,-6,-16,0,55,w,T+.044,C);
  for(int s=-1;s<=1;s+=2){
    blade(6*s,-46,23*s,-3,3*s,52,4,T-.04,#FFB459);
  }
  flare(0,42,13*sat(1-abs(T-.43)*5));
  chips(HALF_PI,T);`
  ],
  [
    "燕返し",
    "#6994FF",
    25,
    "往路と復路で弧を描く",
    `// 切り抜けた先から折り返す
  float delay=param("折り返し",.28,.12,.42,.01);
  blade(-49,29,-2,-56,49,-17,14,T+.045,C);
  blade(49,-17,5,48,-49,-26,12,(T-delay)/(1-delay),#FF5FE8);
  flare(46,-17,7*sat(1-abs(T-delay)*6));
  chips(-.45,T);`
  ],
  [
    "乱れ斬り",
    "#FFE567",
    22,
    "角度の異なる高速連撃",
    `// 斬りつける角度と中心からの距離を毎回変える
  int n=int(param("斬撃数",8,4,10));
  for(int i=0;i<n;i++){
    float q=(T-.6*i/n)/.46;
    push();rotate(random(PI)+i*2.4);
    float h=random(-19,19);
    blade(-49,h,0,random(-32,32),49,h,random(5,11),q,i%2==0?C:#FF5348);
    pop();
  }
  chips(T*7,T);`
  ],
  [
    "双牙斬",
    "#FF7349",
    20,
    "両側から挟み切る",
    `// 二振りの曲刀が鏡像を描く
  float opening=param("開き",69,42,76);
  for(int s=-1;s<=1;s+=2){
    push();scale(s,1);
    blade(2,-51,opening,-12,1,52,16,T+.023,C);
    blade(14,-41,opening+12,-2,11,45,3.4,T-.06,#FFF4AD);
    pop();
  }
  chips(HALF_PI,T);
  flare(0,45,8*sat(1-abs(T-.39)*6));`
  ]
];
var slash = { helpers: helpers3, presets: presets4, fps: 60 };

// effects-impact.js
var helpers4 = `
// 打点に向かう線と、そこから伸びる太い角。芯を残して急速に縮める
void hit(float x,float y,float angle,float r,float w,int n,color c){
  if(r<=.05)return;
  push();translate(x,y);rotate(angle);scale(1,w);
  noStroke();
  for(int p=0;p<3;p++){
    float s=p==0?1:(p==1?.81:.56);
    fill(p==0?c:(p==1?lerpColor(c,#FFFFFF,.48):#FFFFFF));
    if(p==0)glow(c,4);else glow(0,0);
    beginShape();
    for(int k=0;k<2*n;k++){
      float a=PI*k/n;
      float d=k%2==0?.79+.21*cos(7.41*k):.36+.07*sin(k*5);
      vertex(r*s*d*cos(a),r*s*d*sin(a));
    }
    endShape(CLOSE);
  }
  pop();
}
void scatter(float x,float y,float t,float reach,float bias){
  if(t<0)return;
  push();noFill();
  for(int j=0;j<23;j++){
    float a=random(TAU),q=sat(t*random(1.01,1.54));
    float d=reach*random(.59,1);
    float dx=d*(cos(a)+bias),dy=d*sin(a);
    float h=ease(q*1.6),f=h-.34*(1-q);
    if(q>=1)continue;
    stroke(C,224*(1-q));strokeWeight(2.1*(1-q));
    line(x+dx*f,y+dy*f,x+dx*h,y+dy*h);
    dotLight(x+dx*h,y+dy*h,1.17*(1-q));
  }
  pop();
}
`;
var presets5 = [
  [
    "正拳突き",
    "#FF9B15",
    11,
    "まっすぐ突き抜ける衝撃",
    `// 速度線が一点へ集まり、命中後は前へ抜ける
  int rays=int(param("速度線",13,6,20));
  float x=-41+52*ease(T*6);
  for(int i=0;i<rays;i++){
    float y=random(-20,20);
    stroke(C,202*sat(1.25-2*T));strokeWeight(random(.6,3));
    line(-55+random(16),y,x,y*.4);
  }
  hit(x,0,.1,40*ease(.25+5*T)*sat(1.27-2*T),.88,11,C);
  scatter(10,0,T-.09,35,.33);`
  ],
  [
    "横殴り",
    "#FE5740",
    13,
    "横向きに潰れる打点",
    `// 左側の衝突面が扁平になり、右に押し出される
  float pushDist=param("押し込み",29,16,36);
  float x=-18+pushDist*ease(T*2.85);
  for(int j=0;j<3;j++){
    float u=sat(T*1.26-j*.07);
    noFill();stroke(C,255*(1-u));strokeWeight(4*(1-u));
    ellipse(x+8*j,0,12+15*u,106*ease(2.6*u));
  }
  hit(x-6,0,HALF_PI,45*sat(1.38-2.3*T),.5,10,C);
  scatter(x,0,T,27,.81);`
  ],
  [
    "アッパー",
    "#FFBB45",
    15,
    "下から突き上げる打点",
    `// 先行する打点と弧状の圧力線
  float h=param("突き上げ",74,36,78);
  float q=ease(T*2.2),y=31-h*q;
  for(int j=-3;j<=3;j++){
    noFill();stroke(C,195*(1-T));strokeWeight(2+.46*j);
    bezier(-36+j*4,49,16+j*9,50,26+j*6,20,2+j*4,y);
  }
  hit(2,y,-HALF_PI,28*sat(1.36-1.65*T),1.13,9,C);
  scatter(1,y,T,20,0);`
  ],
  [
    "叩きつけ",
    "#F8813A",
    16,
    "地面に響く重い一撃",
    `// 落下軌跡を止めて横向きに圧力を逃がす
  int count=int(param("飛び石",22,6,38));
  float v=sat(T*4.6);
  float y=-35+62*v*v;
  for(int j=-3;j<=3;j++){
    stroke(C,223*sat(1.47-3*T));strokeWeight(2.5);
    line(j*5,max(-52,y-56),j*2,y);
  }
  hit(0,y,0,(19+34*v)*sat(1.58-2*T),.53,13,C);
  float u=sat((T-.21)*1.32);
  noFill();stroke(#FFEDBC,231*(1-u));strokeWeight(2);ellipse(0,31,116*ease(2*u),26*ease(2*u));
  for(int k=0;k<count;k++){
    float x=random(-57,57)*ease(u),z=31-random(12,65)*4*u*(1-u);
    float r=random(2,6)*sin(PI*u);
    noStroke();fill(lerpColor(#AD5444,C,random(1)));triangle(x-r,z,x+r,z+r,x+r*.55,z-r);
    dotLight(x,z,sin(PI*u));
  }`
  ],
  [
    "連打",
    "#FF7264",
    19,
    "高速で移る打点",
    `// 打点ごとに独立した収縮と飛沫
  int n=int(param("ヒット数",7,3,10));
  for(int j=0;j<n;j++){
    float q=(T-j*.69/n)/.36;
    float x=32*cos(4.3*j+1),y=31*sin(2.29*j);
    if(q<0 || q>1)continue;
    hit(x,y,j*.84,28*sat(1-q),.95,8,j%2==0?C:#FFE86F);
    scatter(x,y,q,23,0);
  }`
  ],
  [
    "骨砕き",
    "#FFDB84",
    15,
    "打点から走るひび割れ",
    `// 打ち込んだ場所から亀裂が三段に分岐する
  int n=int(param("亀裂の数",9,5,14));
  for(int k=0;k<n;k++){
    float a=TAU*k/n+random(-.25,.25);
    push();rotate(a);
    float len=random(34,54)*ease(T*3);
    float ox=0,oy=0;
    for(int j=1;j<=7;j++){
      float x=len*j/7,y=random(-6,6);
      stroke(C);strokeWeight((8-j)*.58);line(ox,oy,x,y);
      stroke(#26172A);strokeWeight((8-j)*.33);line(ox,oy,x,y);
      if(j==4){
        stroke(C,184);strokeWeight(1.13);line(x,y,x+3,y+12);line(x+3,y+12,x+11,y+15);
      }
      ox=x;oy=y;
    }
    pop();dotLight(len*cos(a),len*sin(a),.68);
  }
  hit(0,0,T,35*sat(1.3-2.49*T),1,10,C);`
  ],
  [
    "受け止め",
    "#5FDBFF",
    15,
    "盾で弾き返す衝撃",
    `// 多角形の防御面で火花が逆方向へ折れ返る
  int sides=int(param("盾の辺",6,4,9));
  for(int j=0;j<3;j++){
    push();translate(14+j*5,0);scale(.51,1);
    stroke(C,235-60*j);strokeWeight(2.55);
    fill(C,29);beginShape();
    for(int k=0;k<sides;k++){
      float a=TWO_PI*k/sides+.13*sin(22*T);
      vertex(44*cos(a),44*sin(a));
    }
    endShape(CLOSE);pop();
  }
  float x=-38+31*ease(T*6);
  hit(x,0,HALF_PI,36*sat(1.45-2.4*T),.69,10,#FFF39A);
  scatter(-6,0,T,33,-.57);`
  ],
  [
    "急所打ち",
    "#FD3462",
    12,
    "一点に収束する強打",
    `// 遠くから集中線を集めて四方へ反射
  int count=int(param("集中線",29,12,50));
  for(int j=0;j<count;j++){
    push();rotate(TAU*(j+random(-.3,.3))/count);
    float a=12+38*abs(T-.24),b=random(44,59);
    noStroke();fill(C,172*(1-T));
    triangle(a,0,b,-random(1,3),b,random(1,3));pop();
  }
  hit(0,0,.4,36*sat(1.45-2.62*T),1,9,C);
  push();rotate(-.63);flare(0,0,26*sat(1-abs(T-.26)*3.4));pop();
  scatter(0,0,T-.2,49,0);`
  ],
  [
    "挟撃",
    "#FFA139",
    14,
    "左右から同時に衝突",
    `// 両側から押しつぶし、上下へ衝撃を逃がす
  float d=param("突進距離",46,25,49)*sq(1-sat(T*3.6));
  for(int side=-1;side<=1;side+=2){
    push();scale(side,1);
    for(int j=-3;j<=3;j++){
      stroke(C,165);strokeWeight(2.1);
      line(54,7*j,6+d,j*2.2);
    }
    hit(6+d,0,HALF_PI,16+17*sat(1-d/13),.6,7,C);
    pop();
  }
  hit(0,0,HALF_PI,55*sat(1-abs(T-.31)*3.1),.33,8,#FFE196);
  scatter(0,0,T-.22,44,0);`
  ],
  [
    "震脚",
    "#E3A16C",
    19,
    "重い踏み込みと三重の震動",
    `// 接地点を中心に三重の波と土埃が広がる
  float scaleWave=param("波の幅",112,60,116);
  for(int i=0;i<3;i++){
    float q=sat(T*1.36-.134*i);
    stroke(lerpColor(C,#FFFFFF,.3*i),250*(1-q));noFill();strokeWeight(3.2*(1-q));
    ellipse(0,13,scaleWave*ease(q),63*ease(q));
  }
  for(int k=0;k<28;k++){
    float a=TAU*k/28,q=sat(T*random(1.01,1.68));
    float x=47*cos(a)*ease(q),y=13+21*sin(a)*ease(q)-31*sin(q*PI);
    noStroke();fill(C,113*(1-q));circle(x,y,random(5,19)*sin(PI*q));
    dotLight(x,y,.78*sin(PI*q));
  }
  hit(0,13,0,31*sat(1-1.6*T),.68,13,C);`
  ]
];
var impact = { helpers: helpers4, presets: presets5, fps: 60, symbol: "菱形" };

// node-effects.js
var common3 = `float T=0, U=1;
color C=#FFFFFF;
float sat(float x){return constrain(x,0,1);}
float ease(float x){return 1-sq(1-sat(x));}
void dotLight(float x,float y,float s){
  if(s>.01)outPoint("光点",x*U,y*U,s*U);
}
void flare(float x,float y,float r){
  if(r<=.1)return;
  push();translate(x,y);noStroke();blendMode(ADD);
  for(int j=6;j>0;j--){
    fill(C,21);circle(0,0,j*r*.5);
  }
  fill(C,200);circle(0,0,r);
  glow(C,4);fill(255);
  quad(-r*1.82,0,0,-r*.16,r*1.82,0,0,r*.16);
  quad(0,-r*1.32,-r*.18,0,0,r*1.32,r*.18,0);
  pop();
}
`;
function build(graphOf2, group, [name, accent, pose2, hint, body]) {
  const code = common3 + group.helpers + `
void draw(){
  clear();randomSeed(seed);
  T=progress;
  U=min(width,height)/128*param("規模",100,25,130)/100;
  C=picker("主色",${accent});
  translate(width/2,height/2);scale(U);
  noFill();noStroke();blendMode(BLEND);strokeWeight(1);
  ${body}
  outColor("光の色",lerpColor(C,#FFFFFF,.57));
  outNumber("残光",sat((1-T)*3.7));
}`;
  const graph = graphOf2(
    name,
    [
      ["script", 0, 20, {}, code],
      ["paint", 259, 155, { 形: group.symbol || "星", 直径: 4.5, 発光: 4 }],
      ["blend", 511, 0],
      ["move", 777, 18],
      ["output", 1039, 38]
    ],
    [
      [1, "光点", 2, "点群"],
      [1, "光の色", 2, "色"],
      [1, "画像", 3, "背景"],
      [2, "画像", 3, "前景"],
      [3, "画像", 4, "画像"],
      [1, "残光", 4, "不透明度"],
      [4, "画像", 5, "画像"]
    ],
    48
  );
  graph.fps = group.fps || 30;
  return graph;
}
var effectPoses = { ...plumePoses };
for (const set of [lightning3, frost, slash, impact]) {
  for (const [name, , pose2, hint] of set.presets) effectPoses[name] = [pose2, hint];
}
function makeEffects(graphOf2) {
  const plumes = new Map(plumeGraphs(graphOf2).map((g) => [g.name, g]));
  function take(name) {
    const g = plumes.get(name);
    if (!g) throw Error(name);
    plumes.delete(name);
    return g;
  }
  const extra = (set) => set.presets.map((preset) => build(graphOf2, set, preset));
  const groups = {
    explosions: [
      "火球炸裂",
      "破片爆発",
      "地表爆発",
      "連鎖爆破",
      "きのこ雲",
      "二段爆発",
      "横向き爆発",
      "爆炎の殻",
      "空中炸裂",
      "油槽爆発"
    ].map(take),
    lightning: [take("雷電炸裂"), ...extra(lightning3)],
    frost: [take("氷晶破砕"), ...extra(frost)],
    slash: extra(slash),
    impact: extra(impact)
  };
  return { groups, other: [...plumes.values()] };
}

// node-samples.js
var phoenix = `// 翼の付け根から風切羽まで、羽ばたきの位相をずらす
void draw(){
  clear();
  float t=TWO_PI*phase;
  int count=int(param("羽の枚数",13,8,18));
  float beat=param("羽ばたき",19,6,23);
  color flame=picker("翼の色",#FF3414);
  float y=4*sin(t*2);
  translate(64,61+y);
  noStroke();
  // 炎の尾
  for(int j=-3;j<=3;j++){
    for(int k=33;k>=0;k--){
      float q=k/33;
      float x=12*j*q+q*9*sin(7*q-t*2+j);
      float h=q*(52-abs(j)*6);
      fill(lerpColor(#FF182B,#FFCE25,1-q),190);
      circle(x,h,1+7*(1-q));
    }
  }
  for(int side=-1;side<=1;side+=2){
    push();
    scale(side,1);
    for(int i=count-1;i>=0;i--){
      float u=i/(count-1);
      float x=53-31*u*u;
      float h=-29+51*u+beat*sin(2*t-1.6*u);
      float bend=-12+beat*0.58*sin(2*t-0.48);
      fill(lerpColor(flame,#FFA519,u*0.64),246);
      beginShape();
      vertex(1,2);
      bezierVertex(10,bend-7,31,bend+u*20,x,h);
      bezierVertex(x-6,h+15,17,10+u*5,2,5);
      endShape(CLOSE);
      fill(lerpColor(#FF8335,#FFF392,u));
      triangle(1,1,13,bend*0.5+10*u,x-3,h+4);
      if(i%2==0)outPoint("火の粉",side*(x-2),h+y-4,0.56+0.35*cos(t*4+i));
    }
    for(int k=0;k<8;k++){
      float u=k/8;
      fill(#FFF085);
      ellipse(6+u*19,1+u*(-11+9*sin(2*t-.4)),7,7-u*5);
    }
    pop();
  }
  glow(#FF8B10,6);
  fill(#FFF5B4);
  ellipse(0,-2,12,28);
  triangle(-4,-6,4,-5,0,38);
  ellipse(1,-16,9,16);
  triangle(-2,-17,-8,-28,2,-20);
  triangle(0,-18,10,-15,4,-13);
  fill(#CC3111);circle(3,-18,2);
  glow(0,0);
  outColor("火花色",#FFE176);
}`;
var frost2 = `// 一つの枝を六方向に複製。枝先の座標は別の端子へ
void draw(){
  clear();
  translate(64,64);
  float t=phase*TWO_PI;
  float d=param("結晶半径",50,24,54);
  color c=picker("氷の色",#58CAFF);
  noFill();
  for(int j=0;j<6;j++){
    float a=PI*j/3;
    push();
    rotate(a);
    stroke(c);glow(c,5);strokeWeight(2.4);
    line(0,0,d,0);
    line(12,0,18,10.4);line(12,0,18,-10.4);
    noStroke();
    fill(c,82);quad(5,0,d*.57,-5,d*.85,0,d*.57,5);
    for(int k=0;k<4;k++){
      float h=d*(0.31+0.147*k);
      float s=(14-2*k)*(0.81+0.19*sin(t*2-k));
      for(int m=-1;m<=1;m+=2){
        stroke(c);strokeWeight(1.9);
        line(h,0,h+s,m*s);
        stroke(255);strokeWeight(.8);
        line(h,0,h+s,m*s);
        if(k<2)line(h+s*.6,m*s*.6,h+s,m*s*.56);
      }
    }
    stroke(255);line(0,0,d,0);
    fill(255);quad(d-9,0,d-4,-2,d,0,d-4,2);
    pop();
    outPoint("枝先",d*cos(a),d*sin(a),0.78+.25*sin(2*t+j*PI/3+t/6));
  }
  fill(255);noStroke();circle(0,0,6+3*sin(t*3));
  outNumber("回転角",60*phase);
}`;
var butterfly = `// 蝶の左右の翼を同じ模様で描き、羽ばたきで投影幅を変える
void draw(){
  clear();translate(64,64);
  float t=TWO_PI*phase;
  int flap=int(param("羽ばたき",3,1,7));
  color blue=picker("翅の色",#1ABFFF);
  float spread=.32+.68*pow(.5+.5*cos(t*flap),.66);
  rotate(.19*sin(t));
  for(int side=-1;side<=1;side+=2){
    push();scale(spread*side,1);
    noStroke();fill(#252062);
    beginShape();vertex(0,-3);
    bezierVertex(12,-29,44,-38,46,-34);
    bezierVertex(48,-24,41,-4,28,1);
    bezierVertex(42,15,29,25,22,31);
    vertex(22,40);vertex(15,28);
    bezierVertex(6,31,2,14,0,4);endShape(CLOSE);
    for(int i=0;i<6;i++){
      float u=i/5;
      fill(lerpColor(blue,#AE5CFF,u*.78),241);
      beginShape();vertex(2,0);
      bezierVertex(9,-12,21,-23+u*16,41-u*u*15,-30+u*29);
      bezierVertex(45-u*16,-24+u*27,25,-6+u*9,2,0);
      endShape(CLOSE);
      fill(lerpColor(blue,#F449F8,u));
      triangle(3,2,28-16*u,5+u*22,24-16*u,10+u*18);
      fill(#F7E9FF);circle(43-12*u*u,-27+u*23,2.5);
    }
    stroke(#24225F);strokeWeight(.9);
    for(int j=1;j<=5;j++)line(2,1,42-13*j/5,-29+6*j);
    noStroke();fill(#FDDC80);circle(20,19,7);
    fill(#252062);circle(20,19,4);
    fill(#ADFFFF);circle(21,18,1.8);
    fill(blue,170);triangle(2,-2,22,-17,19,-7);
    stroke(#DAE8FF);strokeWeight(.8);noFill();
    bezier(0,-12,3,-19,13,-23,10,-24);
    pop();
  }
  noStroke();fill(#C5F6FF);ellipse(0,0,4,29);circle(0,-12,6);
  outVector("飛行位置",10*sin(t),8*cos(2*t));
  for(int i=0;i<16;i++){
    float u=(phase+i/16)%1;
    outPoint("鱗粉",38*sin(i*13+u)+6*sin(t),-10+64*u,sin(PI*u));
  }
}`;
var cannon = `// 発射中だけ光線を合成し、反動をレンズの位置に返す
void draw(){
  clear();
  float t=phase;
  float kick=constrain(1-abs(t-.4)*9,0,1);
  float power=constrain(min(t*3,(1-t)*6),.16,1);
  float x=30-6*kick;
  color c=picker("主砲色",#1AF1FF);
  translate(x,64);
  noFill();strokeWeight(1.3);
  for(int j=0;j<3;j++){
    stroke(lerpColor(c,#8D41FF,j*.45),power*255);
    float r=22+12*j+6*sin(t*TWO_PI*3+j);
    ellipse(-j*6,0,r*.37,r);
  }
  noStroke();blendMode(ADD);
  for(int i=0;i<10;i++){
    fill(c,25*power);circle(0,0,4+(10-i)*4*power);
  }
  fill(255,255*power);circle(0,0,4+16*power);
  randomSeed(seed);
  for(int j=0;j<28;j++){
    float u=(random(1)+3*t)%1;
    float a=random(TWO_PI);
    stroke(c,210*power*(1-u));strokeWeight(1.3);
    line(22*u*cos(a),51*u*sin(a),20*u*cos(a),42*u*sin(a));
  }
  outImage("集光器");
  clear();noStroke();
  float d=param("ビーム幅",12,4,18)*(1+.16*cos(TWO_PI*8*t));
  float len=constrain((t-.34)*900,0,128-x);
  for(int i=5;i>=1;i--){
    fill(c,44);rect(0,-d*i*.22,len,d*i*.44);
  }
  fill(#FFFFFF);rect(0,-d*.24,len,d*.48);
  stroke(#9E89FF);strokeWeight(1.3);
  for(int m=-1;m<=1;m+=2){
    float y=0;
    for(int i=1;i<=13;i++){
      float z=m*d*random(.55,1.6);
      line((i-1)*len/13,y,i*len/13,z);
      y=z;
    }
  }
  outFlag("照射中", t>.34 && t<.84);
}`;
var water2 = `// 着水後の経過時間で二次の放物線と同心円を描く
void draw(){
  clear();
  translate(64,87);
  float q=phase;
  float hit=.32;
  float t=(q-hit)/(1-hit);
  color c=picker("水色",#36AAFF);
  float h=param("水柱の高さ",48,18,62);
  noFill();
  for(int j=0;j<3;j++){
    float u=(q+1-hit-j*.115)%1;
    float d=11+101*sqrt(u);
    stroke(c,220*(1-u));strokeWeight(2-u);glow(c,4);
    ellipse(0,0,d,d*.31);
    stroke(255,170*(1-u));strokeWeight(.7);
    arc(0,-1,d-3,d*.3,0,2.4);
  }
  glow(0,0);noStroke();
  if(t<0){
    float v=q/hit;
    float y=-68+64*v*v;
    fill(c);triangle(-6,y,0,y-16,6,y);circle(0,y,13);
    fill(255);ellipse(-2,y-2,3,5);
  }else{
    float r=10+38*t;
    float a=sin(PI*min(t*1.65,1));
    for(int side=-1;side<=1;side+=2){
      push();scale(side,1);
      fill(c,164*(1-t));
      beginShape();vertex(0,4);
      bezierVertex(r*.5,1,r*.65,-5,r,-h*a*.88);
      bezierVertex(r*.91,-2,r+7,0,r+4,1);
      endShape(CLOSE);
      fill(#AFFAFF);
      triangle(r*.53,0,r,-h*a*.9,r*.77,-5*a);
      pop();
    }
    fill(c,210*(1-t));ellipse(0,-h*a*.31,12,h*a*.72);
    fill(#EDFFFF);ellipse(-1,-h*a*.39,3,h*a*.41);
    randomSeed(seed);
    for(int i=0;i<23;i++){
      float u=constrain(t*random(1.03,1.95),0,1);
      float x=random(-53,53)*u;
      float y=-h*4*u*(1-u)*random(.42,1.21);
      outPoint("飛沫",x,23+y,random(.32,1)*sin(u*PI));
    }
  }
}`;
var jelly = `// 傘が縮んだ直後に上昇し、触手は遅れて追従
void draw(){
  clear();
  float t=TWO_PI*phase;
  float p=cos(t*2);
  float w=31+6*p;
  color c=picker("傘の色",#28EAD5);
  translate(64+6*sin(t),54+7*sin(2*t+.65));
  noFill();
  int n=int(param("触手の数",12,6,19));
  for(int i=0;i<n;i++){
    float a=PI*i/(n-1);
    float length=37+17*sin(i*5.2);
    float x=.76*w*cos(a),y=0;
    stroke(lerpColor(c,#CD5CFF,.6+.39*sin(i)),190);
    strokeWeight(1+sin(i)*.48);
    for(int k=1;k<=21;k++){
      float u=k/21;
      float x2=.76*w*cos(a)*(1-.32*u)+u*10*sin(t*2-6*u+i)+4*sin(11*u+t+i);
      float y2=length*u;
      line(x,y,x2,y2);
      x=x2;y=y2;
    }
  }
  noStroke();fill(c,103);
  float h=32-4*p;
  beginShape();vertex(-w,1);
  bezierVertex(-w,-h*1.54,w,-h*1.54,w,1);
  bezierVertex(w,8,-w,8,-w,1);endShape(CLOSE);
  noFill();strokeWeight(1);stroke(c,200);glow(c,4);
  for(int j=-3;j<=3;j++){
    float x=j*w/3;
    bezier(0,-h*1.14,x*.85,-h,x,-13,x,0);
  }
  strokeWeight(2);stroke(#AAFFFF);
  bezier(-w,1,-w,-h*1.54,w,-h*1.54,w,1);
  stroke(#C17CFF);ellipse(0,0,w*2,10);
  fill(#E5FFFF);noStroke();
  for(int k=0;k<13;k++){
    circle(w*cos(PI*k/12),5*sin(PI*k/12),2.5);
  }
  glow(0,0);fill(255,160);ellipse(-w*.45,-h*.83,7,3);
  randomSeed(seed);
  for(int k=0;k<12;k++){
    float u=(phase+random(1))%1;
    outPoint("気泡",random(-54,54),54-108*u,sin(PI*u));
  }
}`;
var hourglass = `// 上下の砂量と落下する粒を分け、最後に全体を反転
void draw(){
  clear();translate(64,64);
  float f=min(1,phase/.79);
  color sand=picker("砂の色",#FFBB44);
  color rim=picker("枠の色",#FFC67A);
  for(int side=-1;side<=1;side+=2){
    push();scale(1,side);
    stroke(#82DFFF);strokeWeight(1.4);fill(#387BCD,58);
    beginShape();vertex(-2,0);
    bezierVertex(-2,-9,-25,-15,-25,-36);
    vertex(25,-36);
    bezierVertex(25,-15,2,-9,2,0);endShape(CLOSE);
    noStroke();fill(rim);
    rect(-31,-44,62,6,2);rect(-26,-38,52,2);
    fill(#99542B);rect(-29,-40,58,2);
    fill(#FFEFAC);rect(-29,-44,58,1.5);
    for(int j=-1;j<=1;j+=2){
      fill(rim);rect(29*j-1.5,-38,3,38);
      circle(29*j,-34,6);circle(29*j,-4,6);
      fill(#FFFADE);circle(29*j-1,-35,2);
    }
    stroke(#BBFFFF,195);strokeWeight(1.5);noFill();
    bezier(-21,-33,-21,-25,-18,-21,-16,-19);
    pop();
  }
  noStroke();
  float a=sqrt(1-f);
  fill(sand);triangle(-20*a,-31*a,20*a,-31*a,0,0);
  fill(#FFF2A7);ellipse(0,-31*a,40*a,3*a);
  // 反転中は砂が首の方へ移動し、次の周の上室に続く
  float slip=constrain((phase-.89)/.11,0,1);
  float base=35-4*slip;
  float edge=(35-16*f)*(1-slip);
  float wide=14*f*(1-slip);
  float peak=(35-25*f)*(1-slip);
  fill(sand);quad(-20,base,20,base,wide,edge,-wide,edge);
  triangle(-wide,edge+.5,0,peak,wide,edge+.5);
  fill(#FFF2A7);ellipse(0,base,40,3*slip);
  triangle(-wide,edge,0,peak,0,peak+2*f*(1-slip));
  if(f<1){
    for(int k=0;k<15;k++){
      float y=(k/15+phase*5)%1;
      outPoint("砂粒",sin(k*2+phase*12),y*(35-25*f),1);
    }
  }
  float rot=constrain((phase-.79)/.21,0,1);
  outNumber("反転",180*rot*rot*(3-2*rot));
}`;
var vortex = `// 高さで半径を変え、手前と奥を明るさで区別
void draw(){
  clear();
  float t=phase*TWO_PI;
  int n=int(param("風の筋",12,5,22));
  color c=picker("風色",#47FF98);
  translate(64,64);
  for(int k=0;k<n;k++){
    float u=(k/n+phase)%1;
    float d=8+42*pow(u,1.3);
    float x=6*sin(t+u*6);
    float y=49-93*u;
    float a=k*2.4-t*3;
    float f=sin(PI*u);
    noFill();stroke(c,f*140);strokeWeight(1+u);
    arc(x,y,2*d,d*.38,a,a+4.2);
    noStroke();fill(c,188*f);
    beginShape();
    for(int j=0;j<=30;j++){
      float q=a+j*.11;
      vertex(x+d*cos(q),y+d*.2*sin(q)-j*.26);
    }
    for(int j=30;j>=0;j--){
      float q=a+j*.11;
      vertex(x+(d-2)*cos(q),y+d*.2*sin(q)-j*.26+sin(j*PI/30)*5);
    }
    endShape(CLOSE);
    stroke(#D5FFFA,230*f);strokeWeight(1);
    line(x+d*cos(a),y+d*.2*sin(a),x+d*cos(a+.29),y+d*.2*sin(a+.29));
    outPoint("舞う葉",x+d*cos(a),y+d*.2*sin(a),f);
  }
  outNumber("葉の向き",phase*720);
}`;
var leaf = `// 一枚の葉を描き、点群上で共有する
void draw(){
  clear();noStroke();
  fill(#B2FF40);
  beginShape();vertex(9,64);
  bezierVertex(43,9,80,28,119,64);
  bezierVertex(76,117,32,90,9,64);
  endShape(CLOSE);
  fill(#279954);triangle(12,64,105,64,58,83);
  stroke(#F0FFD3);strokeWeight(4);line(15,64,105,63);
}`;
var eclipse = `// 光球の周りの磁気ループと、手前を横切る月
void draw(){
  clear();
  float t=TWO_PI*phase;
  color c=picker("コロナ",#FF4D23);
  translate(64,64);
  noFill();blendMode(ADD);
  for(int i=0;i<56;i++){
    float a=i*TWO_PI/56;
    float l=6+16*pow(.5+.5*sin(t*3+i*13),2);
    push();rotate(a);
    stroke(c,163);strokeWeight(.8);
    bezier(34,-2,41+l,-5,35+l,12,32,7);
    stroke(#FFB618,113);line(35,0,37+l*.4,1);
    pop();
  }
  stroke(c);glow(c,9);strokeWeight(6);circle(0,0,72);
  noStroke();fill(#FFAB2E);circle(0,0,71);
  fill(#FFF2BC);circle(0,0,68);
  glow(0,0);
  outImage("太陽");
  clear();blendMode(BLEND);
  fill(#080722);circle(0,0,69);
  noFill();stroke(#AD85FF,194);strokeWeight(1.4);circle(0,0,68);
  stroke(#6342B7,83);strokeWeight(1);
  arc(0,0,62,62,2.3,4.5);
  outVector("月の位置",param("移動距離",18,0,23)*pow(sin(t),3),3*sin(t));
}`;
var lotus = `// 外弁から内弁へ、開く角度を少しずつ遅らせる
void petal(float r,float w,color c){
  noStroke();fill(c,231);
  beginShape();vertex(0,0);
  bezierVertex(-w*.9,-r*.22,-w*.58,-r*.66,0,-r);
  bezierVertex(w*.56,-r*.66,w*.9,-r*.22,0,0);endShape(CLOSE);
  fill(255,74);triangle(0,-2,0,-r,w*.34,-r*.52);
  noFill();stroke(255,150);strokeWeight(.8);
  bezier(0,-r,w*.56,-r*.66,w*.9,-r*.22,0,0);
}
void draw(){
  clear();translate(64,78);
  float t=phase*TWO_PI;
  color c=picker("花の色",#FF387E);
  noFill();strokeWeight(1);
  for(int k=0;k<3;k++){
    float u=(phase+k/3)%1;
    stroke(#6A99FF,160*(1-u));
    ellipse(0,6,57+55*u,13+22*u);
  }
  for(int row=0;row<3;row++){
    float u=.5+.5*sin(t-.55*row);
    for(int k=-3;k<=3;k++){
      push();
      rotate((.16+.42*u)*k*(1-row*.17));
      float r=50-8*row+3*cos(k*3);
      color col=lerpColor(c,#FFF3D4,.13+row*.25-.035*abs(k));
      petal(r,18+7*u,col);
      pop();
    }
  }
  randomSeed(seed);
  for(int j=0;j<20;j++){
    float u=(random(1)+phase)%1;
    outPoint("花粉",random(-45,45)*(.52+.48*u),8-u*64,random(.5,1.5)*sin(u*PI));
  }
}`;
function sparks(graphOf2, name, code, port, style, angle = null, light = null) {
  const nodes = [
    ["script", 0, 30, {}, code],
    ["paint", 255, 155, style],
    ["blend", 510, 0]
  ];
  const links = [
    [1, "画像", 3, "背景"],
    [1, port, 2, "点群"],
    [2, "画像", 3, "前景"]
  ];
  if (light) links.push([1, light, 2, "色"]);
  if (angle) {
    nodes.push(["move", 765, 55]);
    links.push([3, "画像", 4, "画像"], [1, angle, 4, "角度"]);
  }
  nodes.push(["output", 255 * nodes.length, 32]);
  links.push([nodes.length - 1, "画像", nodes.length, "画像"]);
  return graphOf2(name, nodes, links);
}
function extraGraphs(graphOf2) {
  return [
    sparks(graphOf2, "紅蓮の鳳凰", phoenix, "火の粉", { 形: "星", 直径: 8, 発光: 5 }, null, "火花色"),
    sparks(graphOf2, "雪華六紋", frost2, "枝先", { 形: "星", 直径: 10, 色: "#c5faff", 発光: 6 }, "回転角"),
    graphOf2(
      "胡蝶の舞",
      [
        ["script", 0, 60, {}, butterfly],
        ["move", 254, 0],
        ["paint", 254, 282, { 形: "星", 直径: 5, 発光: 5, 色: "#B1A1FF" }],
        ["blend", 508, 116],
        ["output", 758, 153]
      ],
      [
        [1, "画像", 2, "画像"],
        [1, "飛行位置", 2, "移動"],
        [1, "鱗粉", 3, "点群"],
        [2, "画像", 4, "背景"],
        [3, "画像", 4, "前景"],
        [4, "画像", 5, "画像"]
      ]
    ),
    graphOf2(
      "雷光砲",
      [
        ["script", 0, 0, {}, cannon],
        ["choose", 253, 202, { オン: 1, オフ: 0 }],
        ["blend", 506, 0],
        ["output", 758, 36]
      ],
      [
        [1, "集光器", 3, "背景"],
        [1, "画像", 3, "前景"],
        [1, "照射中", 2, "条件"],
        [2, "値", 3, "不透明度"],
        [3, "画像", 4, "画像"]
      ]
    ),
    graphOf2(
      "水鏡",
      [
        ["script", 0, 0, {}, water2],
        ["random", 0, 262, { 個数: 23, 最小: 0.55, 最大: 1.45 }],
        ["scale", 250, 185],
        ["paint", 500, 137, { 形: "円", 色: "#97F8FF", 直径: 5, 発光: 4 }],
        ["blend", 750, 0],
        ["output", 1e3, 35]
      ],
      [
        [1, "飛沫", 3, "点群"],
        [2, "数列", 3, "倍率列"],
        [3, "点群", 4, "点群"],
        [1, "画像", 5, "背景"],
        [4, "画像", 5, "前景"],
        [5, "画像", 6, "画像"]
      ]
    ),
    graphOf2(
      "深海の灯",
      [
        ["script", 0, 20, {}, jelly],
        ["time", 0, 260],
        ["wave", 255, 268, { 中心: 5, 振幅: 2 }],
        ["paint", 515, 160, { 形: "リング", 色: "#89D8FF", 発光: 4 }],
        ["blend", 765, 0],
        ["output", 1015, 42]
      ],
      [
        [1, "気泡", 4, "点群"],
        [2, "周期", 3, "周期"],
        [3, "値", 4, "直径"],
        [1, "画像", 5, "背景"],
        [4, "画像", 5, "前景"],
        [5, "画像", 6, "画像"]
      ]
    ),
    sparks(
      graphOf2,
      "時の砂",
      hourglass,
      "砂粒",
      { 形: "菱形", 直径: 2.5, 色: "#FFDF69", 発光: 3 },
      "反転"
    ),
    graphOf2(
      "翠の竜巻",
      [
        ["script", 0, 0, {}, vortex],
        ["script", 0, 292, {}, leaf],
        ["instance", 276, 186, { 幅: 12 }],
        ["blend", 536, 0, { 方法: "通常" }],
        ["output", 796, 38]
      ],
      [
        [1, "舞う葉", 3, "点群"],
        [1, "葉の向き", 3, "角度"],
        [2, "画像", 3, "原画"],
        [1, "画像", 4, "背景"],
        [3, "画像", 4, "前景"],
        [4, "画像", 5, "画像"]
      ]
    ),
    graphOf2(
      "金環日食",
      [
        ["script", 0, 30, {}, eclipse],
        ["move", 260, 180],
        ["blend", 520, 0, { 方法: "通常" }],
        ["output", 780, 44]
      ],
      [
        [1, "画像", 2, "画像"],
        [1, "月の位置", 2, "移動"],
        [1, "太陽", 3, "背景"],
        [2, "画像", 3, "前景"],
        [3, "画像", 4, "画像"]
      ]
    ),
    graphOf2(
      "蓮華開花",
      [
        ["script", 0, 0, {}, lotus],
        ["time", 0, 238],
        ["mix", 255, 205, { 始点: "#FFEB64", 終点: "#FF9CFF" }],
        ["paint", 505, 157, { 形: "星", 直径: 5, 発光: 5 }],
        ["blend", 755, 0],
        ["output", 1005, 44]
      ],
      [
        [1, "画像", 5, "背景"],
        [1, "花粉", 4, "点群"],
        [2, "周期", 3, "割合"],
        [3, "色", 4, "色"],
        [4, "画像", 5, "前景"],
        [5, "画像", 6, "画像"]
      ]
    )
  ];
}

// node-examples.js
var starCode = `// 中心を原点に、光の軌道と星を別々に作る
void draw() {
  clear();
  float r = param("半径",43,5,54);
  float t = TWO_PI * phase;
  float s = min(width, height) / 128;
  int n = int(param("頂点",9,3,24));
  translate(width/2, height/2);
  scale(s);
  rotate(t);
  noFill();
  blendMode(ADD);
  stroke(#347CFF, 145);
  glow(#1780FF, 5);
  strokeWeight(0.8);
  for (int j=0; j<4; j++) {
    beginShape();
    for (int i=0; i<240; i++) {
      float a = i*TWO_PI/240;
      float d = (r-9) * (0.73+0.23*cos(n*a+t*2+j*0.4));
      vertex(d*cos(a),d*sin(a));
    }
    endShape(CLOSE);
  }
  for (int k=0; k<n; k++) {
    float a = k*TWO_PI/n;
    float d = r+3*cos(3*t);
    stroke(#FFC474, 160);
    line(d*cos(a), d*sin(a), d*cos(a+2*TWO_PI/n), d*sin(a+2*TWO_PI/n));
    outPoint("星の位置", s*d*cos(a+t), s*d*sin(a+t),
             1+0.28*sin(t*3+a*2));
  }
  stroke(#FFE099);
  circle(0,0,2*d2(r,t));
  circle(0,0,2*d2(r,t)+5);
  stroke(#66FFFF);
  circle(0,0,18+4*sin(2*t));
  noStroke();
  fill(#A9FFFF);
  ellipse(0,0,25,3);
  ellipse(0,0,3,25);
  outColor("星の色",lerpColor(#48FCFF,#FFB1EC,0.5+0.5*sin(t)));
  outNumber("光の幅", s*(13+4*cos(3*t)));
}
float d2(float r, float t) {
  return r+3*cos(3*t);
}`;
var dust = `// ひとつの点群から、別の画像を2枚出力
void draw() {
  clear();
  translate(width/2,height/2);
  blendMode(ADD);
  noStroke();
  for(int i=0;i<pointCount("粒子");i++){
    float x=pointX("粒子",i);
    float y=pointY("粒子",i);
    fill(#AC43FF,80);
    circle(x,y,10);
  }
  outImage("光の粒");
  clear();
  for(int i=0;i<pointCount("粒子");i++){
    float x=pointX("粒子",i);
    float y=pointY("粒子",i);
    fill(#7AFFFF);
    ellipse(x,y,2,7);
    ellipse(x,y,7,2);
  }
  outImage("十字の星");
}`;
var sizes = `// 配列とベクトルを同時に出す
float[] sizes = new float[64];
void draw(){
  float t=TWO_PI*phase;
  for(int i=0;i<64;i++){
    sizes[i]=0.7+0.55*sin(t*2+i*0.41);
  }
  outList("波",sizes);
  outVector("変位",6*cos(t),6*sin(t));
}`;
function graphOf(name, nodes, links, count2 = 48) {
  return {
    version: 1,
    name,
    w: 128,
    h: 128,
    count: count2,
    fps: 24,
    seed: 17,
    nodes: nodes.map((args, i) => makeNode(i + 1, ...args)),
    links
  };
}
function fromSketch(recipe) {
  const g = graphOf(
    recipe.name,
    [
      ["script", 0, 0, recipe.values, recipe.code],
      ["output", 280, 45]
    ],
    [[1, "画像", 2, "画像"]]
  );
  for (const k of ["w", "h", "fps", "seed", "count"]) g[k] = recipe[k];
  return g;
}
var sampleGraphs = extraGraphs(graphOf);
var { groups: effectGroups, other: otherGraphs } = makeEffects(graphOf);
var explosionGraphs = effectGroups.explosions;
var quickGroups = makeStrikes(graphOf);
var groupNames = {
  explosions: "爆発",
  lightning: "雷",
  frost: "冷気",
  slash: "斬撃",
  impact: "打撃",
  originals: "作例",
  quickSlash: "シンプル斬撃",
  quickHit: "シンプル打撃"
};
var sampleGroups = { ...effectGroups, originals: sampleGraphs, ...quickGroups };
function groupOf(graph) {
  return Object.keys(sampleGroups).find((key) => sampleGroups[key].includes(graph));
}
var graphExamples = [
  graphOf(
    "星の紋章",
    [
      ["script", 0, 36, { 半径: 43, 頂点: 9 }, starCode],
      ["paint", 265, 155, { 形: "星", 発光: 7 }],
      ["blend", 530, 0],
      ["output", 790, 30]
    ],
    [
      [1, "星の位置", 2, "点群"],
      [1, "星の色", 2, "色"],
      [1, "光の幅", 2, "直径"],
      [1, "画像", 3, "背景"],
      [2, "画像", 3, "前景"],
      [3, "画像", 4, "画像"]
    ]
  ),
  graphOf(
    "光の波紋",
    [
      ["time", 0, 0],
      ["ring", 245, 40, { 個数: 32, 半径: 40 }],
      ["warp", 490, 80, { 強さ: 11, 周波数: 1.18 }],
      ["paint", 730, 0, { 形: "菱形", 色: "#ffb758", 直径: 8, 発光: 7 }],
      ["path", 730, 290, { 色: "#e44c9c", 太さ: 1.8 }],
      ["blend", 985, 150],
      ["output", 1235, 185]
    ],
    [
      [1, "角度", 2, "角度"],
      [2, "点群", 3, "点群"],
      [1, "周期", 3, "位相"],
      [3, "点群", 4, "点群"],
      [3, "点群", 5, "点群"],
      [5, "画像", 6, "背景"],
      [4, "画像", 6, "前景"],
      [6, "画像", 7, "画像"]
    ]
  ),
  graphOf(
    "星屑の渦",
    [
      ["time", 0, 0],
      ["scatter", 0, 242, { 個数: 60, 半径: 53 }],
      ["transform", 258, 150],
      ["script", 520, 116, {}, dust],
      ["blend", 780, 150],
      ["output", 1045, 195]
    ],
    [
      [1, "角度", 3, "角度"],
      [2, "点群", 3, "点群"],
      [3, "点群", 4, "粒子"],
      [4, "光の粒", 5, "背景"],
      [4, "十字の星", 5, "前景"],
      [5, "画像", 6, "画像"]
    ],
    72
  ),
  graphOf(
    "星の格子",
    [
      ["script", 0, 205, {}, sizes],
      ["grid", 0, 0, { 列: 8, 行: 8, 間隔: [13, 13] }],
      ["scale", 255, 30],
      ["transform", 510, 120],
      ["paint", 770, 40, { 形: "星", 色: "#9f80ff", 発光: 6, 直径: 12 }],
      ["output", 1025, 75]
    ],
    [
      [1, "波", 3, "倍率列"],
      [2, "点群", 3, "点群"],
      [3, "点群", 4, "点群"],
      [1, "変位", 4, "移動"],
      [4, "点群", 5, "点群"],
      [5, "画像", 6, "画像"]
    ]
  ),
  graphOf(
    "爆発の輪",
    [
      ["time", 0, 0],
      ["math", 260, 0, { B: 48 }],
      ["ring", 509, 0, { 個数: 12 }],
      ["burst", 510, 250, { 大きさ: 118 }],
      ["instance", 768, 120, { 幅: 35 }],
      ["output", 1025, 160]
    ],
    [
      [1, "進行度", 2, "A"],
      [2, "値", 3, "半径"],
      [1, "進行度", 4, "進行度"],
      [3, "点群", 5, "点群"],
      [4, "画像", 5, "原画"],
      [5, "画像", 6, "画像"]
    ],
    24
  ),
  fromSketch(examples[0]),
  ...sampleGraphs,
  ...Object.values(effectGroups).flat(),
  ...otherGraphs,
  ...Object.values(quickGroups).flat(),
  graphOf("新規グラフ", [["output", 550, 160]], [])
];

// painted-strikes.js
var moves = [
  ["flash", "crescent", "upswing", "cleave", "swallow", "orbit", "twin", "thrust", "cross", "hook"],
  ["jab", "repel", "drive", "hammer", "crush", "uppercut", "parry", "one-two", "split", "pulse"]
];
var paintedStrikes = Object.fromEntries(
  ["quickSlash", "quickHit"].map((key, row) => [
    key,
    quickGroups[key].map(({ name, w, h, count: count2, fps }, index2) => {
      const [peak, hint, hold, , , early] = quickPoses[name];
      return {
        key,
        row,
        index: index2,
        name,
        w,
        h,
        count: count2,
        fps,
        peak,
        hint: moves[row][index2] === "hook" ? "紫の鎌が内側へ巻き込む" : hint,
        hold,
        early,
        stroke: moves[row][index2],
        layers: row ? ["衝撃の余波", "打点", "火花と破片"] : ["刃の残光", "筆の軌跡", "刃先の光"]
      };
    })
  ])
);
var { min: min2, max: max2, round, abs: abs2, atan2, hypot, PI: PI2 } = Math;
var clamp2 = (n) => min2(1, max2(0, n));
var out = (t2) => 1 - (1 - clamp2(t2)) ** 2;
var fade = (t2) => 1 - clamp2(t2) ** 2;
var ctx = () => makeCanvas(128, 128).getContext("2d", { willReadFrequently: true });
function path2(id, x, y) {
  switch (id) {
    case "flash":
    case "thrust":
      return [x, y];
    case "crescent":
      return [atan2(y, x + 51), hypot(x + 51, y)];
    case "upswing":
      return [x - y, x + y];
    case "cleave":
      return [y, x];
    case "swallow":
      return [y < 0 ? x - 47 : 47 - x, y, y < 0 ? 0 : 1];
    case "orbit":
      return [atan2(-x, y), hypot(x, y)];
    case "twin":
      return [y - x, x + y, x + y < 0 ? 0 : 1];
    case "cross":
      return [y, x, abs2(x - y) < abs2(x + y) ? 0 : 1];
    case "hook":
      return [atan2(x + 10, 31 - y), hypot(x + 10, 31 - y)];
  }
}
function blade2(spec, pixels) {
  var _a;
  const { stroke, peak, hold, count: count2 } = spec;
  const parts = [];
  for (const p2 of pixels) {
    const [u, v, k = 0] = path2(stroke, p2.x, p2.y);
    if (stroke === "cross" && k === 1 && abs2(p2.x - p2.y) < 10 && abs2(p2.y) < 10) {
      (parts[0] ?? (parts[0] = { lo: Infinity, hi: -Infinity, points: [], widths: [] })).points.push({
        ...p2,
        u,
        v
      });
    }
    const part = parts[k] ?? (parts[k] = { lo: Infinity, hi: -Infinity, points: [], widths: [] });
    part.lo = min2(part.lo, u);
    part.hi = max2(part.hi, u);
    p2.u = u;
    p2.v = v;
    part.points.push(p2);
  }
  for (const part of parts) {
    for (const p2 of part.points) {
      p2.u = (p2.u - part.lo) / max2(1e-3, part.hi - part.lo);
      const bin = round(39 * p2.u);
      const span = (_a = part.widths)[bin] ?? (_a[bin] = [Infinity, -Infinity]);
      span[0] = min2(span[0], p2.v);
      span[1] = max2(span[1], p2.v);
      p2.span = span;
    }
    for (const p2 of part.points) {
      const [a, b] = p2.span;
      p2.edge = abs2(2 * p2.v - a - b) / (b - a + 1);
    }
  }
  const buffers = [ctx(), ctx(), ctx()];
  const tiles = buffers.map((g) => g.createImageData(128, 128));
  const offset = stroke === "twin" ? 1 : stroke === "swallow" ? 3 : stroke === "cross" ? 4 : 0;
  return (layers, i) => {
    const q = clamp2((i - peak - hold) / (count2 - 1 - peak - hold));
    for (const tile2 of tiles) tile2.data.fill(0);
    for (const [k, part] of parts.entries()) {
      const start2 = k === 1 ? offset : 0;
      const end = parts.length === 1 || k === 1 ? peak : stroke === "cross" ? spec.early : peak - offset;
      const h = clamp2((i - start2 + 0.7) / (end - start2 + 0.7));
      if (!h) continue;
      const head = h * (1.52 - 0.52 * h);
      const exit = parts.length === 2 && k === 0 ? clamp2(q * 1.36) : q;
      const tail = exit * (1.2 - 0.2 * exit);
      const width = 1 - 0.95 * exit ** 1.35;
      for (const { u, edge, color: color2, j } of part.points) {
        const reach = head - u;
        if (reach < 0) continue;
        const tip = h === 1 ? 1 : clamp2(12 * reach - 1.35 * edge + 0.22);
        const bank = clamp2(9 * (width - edge) + 1);
        const sweep = clamp2(7 * (u - tail) + 1 - 2 * edge * min2(exit * 6, 1));
        const opacity = bank * tip * sweep * fade(exit);
        const glint = clamp2(1 - abs2(reach - 0.07) / 0.135) * (1 - exit);
        const trace = 0.32 * tip * fade(exit) * clamp2(5 * (u - tail + 0.29)) * clamp2(exit * 12) * (1 - opacity);
        if (trace > 0) {
          tiles[0].data.set(color2, j);
          tiles[0].data[j + 3] = round(color2[3] * trace);
        }
        if (!opacity) continue;
        const d = tiles[1].data;
        d.set(color2, j);
        d[j + 3] = round(color2[3] * opacity);
        if (glint > 0) {
          const light = tiles[2].data;
          light[j] = light[j + 1] = light[j + 2] = 255;
          light[j + 3] = round(165 * glint * opacity * color2[3] / 255);
        }
      }
    }
    tiles.forEach((tile2, n) => {
      buffers[n].putImageData(tile2, 0, 0);
      layers[n].drawImage(buffers[n].canvas, -64, -64 + (n === 0 ? round(3 * q) : 0));
    });
  };
}
function partsOf(pixels, group) {
  const pieces = [];
  for (const p2 of pixels) {
    const k = group(p2), piece = pieces[k] ?? (pieces[k] = { g: ctx(), x: 0, y: 0, m: 0 });
    piece.buf ?? (piece.buf = piece.g.createImageData(128, 128));
    piece.buf.data.set(p2.color, p2.j);
    const weight = p2.color[3];
    piece.m += weight;
    piece.x += p2.x * weight;
    piece.y += p2.y * weight;
  }
  return pieces.map(({ g, x, y, m, buf }) => {
    g.putImageData(buf, 0, 0);
    return { image: g.canvas, x: x / m, y: y / m };
  });
}
function draw(g, part, x = 0, y = 0, sx = 1, sy = sx, turn = 0, alpha = 1) {
  if (!part || alpha <= 0 || sx <= 0 || sy <= 0) return;
  g.save();
  g.translate(part.x + x, part.y + y);
  g.rotate(turn);
  g.scale(sx, sy);
  g.globalAlpha = clamp2(alpha);
  g.drawImage(part.image, -64 - part.x, -64 - part.y);
  g.restore();
}
function impact2(spec, pixels, original) {
  const { stroke, peak, hold, count: count2 } = spec;
  const center = { image: original, x: 0, y: 0 };
  const split2 = {
    repel: ({ r }) => Number(r > 25),
    drive: ({ x }) => Number(x < -6),
    hammer: ({ x, y }) => abs2(x) < 9 + (31 - y) * 0.46 ? 0 : x < 0 ? 1 : 2,
    uppercut: ({ x, y }) => abs2(x) < max2(0, (46 - y) * 0.22) ? 0 : x < 0 ? 1 : 2,
    parry: ({ x, y }) => Math.floor(clamp2((atan2(y - 43, x + 40) + 1.57) / 1.58) * 4.99),
    "one-two": ({ x, y }) => Number(x - y > 0),
    split: ({ x, y, r }) => r < 14 ? 0 : 1 + Number(x > 0) + 2 * Number(y > 0),
    pulse: ({ x, y }) => abs2(x) + 1.4 * abs2(y) < 25 ? 0 : 1 + Number(x > 0)
  };
  const pieces = partsOf(
    pixels,
    split2[stroke] ?? (({ x, y }) => Math.floor((atan2(y, x) + PI2) * 4 / PI2) % 8)
  );
  const halo2 = ctx();
  halo2.drawImage(original, 0, 0);
  halo2.globalCompositeOperation = "source-in";
  halo2.fillStyle = "white";
  halo2.fillRect(0, 0, 128, 128);
  const white2 = { ...center, image: halo2.canvas };
  return ([back, body, front], i) => {
    const a = clamp2((i + 0.4) / (peak + 0.4));
    const q = clamp2((i - peak - hold) / (count2 - 1 - peak - hold)), e = out(q);
    const s = out(a), strength = fade(q), blink = clamp2(1 - 4 * q);
    if (stroke === "one-two") {
      const t2 = clamp2((i + 0.5) / (spec.early + 0.5)), u = clamp2((i - spec.early) / (peak - spec.early));
      const v = out(clamp2((i - peak + 3) / 3));
      draw(
        back,
        pieces[0],
        12 * (1 - t2) - 7 * e,
        -10 * (1 - t2) + 4 * e,
        t2 * (1 - 0.28 * u - 0.68 * e),
        t2 * (1 - 0.28 * u - 0.68 * e),
        -0.24 * e,
        (1 - 0.32 * u) * fade(q * 1.5)
      );
      draw(
        body,
        pieces[1],
        -18 * (1 - v) + 8 * e,
        15 * (1 - v) - 5 * e,
        v * (1 - 0.82 * e),
        v * (1 - 0.82 * e),
        0.3 * e,
        strength
      );
      if (v === 1) draw(front, pieces[1], 0, 0, 1 + 0.14 * e, 1 + 0.14 * e, 0, 0.48 * blink);
      return;
    }
    if (stroke === "split" || stroke === "parry") {
      const fan = stroke === "parry";
      pieces.forEach((p2, k) => {
        const x = p2.x + (fan ? 40 : 0), y = p2.y - (fan ? 43 : 0);
        const sign = k % 2 ? -1 : 1;
        const expand = fan ? 0.18 : 0.58;
        const t2 = (s - 1) * 0.79 + expand * e;
        const size = (0.25 + 0.75 * s) * (1 - 0.83 * q);
        if (!fan && k === 0) draw(body, p2, 0, 0, s * blink);
        else
          draw(
            k % 2 ? front : back,
            p2,
            x * t2 + sign * 3 * q,
            y * t2 + (fan ? 5 : 17) * q * q,
            size,
            size,
            sign * e * (fan ? 0.23 : 1.63),
            strength
          );
      });
      if (fan) draw(body, white2, 0, 0, 1, 1, 0, 0.42 * blink * s ** 8);
      return;
    }
    if (stroke === "repel" || stroke === "pulse") {
      const ring3 = stroke === "repel";
      draw(body, pieces[0], 0, 0, s * blink, s * blink, ring3 ? 0.8 * e : 0);
      const scale = s * (1 + (ring3 ? 0.29 : 0.07) * e);
      for (let k = 1; k < pieces.length; k++) {
        draw(
          back,
          pieces[k],
          ring3 ? 0 : (k === 1 ? -4 : 4) * e,
          0,
          scale,
          ring3 ? scale : s * (1 - 0.84 * e),
          ring3 ? 0.76 * e : 0,
          (1 - 0.58 * q) * strength
        );
      }
      draw(front, white2, 0, 0, 1, 1, 0, 0.33 * s ** 9 * blink);
      return;
    }
    if (stroke === "drive") {
      draw(
        back,
        pieces[1],
        -7 * (1 - s) + 42 * e,
        0,
        0.86 + 0.14 * s - 0.48 * e,
        s * (1 - 0.91 * e),
        0,
        fade(q * 1.25)
      );
      draw(
        body,
        pieces[0],
        -47 * (1 - s) + 14 * e,
        0,
        s * (1 - 0.61 * e),
        s * (1 - 0.86 * e),
        0,
        strength
      );
    } else if (stroke === "hammer" || stroke === "uppercut") {
      const up = stroke === "uppercut", cy = up ? 39 : 27, direction = up ? -1 : 1;
      const sx = s * (1 + (up ? -0.77 : 0.17) * e), sy = (0.36 + 0.64 * s) * (1 - (up ? 0.64 : 0.93) * e);
      if (q === 0) {
        draw(body, center, 0, (1 - sy) * cy - 30 * (1 - s) * direction, sx, sy, 0, s);
      } else {
        const main = pieces[0];
        draw(body, main, 0, (1 - sy) * (cy - main.y) - (up ? 43 : 0) * e, sx, sy, 0, fade(1.3 * q));
        for (const k of [1, 2]) {
          const sign = k === 1 ? -1 : 1;
          draw(
            back,
            pieces[k],
            sign * (up ? 21 : 25) * e,
            (up ? -34 : -11) * e + 9 * q * q,
            1 - 0.75 * q,
            1 - 0.9 * q,
            sign * 0.53 * e,
            strength
          );
        }
      }
    } else {
      const big = stroke === "crush";
      if (q === 0) draw(body, center, 0, 0, s, s, (1 - s) * -0.31);
      else {
        draw(body, center, 0, 0, 1 - 0.83 * e, 1 - 0.83 * e, 0.27 * e, clamp2(1 - 2.5 * q));
        pieces.forEach((p2, k) => {
          const dist = hypot(p2.x, p2.y) || 1;
          const fly = (big ? 30 : 34) * e;
          const size = 1 - 0.92 * e;
          draw(
            back,
            p2,
            p2.x / dist * fly,
            p2.y / dist * fly,
            size,
            size,
            (k % 2 ? 1 : -1) * q * 0.54,
            strength
          );
        });
      }
    }
    draw(front, white2, 0, 0, 1, 1, 0, 0.29 * blink * s ** 16);
  };
}
function preparePaintedStrike(original, spec) {
  const source2 = original.getContext("2d").getImageData(0, 0, 128, 128).data;
  const pixels = [];
  for (let j = 0; j < source2.length; j += 4) {
    if (!source2[j + 3]) continue;
    const x = j / 4 % 128 - 64, y = Math.floor(j / 512) - 64;
    pixels.push({ j, x, y, r: hypot(x, y), color: source2.subarray(j, j + 4) });
  }
  const animate = spec.row === 0 ? blade2(spec, pixels) : impact2(spec, pixels, original);
  return { spec, original, animate };
}

// image-effects.js
var families = [
  [
    "explosions",
    ["衝撃波", "爆炎", "火の粉"],
    [
      ["bloom", "紅蓮の火球", "中心から膨らみ、煙に変わる", 12],
      ["corona", "環状爆発", "爆心が抜け、外周まで燃え抜く", 14],
      ["geyser", "地雷噴火", "土塊を巻き上げる火柱", 13],
      ["cap", "大爆煙", "幹が伸びて煙の傘が広がる", 18],
      ["spike", "閃光爆破", "白い閃光から放射状に炸裂", 9],
      ["jet", "噴進爆風", "右へ突き抜ける爆風", 13],
      ["soot", "黒煙爆発", "噴煙の割れ目に赤い火が走る", 15],
      ["cascade", "三連誘爆", "左下から奥へ連続点火", 21],
      ["drill", "螺旋爆炎", "火を巻き上げる上昇流", 17],
      ["sun", "日輪爆破", "圧縮した光が二重に破裂", 17]
    ]
  ],
  [
    "lightning",
    ["放電", "雷光", "火花"],
    [
      ["fork", "紫電落とし", "枝分かれして地面を撃つ", 10],
      ["rail", "雷走", "左端から走る横放電", 11],
      ["ball", "球雷", "帯電した球から外へ飛び火", 16],
      ["twin", "双雷", "左右の雷が一点に落ちる", 14],
      ["loop", "雷輪", "環を一周して再放電", 17],
      ["root", "逆さ稲妻", "根元から枝先へ駆け上がる", 12],
      ["rain", "雷雲招来", "雲の下を順に落雷が移動", 19],
      ["coil", "螺旋雷柱", "二筋の電流が絡んで昇る", 14],
      ["nova", "金雷八方", "中心から八方へ走る金の雷", 10],
      ["bars", "雷牢", "上下の輪を雷の格子で結ぶ", 18]
    ]
  ],
  [
    "frost",
    ["冷気", "氷晶", "氷片"],
    [
      ["fan", "氷槍扇", "中央から扇状に立ち上がる", 17],
      ["drop", "氷柱墜落", "空中で凍結してから落下", 17],
      ["flake", "六花結晶", "六本の枝を伸ばして回転", 19],
      ["globe", "凍結核", "結氷した球体が砕け散る", 19],
      ["wall", "氷壁", "端から順にせり上がる五本柱", 20],
      ["twister", "雪嵐", "雪と破片を吸い上げる渦", 16],
      ["breath", "氷結吐息", "冷気の塊が右へ広がる", 15],
      ["wreath", "氷輪", "氷の穂先が環を描いて開く", 18],
      ["burst", "氷晶爆砕", "破片が放射状に飛び散る", 11],
      ["surf", "凍波", "氷の波が地表を走る", 16]
    ]
  ],
  [
    "slash",
    ["残像", "刃の軌跡", "切っ先"],
    [
      ["azure", "蒼月斬り", "左上から右下へ振り抜く", 12],
      ["quick", "居合一閃", "水平に抜き、遅れて光る", 9],
      ["cross", "紅十字", "逆方向の二太刀が交差", 19],
      ["claws", "紫爪三連", "三本の爪が時間差で走る", 18],
      ["orbit", "旋風斬", "一周して刃先が追いつく", 19],
      ["jade", "翠の逆袈裟", "右上へ跳ね上がる曲線", 12],
      ["cleave", "真っ向斬り", "上から一直線に両断", 11],
      ["swallow", "燕二段", "上段と下段を往復", 20],
      ["flurry", "乱れ桜", "四方向から連続で斬り込む", 23],
      ["fang", "双牙挟み", "二つの弧が両脇から迫る", 14]
    ]
  ],
  [
    "impact",
    ["衝撃波", "打点", "飛散物"],
    [
      ["jab", "打ち込み", "一点を圧縮して弾き返す", 9],
      ["hook", "横打ち", "左から滑り込み右へ弾く", 12],
      ["upper", "打ち上げ", "下から曲線を描いて打ち上げる", 13],
      ["smash", "岩盤砕き", "真下へ打ち込み岩が跳ねる", 14],
      ["triple", "三点連打", "左右と頭上で三度弾ける", 20],
      ["heavy", "会心打", "一瞬止めて赤い衝撃を放つ", 13],
      ["block", "盾受け", "盾がのけぞり火花を返す", 14],
      ["daze", "気絶星", "衝撃の後を三つの星が巡る", 18],
      ["press", "挟み潰し", "両側から押し込み中心で衝突", 14],
      ["stomp", "震踏", "踏み込んだ足元から土煙が広がる", 15]
    ]
  ]
];
var pictures = Object.fromEntries(
  families.map(([key, layers, items], row) => [
    key,
    items.map(([id, name, hint, peak], index2) => ({
      key,
      id,
      name,
      hint,
      peak,
      row,
      index: index2,
      layers,
      w: 128,
      h: 128,
      count: 48,
      fps: row < 3 ? 30 : 60
    }))
  ])
);
var { PI: PI3, sin: sin2, cos: cos2, hypot: hypot2, atan2: atan22, abs: abs3, floor: floor2, round: round2, min: min3, max: max3 } = Math;
var tau2 = PI3 * 2;
var sat = (x) => max3(0, min3(1, x));
var phase2 = (t2, a, b) => sat((t2 - a) / (b - a));
var ease2 = (x) => 1 - (1 - sat(x)) ** 3;
var bell = (x, c, w) => sat(1 - abs3(x - c) / w);
var period = (x) => x - floor2(x);
var ramp = (t2, a, b, c, d) => phase2(t2, a, b) * (1 - phase2(t2, c, d));
function rand(n, k = 0) {
  let v = Math.imul(1531 + n, 374761393) ^ Math.imul(k + 400, 668265263);
  v = Math.imul(v ^ v >>> 13, 1274126177);
  return ((v ^ v >>> 16) >>> 0) / 4294967296;
}
function surface(w = 128, h = 128) {
  const g = makeCanvas(w, h).getContext("2d", { willReadFrequently: true });
  g.imageSmoothingEnabled = false;
  return g;
}
function tile(sheet, row, col) {
  const g = surface();
  g.drawImage(sheet, col * 128, row * 128, 128, 128, 0, 0, 128, 128);
  return g.canvas;
}
function arrival(id, x, y, r, a) {
  const right = (x + 50) / 100, down = (y + 50) / 100, up = 1 - down;
  const diagonal = (x + y + 86) / 172, rising = (x - y + 86) / 172;
  const radial = r / 55, angle = period(a / tau2 + 0.25);
  switch (id) {
    case "geyser":
    case "drill":
    case "root":
    case "coil":
    case "twister":
      return up;
    case "cap":
      return 0.77 * up + 0.23 * abs3(x) / 50;
    case "jet":
    case "rail":
    case "quick":
    case "hook":
    case "breath":
      return right;
    case "soot":
      return 0.58 * radial + 0.42 * up;
    case "cascade":
      return (rising < 0.3 ? 0 : rising < 0.54 ? 0.34 : 0.67) + 0.32 * radial;
    case "fork":
    case "cleave":
    case "drop":
      return down;
    case "twin":
      return 0.76 * down + (x > 0 ? 0.22 : 0);
    case "loop":
    case "orbit":
      return angle;
    case "rain":
      return y < 0 ? 0.07 * down : 0.22 + 0.31 * right + 0.47 * max3(0, y / 42);
    case "bars":
      return 0.74 * down + 0.25 * abs3(x) / 40;
    case "fan":
      return 0.73 * up + 0.25 * abs3(x) / 49;
    case "wall":
      return 0.48 * floor2(sat(right) * 5) / 4 + 0.52 * sat((32 - y) / 64);
    case "wreath":
      return 0.55 * radial + 0.43 * angle;
    case "surf":
      return 0.65 * right + 0.35 * up;
    case "azure":
      return diagonal;
    case "cross":
      return abs3(x - y) < abs3(x + y) ? 0.44 * diagonal : 0.57 + 0.43 * rising;
    case "claws":
      return 0.24 * (x + y < -17 ? 0 : x + y > 16 ? 2 : 1) + 0.52 * (1 - rising);
    case "jade":
      return rising;
    case "swallow":
      return y < 4 - 0.42 * x ? 0.42 * right : 0.56 + 0.44 * (1 - right);
    case "flurry": {
      const lane = abs3(x - y) < 12 ? 0 : abs3(x + y) < 9 ? 3 : abs3(y) < 13 ? 1 : 2;
      return 0.231 * lane + 0.3 * [diagonal, 1 - right, down, rising][lane];
    }
    case "fang":
      return x < 0 ? down : up;
    case "upper":
      return 0.28 * right + 0.72 * up;
    case "smash":
      return hypot2(x, y - 23) / 64;
    case "triple":
      return y < -1 ? 0.65 + 0.32 * hypot2(x, y + 20) / 26 : 0.32 * hypot2(abs3(x) - 22, y - 17) / 26 + (x > 0 ? 0.32 : 0);
    case "block":
      return hypot2(x + 9, y) / 60;
    case "press":
      return 1 - abs3(x) / 50;
    case "stomp":
      return hypot2(x, y * 1.5) / 55;
    default:
      return radial;
  }
}
function fracture(pixels, seed) {
  const seeds = Array.from({ length: 28 }, (_2, i) => {
    const angle = i * 2.39996, r = 10 * Math.sqrt(i);
    return { x: cos2(angle) * r, y: sin2(angle) * r, points: [], i };
  });
  for (const p2 of pixels) {
    let best = Infinity, selected;
    for (const s of seeds) {
      const d = (s.x - p2.x) ** 2 + (s.y - p2.y) ** 2;
      if (d < best) {
        best = d;
        selected = s;
      }
    }
    selected.points.push(p2);
  }
  return seeds.filter((s) => s.points.length).map(({ points: points2, i }) => {
    const xs = points2.map((p2) => p2.x), ys = points2.map((p2) => p2.y);
    const x = min3(...xs), y = min3(...ys), w = max3(...xs) - x + 1, h = max3(...ys) - y + 1;
    const g = surface(w, h), pic = g.createImageData(w, h);
    for (const p2 of points2) pic.data.set(p2.color, 4 * ((p2.y - y) * w + p2.x - x));
    g.putImageData(pic, 0, 0);
    const cx = x + w / 2, cy = y + h / 2, angle = atan22(cy, cx) + 0.36 * (rand(i, seed) - 0.5);
    const speed = 14 + rand(i, seed + 1) * 30, depth = rand(i, seed + 2) - 0.5;
    return {
      image: g.canvas,
      x: cx,
      y: cy,
      vx: speed * cos2(angle),
      vy: speed * sin2(angle) - 24,
      z: depth,
      spin: 6 * (rand(i, seed + 3) - 0.5)
    };
  });
}
function preparePicture(sheet, spec) {
  const { row, index: index2, id } = spec;
  const original = tile(sheet, row, index2);
  if (spec.stroke) return preparePaintedStrike(original, spec);
  const source2 = original.getContext("2d").getImageData(0, 0, 128, 128).data;
  const pixels = [], g = surface(), buffer = g.createImageData(128, 128);
  for (let j = 0; j < source2.length; j += 4) {
    if (!source2[j + 3]) continue;
    const x = j / 4 % 128 - 64, y = floor2(j / 512) - 64, r = hypot2(x, y), a = atan22(y, x);
    const distance = arrival(id, x, y, r, a);
    const noise2 = 0.5 + 0.2 * sin2(0.31 * x + 0.12 * y) + 0.15 * cos2(0.39 * y - 0.22 * x) + 0.15 * (rand(floor2(x / 3), floor2(y / 3)) - 0.5);
    const roughness = row === 0 ? 0.18 : row === 1 ? 0.09 : row === 2 ? 0.055 : 0.012;
    const u = sat(distance + (noise2 - 0.5) * roughness);
    pixels.push({ x, y, r, a, u, noise: noise2, color: source2.subarray(j, j + 4), j });
  }
  const bits = row === 2 || row === 4 && [3, 9].includes(index2) ? fracture(pixels, 25 * row + index2) : null;
  const stars = id === "daze" ? separateStars(pixels) : null;
  const tips = [];
  if (row === 3)
    for (let k = 0; k < 48; k++) {
      let best = -Infinity;
      for (const p2 of pixels) {
        const score = p2.color[0] + p2.color[1] + p2.color[2] - 12e3 * abs3(p2.u - k / 47);
        if (score > best) {
          best = score;
          tips[k] = p2;
        }
      }
    }
  return {
    spec,
    original,
    pixels,
    bits,
    tips,
    stars,
    g,
    buffer,
    extra: [tile(sheet, row, 10), tile(sheet, row, 11)]
  };
}
function sprite(g, src, x = 0, y = 0, s = 1, angle = 0, alpha = 1, sy = s) {
  if (alpha <= 5e-3 || abs3(s) < 2e-3 || abs3(sy) < 2e-3) return;
  g.save();
  g.translate(round2(x), round2(y));
  if (angle) g.rotate(angle);
  g.scale(s, sy);
  g.globalAlpha = sat(alpha);
  g.drawImage(src, -src.width / 2, -src.height / 2);
  g.restore();
}
function streak2(g, x, y, dx, dy, width, color2, alpha) {
  if (alpha <= 0) return;
  g.globalAlpha = sat(alpha);
  g.strokeStyle = color2;
  g.lineWidth = width;
  g.beginPath();
  g.moveTo(round2(x), round2(y));
  g.lineTo(round2(x + dx), round2(y + dy));
  g.stroke();
  g.globalAlpha = 1;
}
function pulse(g, x, y, r, flat, color2, alpha, width = 1.4) {
  if (r < 1 || alpha <= 0) return;
  g.strokeStyle = color2;
  g.lineWidth = width;
  g.globalAlpha = sat(alpha);
  g.beginPath();
  g.ellipse(x, y, r, r * flat, 0, 0, tau2);
  g.stroke();
  g.globalAlpha = 1;
}
function flare(g, x, y, r, color2, level = 1) {
  if (r < 1 || level <= 0) return;
  g.save();
  g.translate(x, y);
  for (let k = 4; k > 0; k--) {
    const a = r * k / 4;
    g.globalAlpha = sat(level * (k === 1 ? 1 : 0.46 / k));
    g.fillStyle = k === 1 ? "#ffffff" : color2;
    g.beginPath();
    g.arc(0, 0, a, 0, tau2);
    g.fill();
  }
  streak2(g, -r * 1.35, 0, r * 2.7, 0, 1.4, "#fffbea", level);
  streak2(g, 0, -r, 0, r * 2, 1, "#fff", level);
  g.restore();
}
function shards(g, art, u, dx = 0, dy = 0) {
  for (const b of art.bits) {
    const depth = 1 / (1 - b.z * u * 0.9), t2 = u * (1 + b.z * 0.36);
    const size = (1 - phase2(t2, 0.28, 1) * 0.78) * depth;
    sprite(
      g,
      b.image,
      dx + (b.x + b.vx * t2) * depth,
      dy + (b.y + b.vy * t2 + 42 * t2 * t2) * depth,
      size,
      b.spin * t2,
      1 - phase2(u, 0.28 + b.z * 0.27, 0.99),
      size * cos2(t2 * b.spin * 1.35)
    );
  }
}
function reveal(art, head = 1, tail = -1, light = 0, erode = 0, hot = false) {
  const { buffer, pixels, g, original } = art;
  if (head >= 1.1 && tail < -0.1 && !light && !erode) return original;
  const d = buffer.data;
  d.fill(0);
  for (const p2 of pixels) {
    const { j, u, noise: noise2, color: c } = p2;
    const front = head - u, back = u - tail;
    if (front < -0.01 || back < 0) continue;
    const burn = noise2 * 0.63 + 0.37 * u - erode;
    if (erode > 0 && burn < 0) continue;
    const rim = front < 0.085 ? 1 - front / 0.085 : back < 0.04 ? 0.55 : 0;
    const f = sat(light + rim * 0.86);
    if (hot && erode > 0) {
      const heat = sat((burn - 0.045) * 4.2);
      d[j] = 64 + (c[0] - 64) * heat;
      d[j + 1] = 42 + (c[1] - 42) * heat;
      d[j + 2] = 68 + (c[2] - 68) * heat;
    } else {
      d[j] = c[0] + (255 - c[0]) * f;
      d[j + 1] = c[1] + (255 - c[1]) * f;
      d[j + 2] = c[2] + (255 - c[2]) * f;
    }
    d[j + 3] = c[3] * sat(front * 30 + 1) * sat(back * 28) * sat(burn * 13);
  }
  g.putImageData(buffer, 0, 0);
  return g.canvas;
}
function explosion([back, body, front], art, t2, p2) {
  const k = art.spec.index;
  const x = k === 5 ? -36 : k === 7 ? -34 : 0, y = [0, 0, 40, 40, 0, 0, 7, 31, 43, 0][k];
  const grow = phase2(t2, 0, p2), cool = phase2(t2, p2, 1);
  const smoke = k === 6, floorShot = [2, 3, 8].includes(k);
  const burst2 = k === 9 ? 0.14 : 0;
  const eye = k === 7 ? [
    [x, y],
    [-12, 10],
    [17, -15]
  ] : [[x, y]];
  for (const [n, [xx, yy]] of eye.entries()) {
    const a = phase2(t2, n * 0.131 + burst2, n * 0.131 + burst2 + 0.39);
    const shock = 53 * ease2(a);
    if (floorShot || [1, 4, 9].includes(k)) {
      pulse(
        back,
        xx * (1 - a),
        yy * (1 - a * 0.24),
        shock,
        floorShot ? 0.21 : 1,
        "#ff962d",
        0.74 * (1 - a),
        3 - 2 * a
      );
      pulse(
        back,
        xx * (1 - a),
        yy * (1 - a * 0.24),
        shock * 0.82,
        floorShot ? 0.21 : 1,
        "#fff6a6",
        0.62 * (1 - a)
      );
    } else flare(back, xx, yy, 32 * bell(a, 0.4, 0.42), "#ff9425", 0.85);
    flare(front, xx, yy, 23 * bell(t2, n * 0.131 + burst2 + 0.056, 0.105), "#ffab20", 0.95);
  }
  for (let i = 0; i < (smoke ? 13 : 8); i++) {
    const a = tau2 * i / 8 + rand(i, 9), age = phase2(t2, 0.16 + 0.4 * rand(i, k + 1), 1);
    const r = ease2(age) * (14 + rand(i, 6) * 18), z = rand(i, 3);
    const dx2 = k === 5 ? -28 + 27 * age : k === 7 ? eye[i % 3][0] : 0;
    const lift = k === 3 ? 42 : k === 8 ? 47 : k === 6 ? 24 : k === 7 ? 18 : 27;
    const baseY = k === 7 ? eye[i % 3][1] : floorShot ? 25 : y * 0.3;
    sprite(
      back,
      art.extra[0],
      dx2 + cos2(a) * r,
      baseY + sin2(a) * r * 0.68 - age * lift,
      (0.14 + z * 0.36) * ease2(age * 1.95),
      a + 0.8 * age,
      (smoke ? 0.92 : 0.68) * ramp(age, 0, 0.13, 0.47, 0.99)
    );
  }
  const launch = ease2(phase2(t2, burst2, p2));
  const push = 1 + 0.1 * sin2(PI3 * cool);
  let sx = launch * push, sy = sx, dx = 0, dy = -cool * (smoke ? 12 : 6), angle = 0, head = 1.2;
  switch (k) {
    case 0:
      sx *= 1 + 0.04 * sin2(25 * t2);
      sy *= 1 - 0.03 * sin2(25 * t2);
      break;
    case 1:
      angle = 0.9 * (grow - 1) + cool * 0.32;
      sx = sy = (0.14 + 0.86 * launch) * push;
      break;
    case 2:
    case 3:
    case 8:
      head = 1.13 * grow;
      sy = 0.52 + 0.48 * launch;
      sx = 0.5 + 0.5 * launch;
      dy += 42 * (1 - sy);
      if (k === 3) sx *= 0.64 + 0.36 * ease2(phase2(t2, 0.14, p2));
      if (k === 8) dx = 3 * sin2(t2 * 19);
      break;
    case 4:
      sx = sy = push * ease2(phase2(t2, 0.025, p2));
      angle = -0.19 * (1 - launch);
      break;
    case 5:
      sx = 0.18 + 0.82 * launch;
      sy = 0.22 + 0.78 * launch;
      dx = -40 * (1 - launch) + cool * 16;
      head = 1.12 * grow;
      break;
    case 6:
      sy = launch * (1 + cool * 0.16);
      dy -= cool * 4;
      break;
    case 7:
      sx = sy = 0.9 + 0.1 * grow;
      head = 1.14 * grow;
      break;
    case 9:
      if (t2 < burst2) {
        sprite(body, art.original, 0, 0, 0.44 - 0.25 * t2 / burst2, -2 * t2, 1);
        flare(front, 0, 0, 11, "#ffce3a");
      } else {
        sx = sy = (0.16 + 0.84 * launch) * push;
        angle = 0.16 * (launch - 1);
      }
      break;
  }
  const hot = bell(t2, burst2 + 0.086, 0.12) * 0.8;
  sprite(
    body,
    reveal(art, head, -1, hot, phase2(cool, 0.1, 1) * 0.93, true),
    dx,
    dy,
    sx,
    angle,
    1 - phase2(cool, 0.42, 0.98),
    sy
  );
  if (k === 1) pulse(front, 0, 0, 14 * grow + 39 * cool, 1, "#ffdf6e", bell(t2, 0.32, 0.35));
  if (k === 9) pulse(front, 0, 0, 58 * ease2(phase2(t2, 0.28, 0.82)), 0.32, "#fff2ac", bell(t2, 0.48, 0.27), 2);
  if (k === 4 || k === 9) flare(front, 0, 0, 27 * bell(t2, p2, 0.18), "#ffe244");
  for (let i = 0; i < 32; i++) {
    const [xx, yy] = eye[i % eye.length], age = phase2(t2, burst2 + i % eye.length * 0.131 + rand(i, k) * 0.12, 0.77 + 0.23 * rand(i, 18));
    const a = floorShot ? -PI3 * rand(i, 5) : k === 5 ? (rand(i, k) - 0.5) * 1.85 : tau2 * rand(i, k + 12);
    const speed = (floorShot || k === 5 ? 92 : 62) * (0.46 + 0.54 * rand(i, 7)), r = speed * (1 - (1 - age) ** 2);
    const px = xx + r * cos2(a), py = yy + r * sin2(a) + age ** 2 * (floorShot ? 44 : 18);
    const visible = ramp(age, 0, 0.12, 0.51, 0.99) * ramp(t2, 0, 0.11, 0.8, 1);
    const trail = t2 < p2 + 0.12 ? back : front;
    if (i % 4 === 0) sprite(trail, art.extra[1], px, py, 0.14 * (1 - age * 0.82), a + PI3 / 4, visible);
    else
      streak2(
        trail,
        px,
        py,
        -cos2(a) * (1 - age) * 6,
        -sin2(a) * (1 - age) * 6,
        1 + rand(i, 1),
        i % 3 ? "#ffb22e" : "#fffaae",
        visible
      );
  }
}
function electric([back, body, front], art, t2, p2) {
  const k = art.spec.index;
  const x = [0, 42, 0, 0, 0, 0, 0, 0, 0, 0][k], y = [44, 0, 0, 36, 0, 43, 37, 41, 0, 34][k];
  const charge = phase2(t2, 0, p2), late = phase2(t2, p2, 1), wave = sin2(28 * t2), full = 1 - phase2(t2, 0.62, 1);
  const gold2 = k === 6 || k === 8, hue = gold2 ? "#ffbf32" : k === 9 ? "#b579ff" : "#4ccbff";
  const flashes = bell(t2, p2, 0.079) + 0.89 * bell(t2, p2 + 0.19, 0.052) + 0.65 * bell(t2, 0.764, 0.065);
  const flicker = 0.79 + 0.21 * cos2(62 * t2 + k);
  const idle = k === 2 || k === 4 || k === 8;
  const end = phase2(t2, 0.68, 0.98);
  let turn = 0, size = 1, sx = 1, dx = 0, dy = 0;
  if (idle) {
    size = (0.18 + 0.82 * ease2(charge)) * (1 + 0.04 * wave + 0.07 * late);
    turn = k === 2 ? 3.6 * t2 : k === 4 ? -0.8 * t2 : 0.2 * late;
    pulse(back, 0, 0, 56 * ease2(phase2(t2, p2 * 0.44, p2 + 0.32)), 1, hue, full * 0.6 * flicker);
  } else {
    const u = phase2(t2, p2 - 0.05, p2 + 0.46);
    pulse(back, x * (1 - u * 0.22), y, 42 * ease2(u), 0.23, hue, 1 - u);
    if (k === 1) dx = -7 * (1 - charge) + 6 * late;
    if (k === 3) sx = 0.76 + 0.24 * ease2(charge);
    if (k === 7) sx = 1 + sin2(t2 * 31) * 0.15;
    if (k === 9) {
      sx = 0.3 + 0.7 * ease2(charge);
      pulse(back, 0, -36, 35 * sx, 0.25, hue, full * 0.7);
    }
  }
  const fade2 = phase2(t2, 0.56, 0.98);
  const head = 1.11 * charge;
  const tail = k === 6 ? -0.2 : 1.14 * end - 0.1;
  const alpha = full * (0.62 * flicker + 0.31 * sat(flashes) + 0.25);
  const lit = reveal(art, head, tail, 0.28 * flashes);
  if (t2 > p2 && k !== 6) {
    const revisit = period((t2 - p2) * 5.3);
    sprite(
      back,
      lit,
      dx + (revisit - 0.5) * 13,
      dy,
      size * sx,
      turn + 0.05,
      full * 0.38 * (1 - revisit),
      size
    );
  }
  sprite(body, lit, dx, dy, size * sx, turn, alpha, size);
  if (k === 6) {
    for (let i = 0; i < 3; i++) {
      const q = phase2(t2, 0.23 + 0.14 * i, 0.38 + 0.14 * i);
      flare(front, -30 + i * 30, 34, 14 * sin2(q * PI3), hue);
    }
  } else if (k === 4 || k === 7) {
    for (let i = 0; i < 2; i++) {
      const a = tau2 * (1.7 * t2 + i / 2);
      sprite(
        front,
        art.extra[0],
        cos2(a) * (k === 4 ? 39 : 17),
        k === 4 ? sin2(a) * 38 : 43 - period(1.95 * t2 + i / 2) * 86,
        0.21 + 0.14 * flashes,
        a,
        full
      );
    }
  } else flare(front, x, y, 18 * flashes, hue);
  for (let i = 0; i < 14; i++) {
    const a = tau2 * rand(i, k + 1), age = phase2(t2, rand(i, k + 18) * 0.57, 0.82 + 0.18 * rand(i, 14));
    const radius = idle ? 22 + 34 * age : 10 + 28 * age;
    const px = x * (1 - age * 0.24) + radius * cos2(a), py = y * 0.52 + radius * sin2(a);
    const spark = bell(period(t2 * 3.6 + rand(i, 17)), 0.5, 0.32);
    sprite(
      i % 3 ? back : front,
      art.extra[i % 2],
      px,
      py,
      0.12 + 0.17 * spark,
      a + 0.3 * wave,
      full * phase2(age, 0, 0.12) * spark
    );
  }
  if (k === 5 || k === 0 || k === 1 || k === 3) {
    const u = k === 5 ? 1 - charge : charge;
    sprite(
      front,
      art.extra[0],
      k === 1 ? u * 92 - 46 : 0,
      k === 1 ? 0 : u * 88 - 44,
      0.27 + 0.13 * flashes,
      0,
      sat(1.3 - charge) * full
    );
  }
}
function frost3([back, body, front], art, t2, p2) {
  const k = art.spec.index;
  const ground2 = [0, 4, 5, 9].includes(k), floorY = k === 4 ? 29 : k === 9 ? 26 : 43;
  const grow = phase2(t2, 0, p2), bloom = ease2(grow), impact3 = k === 1 ? 0.55 : k === 8 ? 0.35 : k === 6 ? 0.58 : 0.64;
  const travel = phase2(t2, impact3, 1);
  let x = 0, y = 0, s = 1, rot = 0, head = 1.14 * grow;
  if (ground2) pulse(back, 0, floorY, 54 * bloom, 0.2, "#73f4ff", ramp(t2, 0, 0.14, 0.55, 0.82), 2);
  switch (k) {
    case 1:
      y = -17 * (1 - bloom) + 20 * phase2(t2, p2, impact3) ** 2;
      s = 0.61 + 0.39 * bloom;
      break;
    case 2:
      rot = 1.35 * (t2 - p2);
      s = 0.3 + 0.7 * bloom;
      break;
    case 3:
      rot = 0.32 * (t2 - p2);
      s = 0.18 + 0.82 * bloom;
      break;
    case 5:
      x = 4 * sin2(17 * t2);
      break;
    case 6:
      x = -13 * (1 - bloom) + 10 * phase2(t2, p2, impact3);
      break;
    case 7:
      s = 0.56 + 0.44 * bloom;
      rot = -1.6 * (t2 - p2);
      break;
    case 8:
      s = 0.12 + 0.88 * bloom;
      head = 1.15;
      break;
    case 9:
      x = -10 * (1 - bloom);
      break;
  }
  for (let i = 0; i < 9; i++) {
    const age = phase2(t2, 0.38 * rand(i, k), 0.82 + 0.18 * rand(i, 16)), a = tau2 * rand(i, 13) + 0.56 * age;
    const r = (0.43 + 0.5 * rand(i, 0)) * 48 * ease2(age);
    sprite(
      back,
      art.extra[1],
      k === 6 ? age * 80 - 42 : cos2(a) * r,
      ground2 ? floorY - 8 * age : sin2(a) * r,
      0.19 + 0.23 * age,
      a,
      0.49 * sin2(PI3 * age)
    );
  }
  if (t2 <= impact3) {
    sprite(body, reveal(art, head, -1, 0.42 * bell(t2, impact3, 0.044)), x, y, s, rot);
    const q = phase2(t2, p2 - 0.02, impact3);
    if (q > 0 && q < 1) {
      body.save();
      body.globalCompositeOperation = "source-atop";
      body.fillStyle = "#f8ffffa6";
      body.rotate(0.37);
      body.fillRect(round2(q * 130) - 65, -70, 6, 140);
      body.restore();
    }
  } else {
    body.save();
    body.translate(x, y);
    body.rotate(rot);
    shards(body, art, ease2(travel * 0.68));
    body.restore();
  }
  for (let i = 0; i < 24; i++) {
    const age = phase2(t2, 0.44 * rand(i, 32), 0.75 + 0.25 * rand(i, 11));
    const a = tau2 * i / 24 + (k === 5 ? 11 : 1.5) * age;
    const r = k === 5 ? 6 + 41 * age : 16 + 38 * age;
    const dx = k === 6 ? age * 108 - 54 : r * cos2(a);
    const dy = k === 5 ? 48 - age * 100 : k === 6 ? sin2(a) * 22 : sin2(a) * r;
    const alpha = sin2(PI3 * age) * (0.6 + 0.4 * sin2(22 * age + i));
    if (i % 3 === 0) sprite(front, art.extra[0], dx, dy, 0.063 + 0.094 * rand(i, 7), a, alpha);
    else flare(front, dx, dy, (3 + 4 * rand(i, 9)) * alpha, "#9ceaff", alpha);
  }
  flare(
    front,
    k === 6 ? 32 : 0,
    ground2 ? floorY : k === 1 ? 44 : 0,
    23 * bell(t2, impact3, 0.076),
    "#8eeeff"
  );
}
function cut([back, body, front], art, t2, p2) {
  const k = art.spec.index;
  const hue = [
    "#5be6ff",
    "#ffda36",
    "#ff5830",
    "#d767ff",
    "#39eacf",
    "#92ff55",
    "#317eff",
    "#ffbf33",
    "#ff67cb",
    "#659cff"
  ][k];
  const travel = phase2(t2, 0, p2);
  const head = 1.09 * travel;
  const tail = 1.35 * phase2(t2, p2 * 0.8, 0.86) - 0.16;
  const late = phase2(t2, p2, 1);
  const rot = k === 4 ? 1.4 * (t2 - p2) : 0;
  const x = k === 1 ? late * 8 : 0, y = k === 6 ? late * 10 : 0;
  const w = k === 9 ? 1.14 - travel * 0.14 - late * 0.55 : 1;
  const ghost = reveal(art, head, tail - 0.14);
  const a = 1 - phase2(t2, p2, 0.86);
  sprite(back, ghost, x - 6 * late, y + 7 * late, w * 1.05, rot - 0.055, 0.4 * a, 1.03);
  const img = reveal(art, head, tail, 0.33 * bell(t2, p2, 0.072));
  sprite(body, img, x, y, w, rot, 1 - phase2(t2, p2 + 0.05, 0.83), 1);
  if (k === 1) flare(front, 0, 0, 12 * bell(t2, 0.42, 0.13), hue);
  if (k === 2 || k === 8 || k === 9) flare(front, 0, 0, 19 * bell(t2, p2, 0.105), hue);
  for (let i = 0; i < 34; i++) {
    const start2 = p2 * (0.02 + 0.9 * rand(i, k)), age = phase2(t2, start2, start2 + 0.33 + 0.25 * rand(i, 7));
    if (age <= 0 || age >= 1) continue;
    const b = art.tips[floor2(48 * start2 / p2)];
    if (!b) continue;
    const angle = tau2 * rand(i, 22), length = (8 + 19 * rand(i, 8)) * age;
    const ax = b.x + length * cos2(angle), ay = b.y + length * sin2(angle) + 9 * age * age;
    if (i % 4 === 0) sprite(front, art.extra[0], ax, ay, 0.07 + 0.095 * (1 - age), angle, 1 - age);
    else streak2(front, ax, ay, 5 * cos2(angle) * (1 - age), 5 * sin2(angle) * (1 - age), 1.2, hue, 1 - age);
  }
  if (travel < 1) {
    const tip = art.tips[floor2(travel * 48)];
    if (tip) sprite(front, art.extra[0], tip.x, tip.y, 0.3, rot, 0.94);
  }
  if (k === 5 || k === 0 || k === 7 || k === 3) {
    const d = k === 0 ? 0.98 : k === 3 ? -0.27 : 0;
    sprite(back, art.extra[1], -3, late * 16, 1.05, d, 0.54 * bell(t2, p2 + 0.14, 0.21));
  }
  for (let i = 0; i < 11; i++) {
    const u = phase2(t2, p2 + 0.17 * rand(i, k), 0.82 + 0.18 * rand(i, 8)), b = art.tips[i * 4 + 3];
    if (b) flare(front, b.x + sin2(i) * u * 13, b.y + u * u * 21, 4 * sin2(u * PI3), hue, 0.8);
  }
}
function separateStars(pixels) {
  const centers = [
    [-2, -22],
    [32, 4],
    [-31, 19]
  ];
  const shapes = centers.map(() => surface()), orbit = surface();
  const targets = [...shapes, orbit], buffers = targets.map((g) => g.createImageData(128, 128));
  for (const { x, y, j, color: color2 } of pixels) {
    const which = centers.findIndex(([cx, cy]) => hypot2(x - cx, y - cy) < 16);
    buffers[which < 0 ? 3 : which].data.set(color2, j);
  }
  targets.forEach((g, i) => g.putImageData(buffers[i], 0, 0));
  return { centers, orbit: orbit.canvas, shapes: shapes.map((g) => g.canvas) };
}
function dizzy([back, body, front], art, t2, p2) {
  const { centers, orbit, shapes } = art.stars;
  const grow = ease2(t2 / 0.18), alpha = 1 - phase2(t2, 0.68, 0.98), turn = (t2 - p2) * tau2 * 1.33;
  const y0 = 6 - 16 * ease2(t2 * 0.92);
  sprite(back, orbit, 0, y0, grow, 0, alpha * (0.55 + 0.35 * cos2(5 * turn)));
  for (const [i, [x, y]] of centers.entries()) {
    const a = atan22((y + 0.24 * x) / 24, x / 39) + turn;
    const px = 39 * cos2(a) * grow, py = 24 * sin2(a) * grow - 0.24 * px + y0;
    const scale = grow * (0.98 + 0.19 * sin2(a));
    body.save();
    body.translate(px, py);
    body.rotate(turn * 0.6);
    body.scale(scale, scale);
    body.globalAlpha = alpha;
    body.drawImage(shapes[i], -64 - x, -64 - y);
    body.restore();
    flare(front, px, py, 10 * max3(0, cos2(3 * a)) ** 4, "#ffda35", alpha);
  }
}
function hit([back, body, front], art, t2, p2) {
  const k = art.spec.index;
  const [x, y] = [
    [0, 0],
    [31, 0],
    [11, -22],
    [0, 21],
    [0, -18],
    [0, 4],
    [-8, 0],
    [0, 0],
    [0, 0],
    [0, 9]
  ][k];
  const ground2 = k === 3 || k === 9, heavy = k === 5 || ground2;
  const gold2 = k === 6 ? "#63dfff" : k === 5 ? "#ff3041" : "#ffb929";
  const charge = phase2(t2, 0, p2), q = phase2(t2, p2, 1);
  const power = ease2(charge);
  const targets = k === 4 ? [
    [-20, 14, 0.09],
    [20, 14, 0.24],
    [0, -17, p2]
  ] : [[x, y, p2]];
  for (const [cx, cy, start2] of targets) {
    const j = phase2(t2, start2 - 0.1, start2 + 0.32);
    pulse(
      back,
      cx * (1 - j * 0.4),
      cy,
      55 * ease2(j),
      ground2 ? 0.28 : 1,
      gold2,
      ramp(j, 0, 0.1, 0.24, 1),
      3 - 2 * j
    );
    if (k !== 7) flare(front, cx, cy, 15 * bell(t2, start2, 0.082), gold2, 0.9);
  }
  let sx = 0.14 + 0.86 * power, sy = sx, dx = 0, dy = 0, rot = 0, head = 1.11 * charge, alpha = 1 - phase2(q, 0.14, 0.71);
  switch (k) {
    case 0:
      dx = -14 * (1 - charge) + q * 8;
      sy *= 1 + 0.12 * bell(t2, p2, 0.115);
      break;
    case 1:
      dx = -27 * (1 - charge) + q * 16;
      sy = 1;
      break;
    case 2:
      dy = 20 * (1 - power) - q * 17;
      rot = -0.15 * (1 - power);
      break;
    case 3:
    case 9:
      sx = power;
      sy = 0.38 + 0.62 * power;
      dy = (1 - sy) * 22;
      break;
    case 4:
      sx = sy = 1;
      head = 1.17 * charge;
      break;
    case 5:
      sx = sy = charge < 0.48 ? 0.21 : 0.6 + 0.4 * ease2((charge - 0.48) * 2);
      rot = 0.035 * sin2(76 * t2);
      break;
    case 6:
      dx = 9 * bell(t2, p2 + 0.05, 0.11);
      sx = 1 - 0.22 * bell(t2, p2 + 0.045, 0.098);
      sy = 1;
      head = 1.2 * ease2(charge);
      break;
    case 7:
      dizzy([back, body, front], art, t2, p2);
      return;
    case 8:
      sx = 1.15 - 0.15 * power - 0.26 * bell(t2, p2 + 0.07, 0.1);
      sy = 0.58 + 0.42 * power;
      break;
  }
  if (ground2 && q > 0.14) shards(body, art, phase2(q, 0.14, 0.98));
  else {
    if ([1, 2, 8].includes(k))
      sprite(back, art.original, dx - 4, dy + 4, sx * 1.12, rot, 0.26 * bell(t2, p2, 0.21), sy * 0.94);
    sprite(
      body,
      reveal(art, head, -1, 0.36 * bell(t2, p2, 0.054), ground2 ? 0 : phase2(q, 0.24, 0.87) * 0.8),
      dx,
      dy,
      sx,
      rot,
      ground2 ? 1 : alpha,
      sy
    );
  }
  for (let i = 0; i < (heavy ? 30 : 21); i++) {
    const [cx, cy, start2] = targets[i % targets.length];
    const u = phase2(t2, start2 - 0.064 + 0.08 * rand(i, k + 4), 0.71 + 0.29 * rand(i, k + 6));
    if (u <= 0 || u >= 1) continue;
    const angle = ground2 ? -PI3 * rand(i, 4) : k === 1 ? PI3 + 2.9 * (rand(i, 7) - 0.5) : k === 2 ? PI3 / 2 + 2.1 * (rand(i, 2) - 0.5) : tau2 * rand(i, 5);
    const speed = (ground2 ? 87 : 61) * (0.48 + 0.56 * rand(i, 39));
    const r = u * speed * (1.9 - 0.95 * u), vx = cos2(angle), vy = sin2(angle);
    const px = cx + r * vx, py = cy + r * vy + (ground2 ? 69 : 16) * u * u;
    const alpha2 = ramp(u, 0, 0.08, 0.38, 1);
    const sparks2 = u < 0.19 ? back : front;
    if (ground2 && i % 2 === 0)
      sprite(sparks2, art.extra[0], px, py, 0.06 + 0.15 * rand(i, 7), angle + u * 4, alpha2);
    else if (ground2 && i % 3 === 0)
      sprite(back, art.extra[1], px * 0.72, 24 - u * 23, 0.1 + 0.31 * ease2(u), angle, 0.75 * alpha2);
    else {
      streak2(sparks2, px, py, -vx * 12 * (1 - u), -vy * 12 * (1 - u), 2.1 * (1 - u) + 0.7, gold2, alpha2);
      streak2(sparks2, px, py, -vx * 4 * (1 - u), -vy * 4 * (1 - u), 1, "#fff", alpha2);
    }
  }
}
var animation = [explosion, electric, frost3, cut, hit];
var feather;
function edgeMask() {
  const g = surface(), pixels = g.createImageData(128, 128);
  for (let y = 0; y < 128; y++)
    for (let x = 0; x < 128; x++) {
      const d = min3(x, y, 127 - x, 127 - y);
      pixels.data[(y * 128 + x) * 4 + 3] = round2(255 * phase2(d, 1, 10));
    }
  g.putImageData(pixels, 0, 0);
  return g.canvas;
}
function paint(contexts, art, i) {
  for (const g of contexts) {
    g.setTransform(1, 0, 0, 1, 0, 0);
    g.clearRect(0, 0, 128, 128);
    g.translate(64, 64);
  }
  const { row, peak, count: count2 } = art.spec;
  if (i === count2 - 1) return;
  if (art.animate) art.animate(contexts, i);
  else animation[row](contexts, art, i / (count2 - 1), peak / (count2 - 1));
  feather ?? (feather = edgeMask());
  for (const g of contexts) {
    g.save();
    g.globalCompositeOperation = "destination-in";
    g.drawImage(feather, -64, -64);
    g.restore();
  }
}
function picturePreview(art) {
  const layers = [surface(), surface(), surface()];
  return (i) => {
    paint(layers, art, i);
    const g = surface();
    for (const layer of layers) g.drawImage(layer.canvas, 0, 0);
    return g.canvas;
  };
}
function pictureProject(art) {
  const spec = art.spec;
  const ms = (i) => round2(i * 1e3 / spec.fps);
  const layers = spec.layers.map((name) => track(name, []));
  for (let i = 0; i < spec.count; i++) {
    const contexts = layers.map(() => surface());
    paint(contexts, art, i);
    contexts.forEach((g, j) => {
      g.setTransform(1, 0, 0, 1, 0, 0);
      layers[j].frames.push(frame(g.canvas, ms(i + 1) - ms(i)));
    });
  }
  const source2 = track("原画", [frame(art.original, ms(1))]);
  source2.visible = false;
  source2.hold = true;
  return { title: spec.name, w: 128, h: 128, cols: 8, loop: true, layers: [source2, ...layers] };
}

// strike-preview.js
var dummy = [
  "    oo       oo    ",
  "    oco     oco    ",
  "   oobbooooobboo   ",
  "  ooccccccbbbbboo  ",
  " oocccccccbbbbbao  ",
  " occccbbbbbbbbbao  ",
  "occcbbbbbbbbbbbaao ",
  "ocbbbbbbbbbbbbbbao ",
  "obbbboobbbboobbbao ",
  "obbbbwwbbbbwwbbaao ",
  "oabbbwwbbbbwwbbaao ",
  "oaabbbbbbbbbbbaaao ",
  " oaabbbbbbbbaaaao  ",
  "  oaaaaaaaaaaaao   ",
  "   oooooooooooo    ",
  "   obbao   oabbo   ",
  "   ooooo   ooooo   "
];
var fills = { o: "#1b223a", a: "#3b4e70", b: "#647fa2", c: "#9eb6d2", w: "#fcfaf1" };
var struck = { o: "#c7e2ff", a: "#322248", b: "#573854", c: "#95617a", w: "#ffe194" };
function target(palette) {
  const c = document.createElement("canvas");
  c.width = 19;
  c.height = 17;
  const g = c.getContext("2d");
  dummy.forEach(
    (row, y) => [...row].forEach((k, x) => {
      if (k === " ") return;
      g.fillStyle = palette[k];
      g.fillRect(x, y, 1, 1);
    })
  );
  return c;
}
var sprites;
function drawStrike(ctx3, image2, age, pose2) {
  const [contact, , hold, dx, dy, early] = pose2;
  sprites ?? (sprites = [target(fills), target(struck)]);
  const at2 = age - contact;
  const jab = early !== void 0 && age >= early && at2 < 0;
  const lock = jab ? age === early : at2 >= 0 && at2 < hold + 1;
  const t2 = Math.max(0, at2 - hold);
  const kick = jab ? 6 * Math.sin(Math.PI * (age - early) / (contact - early)) : t2 < 22 ? Math.sin(t2 * 0.275) * Math.exp(-t2 * 0.16) * (12 + hold * 4) : 0;
  let x = 64 + dx * kick, y = 64 + dy * kick;
  if (lock) {
    x += dx * 3;
    y += dy * 3;
  }
  const squash = lock ? 0.18 : 9e-3 * kick;
  const shape = Math.abs(dy) > 0.8 ? 1 + squash : 1 - squash;
  ctx3.clearRect(0, 0, 128, 128);
  ctx3.save();
  ctx3.fillStyle = "#24304b";
  ctx3.beginPath();
  ctx3.ellipse(64, 89, 28, 4, 0, 0, 2 * Math.PI);
  ctx3.fill();
  ctx3.imageSmoothingEnabled = false;
  ctx3.translate(Math.round(x), Math.round(y));
  ctx3.rotate(kick * dx * 0.017);
  ctx3.scale(shape, 1 / shape);
  ctx3.drawImage(sprites[Number(lock)], -27, -27, 57, 51);
  ctx3.restore();
  if (image2) {
    ctx3.save();
    ctx3.globalCompositeOperation = "source-over";
    ctx3.drawImage(image2, 0, 0);
    ctx3.restore();
  }
}
function strikePractice(card, age, pose2) {
  const frame2 = card.frames[Math.floor(age)];
  if (frame2) {
    if (!card.overlay) card.overlay = document.createElement("canvas");
    if (card.overlay.width !== frame2.width) card.overlay.width = card.overlay.height = frame2.width;
    card.overlay.getContext("2d").putImageData(frame2, 0, 0);
  }
  drawStrike(card.canvas.getContext("2d"), frame2 ? card.overlay : null, age, pose2);
}

// node-board.js
var $3 = (id) => document.getElementById(id);
function el(tag, cls, text) {
  const element = document.createElement(tag);
  if (cls) element.className = cls;
  if (text !== void 0) element.textContent = text;
  return element;
}
function installBoard(ui) {
  const board = $3("ngBoard"), scene = $3("ngScene"), blocks = $3("ngBlocks"), svg = $3("ngLinks"), inspector2 = $3("ngInspector");
  let scale = 1, ox = 0, oy = 0, drag2, waiting;
  const nodeEls = /* @__PURE__ */ new Map(), ports = /* @__PURE__ */ new Map(), slot = (id, dir, k) => JSON.stringify([id, dir, k]);
  const selected = () => ui.graph.nodes.find((n) => n.id === ui.id);
  const coords = (e) => {
    const r = board.getBoundingClientRect();
    return [(e.clientX - r.left - ox) / scale, (e.clientY - r.top - oy) / scale];
  };
  const color2 = (element, type) => element.style.setProperty("--dot", types2[type][1]);
  const paintHeader = (element, spec) => element.style.setProperty("--head", categories[spec.category]);
  for (const [type, [name]] of Object.entries(types2)) {
    const item = el("span", "", name);
    color2(item, type);
    $3("ngLegend").append(item);
  }
  function transform() {
    scene.style.transform = "translate(" + ox + "px," + oy + "px) scale(" + scale + ")";
    const unit = scale < 0.6 ? 44 : 22;
    board.style.backgroundSize = unit * scale + "px " + unit * scale + "px";
    board.style.backgroundPosition = ox + "px " + oy + "px";
    $3("ngFit").textContent = Math.round(scale * 100) + "% · 全体";
  }
  function fit() {
    const list2 = ui.graph.nodes, w = board.clientWidth, h = board.clientHeight;
    if (!list2.length || !w || !h) return;
    const x = Math.min(...list2.map((n) => n.x)), y = Math.min(...list2.map((n) => n.y));
    const dx = Math.max(...list2.map((n) => n.x + 190)) - x;
    const dy = Math.max(...list2.map((n) => n.y + nodeEls.get(n.id).offsetHeight)) - y;
    scale = Math.max(0.12, Math.min(1.18, (w - 42) / dx, (h - 40) / dy));
    ox = (w - dx * scale) / 2 - x * scale;
    oy = (h - dy * scale) / 2 - y * scale;
    transform();
  }
  function zoom2(factor, x = board.clientWidth / 2, y = board.clientHeight / 2) {
    const next = Math.min(2.5, Math.max(0.12, scale * factor));
    ox = x - (x - ox) * next / scale;
    oy = y - (y - oy) * next / scale;
    scale = next;
    transform();
  }
  board.onwheel = (e) => {
    if (e.target.matches("input,select")) {
      e.preventDefault();
      return;
    }
    e.preventDefault();
    const r = board.getBoundingClientRect();
    zoom2(Math.exp(-e.deltaY * 14e-4), e.clientX - r.left, e.clientY - r.top);
  };
  $3("ngOut").onclick = () => zoom2(0.8);
  $3("ngIn").onclick = () => zoom2(1.25);
  $3("ngFit").onclick = fit;
  function pos(port) {
    const e = port.button, r = e.getBoundingClientRect(), s = scene.getBoundingClientRect();
    return [(r.x + r.width / 2 - s.x) / scale, (r.y + r.height / 2 - s.y) / scale];
  }
  function curve([ax, ay], [bx, by], type, ghost = false) {
    const path3 = document.createElementNS("http://www.w3.org/2000/svg", "path");
    const d = Math.max(40, Math.abs(bx - ax) * 0.45);
    path3.setAttribute(
      "d",
      "M" + ax + " " + ay + " C" + (ax + d) + " " + ay + " " + (bx - d) + " " + by + " " + bx + " " + by
    );
    path3.setAttribute("stroke", types2[type][1]);
    path3.style.opacity = ghost ? 1 : 0.85;
    if (ghost) path3.setAttribute("stroke-dasharray", "6 4");
    svg.append(path3);
  }
  function wires(cursor) {
    svg.replaceChildren();
    for (const [id, a, j, b] of ui.graph.links) {
      const from = ports.get(slot(id, "output", a)), to = ports.get(slot(j, "input", b));
      curve(pos(from), pos(to), from.type);
    }
    if (waiting && cursor) {
      const p2 = pos(waiting);
      if (waiting.dir === "output") curve(p2, cursor, waiting.type, true);
      else curve(cursor, p2, waiting.type, true);
    }
  }
  function select(id) {
    if (ui.id === id) return;
    nodeEls.get(ui.id)?.classList.remove("active");
    ui.id = id;
    nodeEls.get(id)?.classList.add("active");
    inspect();
  }
  function removeWire(id, key) {
    ui.change((g) => {
      g.links = g.links.filter((l) => l[2] !== id || l[3] !== key);
    });
  }
  function mark(port) {
    waiting = port;
    board.classList.toggle("linking", !!port);
    for (const p2 of ports.values()) {
      p2.button.classList.toggle("wait", p2 === port);
      p2.button.classList.toggle(
        "match",
        !!port && p2.type === port.type && p2.dir !== port.dir && p2.id !== port.id
      );
    }
    if (port) ui.note(types2[port.type][0] + " の端子を選択　／　Esc で解除");
    wires();
  }
  function finish(target2) {
    const first = waiting;
    mark(null);
    if (!target2 || target2 === first) {
      ui.status();
      return;
    }
    if (target2.dir === first.dir) {
      mark(target2);
      return;
    }
    const [a, b] = first.dir === "output" ? [first, target2] : [target2, first];
    ui.change((g) => connect(g, [a.id, a.key, b.id, b.key]));
  }
  function socket(n, dir, key, type) {
    const button = el("button", "ngPort");
    const port = { id: n.id, dir, key, type, button };
    button.dataset.port = key;
    button.title = (dir === "output" ? "出力" : "入力") + "　" + key + "（" + types2[type][0] + "）";
    button.setAttribute("aria-label", button.title);
    color2(button, type);
    ports.set(slot(n.id, dir, key), port);
    button.onpointerdown = (e) => {
      e.stopPropagation();
      if (e.button !== 0 || drag2) return;
      e.preventDefault();
      select(n.id);
      if (waiting) {
        finish(port);
        return;
      }
      mark(port);
      drag2 = { kind: "wire", id: e.pointerId, start: [e.clientX, e.clientY] };
      board.setPointerCapture(e.pointerId);
    };
    button.onclick = (e) => {
      if (e.detail === 0) {
        if (waiting) finish(port);
        else mark(port);
      }
    };
    return button;
  }
  function field(n, key, info) {
    const box = el("div", "ngControl");
    const parts = info.type === "vector" ? 2 : 1;
    for (let i = 0; i < parts; i++) {
      const input = el(info.options ? "select" : "input");
      if (info.options) for (const opt of info.options) input.add(new Option(opt, opt));
      else
        input.type = { number: "number", vector: "number", flag: "checkbox", color: "color" }[info.type];
      input.setAttribute("aria-label", key + (parts === 2 ? [" X", " Y"][i] : ""));
      input.dataset.field = slot(n.id, key, i);
      if (input.type === "number")
        Object.assign(input, {
          step: info.step || 0.1,
          min: info.min ?? -1e4,
          max: info.max ?? 1e4
        });
      const prop2 = info.type === "flag" ? "checked" : "value";
      const get = () => parts === 2 ? n.values[key][i] : n.values[key];
      input[prop2] = get();
      if (input.type === "number") {
        const value = input.value;
        for (const v of [parts === 2 ? info.value[i] : info.value, value]) {
          input.value = v;
          if (input.validity.stepMismatch) {
            const places = Math.max(
              ...[v, input.min, input.step].map((x) => (String(x).split(".")[1] || "").length)
            );
            input.step = places ? "1e-" + places : "1";
            if (input.validity.stepMismatch) input.step = "any";
          }
        }
        input.value = value;
      }
      let recorded = false;
      input.oninput = () => {
        if (input.type === "number" && (input.value === "" || !input.validity.valid)) return;
        if (!recorded) {
          ui.remember();
          recorded = true;
        }
        const v = input.type === "number" ? +input.value : input[prop2];
        if (parts === 2) n.values[key][i] = v;
        else n.values[key] = v;
        for (const peer of $3("nodes").querySelectorAll("[data-field]")) {
          if (peer !== input && peer.dataset.field === input.dataset.field) peer[prop2] = v;
        }
        ui.schedule();
      };
      input.onchange = input.onblur = () => {
        recorded = false;
        input[prop2] = get();
      };
      box.append(input);
    }
    return box;
  }
  function inputs(n, spec, side = false) {
    const rows = [];
    for (const [key, info] of Object.entries(spec.inputs)) {
      const row = el("div", side ? "ngField" : "ngCell input"), label = el("span", "ngName", key);
      label.title = key;
      const link = ui.graph.links.find((l) => l[2] === n.id && l[3] === key);
      if (!side && !info.options) row.append(socket(n, "input", key, info.type));
      row.append(label);
      if (link) {
        if (side) {
          const hint = el("span", "ngHint", "#" + link[0] + " · " + link[1]);
          color2(hint, info.type);
          hint.title = hint.textContent;
          row.append(hint);
        } else {
          const cut2 = el("button", "ngCut", "×");
          cut2.title = key + " の接続を外す";
          cut2.onclick = () => removeWire(n.id, key);
          row.append(cut2);
        }
      } else if (info.value !== void 0) row.append(field(n, key, info));
      else if (side) row.append(el("span", "ngHint", "未接続"));
      rows.push(row);
    }
    return rows;
  }
  function adjust2(n, key, info) {
    const row = el("div", "ngField"), label = el("span", "ngName", key);
    label.title = key;
    const box = field(n, key, info);
    const input = box.firstElementChild;
    if (input.type === "number" && info.type === "number" && info.max - info.min <= 360) {
      const slider = el("input");
      slider.type = "range";
      slider.setAttribute("aria-label", key + "を調整");
      for (const k of ["min", "max", "step", "value"]) slider[k] = input[k];
      slider.dataset.field = input.dataset.field;
      slider.oninput = () => {
        input.value = slider.value;
        input.oninput();
      };
      slider.onchange = input.onchange;
      box.prepend(slider);
    } else if (input.type === "color") {
      const hex = el("input");
      hex.setAttribute("aria-label", key + "のカラーコード");
      hex.maxLength = 7;
      hex.spellcheck = false;
      hex.dataset.field = input.dataset.field;
      hex.value = input.value;
      hex.onchange = () => {
        const value = hex.value.trim().replace(/^#/, "");
        if (/^[0-9a-f]{6}$/i.test(value) && "#" + value.toLowerCase() !== input.value) {
          input.value = "#" + value;
          input.oninput();
          input.onchange();
        }
        hex.value = input.value;
      };
      hex.onkeydown = (e) => {
        if (e.key === "Enter") hex.blur();
      };
      box.append(hex);
    }
    row.append(label, box);
    return row;
  }
  function quickFields(reset) {
    waiting = null;
    const panel = $3("ngFields");
    const expanded = new Map([...panel.children].map((e) => [e.dataset.id, e.open]));
    const top = reset ? 0 : panel.scrollTop;
    panel.replaceChildren();
    for (const n of ui.graph.nodes) {
      const spec = schema(n);
      const fields = Object.entries(spec.inputs).filter(
        ([key, info]) => info.value !== void 0 && !ui.graph.links.some((l) => l[2] === n.id && l[3] === key)
      );
      if (!fields.length && n.kind !== "script") continue;
      const group = el("details");
      group.dataset.id = n.id;
      const main = n.kind === "script" || n.kind === "plume";
      group.open = (!reset ? expanded.get(String(n.id)) : void 0) ?? (main || !panel.childElementCount);
      const heading = el("summary", "", n.kind === "script" ? "基本設定" : spec.name);
      if (ui.graph.nodes.some((other) => other.kind === n.kind && other.id !== n.id))
        heading.append(el("small", "", "#" + n.id));
      group.append(heading);
      for (const [key, info] of fields) group.append(adjust2(n, key, info));
      if (n.kind === "script") group.append(editButton(n));
      panel.append(group);
    }
    if (!panel.childElementCount)
      panel.append(el("p", "", "ノードで部品を追加すると、設定を変更できます。"));
    panel.scrollTop = top;
  }
  function editButton(n) {
    const b = el("button", "ngEdit", "コードを編集");
    b.onclick = () => ui.openScript(n);
    return b;
  }
  function inspect() {
    inspector2.replaceChildren();
    const n = selected();
    $3("ngDelete").disabled = $3("ngCopy").disabled = !n || n.kind === "output";
    if (!n) {
      inspector2.append(el("p", "", "ノードを選ぶと設定を変更できます。"));
      return;
    }
    const spec = schema(n);
    const heading = el("div", "ngTitle", spec.name + "　#" + n.id);
    paintHeader(heading, spec);
    inspector2.append(heading, ...inputs(n, spec, true));
    if (n.kind === "script") {
      inspector2.append(editButton(n), el("p", "", "出力　" + Object.keys(spec.outputs).join("・")));
    } else if (n.kind === "time")
      inspector2.append(
        el("p", "", "周期は 0 以上 1 未満、進行度は 0 から 1、角度は 0° 以上 360° 未満です。")
      );
    else if (n.kind === "spell")
      inspector2.append(
        el("p", "", "自動再生を外すと進行度でコマを指定できます。隕石の着弾は前面に含まれます。")
      );
    else if (n.kind === "output")
      inspector2.append(el("p", "", "ここに接続した画像をプレビューし、タイムラインへ送ります。"));
  }
  function place(block, n) {
    block.style.transform = "translate(" + n.x + "px," + n.y + "px)";
  }
  function render2() {
    waiting = null;
    drag2 = null;
    board.classList.remove("linking");
    ports.clear();
    nodeEls.clear();
    blocks.replaceChildren();
    for (const n of ui.graph.nodes) {
      const spec = schema(n), block = el("div", "ngBlock");
      block.dataset.id = n.id;
      block.dataset.kind = n.kind;
      block.classList.toggle("active", n.id === ui.id);
      place(block, n);
      nodeEls.set(n.id, block);
      const h = el("div", "ngHead", spec.name);
      h.append(el("small", "", "#" + n.id));
      paintHeader(block, spec);
      block.append(h);
      for (const [key, type] of Object.entries(spec.outputs)) {
        const row = el("div", "ngCell output"), label = el("span", "ngName", key);
        label.title = key;
        row.append(label, socket(n, "output", key, type));
        block.append(row);
      }
      block.append(...inputs(n, spec));
      if (n.kind === "script") block.append(editButton(n));
      blocks.append(block);
    }
    inspect();
    wires();
  }
  board.onpointerdown = (e) => {
    if (e.button !== 0 || drag2) return;
    if (waiting) {
      mark(null);
      ui.status();
    }
    const block = e.target.closest(".ngBlock");
    if (block) select(Number(block.dataset.id));
    if (block && !e.target.closest(".ngHead")) return;
    if (!block) select(null);
    e.preventDefault();
    const n = selected();
    drag2 = {
      id: e.pointerId,
      kind: block ? "node" : "pan",
      start: [e.clientX, e.clientY],
      origin: block ? [n.x, n.y] : [ox, oy]
    };
    board.setPointerCapture(e.pointerId);
  };
  board.onpointermove = (e) => {
    if (!drag2 || e.pointerId !== drag2.id) return;
    const dx = e.clientX - drag2.start[0], dy = e.clientY - drag2.start[1];
    if (Math.hypot(dx, dy) < 3 && !drag2.moved) return;
    if (drag2.kind === "node" && !drag2.moved) ui.remember();
    drag2.moved = true;
    if (drag2.kind === "wire") {
      wires(coords(e));
      return;
    }
    if (drag2.kind === "pan") {
      ox = drag2.origin[0] + dx;
      oy = drag2.origin[1] + dy;
      transform();
      return;
    }
    const n = selected();
    n.x = Math.round(drag2.origin[0] + dx / scale);
    n.y = Math.round(drag2.origin[1] + dy / scale);
    place(nodeEls.get(n.id), n);
    wires();
  };
  board.onpointerup = (e) => {
    if (!drag2 || e.pointerId !== drag2.id) return;
    const link = drag2.kind === "wire" && drag2.moved;
    drag2 = null;
    if (link) {
      const button = document.elementFromPoint(e.clientX, e.clientY)?.closest(".ngPort");
      finish([...ports.values()].find((p2) => p2.button === button));
    }
  };
  board.onpointercancel = () => {
    drag2 = null;
    mark(null);
    ui.status();
  };
  function add(kind, copy) {
    ui.change((g) => {
      const id = Math.max(...g.nodes.map((n2) => n2.id)) + 1;
      const candidate = copy ? structuredClone(copy) : makeNode(
        id,
        kind,
        (board.clientWidth / 2 - ox) / scale - 95,
        (board.clientHeight / 2 - oy) / scale - 100
      );
      candidate.id = id;
      const collides = (x, y) => g.nodes.some(
        (n2) => Math.abs(n2.x - x) < 220 && y + 240 > n2.y && y < n2.y + nodeEls.get(n2.id).offsetHeight + 25
      );
      const origin = candidate.x;
      if (g.nodes.length === 1) {
        candidate.x = g.nodes[0].x - 530;
        candidate.y = g.nodes[0].y;
      }
      for (let i = 1; i <= g.nodes.length * 2 + 1 && collides(candidate.x, candidate.y); i++) {
        candidate.x = origin + Math.ceil(i / 2) * 255 * (i % 2 ? -1 : 1);
      }
      g.nodes.push(candidate);
      ui.id = id;
    });
    const n = selected();
    if (n && (ox + n.x * scale < 0 || oy + n.y * scale < 0 || ox + (n.x + 190) * scale > board.clientWidth || oy + (n.y + 125) * scale > board.clientHeight))
      fit();
  }
  $3("ngCopy").onclick = () => {
    if (selected()) add(selected().kind, selected());
  };
  $3("ngDelete").onclick = () => ui.change((g) => {
    g.nodes = g.nodes.filter((n) => n.id !== ui.id);
    g.links = g.links.filter((l) => l[0] !== ui.id && l[2] !== ui.id);
    ui.id = null;
  });
  const menu = $3("ngMenu"), search = $3("ngSearch");
  function catalog() {
    const items = $3("ngItems");
    items.replaceChildren();
    for (const [kind, spec] of Object.entries(library)) {
      if (kind === "output" || !(kind + spec.category + spec.name).includes(search.value.trim().toLowerCase()))
        continue;
      const b = el("button", "", spec.name);
      paintHeader(b, spec);
      b.title = spec.category;
      b.dataset.add = kind;
      b.onclick = () => {
        menu.hidden = true;
        add(kind);
      };
      items.append(b);
    }
  }
  $3("ngAdd").onclick = () => {
    menu.hidden = !menu.hidden;
    if (!menu.hidden) {
      search.value = "";
      catalog();
      search.focus();
    }
  };
  search.oninput = catalog;
  search.onkeydown = (e) => {
    if (e.key === "Enter") $3("ngItems").firstElementChild?.click();
  };
  $3("nodes").addEventListener("pointerdown", (e) => {
    if (!e.target.closest("#ngMenu,#ngAdd")) menu.hidden = true;
  });
  $3("nodes").addEventListener("cancel", (e) => {
    if (!menu.hidden || waiting) {
      e.preventDefault();
      menu.hidden = true;
      drag2 = null;
      mark(null);
      ui.status();
    }
  });
  new ResizeObserver(() => {
    if ($3("nodes").open && ui.graph) fit();
  }).observe(board);
  return { render: render2, fit, quickFields };
}

// node-sample-gallery.js
var poses = {
  ...effectPoses,
  ...quickPoses,
  紅蓮の鳳凰: [18, "翼の動きと火の粉"],
  雪華六紋: [4, "六方向の枝と回転"],
  胡蝶の舞: [0, "羽ばたきと飛行経路"],
  雷光砲: [23, "発射のオン・オフ"],
  水鏡: [25, "水柱と飛沫の大きさ"],
  深海の灯: [2, "触手の揺れと気泡"],
  時の砂: [13, "落砂と時計の反転"],
  翠の竜巻: [10, "渦に沿って葉を配置"],
  金環日食: [1, "太陽と月を別々に合成"],
  蓮華開花: [13, "開花と花粉の色変化"]
};
var thumbnails = /* @__PURE__ */ new WeakMap();
function fillThumbnails(group, buttons) {
  const graphs = sampleGroups[group];
  if (!graphs) return;
  const missing = [];
  const put = (graph, canvas, pixels) => {
    thumbnails.set(graph, pixels);
    canvas.getContext("2d").putImageData(pixels, 0, 0);
  };
  graphs.forEach((graph, i) => {
    const canvas = el("canvas");
    canvas.width = graph.w;
    canvas.height = graph.h;
    canvas.setAttribute("aria-hidden", "true");
    buttons[i].querySelector("span").before(canvas);
    if (thumbnails.has(graph)) put(graph, canvas, thumbnails.get(graph));
    else missing.push({ graph, canvas });
  });
  if (!missing.length) return;
  let worker;
  try {
    worker = workerForSketch();
  } catch {
    return;
  }
  function next() {
    if (!missing.length) return worker.terminate();
    const { graph, canvas } = missing.shift();
    const posterFrame = group === "originals" ? void 0 : samplePose(graph);
    worker.onmessage = ({ data }) => {
      const pixels = data.frames?.[posterFrame === void 0 ? samplePose(graph) : 0];
      if (pixels) put(graph, canvas, pixels);
      next();
    };
    worker.postMessage({ graph, posterFrame });
  }
  worker.onerror = () => worker.terminate();
  next();
  return () => worker.terminate();
}
function samplePose(graph) {
  return poses[graph.name]?.[0] ?? 0;
}
function installSampleGallery(select, choosePicture) {
  const dialog = document.getElementById("ngSamplesDialog");
  const grid = document.getElementById("ngCards");
  const toggle = document.getElementById("ngFreeze");
  const buttons = /* @__PURE__ */ new Map();
  const imageTab = document.getElementById("pictureTab");
  const graphTab = document.getElementById("graphTab");
  const hint = document.getElementById("galleryHint");
  const quickTab = document.getElementById("quickTab");
  const paintedTab = document.getElementById("paintedTab");
  const groupBar = document.getElementById("ngGroups");
  const quick = (key) => Object.hasOwn(quickGroups, key);
  const slow = el("button", "", "半速");
  slow.id = "ngHalfSpeed";
  slow.title = "一覧の再生速度だけを半分にする";
  const training = el("button", "", "試し打ち");
  training.id = "ngPractice";
  let practice = false, halfSpeed = false;
  const original = el("button", "", "原画を見る");
  original.id = "pictureOriginal";
  let cards = [], current2 = "explosions", images = false, comparing = false;
  const atlases = /* @__PURE__ */ new Map();
  const regularKey = () => quick(current2) ? current2 === "quickHit" ? "impact" : "slash" : current2;
  imageTab.onclick = () => changeGroup(current2 === "originals" ? "explosions" : regularKey(), true);
  graphTab.onclick = () => changeGroup(regularKey(), false);
  const quickKey = () => ["impact", "quickHit"].includes(current2) ? "quickHit" : "quickSlash";
  quickTab.onclick = () => changeGroup(quickKey(), false);
  paintedTab.onclick = () => changeGroup(quickKey(), true);
  slow.onclick = () => {
    halfSpeed = !halfSpeed;
    syncButtons();
  };
  training.onclick = () => {
    comparing = false;
    practice = !practice;
    elapsed = 0;
    for (const card of cards) {
      card.trigger = null;
      card.index = card.pose;
      paintPoster(card);
    }
    syncButtons();
    pause2(paused);
  };
  const quickLabels = { quickSlash: "斬撃10種", quickHit: "打撃10種" };
  for (const [key, graphs] of Object.entries(sampleGroups)) {
    const text = quickLabels[key] ?? (key === "originals" ? "作例10選" : groupNames[key] + graphs.length + "種");
    const button = el("button", "", text);
    button.id = "ng" + key[0].toUpperCase() + key.slice(1);
    button.onclick = () => changeGroup(key);
    groupBar.append(button);
    buttons.set(key, button);
  }
  groupBar.append(original, slow, training);
  original.onclick = () => {
    if (practice) training.click();
    comparing = !comparing;
    syncButtons();
    for (const card of cards) if (card.art) paintPicture(card, card.index);
    pause2(paused);
  };
  function syncButtons() {
    const simple = quick(current2);
    imageTab.setAttribute("aria-pressed", String(images && !simple));
    paintedTab.setAttribute("aria-pressed", String(images && simple));
    graphTab.setAttribute("aria-pressed", String(!images && !simple));
    quickTab.setAttribute("aria-pressed", String(simple && !images));
    groupBar.classList.toggle("paintedGroups", simple && images);
    groupBar.classList.toggle("strikeGroups", simple);
    for (const [key, button] of buttons) {
      button.hidden = quick(key) !== simple || key === "originals" && images;
    }
    slow.hidden = training.hidden = !simple;
    slow.setAttribute("aria-pressed", String(halfSpeed));
    training.setAttribute("aria-pressed", String(practice));
    training.textContent = practice ? "編集に戻る" : "試し打ち";
    original.hidden = !images;
    original.setAttribute("aria-pressed", String(comparing));
    original.textContent = comparing ? "動きに戻る" : "原画を見る";
    toggle.disabled = comparing;
    hint.textContent = practice ? "的を押すたびに一撃" : images ? "選ぶとタイムラインで編集" : "選ぶと調整画面で編集";
  }
  function cardFor(graph, index2) {
    const [pose2, hint2] = images ? [graph.peak, graph.hint] : poses[graph.name];
    const button = el("button"), canvas = el("canvas"), caption = el("small");
    canvas.width = graph.w;
    canvas.height = graph.h;
    const number = el("span", "ngIndex", String(index2 + 1).padStart(2, "0"));
    number.setAttribute("aria-hidden", "true");
    button.append(number, canvas, el("strong", "", graph.name), caption);
    if (thumbnails.has(graph)) {
      canvas.getContext("2d").putImageData(thumbnails.get(graph), 0, 0);
      canvas.classList.add("ngPoster");
    }
    if (images || quick(current2)) button.disabled = true;
    const card = { graph, canvas, button, caption, pose: pose2, hint: hint2 };
    button.onclick = () => {
      if (practice) return trigger([card]);
      dialog.close();
      select(graph);
    };
    grid.append(button);
    return card;
  }
  function pictureFrame(card, index2) {
    var _a;
    if (index2 < 0 || index2 >= card.graph.count) return null;
    return (_a = card.cache)[index2] ?? (_a[index2] = card.render(index2));
  }
  function paintPicture(card, index2) {
    const g = card.canvas.getContext("2d");
    g.clearRect(0, 0, 128, 128);
    g.drawImage(comparing ? card.art.original : pictureFrame(card, index2), 0, 0);
    card.index = index2;
  }
  async function loadPictures(batch) {
    const filename = quick(current2) ? "samples/Strikes-art.png" : "samples/Battle-art.png";
    try {
      if (!atlases.has(filename)) atlases.set(filename, readImage(filename));
      const sheet = await atlases.get(filename);
      if (batch !== cards) return;
      for (const card of batch) {
        card.art = preparePicture(sheet, card.graph);
        card.render = picturePreview(card.art);
        card.cache = [];
        card.index = card.pose;
        paintPoster(card);
        card.caption.textContent = card.hint;
        card.button.setAttribute("aria-busy", "false");
        card.button.disabled = false;
        card.button.onclick = () => {
          if (practice) return trigger([card]);
          const project = pictureProject(card.art);
          dialog.close();
          const index2 = paused && !comparing ? card.index : card.pose;
          choosePicture(project, Math.round(index2 * 1e3 / card.graph.fps), !paused);
        };
      }
      elapsed = 0;
      last = performance.now();
    } catch {
      atlases.delete(filename);
      if (batch !== cards) return;
      for (const card of batch) {
        card.caption.textContent = "原画を読み込めません";
        card.button.setAttribute("aria-busy", "false");
      }
    }
  }
  let raf, paused, elapsed, last;
  const workers = /* @__PURE__ */ new Set();
  function trigger(targets) {
    const now = performance.now();
    for (const card of targets) {
      if (!card.frames && !card.art) continue;
      card.trigger = elapsed;
      card.index = -1;
    }
    if (!raf) {
      last = now;
      raf = requestAnimationFrame(draw2);
    }
  }
  function paintTarget(card, age) {
    const pose2 = quickPoses[card.graph.name];
    if (card.art) drawStrike(card.canvas.getContext("2d"), pictureFrame(card, age), age, pose2);
    else strikePractice(card, age, pose2);
  }
  function paintPoster(card) {
    if (!card.frames && !card.art) return;
    if (practice) paintTarget(card, -1);
    else if (card.art) paintPicture(card, card.pose);
    else card.canvas.getContext("2d").putImageData(card.frames[card.pose], 0, 0);
  }
  function draw2(now) {
    raf = 0;
    elapsed += Math.max(0, now - last) * (quick(current2) && halfSpeed ? 0.5 : 1);
    last = now;
    for (const [n, card] of cards.entries()) {
      if (card.art && !quick(current2)) {
        const { count: count2, fps } = card.graph;
        const tick3 = Math.max(0, Math.floor(elapsed * fps / 1e3) - 10 - n * 7 % 25) % (count2 + 12);
        const i = (card.pose + Math.max(0, tick3 - 12)) % count2;
        if (i !== card.index) paintPicture(card, i);
        continue;
      }
      if (!card.frames && !card.art) continue;
      if (practice) {
        if (card.trigger == null) continue;
        const age = Math.floor((elapsed - card.trigger) * card.graph.fps / 1e3);
        if (age !== card.index) paintTarget(card, age);
        card.index = age;
        if (age >= card.graph.count + 18) card.trigger = null;
        continue;
      }
      const tick2 = Math.floor(elapsed * card.graph.fps / 1e3);
      let index2 = (card.pose + tick2) % card.graph.count;
      if (quick(current2)) {
        const start2 = 20 + n % 5 * 8 + Math.floor(n / 5) * 4;
        const phase3 = (tick2 - start2) % 68;
        index2 = phase3 >= 0 && phase3 < card.graph.count ? phase3 : card.pose;
      }
      if (index2 !== card.index) {
        if (card.art) paintPicture(card, index2);
        else card.canvas.getContext("2d").putImageData(card.frames[index2], 0, 0);
        card.index = index2;
      }
    }
    if (practice ? cards.some((card) => card.trigger != null) : !paused && !comparing)
      raf = requestAnimationFrame(draw2);
  }
  function pause2(value) {
    paused = value;
    toggle.textContent = practice ? "一斉に打つ" : paused ? "再生" : "一時停止";
    cancelAnimationFrame(raf);
    last = performance.now();
    raf = 0;
    if (!practice && !paused && !comparing) raf = requestAnimationFrame(draw2);
  }
  toggle.onclick = () => practice ? trigger(cards) : pause2(!paused);
  function stop() {
    cancelAnimationFrame(raf);
    for (const worker of workers) worker.terminate();
    workers.clear();
    grid.replaceChildren();
    cards = [];
  }
  dialog.addEventListener("close", () => {
    if (!dialog.open) stop();
  });
  function show(key = current2, pictureMode = images) {
    paused = matchMedia("(prefers-reduced-motion: reduce)").matches;
    changeGroup(key, pictureMode);
    dialog.showModal();
    buttons.get(key).focus({ preventScroll: true });
  }
  function changeGroup(key, pictureMode = images) {
    if (dialog.open && key === current2 && cards.length && pictureMode === images) return;
    if (!cards.length || images !== pictureMode || quick(current2) !== quick(key)) comparing = false;
    stop();
    if (!quick(key) || !dialog.open) practice = false;
    images = pictureMode;
    current2 = key;
    syncButtons();
    for (const [id, button] of buttons) button.setAttribute("aria-pressed", String(id === key));
    const catalog = images ? quick(key) ? paintedStrikes : pictures : sampleGroups;
    cards = catalog[key].map(cardFor);
    elapsed = 0;
    for (const { button, caption, graph, hint: hint2 } of cards) {
      button.setAttribute("aria-busy", "true");
      caption.textContent = thumbnails.has(graph) ? hint2 : "生成中…";
    }
    grid.scrollTop = 0;
    pause2(paused);
    if (images) return loadPictures(cards);
    const posters = key === "originals" ? [] : cards.filter((c) => !thumbnails.has(c.graph));
    const queue = cards.slice();
    function run(worker) {
      const still = posters.length > 0;
      const card = still ? posters.shift() : queue.shift();
      if (!card) {
        workers.delete(worker);
        worker.terminate();
        return;
      }
      function finish(data) {
        if (!workers.has(worker)) return;
        if (still) {
          if (data.frames && !practice) {
            thumbnails.set(card.graph, data.frames[0]);
            card.canvas.getContext("2d").putImageData(data.frames[0], 0, 0);
            card.canvas.classList.add("ngPoster");
            card.caption.textContent = card.hint;
          }
          run(worker);
          return;
        }
        card.button.setAttribute("aria-busy", "false");
        card.caption.textContent = data.error ? "プレビュー失敗" : card.hint;
        if (data.frames) {
          card.frames = data.frames;
          card.index = card.pose;
          thumbnails.set(card.graph, card.frames[card.pose]);
          paintPoster(card);
          card.button.disabled = false;
        }
        run(worker);
      }
      worker.onmessage = (event) => finish(event.data);
      worker.postMessage({ graph: card.graph, posterFrame: still ? card.pose : void 0 });
    }
    function failed() {
      for (const worker of workers) worker.terminate();
      workers.clear();
      for (const card of cards) {
        if (card.frames) continue;
        card.button.setAttribute("aria-busy", "false");
        card.caption.textContent = "プレビュー失敗";
      }
    }
    try {
      for (let i = 0; i < 2; i++) {
        const worker = workerForSketch();
        workers.add(worker);
        worker.onerror = () => {
          if (workers.has(worker)) failed();
        };
        run(worker);
      }
    } catch {
      failed();
    }
  }
  return show;
}

// nodes.js
var $4 = (id) => document.getElementById(id);
var dims = { ngW: "w", ngH: "h", ngCount: "count", ngFps: "fps", ngSeed: "seed" };
var snippets = [
  'outNumber("大きさ", 8);',
  'outVector("移動", 4, 8);',
  'outPoint("点", 0, 0, 1);',
  'outColor("光", #BBEEFF);',
  'outImage("光の層");',
  'outFlag("表示", true);',
  'outList("倍率", [1, 0.5, 2]);',
  'float r = inNumber("半径");',
  'fill(inColor("着色"));',
  'translate(inX("位置"), inY("位置"));',
  'if (inFlag("有効")) clear();',
  'inImage("下絵");',
  'int n = pointCount("入力点");',
  'float x = pointX("入力点",0);',
  'float y = pointY("入力点",0);',
  'float s = pointSize("入力点",0);',
  'int n = listSize("入力列");',
  'float a = listValue("入力列",0);'
];
function scriptEditor(ui) {
  const dialog = $4("ngScript"), code = $4("ngCode"), list2 = $4("ngScripts"), error = $4("ngScriptError");
  let editing, values;
  code.oninput = () => highlightCode("ng");
  code.onscroll = () => syncCode("ng");
  new ResizeObserver(code.onscroll).observe(code);
  const presets6 = [
    { name: "点群と色", code: defaultScript },
    { name: "星の紋章", code: starCode },
    ...examples
  ];
  list2.add(new Option("作例を挿入…", ""));
  presets6.forEach((r, i) => list2.add(new Option(r.name, String(i))));
  list2.onchange = () => {
    if (!list2.value) return;
    code.value = presets6[+list2.value].code;
    list2.value = "";
    values = {};
    code.scrollTop = 0;
    code.oninput();
  };
  for (const text of snippets) {
    const b = el("button", "", text);
    b.onclick = () => {
      code.setRangeText(text + "\n", code.selectionStart, code.selectionEnd, "end");
      code.oninput();
      code.focus();
    };
    $4("ngSnippets").append(b);
  }
  $4("ngPde").onclick = () => {
    $4("ngPdeFile").value = "";
    $4("ngPdeFile").click();
  };
  $4("ngPdeFile").onchange = async () => {
    const f = $4("ngPdeFile").files[0];
    if (!f) return;
    try {
      if (f.size > 25e4) throw Error("ファイルが大きすぎます");
      let text = (await f.text()).replace(/\r\n?/g, "\n");
      let meta = {};
      const tag = "// DotEditor.sketch ";
      if (text.startsWith(tag)) {
        const end = text.indexOf("\n");
        meta = JSON.parse(text.slice(tag.length, end));
        text = text.slice(end + 1);
        validateSketch({ ...meta, code: text });
      }
      if (text.length > 5e4) throw Error("コードは5万文字以内で指定してください");
      code.value = text;
      values = meta.values || {};
      error.textContent = "";
      code.oninput();
    } catch (e) {
      error.textContent = e.message;
    }
  };
  $4("ngAccept").onclick = () => {
    try {
      if (!code.value.trim()) throw Error("コードを入力してください");
      const next = structuredClone(ui.graph);
      editScript(next, editing, code.value, values);
      const removed = ui.graph.links.length - next.links.length;
      validateGraph(next);
      ui.change((g) => Object.assign(g, next));
      dialog.close();
      if (removed) ui.note(removed + " 本の接続を解除しました。Ctrl+Z で戻せます。");
    } catch (e) {
      error.textContent = e.message;
    }
  };
  code.onkeydown = (e) => {
    if (e.key === "Tab" && !e.shiftKey) {
      e.preventDefault();
      code.setRangeText("  ", code.selectionStart, code.selectionEnd, "end");
      code.oninput();
    }
    if (e.key === "Enter" && (e.ctrlKey || e.metaKey)) $4("ngAccept").click();
  };
  ui.openScript = (n) => {
    editing = n.id;
    values = null;
    error.textContent = "";
    code.value = n.code;
    code.scrollTop = 0;
    list2.value = "";
    dialog.showModal();
    code.oninput();
  };
}
function installNodes({ current: current2, commit, pause: pause2, source: source2, icon: icon2, exportLayer, choosePicture }) {
  const dlg = $4("nodes"), select = $4("ngExamples"), apply = $4("ngApply"), output = $4("ngExport"), family = $4("ngFamily"), choices = $4("ngChoices"), target2 = $4("ngTarget");
  const view2 = $4("ngView"), ctx3 = view2.getContext("2d"), slider = $4("ngSeek");
  const catalog = /* @__PURE__ */ new Map(), drafts = /* @__PURE__ */ new Map(), savedDrafts = /* @__PURE__ */ new WeakMap();
  let key = "", last = "0", base, fileIndex = 0, serial2 = 0, worker, timer, timeout, result, raf, frame2 = 0, start2 = 0, quick = false, playing2 = true;
  let past = [], future2 = [], error = "";
  const ui = { graph: null, id: null, change, remember: remember2, schedule, note, status };
  const board = installBoard(ui);
  scriptEditor(ui);
  function note(s, kind = "") {
    $4("ngStatus").textContent = s;
    $4("ngStatus").className = kind;
  }
  function status() {
    if (error) return note(error, "error");
    if (apply.disabled) return note("生成中…");
    const g = ui.graph;
    const update2 = target2.value === "update";
    const info = update2 ? "再生成で手描きの変更も置き換わります" : "同じ色の端子をつないで接続";
    if (quick) return note(update2 ? info : "設定を残すには「ノード保存」を押してください", "ok");
    note(
      g.nodes.length + " ノード  ·  " + g.links.length + " 接続  ·  " + g.count + " コマ　　" + info,
      "ok"
    );
  }
  target2.onchange = status;
  function historyButtons() {
    $4("ngUndo").disabled = past.length === 0;
    $4("ngRedo").disabled = future2.length === 0;
  }
  function state() {
    return { graph: structuredClone(ui.graph), id: ui.id };
  }
  function remember2() {
    past.push(state());
    if (past.length > 60) past.shift();
    future2 = [];
    historyButtons();
  }
  function change(fn2) {
    const next = structuredClone(ui.graph), id = ui.id;
    try {
      fn2(next);
      if (next.nodes.length > 100 || next.links.length > 400) throw Error("100ノード・400接続までです");
      plan(next);
      const nextId = ui.id;
      ui.id = id;
      remember2();
      ui.graph = next;
      ui.id = nextId;
      refresh2();
    } catch (e) {
      ui.id = id;
      note(e.message, "error");
    }
  }
  function restore3(from, to) {
    if (!from.length) return;
    to.push(state());
    Object.assign(ui, from.pop());
    refresh2();
  }
  $4("ngUndo").onclick = () => restore3(past, future2);
  $4("ngRedo").onclick = () => restore3(future2, past);
  function renderMode(reset = false) {
    dlg.classList.toggle("quick", quick);
    $4("ngQuickMode").setAttribute("aria-pressed", String(quick));
    $4("ngGraphMode").setAttribute("aria-pressed", String(!quick));
    if (!quick) $4("ngNow").textContent = "プレビュー";
    $4("ngMenu").hidden = true;
    if (quick) {
      board.quickFields(reset);
    } else {
      board.render();
    }
  }
  function mode2(next) {
    if (quick === next) return;
    quick = next;
    renderMode();
    if (quick) navigation();
    else board.fit();
    status();
  }
  $4("ngQuickMode").onclick = () => mode2(true);
  $4("ngGraphMode").onclick = () => mode2(false);
  function refresh2(reset = false) {
    for (const [id, k] of Object.entries(dims)) $4(id).value = ui.graph[k];
    renderMode(reset);
    historyButtons();
    schedule(0);
  }
  for (const [id, k] of Object.entries(dims)) {
    $4(id).onchange = () => {
      const v = $4(id).valueAsNumber;
      if (!$4(id).validity.valid || !Number.isFinite(v)) {
        $4(id).value = ui.graph[k];
        return;
      }
      remember2();
      ui.graph[k] = v;
      schedule();
    };
  }
  $4("ngDice").onclick = () => {
    $4("ngSeed").value = Math.floor(Math.random() * 1e6);
    $4("ngSeed").onchange();
  };
  function display(i) {
    if (!result) return;
    frame2 = i;
    slider.value = i;
    $4("ngFrame").textContent = frame2 + 1 + " / " + result.frames.length;
    ctx3.putImageData(result.frames[i], 0, 0);
  }
  function tick2(t2) {
    if (!result || !playing2 || !dlg.open) return;
    const fps = result.graph.fps;
    const rest = quick && Object.hasOwn(quickGroups, family.value) ? Math.round(fps * 0.45) : 0;
    const stepIndex = Math.max(0, Math.floor((t2 - start2) * fps / 1e3)) % (result.frames.length + rest);
    const i = Math.min(result.frames.length - 1, stepIndex);
    if (frame2 !== i) display(i);
    raf = requestAnimationFrame(tick2);
  }
  function play(on3) {
    playing2 = on3;
    $4("ngPlay").title = on3 ? "一時停止" : "再生";
    icon2($4("ngPlay"), on3 ? "pause" : "play");
    cancelAnimationFrame(raf);
    if (result && on3) {
      start2 = performance.now() - frame2 * 1e3 / result.graph.fps;
      raf = requestAnimationFrame(tick2);
    }
  }
  $4("ngPlay").onclick = () => play(!playing2);
  slider.oninput = () => {
    play(false);
    display(+slider.value);
  };
  $4("ngBg").onclick = () => {
    const s = $4("ngStage");
    s.className = { "": "check", check: "light", light: "" }[s.className];
  };
  function cancel() {
    serial2++;
    clearTimeout(timer);
    clearTimeout(timeout);
    worker?.terminate();
    worker = null;
  }
  function schedule(ms = 150) {
    cancel();
    error = "";
    output.disabled = apply.disabled = true;
    status();
    timer = setTimeout(run, ms);
  }
  async function run() {
    const job = serial2;
    const fail = (message2) => {
      if (job !== serial2) return;
      cancel();
      error = message2;
      status();
      result = null;
      cancelAnimationFrame(raf);
      ctx3.clearRect(0, 0, view2.width, view2.height);
      $4("ngFrame").textContent = "—";
      $4("ngTiming").textContent = "生成できません";
    };
    try {
      const graph = validateGraph(ui.graph);
      worker = workerForSketch();
      timeout = setTimeout(
        () => fail("処理が長いため中止しました。コマ数か計算量を減らしてください。"),
        12e3
      );
      worker.onerror = (e) => {
        e.preventDefault();
        fail(e.message || "描画に失敗しました");
      };
      worker.onmessage = ({ data }) => {
        if (job !== serial2) return;
        if (data.error) return fail(data.error);
        if (data.preview) {
          view2.width = graph.w;
          view2.height = graph.h;
          ctx3.putImageData(data.preview, 0, 0);
          return;
        }
        cancel();
        result = data;
        view2.width = graph.w;
        view2.height = graph.h;
        slider.max = graph.count - 1;
        display(playing2 ? 0 : Math.min(frame2, graph.count - 1));
        play(playing2);
        $4("ngTiming").textContent = graph.w + " × " + graph.h + "　" + (graph.count / graph.fps).toFixed(2) + " 秒";
        output.disabled = apply.disabled = false;
        status();
      };
      const icons2 = graph.nodes.some((n) => n.kind === "spell") ? await createImageBitmap(await spellIcons()) : null;
      const burst2 = await createImageBitmap(source2);
      if (job !== serial2) {
        burst2.close();
        icons2?.close();
        return;
      }
      worker.postMessage({ graph, burst: burst2, icons: icons2, preview: !result }, icons2 ? [burst2, icons2] : [burst2]);
    } catch (e) {
      fail(e.message);
    }
  }
  function register(id, g, name = g.name, parent = select) {
    catalog.set(id, g);
    parent.append(new Option(name, id));
  }
  const optgroups = /* @__PURE__ */ new Map();
  graphExamples.forEach((g, i) => {
    const key2 = groupOf(g);
    const label = key2 ? groupNames[key2] : otherGraphs.includes(g) ? "その他" : null;
    if (label && !optgroups.has(label)) {
      const section = document.createElement("optgroup");
      section.label = label;
      select.append(section);
      optgroups.set(label, section);
    }
    register(String(i), g, g.name, optgroups.get(label));
  });
  function storeDraft() {
    if (key) drafts.set(key, { ...state(), past, future: future2 });
  }
  let siblings = [], stopThumbnails;
  const familyOf = (id) => groupOf(catalog.get(id)) || "extra";
  const familyIds = (group2) => [...catalog.keys()].filter((id) => familyOf(id) === group2);
  for (const [id, name] of Object.entries({ ...groupNames, extra: "その他・読込" })) {
    family.add(new Option(name, id));
  }
  function navigate(id) {
    if (!id || id === key) return;
    storeDraft();
    load(id);
  }
  family.onchange = () => navigate(familyIds(family.value)[0]);
  function step(delta) {
    const index2 = siblings.indexOf(key);
    navigate(siblings[(index2 + delta + siblings.length) % siblings.length]);
  }
  $4("ngPrevious").onclick = () => step(-1);
  $4("ngNext").onclick = () => step(1);
  function navigation() {
    family.value = familyOf(key);
    const ids = familyIds(family.value);
    if (ids.length !== siblings.length || ids.some((id, i) => id !== siblings[i])) {
      siblings = ids;
      choices.replaceChildren();
      for (const [index2, id] of ids.entries()) {
        const button = el("button");
        const label = select.querySelector('option[value="' + id + '"]').textContent;
        button.title = label;
        button.append(el("small", "", String(index2 + 1).padStart(2, "0")), el("span", "", label));
        button.onclick = () => navigate(id);
        choices.append(button);
      }
      stopThumbnails?.();
      stopThumbnails = fillThumbnails(family.value, choices.children);
    }
    for (const [i, button] of [...choices.children].entries()) {
      button.setAttribute("aria-current", String(siblings[i] === key));
    }
    const currentIndex = siblings.indexOf(key);
    $4("ngNow").textContent = (groupNames[family.value] || "その他") + "　" + (currentIndex + 1) + " / " + siblings.length;
    choices.children[currentIndex]?.scrollIntoView({ block: "nearest" });
  }
  function load(id) {
    key = select.value = id;
    if (id !== "layer") last = id;
    const draft = drafts.get(id);
    ui.graph = structuredClone(draft?.graph || catalog.get(id));
    ui.id = draft?.id ?? ui.graph.nodes[0].id;
    past = draft?.past || [];
    future2 = draft?.future || [];
    target2.value = id === "layer" ? "update" : target2.value === "add" ? "add" : "new";
    frame2 = quick && !playing2 && groupOf(catalog.get(id)) ? samplePose(ui.graph) : 0;
    result = null;
    slider.value = slider.max = 0;
    ctx3.clearRect(0, 0, view2.width, view2.height);
    $4("ngFrame").textContent = $4("ngTiming").textContent = "";
    refresh2(true);
    if (quick) navigation();
    else board.fit();
    play(playing2);
  }
  $4("ngReset").onclick = () => {
    remember2();
    ui.graph = structuredClone(catalog.get(key));
    ui.id = ui.graph.nodes[0].id;
    refresh2();
    board.fit();
  };
  select.onchange = () => navigate(select.value);
  function loadFile(g) {
    const id = "file" + ++fileIndex;
    register(id, g, "読込 · " + g.name);
    storeDraft();
    load(id);
  }
  $4("ngOpen").onclick = () => {
    $4("ngFile").value = "";
    $4("ngFile").click();
  };
  $4("ngFile").onchange = async () => {
    const file = $4("ngFile").files[0];
    if (!file) return;
    try {
      if (file.size > 8e6) throw Error("ファイルが大きすぎます");
      const g = validateGraph(JSON.parse(await file.text()));
      if (dlg.open) loadFile(g);
    } catch (e) {
      note("読み込めませんでした。" + e.message, "error");
    }
  };
  $4("ngSave").onclick = () => {
    try {
      const g = validateGraph(ui.graph);
      download(
        new Blob([JSON.stringify(g, null, 2)], { type: "application/json" }),
        g.name + ".nodes.json"
      );
    } catch (e) {
      note(e.message, "error");
    }
  };
  $4("ngHelp").onclick = () => $4("ngInstructions").showModal();
  dlg.onkeydown = (e) => {
    const ctrl = e.ctrlKey || e.metaKey, key2 = e.key.toLowerCase();
    if (ctrl && key2 === "s") {
      e.preventDefault();
      $4("ngSave").click();
      return;
    }
    if (e.target.matches("select,input,textarea")) return;
    const action = ctrl ? { d: "ngCopy", z: e.shiftKey ? "ngRedo" : "ngUndo", y: "ngRedo" }[key2] : { delete: "ngDelete", home: "ngFit", " ": "ngPlay", a: "ngAdd" }[key2];
    if (quick && ["ngCopy", "ngDelete", "ngFit", "ngAdd"].includes(action)) return;
    if (key2 === " " && e.target.matches("button")) return;
    if (action) {
      e.preventDefault();
      $4(action).click();
    }
  };
  function renderedLayer() {
    const g = validateGraph(ui.graph);
    const layer = layerFrom({ recipe: g, frames: result.frames });
    delete layer.sketch;
    layer.graph = g;
    return layer;
  }
  output.onclick = () => {
    if (!result || output.disabled) return;
    try {
      exportLayer(renderedLayer(), frame2);
      if (playing2) {
        play(false);
        $4("download").addEventListener("close", () => play(true), { once: true });
      }
    } catch (e) {
      note(e.message, "error");
    }
  };
  apply.onclick = () => {
    if (!result || apply.disabled) return;
    try {
      const layer = renderedLayer();
      commit(layer, target2.value);
      if (base && target2.value === "update") {
        savedDrafts.delete(base);
        base = null;
      }
      dlg.close();
    } catch (e) {
      note(e.message, "error");
    }
  };
  function open(sketch2, preset) {
    pause2();
    base = current2().graph;
    select.querySelector("option[value=layer]")?.remove();
    drafts.delete("layer");
    catalog.delete("layer");
    if (base) {
      register("layer", base, "編集中 · " + current2().name);
      if (savedDrafts.has(base)) drafts.set("layer", savedDrafts.get(base));
    }
    target2.querySelector("[value=update]").disabled = !base;
    quick = preset !== void 0;
    let first = preset ?? (base ? "layer" : last);
    if (sketch2) {
      first = "file" + ++fileIndex;
      register(first, fromSketch(sketch2), "スケッチ · " + sketch2.name);
    }
    playing2 = !matchMedia("(prefers-reduced-motion: reduce)").matches;
    $4("ngMenu").hidden = true;
    target2.value = "new";
    dlg.showModal();
    siblings = [];
    load(first);
  }
  dlg.addEventListener("close", () => {
    storeDraft();
    stopThumbnails?.();
    if (base && drafts.has("layer")) savedDrafts.set(base, drafts.get("layer"));
    cancel();
    cancelAnimationFrame(raf);
    result = null;
  });
  $4("showNodes").onclick = () => open(current2().sketch);
  const showSamples = installSampleGallery(
    (graph) => {
      const id = String(graphExamples.indexOf(graph));
      if (!dlg.open) return open(null, id);
      if (id === key) return mode2(true);
      quick = true;
      navigate(id);
    },
    (project, pose2, autoplay) => {
      if (dlg.open) dlg.close();
      choosePicture(project, pose2, autoplay);
    }
  );
  const samples2 = document.body.hasAttribute("data-node-samples") || location.hash === "#node-samples";
  $4("showEffects").onclick = () => {
    pause2();
    showSamples();
  };
  $4("ngSamples").onclick = () => showSamples(groupOf(catalog.get(key)) || "originals", false);
  const group = Object.keys(effectGroups).find((id) => location.hash === "#" + id) || (document.body.hasAttribute("data-explosions") ? "explosions" : void 0);
  const imageGroup = Object.keys(effectGroups).find((id) => location.hash === "#image-" + id);
  if (location.hash === "#painted-slash" || location.hash === "#painted-hit" || !location.hash && document.body.hasAttribute("data-painted-strikes"))
    showSamples(location.hash === "#painted-hit" ? "quickHit" : "quickSlash", true);
  else if (location.hash === "#quick-slash" || location.hash === "#quick-hit" || !location.hash && document.body.hasAttribute("data-quick-strikes"))
    showSamples(location.hash === "#quick-hit" ? "quickHit" : "quickSlash", false);
  else if (imageGroup || location.hash === "#image-effects") showSamples(imageGroup || "explosions", true);
  else if (group || samples2) showSamples(group || "originals", false);
  else if (document.body.hasAttribute("data-pictures") && !location.hash) showSamples("explosions", true);
  else if (document.body.hasAttribute("data-nodes") || location.hash === "#nodes") open();
  return open;
}

// studio.js
var $5 = (id) => document.getElementById(id);
var paths = {
  grid: "M3 3h7v7H3zM14 3h7v7h-7zM3 14h7v7H3zM14 14h7v7h-7z",
  tune: "M3 6h6m4 0h8M3 18h10m4 0h4M9 4v4h4V4zM13 16v4h4v-4z",
  left: "M15 5l-7 7 7 7",
  right: "M9 5l7 7-7 7",
  nodes: "M2 3h7v6H2zM15 15h7v6h-7zM9 6c10 0-4 12 6 12",
  code: "M7 6 1 12l6 6m10-12 6 6-6 6M14 3l-4 18",
  close: "M5 5l14 14M5 19 19 5",
  dice: "M6 3h12q3 0 3 3v12q0 3-3 3H6q-3 0-3-3V6q0-3 3-3M8 8h.2M16 8h.2M12 12h.2M8 16h.2M16 16h.2",
  home: "M5 4v16M19 5l-9 7 9 7z",
  undo: "M9 5 3 11l6 6M3 11h11q7 0 7 8",
  redo: "m15 5 6 6-6 6m6-6H10q-7 0-7 8",
  save: "M4 3h12l5 5v13H3V3h1m3 0v6h9V3M7 21v-8h10v8",
  folder: "M3 19V5h7l2 2h9v4M3 19l3-8h16l-3 8z",
  export: "M12 3v12m-5-5 5 5 5-5M3 15v5h18v-5",
  plus: "M12 4v16M4 12h16",
  minus: "M4 12h16",
  copy: "M9 9h12v12H9zM5 15H3V3h12v2",
  trash: "M3 6h18M9 6V3h6v3m-10 0 1 15h12l1-15M10 10v7m4-7v7",
  up: "M6 14l6-6 6 6",
  down: "M6 10l6 6 6-6",
  move: "M12 2v20M2 12h20M9 5l3-3 3 3M9 19l3 3 3-3M5 9l-3 3 3 3m14-6 3 3-3 3",
  pen: "m3 21 5-1L21 7l-4-4L4 16zM14 6l4 4",
  erase: "m3 14 7 7h4l8-9L12 3zM7 10l9 9m-6 2h11",
  play: "M6 4v16l13-8z",
  pause: "M6 4h4v16H6zM14 4h4v16h-4z",
  prev: "M6 5v14m13-14L9 12l10 7z",
  next: "M18 5v14M5 5l10 7-10 7z",
  loop: "M3 10V8q0-3 3-3h14m-3-3 3 3-3 3m4 6v2q0 3-3 3H4m3-3-3 3 3 3",
  onion: "M16 12a7 7 0 1 0 0 .01M15 5a7 7 0 0 1 0 14",
  diamond: "M12 3 21 12 12 21 3 12z",
  eye: "M2 12q10-16 20 0-10 16-20 0M15 12a3 3 0 1 0 0 .01",
  hidden: "M2 2l20 20M3 10l-1 2q5 8 13 6M9 5Q16 3 22 12l-2 3"
};
function icon(el2, id, label = "") {
  const fill = ["play", "pause", "prev", "next"].includes(id) ? "currentColor" : "none";
  el2.innerHTML = '<svg aria-hidden="true" width="17" height="17" viewBox="0 0 24 24" fill="' + fill + '" stroke="currentColor" stroke-width="1.8" stroke-linejoin="round" stroke-linecap="round"><path d="' + paths[id] + '"/></svg>';
  el2.dataset.i = id;
  el2.classList.toggle("withText", !!label);
  if (label) el2.append(label);
  else el2.setAttribute("aria-label", el2.title);
}
document.querySelectorAll("[data-i]").forEach((b) => icon(b, b.dataset.i, b.textContent.trim()));
for (const b of document.querySelectorAll("[data-close]")) b.onclick = () => b.closest("dialog").close();
var view = $5("view");
var ctx2 = view.getContext("2d");
var samples = $5("burst");
var p;
var line;
var index = 0;
var t = 0;
var playing = false;
var ended = false;
var mode = "move";
var zoom = 0;
var source;
var drag = null;
var version = 0;
var saved = 0;
var serial = 0;
var previous = [];
var future = [];
var noticeTimeout;
var lastTime;
var request;
var initial = true;
var current = () => p.layers[index];
var clock = () => line.clocks[index];
var chosen = () => Math.max(0, frameIndex(clock().starts, t - current().start));
var selection = () => current().frames[chosen()];
var pressed = (id, on3) => $5(id).setAttribute("aria-pressed", String(on3));
var on2 = (id) => $5(id).getAttribute("aria-pressed") === "true";
var fname = (project = p) => project.title.replace(/[\\/:*?"<>|]/g, "_").trim() || "animation";
var read = (id, old) => {
  const el2 = $5(id);
  const n = el2.valueAsNumber;
  return Number.isFinite(n) ? Math.min(+el2.max, Math.max(+el2.min, Math.round(n))) : old;
};
function notice(s) {
  $5("status").textContent = s;
  $5("status").hidden = false;
  clearTimeout(noticeTimeout);
  noticeTimeout = setTimeout(() => $5("status").hidden = true, 3200);
}
function snapshot() {
  return {
    index,
    t,
    version,
    p: {
      ...p,
      layers: p.layers.map((l) => ({
        ...l,
        base: { ...l.base },
        frames: l.frames.map((f) => ({ ...f, key: f.key && { ...f.key } }))
      }))
    }
  };
}
function remember() {
  previous.push(snapshot());
  if (previous.length > 50) previous.shift();
  future = [];
  version = ++serial;
  initial = false;
  ended = false;
}
function restore2(from, to) {
  if (!from.length) return;
  pause();
  to.push(snapshot());
  ({ index, t, p, version } = from.pop());
  ended = false;
  initial = false;
  refresh();
}
function pause() {
  playing = false;
  cancelAnimationFrame(request);
  $5("play").title = "再生 (Space)";
  icon($5("play"), "play");
}
function edit(action, { align = false } = {}) {
  pause();
  const i = chosen();
  remember();
  action(i);
  line = timeline(p);
  if (align) t = current().start + clock().starts[Math.min(i, current().frames.length - 1)];
  refresh();
}
function replace(project, at2 = 0, selected = 0) {
  pause();
  if (p) remember();
  p = project;
  t = at2;
  index = selected;
  zoom = 0;
  mode = "move";
  initial = true;
  ended = false;
  refresh();
}
function adjust() {
  const space = $5("stage");
  const scale = zoom || Math.max(
    0.01,
    Math.min((space.clientWidth - 36) / view.width, (space.clientHeight - 32) / view.height, 16)
  );
  $5("art").style.width = Math.round(scale * view.width) + "px";
  $5("art").style.height = Math.round(scale * view.height) + "px";
  $5("fit").textContent = Math.round(scale * 100) + "%";
}
function fitBox(canvas, image2) {
  const g = canvas.getContext("2d");
  const s = Math.min(canvas.width / image2.width, canvas.height / image2.height);
  const w = Math.round(s * image2.width), h = Math.round(s * image2.height);
  g.imageSmoothingEnabled = false;
  g.clearRect(0, 0, canvas.width, canvas.height);
  g.drawImage(image2, Math.floor((canvas.width - w) / 2), Math.floor((canvas.height - h) / 2), w, h);
}
function render() {
  const canvas = mode === "move" ? p : selection().image;
  const w = canvas.w ?? canvas.width, h = canvas.h ?? canvas.height;
  if (view.width !== w || view.height !== h) {
    view.width = w;
    view.height = h;
    adjust();
  }
  if (mode === "move") composite(ctx2, p, line, t, !playing && on2("onion") ? index : -1);
  else {
    ctx2.clearRect(0, 0, w, h);
    if (on2("onion")) {
      ctx2.globalAlpha = 0.25;
      for (const i of [chosen() - 1, chosen() + 1]) {
        const im = current().frames[i]?.image;
        if (im) ctx2.drawImage(im, Math.floor((w - im.width) / 2), Math.floor((h - im.height) / 2));
      }
      ctx2.globalAlpha = 1;
    }
    ctx2.drawImage(selection().image, 0, 0);
  }
}
function timeLabels() {
  const i = chosen(), l = current(), elapsed = t - l.start;
  $5("clock").textContent = (t / 1e3).toFixed(2) + " / " + (line.end / 1e3).toFixed(2) + " s";
  $5("seek").value = t;
  $5("counter").textContent = (elapsed < 0 ? "開始前" : elapsed >= clock().length && !l.hold ? "終了" : i + 1) + " / " + l.frames.length;
  const active = $5("frames").children[i];
  if (active && !active.classList.contains("current")) {
    $5("frames").querySelector(".current")?.classList.remove("current");
    active.classList.add("current");
    const box = $5("frames").getBoundingClientRect(), b = active.getBoundingClientRect();
    if (b.left < box.left || b.right > box.right)
      $5("frames").scrollLeft += b.left - box.left - box.width / 2 + b.width / 2;
  }
  if (document.activeElement !== $5("duration")) $5("duration").value = selection().ms;
}
function inspector() {
  const l = current(), key = selection().key;
  const v = pose(l, clock(), Math.max(0, t - l.start));
  for (const k of Object.keys(v)) if (document.activeElement !== $5(k)) $5(k).value = Math.round(v[k]);
  $5("alphaOut").textContent = Math.round(v.alpha) + "%";
  for (const k of ["glow", "trail", "start", "blend"]) $5(k).value = l[k];
  for (const k of ["glow", "trail"]) $5(k + "Out").textContent = l[k];
  $5("hold").checked = l.hold;
  icon($5("key"), "diamond", key ? "キー解除" : "キー追加");
  pressed("key", !!key);
  $5("keyHelp").textContent = clock().keys.length ? "変形を変更すると選択コマにキーが付きます。" : "全コマに反映中。キーを追加すると、コマごとに変形できます。";
}
function update() {
  render();
  timeLabels();
  inspector();
}
function goto(ms) {
  pause();
  initial = false;
  ended = false;
  t = Math.max(0, Math.min(line.end - 1, Math.round(ms)));
  update();
}
function jump(i) {
  const c = clock().starts;
  goto(current().start + c[(i + c.length) % c.length]);
}
var coverage = /* @__PURE__ */ new WeakMap();
function layerPoster(frames) {
  if (frames.length === 1) return frames[0].image;
  const step = Math.ceil(frames.length / 8);
  let poster = frames[0].image, best = -1;
  for (let i = 0; i < frames.length; i += step) {
    const image2 = frames[i].image;
    if (!coverage.has(image2)) {
      const g = makeCanvas(16, 16).getContext("2d", { willReadFrequently: true });
      g.drawImage(image2, 0, 0, 16, 16);
      const data = g.getImageData(0, 0, 16, 16).data;
      let sum = 0;
      for (let j = 3; j < data.length; j += 4) sum += data[j];
      coverage.set(image2, sum);
    }
    if (coverage.get(image2) > best) {
      best = coverage.get(image2);
      poster = image2;
    }
  }
  return poster;
}
function layerPanel() {
  $5("layerCount").textContent = p.layers.length;
  const layerScroll = $5("layers").scrollTop;
  $5("layers").replaceChildren();
  p.layers.forEach((l, n) => {
    const div = document.createElement("div"), button = document.createElement("button"), eye = document.createElement("button");
    div.className = "layer" + (n === index ? " current" : "") + (l.visible ? " show" : "");
    const label = document.createElement("span"), info = document.createElement("small");
    label.textContent = l.name;
    info.textContent = (l.graph ? "ノード · " : l.sketch ? "</> " : "") + l.frames.length + " コマ · " + l.start + " ms";
    label.append(info);
    const thumb = makeCanvas(64, 64);
    fitBox(thumb, layerPoster(l.frames));
    button.append(thumb, label);
    button.title = l.name + "（ダブルクリックで改名）";
    eye.title = l.visible ? "非表示にする" : "表示する";
    icon(eye, l.visible ? "eye" : "hidden");
    eye.onclick = () => edit(() => l.visible = !l.visible);
    button.onclick = () => {
      if (index === n) return;
      pause();
      index = n;
      initial = false;
      if (t < l.start || t >= l.start + clock().length) t = l.start;
      refresh();
    };
    button.ondblclick = () => {
      const name = prompt("レイヤー名", l.name)?.trim();
      if (name) edit(() => l.name = name.slice(0, 80));
    };
    div.append(button, eye);
    $5("layers").prepend(div);
  });
  $5("layers").scrollTop = layerScroll;
  $5("up").disabled = index === p.layers.length - 1;
  $5("down").disabled = index === 0;
  $5("removeLayer").disabled = p.layers.length === 1;
}
function framePanel() {
  const strip = $5("frames"), scroll = strip.scrollLeft;
  const frames = current().frames;
  const buttons = frames.map((f, i) => {
    const btn = document.createElement("button"), n = document.createElement("span");
    n.textContent = String(i + 1).padStart(2, "0");
    if (f.key) {
      const diamond = document.createElement("b");
      diamond.textContent = "◆";
      n.append(diamond);
    }
    const thumb = makeCanvas(76, 76);
    fitBox(thumb, f.image);
    btn.append(n, thumb, f.ms + " ms");
    btn.title = i + 1 + " コマ目・ドラッグで並べ替え";
    btn.onclick = () => jump(i);
    btn.draggable = true;
    btn.ondragstart = (e) => e.dataTransfer.setData("application/x-dot-frame", String(i));
    btn.ondragover = (e) => {
      if (e.dataTransfer.types.includes("application/x-dot-frame")) {
        e.preventDefault();
        btn.classList.add("over");
      }
    };
    btn.ondragleave = () => btn.classList.remove("over");
    btn.ondrop = (e) => {
      const src = e.dataTransfer.getData("application/x-dot-frame");
      if (!src) return;
      e.preventDefault();
      btn.classList.remove("over");
      edit(() => frames.splice(i, 0, frames.splice(+src, 1)[0]));
      jump(i);
    };
    return btn;
  });
  strip.replaceChildren(...buttons);
  strip.scrollLeft = scroll;
  $5("removeFrame").disabled = frames.length === 1;
  const ms = frames[0].ms;
  $5("fps").value = frames.every((f) => f.ms === ms) ? Number((1e3 / ms).toFixed(2)) : "";
}
function refresh() {
  line = timeline(p);
  $5("showSketch").title = current().sketch ? "このレイヤーのスケッチを再編集" : "コードからアニメーションを生成";
  t = Math.max(0, Math.min(line.end - 1, t));
  $5("seek").max = line.end - 1;
  $5("title").value = p.title;
  $5("size").textContent = p.w + " × " + p.h + " px";
  $5("undo").disabled = !previous.length;
  $5("redo").disabled = !future.length;
  pressed("loop", p.loop);
  layerPanel();
  framePanel();
  setMode(mode);
  update();
  adjust();
}
function tick(now) {
  if (!playing) return;
  t += Math.max(0, now - lastTime) * Number($5("speed").value);
  lastTime = now;
  if (t >= line.end) {
    if (p.loop) t %= line.end;
    else {
      t = line.end - 1;
      ended = true;
      pause();
    }
  }
  update();
  if (playing) request = requestAnimationFrame(tick);
}
function togglePlay() {
  if (playing) {
    pause();
    update();
    return;
  }
  setMode("move");
  if (initial || ended || t >= line.end - 1) t = 0;
  initial = ended = false;
  playing = true;
  $5("play").title = "一時停止 (Space)";
  icon($5("play"), "pause");
  lastTime = performance.now();
  request = requestAnimationFrame(tick);
}
function setMode(name) {
  if (name !== "move") pause();
  mode = name;
  for (const k of ["move", "pen", "eraser"]) pressed(k, mode === k);
  $5("modeHint").hidden = mode === "move";
  view.style.cursor = mode === "move" ? "move" : "crosshair";
  render();
}
function changeKey() {
  edit(
    (i) => {
      const f = selection();
      f.key = f.key ? null : { ...pose(current(), clock(), clock().starts[i]) };
    },
    { align: true }
  );
}
function targetPose() {
  var _a;
  if (!clock().keys.length) return current().base;
  return (_a = selection()).key ?? (_a.key = { ...pose(current(), clock(), clock().starts[chosen()]) });
}
function drawStroke(x0, y0, x1, y1) {
  const g = selection().image.getContext("2d");
  const count2 = Math.max(1, Math.abs(x1 - x0), Math.abs(y1 - y0));
  g.fillStyle = $5("ink").value;
  for (let s = 0; s <= count2; s++) {
    const x = Math.round(x0 + (x1 - x0) * s / count2), y = Math.round(y0 + (y1 - y0) * s / count2);
    if (mode === "pen") g.fillRect(x, y, 1, 1);
    else g.clearRect(x, y, 1, 1);
  }
}
function point(e) {
  const r = view.getBoundingClientRect();
  return [
    Math.floor((e.clientX - r.x) * view.width / r.width),
    Math.floor((e.clientY - r.y) * view.height / r.height)
  ];
}
view.onpointerdown = (e) => {
  if (e.button !== 0 || drag) return;
  pause();
  const [x, y] = point(e);
  view.setPointerCapture(e.pointerId);
  drag = { id: e.pointerId, x, y };
  if (mode !== "move") {
    remember();
    selection().image = copyImage(selection().image);
    drawStroke(x, y, x, y);
    render();
  }
};
view.onpointermove = (e) => {
  if (!drag || drag.id !== e.pointerId) return;
  const [x, y] = point(e);
  if (mode === "move") {
    if (!drag.base) {
      if (x === drag.x && y === drag.y) return;
      remember();
      t = current().start + clock().starts[chosen()];
      drag.base = { ...targetPose() };
      line = timeline(p);
    }
    const v = targetPose();
    v.x = Math.max(-8192, Math.min(8192, Math.round(drag.base.x + x - drag.x)));
    v.y = Math.max(-8192, Math.min(8192, Math.round(drag.base.y + y - drag.y)));
    inspector();
  } else {
    drawStroke(drag.x, drag.y, x, y);
    drag.x = x;
    drag.y = y;
  }
  render();
};
view.onlostpointercapture = () => {
  drag = null;
  refresh();
};
function addFrame(blank) {
  if (current().frames.length >= 2e3) return notice("1 レイヤーは 2000 コマまでです");
  const i = chosen(), f = selection();
  edit(
    () => current().frames.splice(
      i + 1,
      0,
      blank ? frame(makeCanvas(f.image.width, f.image.height), f.ms) : { ...f, key: f.key && { ...f.key } }
    )
  );
  jump(i + 1);
}
function layerMove(step) {
  edit(() => {
    const [l] = p.layers.splice(index, 1);
    index += step;
    p.layers.splice(index, 0, l);
  });
}
function checkProject(layers) {
  integer2(layers.length, 1, 256);
  const imgs = new Set(layers.flatMap((l) => l.frames.map((f) => f.image)));
  if (imgs.size > 12e3 || Array.from(imgs).reduce((sum, im) => sum + im.width * im.height, 0) > 64e6)
    throw Error("作品全体の画像が大きすぎます。出力サイズかコマ数を減らしてください");
}
var importer = setupImport({
  replace,
  commit: (l, cols, target2) => {
    const w = Math.max(...l.frames.map((f) => f.image.width)), h = Math.max(...l.frames.map((f) => f.image.height));
    if (target2 === "new") {
      replace({ title: l.name.slice(0, 64), w, h, loop: true, cols, layers: [l] });
      return;
    }
    checkProject([...p.layers, l]);
    if (target2 === "append") {
      const dest = current().frames, i = dest.length;
      integer2(i + l.frames.length, 1, 2e3);
      edit(() => dest.push(...l.frames));
      jump(i);
    } else {
      edit(() => {
        p.layers.splice(++index, 0, l);
        t = 0;
      });
      if (w > p.w || h > p.h) notice("枠より大きな画像です。上の寸法ボタンで表示範囲を広げられます");
    }
  }
});
$5("import").onclick = () => {
  pause();
  importer.open();
};
$5("addLayer").onclick = () => {
  pause();
  importer.open("layer");
};
$5("append").onclick = () => {
  pause();
  importer.open("append");
};
$5("title").onchange = () => edit(() => p.title = $5("title").value.trim() || "無題");
$5("up").onclick = () => layerMove(1);
$5("down").onclick = () => layerMove(-1);
$5("cloneLayer").onclick = () => {
  if (p.layers.length >= 256) return notice("レイヤーの上限です");
  const layer = snapshot().p.layers[index];
  layer.name = (layer.name + " 複製").slice(0, 80);
  edit(() => p.layers.splice(++index, 0, layer));
};
$5("removeLayer").onclick = () => edit(() => {
  p.layers.splice(index, 1);
  index = Math.max(0, index - 1);
  t = current().start;
});
$5("addFrame").onclick = () => addFrame(true);
$5("cloneFrame").onclick = () => addFrame(false);
$5("removeFrame").onclick = () => edit((i) => current().frames.splice(i, 1), { align: true });
$5("home").onclick = () => goto(0);
$5("prev").onclick = () => jump(chosen() - 1);
$5("next").onclick = () => jump(chosen() + 1);
$5("onion").onclick = () => {
  pause();
  pressed("onion", !on2("onion"));
  render();
};
$5("play").onclick = togglePlay;
$5("seek").oninput = () => goto(+$5("seek").value);
$5("loop").onclick = () => {
  remember();
  p.loop = !p.loop;
  pressed("loop", p.loop);
  $5("undo").disabled = false;
  $5("redo").disabled = true;
};
$5("undo").onclick = () => restore2(previous, future);
$5("redo").onclick = () => restore2(future, previous);
$5("key").onclick = changeKey;
for (const k of ["move", "pen", "eraser"]) $5(k).onclick = () => setMode(k);
$5("bg").onclick = () => {
  const a = $5("art");
  a.className = { "": "check", check: "light", light: "" }[a.className];
};
$5("fit").onclick = () => {
  zoom = 0;
  adjust();
};
for (const id of ["minus", "plus"])
  $5(id).onclick = () => {
    const s = $5("art").clientWidth / view.width;
    zoom = Math.max(0.03, Math.min(60, s * (id === "minus" ? 0.8 : 1.25)));
    adjust();
  };
new ResizeObserver(adjust).observe($5("stage"));
$5("help").onclick = () => {
  pause();
  $5("guide").showModal();
};
var creating = false;
function dimensions(fresh) {
  pause();
  creating = fresh;
  $5("resizeTitle").textContent = fresh ? "新しいアニメーション" : "出力サイズ";
  $5("resizeHint").hidden = fresh;
  $5("resize").textContent = fresh ? "作成" : "変更";
  $5("width").value = fresh ? 128 : p.w;
  $5("height").value = fresh ? 128 : p.h;
  $5("resizeDialog").showModal();
}
$5("size").onclick = () => dimensions(false);
$5("new").onclick = () => dimensions(true);
$5("resize").onclick = () => {
  zoom = 0;
  const w = read("width", p.w), h = read("height", p.h);
  if (creating) {
    replace({
      title: "無題",
      w,
      h,
      loop: true,
      cols: 5,
      layers: [track("レイヤー 1", [frame(makeCanvas(w, h))])]
    });
    setMode("pen");
  } else
    edit(() => {
      p.w = w;
      p.h = h;
    });
  $5("resizeDialog").close();
};
for (const field of ["x", "y", "scale", "angle", "duration", "start", "fps", "blend"]) {
  $5(field).addEventListener("focus", () => {
    if (playing) {
      pause();
      update();
    }
  });
}
$5("drop").onkeydown = (e) => {
  if (e.key === "Enter" || e.key === " ") {
    e.preventDefault();
    $5("files").click();
  }
};
$5("duration").onchange = () => edit(() => selection().ms = read("duration", selection().ms), { align: true });
$5("equal").onclick = () => {
  const fps = $5("fps").valueAsNumber;
  if (!(fps >= 1 && fps <= 120)) return notice("1〜120 fps を指定してください");
  edit(
    () => current().frames.forEach(
      (f, i) => f.ms = Math.round(1e3 * (i + 1) / fps) - Math.round(1e3 * i / fps)
    ),
    { align: true }
  );
  $5("fps").value = fps;
};
$5("start").onchange = () => edit(() => current().start = read("start", current().start), { align: true });
$5("hold").onchange = () => edit(() => current().hold = $5("hold").checked);
$5("blend").onchange = () => edit(() => current().blend = $5("blend").value);
for (const k of ["x", "y", "scale", "angle"])
  $5(k).onchange = () => {
    const value = read(k, Math.round(pose(current(), clock(), t - current().start)[k]));
    $5(k).value = value;
    edit(() => targetPose()[k] = value, { align: true });
  };
for (const k of ["glow", "trail", "alpha"]) {
  let pending = false;
  $5(k).oninput = () => {
    if (!pending) {
      pause();
      remember();
      pending = true;
      t = current().start + clock().starts[chosen()];
    }
    (k === "alpha" ? targetPose() : current())[k] = +$5(k).value;
    line = timeline(p);
    update();
  };
  $5(k).onchange = () => {
    pending = false;
    refresh();
  };
}
$5("save").onclick = () => {
  try {
    checkProject(p.layers);
    const data = new Blob([serialize(p)], { type: "application/json" });
    if (data.size > 15e7) throw Error("保存容量の上限を超えています");
    download(data, fname() + ".dot.json");
    saved = version;
    notice("プロジェクトを保存しました");
  } catch (e) {
    notice(e.message);
  }
};
var exportJob;
function exportSummary() {
  const { project: p2, line: line2, allCuts } = exportJob;
  const type = $5("format").value;
  const cuts = type === "gif" ? gifExposures(allCuts) : allCuts;
  exportJob.cuts = cuts;
  $5("columns").max = cuts.length;
  if (+$5("columns").value > cuts.length) $5("columns").value = cuts.length;
  const sheet = ["png", "pixi", "phaser", "js"].includes(type);
  const cols = Math.min(cuts.length, read("columns", p2.cols));
  $5("columnsRow").hidden = !sheet;
  $5("formatInfo").textContent = formatHints[type];
  const grid = sheet ? "　シート " + p2.w * cols + " × " + p2.h * Math.ceil(cuts.length / cols) + " px" : "";
  $5("exportSpec").textContent = type === "still" ? p2.w + " × " + p2.h + " px" : cuts.length + " コマ · " + line2.end + " ms" + grid;
}
$5("columns").oninput = $5("format").onchange = exportSummary;
function openExport(project, line2, time) {
  const allCuts = exposures(project, line2);
  exportJob = { project, line: line2, time, allCuts };
  $5("columns").value = Math.min(allCuts.length, project.cols);
  $5("download").querySelector(".error").textContent = "";
  $5("download").querySelector("h2").textContent = "書き出す　" + project.title;
  exportSummary();
  $5("download").showModal();
}
$5("download").addEventListener("close", () => {
  if (!$5("download").open) exportJob = null;
});
$5("export").onclick = () => {
  pause();
  try {
    openExport(p, line, t);
  } catch (e) {
    notice(e.message);
  }
};
function singleLayer(layer) {
  const { w, h } = layer.graph || layer.sketch;
  return {
    title: layer.name,
    w,
    h,
    cols: Math.ceil(Math.sqrt(layer.frames.length)),
    loop: true,
    layers: [layer]
  };
}
var writing = false;
$5("download").oncancel = (e) => {
  if (writing) e.preventDefault();
};
$5("render").onclick = async () => {
  const dlg = $5("download"), msg = dlg.querySelector(".error");
  try {
    const { project, line: line2, cuts, time } = exportJob;
    const format2 = $5("format").value, cols = $5("columnsRow").hidden ? 1 : integer2($5("columns").valueAsNumber, 1, cuts.length);
    writing = true;
    dlg.querySelectorAll("button,input,select").forEach((el2) => el2.disabled = true);
    const { blob, ext } = await write(
      format2,
      project,
      line2,
      cuts,
      cols,
      time,
      (s) => msg.textContent = s
    );
    download(blob, fname(project) + "." + ext);
    dlg.close();
    if (project === p) notice("書き出しました");
  } catch (e) {
    msg.textContent = e.message;
  } finally {
    writing = false;
    dlg.querySelectorAll("button,input,select").forEach((el2) => el2.disabled = false);
  }
};
window.addEventListener("keydown", (e) => {
  if (!p || drag || document.querySelector("dialog[open]") || e.isComposing) return;
  if ((e.ctrlKey || e.metaKey) && e.key.toLowerCase() === "s") {
    e.preventDefault();
    $5("save").click();
    return;
  }
  if (e.target.matches("select,input:not([type=range])")) {
    if (e.key === "Enter") e.target.blur();
    return;
  }
  const key = e.key.toLowerCase();
  const id = e.ctrlKey || e.metaKey ? { z: e.shiftKey ? "redo" : "undo", d: "cloneFrame", y: "redo" }[key] : {
    " ": "play",
    home: "home",
    arrowleft: "prev",
    arrowright: "next",
    delete: "removeFrame",
    v: "move",
    b: "pen",
    e: "eraser",
    k: "key"
  }[key];
  if (id) {
    e.preventDefault();
    $5(id).click();
  }
});
window.addEventListener("beforeunload", (e) => {
  if (version !== saved) {
    e.preventDefault();
    e.returnValue = "";
  }
});
function example(chain2) {
  const proj = sample(source, chain2);
  replace(proj, chain2 ? 515 : 500);
}
async function start() {
  source = await readImage("samples/Explosion-15.png");
  for (const chain2 of [false, true]) {
    const proj = sample(source, chain2), c = makeCanvas(proj.w, proj.h);
    composite(c.getContext("2d"), proj, timeline(proj), chain2 ? 515 : 500);
    fitBox((chain2 ? $5("chain") : samples).querySelector("canvas"), c);
  }
  example(false);
  samples.onclick = () => example(false);
  $5("chain").onclick = () => example(true);
  const generators = {
    source,
    pause,
    icon,
    current,
    exportLayer(layer, frame2) {
      const project = singleLayer(layer);
      if (layer.frames.length === 48) project.cols = 8;
      const line2 = timeline(project);
      openExport(project, line2, line2.clocks[0].starts[frame2]);
    },
    commit(layer, target2) {
      const { w, h } = layer.graph || layer.sketch;
      if (target2 === "new") {
        replace(singleLayer(layer));
      } else {
        const update2 = target2 === "update";
        const layers = p.layers.slice();
        if (update2) {
          const old = current();
          layer.frames.forEach((f, i) => {
            f.key = old.frames[i]?.key ?? null;
          });
          layers[index] = {
            ...old,
            frames: layer.frames,
            sketch: layer.sketch,
            graph: layer.graph
          };
        } else layers.splice(index + 1, 0, layer);
        checkProject(layers);
        edit(() => {
          p.layers = layers;
          if (!update2) index++;
          t = 0;
        });
        if (w > p.w || h > p.h)
          notice("生成した画像の一部が枠の外です。右上の出力サイズで表示範囲を調整できます。");
      }
      togglePlay();
    }
  };
  const openNodes = installNodes({
    ...generators,
    choosePicture(project, pose2, autoplay) {
      replace(project, pose2, 2);
      if (autoplay) togglePlay();
    }
  });
  installSketch({ ...generators, openNodes });
  installGallery(
    source,
    pause,
    (project) => {
      replace(project, 0, 1);
      togglePlay();
    },
    notice
  );
  if (location.hash === "#board") {
    const url = sessionStorage.getItem("dot.motion.import");
    if (url) {
      importer.open();
      importer.show([await readImage(url)], "ドット絵");
    }
  }
}
start().catch((e) => notice("素材を開けませんでした。" + e.message));
