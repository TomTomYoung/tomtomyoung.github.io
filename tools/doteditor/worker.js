// sketch-noise.js
var { floor } = Math;
var lerp = (a, b, u) => a + (b - a) * u;
function generator(seed) {
  let state = seed >>> 0;
  return () => {
    state = Math.imul(state, 1664525) + 1013904223 >>> 0;
    return state / 4294967296;
  };
}
function field(seed) {
  const rand = generator(seed);
  const table = Float32Array.from({ length: 4096 }, rand);
  function sample(x, y, z) {
    const X = floor(x), Y = floor(y), Z = floor(z);
    const f = (t) => t * t * (3 - 2 * t), u = f(x - X), v = f(y - Y);
    const row = (i2) => lerp(table[i2 & 4095], table[i2 + 1 & 4095], u);
    const plane = (i2) => lerp(row(i2), row(i2 + 37), v);
    const i = X + 37 * Y + 733 * Z;
    return lerp(plane(i), plane(i + 733), f(z - Z));
  }
  return (x, y = 0, z = 0) => sample(x, y, z) * 0.65 + sample(2 * x, 2 * y, 2 * z) * 0.25 + sample(4 * x, 4 * y, 4 * z) * 0.1;
}

// sketch-language.js
var types = new Set(
  "void float double int boolean color String char long let const var function".split(" ")
);
var precedence = {
  "=": 1,
  "+=": 1,
  "-=": 1,
  "*=": 1,
  "/=": 1,
  "%=": 1,
  "?": 2,
  "||": 3,
  "&&": 4,
  "==": 5,
  "!=": 5,
  "<": 6,
  ">": 6,
  "<=": 6,
  ">=": 6,
  "+": 7,
  "-": 7,
  "*": 8,
  "/": 8,
  "%": 8
};
function fail(line, message) {
  throw Error(line + " 行目　" + message);
}
function tokenize(source) {
  const tokens = [];
  const pattern = /\s+|\/\/[^\n]*|\/\*[\s\S]*?\*\/|"(?:\\.|[^"\\\n])*"|'(?:\\.|[^'\\\n])*'|#[\da-fA-F]{6}\b|(?:\d+\.?\d*|\.\d+)(?:e[+-]?\d+)?[fF]?|[\p{L}_$][\p{L}\p{N}_$]*|==|!=|<=|>=|\+\+|--|\+=|-=|\*=|\/=|%=|&&|\|\||./guy;
  let line = 1;
  for (const [value] of source.matchAll(pattern)) {
    if (!/^\s|^\/\/|^\/\*/.test(value)) tokens.push({ value, line });
    line += value.split("\n").length - 1;
  }
  tokens.push({ value: "", line });
  return tokens;
}
var scope = (parent) => Object.create(parent);
function binary(op, a, b, line) {
  if (Array.isArray(a) || Array.isArray(b)) fail(line, "配列には添字を指定してください");
  switch (op) {
    case "+": {
      const v = a + b;
      if (typeof v === "string" && v.length > 4096) fail(line, "文字列が長すぎます");
      return v;
    }
    case "-":
      return a - b;
    case "*":
      return a * b;
    case "/":
      return a / b;
    case "%":
      return a % b;
    case "==":
      return a === b;
    case "!=":
      return a !== b;
    case "<":
      return a < b;
    case ">":
      return a > b;
    case "<=":
      return a <= b;
    case ">=":
      return a >= b;
  }
  fail(line, "演算子を確認してください");
}
function compileSketch(source, api, globals) {
  const tokens = tokenize(source), functions = /* @__PURE__ */ new Map(), root = scope(null);
  const steps = 15e5;
  let pos = 0, depth = 0, budget = steps, allocated = 0;
  const at = () => tokens[pos].value;
  const eat = (s) => at() === s && !!++pos;
  function need(s) {
    if (!eat(s))
      fail(
        tokens[pos].line,
        "「" + s + "」が必要です。" + (at() ? "「" + at() + "」の前を確認してください" : "")
      );
  }
  function name() {
    if (!/^[\p{L}_$]/u.test(at())) fail(tokens[pos].line, "名前が必要です");
    return tokens[pos++].value;
  }
  function spend(line) {
    if (--budget < 0) fail(line, "1 コマの計算量を超えました。ループの終了条件を確認してください");
  }
  function call(id, args, line) {
    spend(line);
    if (functions.has(id)) {
      if (depth >= 48) fail(line, "関数の呼び出しが深すぎます");
      const { params, body } = functions.get(id), local2 = scope(root);
      if (params.length !== args.length) fail(line, id + " の引数は " + params.length + " 個です");
      params.forEach((key, i) => local2[key] = args[i]);
      depth++;
      const out = body(local2);
      depth--;
      return out?.value;
    }
    if (!Object.hasOwn(api, id)) fail(line, "未定義の関数 " + id + "()");
    if (id !== "outList" && args.some(Array.isArray)) fail(line, "配列には添字を指定してください");
    try {
      return api[id](...args);
    } catch (e) {
      fail(line, e.message);
    }
  }
  function variable(id, line) {
    function owner(env2) {
      for (let p = env2; p; p = Object.getPrototypeOf(p)) if (Object.hasOwn(p, id)) return p;
    }
    const read = (env2) => {
      const p = owner(env2);
      if (p) return p[id];
      if (Object.hasOwn(globals, id)) return globals[id];
      fail(line, "未定義の変数 " + id);
    };
    read.ref = (env2) => {
      const p = owner(env2);
      if (!p) fail(line, "代入できません　" + id);
      return [p, id];
    };
    return read;
  }
  function write(left, op, right, line, post = false) {
    if (!left.ref) fail(line, "変数か配列の要素に代入してください");
    return (env2) => {
      const [obj, key] = left.ref(env2), old = obj[key], v = right(env2);
      if (Array.isArray(obj) && Array.isArray(v)) fail(line, "一次元配列のみ使えます");
      obj[key] = op === "=" ? v : binary(op[0], old, v, line);
      return post ? old : obj[key];
    };
  }
  function argumentList(item, end) {
    const a = [];
    if (!eat(end)) {
      do {
        a.push(item());
      } while (eat(","));
      need(end);
    }
    return a;
  }
  function primary() {
    const { value: s, line } = tokens[pos];
    if (eat("(")) {
      const v = expr();
      need(")");
      return v;
    }
    if (eat("-") || eat("+") || eat("!")) {
      const v = expr(9);
      return (env2) => s === "!" ? !v(env2) : s === "-" ? -v(env2) : +v(env2);
    }
    if (eat("++") || eat("--")) return write(expr(9), s, () => 1, line);
    if (eat("new")) {
      if (!types.has(name())) fail(line, "数値配列を指定してください");
      need("[");
      const size = expr();
      need("]");
      return (env2) => {
        const n = size(env2);
        if (!Number.isInteger(n) || n < 0 || n > 65536 || (allocated += n) > 2e6)
          fail(line, "配列の要素数が範囲外です");
        return new Array(n).fill(0);
      };
    }
    if (eat("[") || eat("{")) {
      const list2 = argumentList(() => expr(), s === "[" ? "]" : "}");
      return (env2) => {
        if ((allocated += list2.length) > 2e6) fail(line, "配列の要素数が範囲外です");
        const values = list2.map((v) => v(env2));
        if (values.some(Array.isArray)) fail(line, "一次元配列のみ使えます");
        return values;
      };
    }
    if (/^\d|^\.\d/.test(s)) {
      pos++;
      const n = Number(s.replace(/[fF]$/, ""));
      return () => n;
    }
    if (s[0] === "#") {
      pos++;
      return () => s;
    }
    if (/^["']/.test(s)) {
      if (s.length < 2) fail(line, "文字列を閉じてください");
      pos++;
      const text = s.slice(1, -1).replace(/\\(.)/g, "$1");
      return () => text;
    }
    if (eat("true") || eat("false")) return () => s === "true";
    const id = name();
    if (eat("(")) {
      const args = argumentList(() => expr(), ")");
      return (env2) => call(
        id,
        args.map((v) => v(env2)),
        line
      );
    }
    const read = variable(id, line);
    if (eat(".")) {
      need("length");
      return (env2) => read(env2)?.length || 0;
    }
    if (!eat("[")) return read;
    const idx = expr();
    need("]");
    const access = (env2) => {
      const [arr, i] = access.ref(env2);
      return arr[i];
    };
    access.ref = (env2) => {
      const arr = read(env2), i = idx(env2);
      if (!Array.isArray(arr) || !Number.isInteger(i) || i < 0 || i >= arr.length)
        fail(line, id + " の添字が範囲外です");
      return [arr, i];
    };
    return access;
  }
  function expr(min5 = 1) {
    let v = primary();
    if (at() === "++" || at() === "--") {
      const { value, line } = tokens[pos++];
      v = write(v, value, () => 1, line, true);
    }
    while (Object.hasOwn(precedence, at()) && precedence[at()] >= min5) {
      const { value: op, line } = tokens[pos++], p = precedence[op], left = v;
      if (op === "?") {
        const yes = expr();
        need(":");
        const no = expr(2);
        v = (env2) => left(env2) ? yes(env2) : no(env2);
      } else {
        const right = expr(p === 1 ? 1 : p + 1);
        if (p === 1) v = write(left, op, right, line);
        else if (op === "&&") v = (env2) => left(env2) && right(env2);
        else if (op === "||") v = (env2) => left(env2) || right(env2);
        else v = (env2) => binary(op, left(env2), right(env2), line);
      }
    }
    return v;
  }
  function type() {
    const kind = name();
    if (eat("[")) need("]");
    return kind;
  }
  function declaration(global) {
    const kind = type(), id = name();
    if (global && eat("(")) {
      const params = argumentList(() => {
        if (types.has(at())) type();
        return name();
      }, ")");
      if (functions.has(id)) fail(tokens[pos].line, id + " が重複しています");
      need("{");
      const body = block();
      functions.set(id, { params, body });
      return () => {
      };
    }
    const defs = [];
    let key = id;
    do {
      if (defs.length) key = name();
      if (eat("[")) need("]");
      const init2 = eat("=") ? expr() : () => kind === "boolean" ? false : 0;
      defs.push([key, init2]);
    } while (eat(","));
    need(";");
    return (env2) => {
      for (const [id2, v] of defs) env2[id2] = v(env2);
    };
  }
  function statement(global = false, loop = false) {
    const { line } = tokens[pos];
    if (eat(";")) return () => {
    };
    if (eat("{")) {
      const body = block(false, loop);
      return (env2) => body(scope(env2));
    }
    if (eat("if")) {
      need("(");
      const cond = expr();
      need(")");
      const yes = statement(false, loop), no = eat("else") ? statement(false, loop) : () => {
      };
      return (env2) => cond(env2) ? yes(env2) : no(env2);
    }
    const forLoop = eat("for");
    if (forLoop || eat("while")) {
      need("(");
      const init2 = forLoop ? statement() : () => {
      };
      const cond = at() === ";" ? () => true : expr();
      if (forLoop) need(";");
      const next = at() === ")" ? () => {
      } : expr();
      need(")");
      const body = statement(false, true);
      return (parent) => {
        const env2 = scope(parent);
        init2(env2);
        while (cond(env2)) {
          spend(line);
          const result = body(env2);
          if (result?.kind === "break") break;
          if (result?.kind === "return") return result;
          next(env2);
        }
      };
    }
    if (eat("return")) {
      const v2 = at() === ";" ? () => {
      } : expr();
      need(";");
      return (env2) => ({ kind: "return", value: v2(env2) });
    }
    if (loop && (at() === "break" || at() === "continue")) {
      const kind = name();
      need(";");
      return () => ({ kind });
    }
    if (types.has(at()) && tokens[pos + 1].value !== "(") return declaration(global);
    const v = expr();
    need(";");
    return (env2) => {
      v(env2);
    };
  }
  function block(global = false, loop = false) {
    const stmts = [];
    while (at() && at() !== "}") stmts.push(statement(global, loop));
    if (!global) need("}");
    return (env2) => {
      for (const s of stmts) {
        const result = s(env2);
        if (result) return result;
      }
    };
  }
  const init = block(true);
  if (at()) fail(tokens[pos].line, "余分な「}」があります");
  if (!functions.has("draw") && !functions.has("setup")) fail(1, "void draw() { … } を定義してください");
  init(root);
  if (functions.has("setup")) call("setup", [], 1);
  return () => {
    budget = steps;
    if (functions.has("draw")) call("draw", [], 1);
  };
}

// node-plume.js
var { min, max, round, floor: floor2 } = Math;
var clamp = (x, hi = 1) => min(hi, max(0, x));
var rgb = (hex) => [1, 3, 5].map((i) => parseInt(hex.slice(i, i + 2), 16));
var mix = (a, b, t) => a.map((x, i) => round(x + t * (b[i] - x)));
function palette(smoke, fire2) {
  const dark = rgb(smoke), bright = rgb(fire2);
  const embers = bright.map((v) => round(v * 0.56));
  const gold2 = bright.map((v) => min(255, round(2.38 * v + 19)));
  return [
    ...[0.44, 0.64, 0.83, 1, 1.18, 1.42].map((f) => dark.map((v) => min(255, round(f * v)))),
    mix(dark, embers, 0.65),
    embers,
    bright,
    mix(bright, gold2, 0.56),
    gold2,
    mix(gold2, [255, 255, 243], 0.46),
    mix(gold2, [255, 255, 252], 0.8),
    [255, 255, 255]
  ];
}
function drawPlume(ctx, v, seed, time) {
  const { width: w, height: h } = ctx.canvas;
  const opacity = clamp(v.濃度);
  if (!opacity || !v.点群.length) return;
  const colors = palette(v.煙色, v.炎色);
  const noise2 = field(seed);
  const depth = new Float32Array(w * h).fill(-1);
  const heat = new Float32Array(w * h);
  const shade = new Float32Array(w * h);
  const image2 = ctx.createImageData(w, h);
  const pixels = image2.data;
  let work = 0;
  const rough = clamp(v.乱れ, 2);
  v.点群.forEach(([dx, dy, s], i) => {
    const r = clamp(v.半径 * s, 4096);
    if (r < 0.35) return;
    const x = dx + w / 2 - 0.5, y = dy + h / 2 - 0.5, extent = r * 1.25;
    const left = max(0, Math.ceil(x - extent)), right = min(w - 1, floor2(x + extent));
    const top = max(0, Math.ceil(y - extent)), bottom = min(h - 1, floor2(y + extent));
    if (left > right || top > bottom) return;
    work += (right - left + 1) * (bottom - top + 1);
    if (work > 16e6) throw Error("炎の点数か半径を減らしてください");
    const temperatures = v.熱量列;
    const energy = clamp((temperatures.length ? temperatures[i % temperatures.length] : 1) * v.熱量, 3);
    for (let j = top; j <= bottom; j++) {
      const b = (j - y) / r;
      for (let k = left; k <= right; k++) {
        const a = (k - x) / r, d = 1 - a * a - b * b;
        const p = j * w + k;
        if (d <= depth[p] || d < -0.55) continue;
        depth[p] = d;
        heat[p] = energy;
        shade[p] = 0.38 * d - 0.29 * b - 0.16 * a;
      }
    }
  });
  for (let y = 0; y < h; y++) {
    for (let x = 0; x < w; x++) {
      const i = y * w + x, d = depth[i];
      if (d < -0.55) continue;
      const cloud = noise2(x * 0.081, y * 0.081 + time * 3, time * 3.7) - 0.5;
      const fleck = noise2(x * 0.315 + 17, y * 0.315 + time * 9, 40 + time * 6) - 0.5;
      const texture = rough * (cloud + 0.52 * fleck);
      const surface = d + texture * 1.44 - (1 - clamp(heat[i] * 2)) * 0.16;
      if (surface <= 0) continue;
      const temp = heat[i] * (0.65 + 0.43 * d + texture * 1.46);
      const light = shade[i] + 0.85 * texture;
      const index = temp < 0.31 ? floor2(clamp(2.55 + light * 5 + temp * 3, 5)) : floor2(clamp(6 + (temp - 0.31) * 8.9, 13));
      const c = colors[index];
      const k = i * 4;
      pixels[k] = c[0];
      pixels[k + 1] = c[1];
      pixels[k + 2] = c[2];
      pixels[k + 3] = 255 * opacity * clamp(0.34 + surface * 3.1) * (index < 6 ? 0.6 + surface * 0.28 : 1);
    }
  }
  ctx.putImageData(image2, 0, 0);
}

// motion.js
function makeCanvas(w, h) {
  if (typeof document === "undefined") return new OffscreenCanvas(w, h);
  const c = document.createElement("canvas");
  c.width = w;
  c.height = h;
  return c;
}

// spells.js
var { sin, cos, PI, sqrt, floor: floor3, abs, max: max2, min: min2, pow } = Math;
var tau = 2 * PI;
var clamp2 = (x) => max2(0, min2(1, x));
var phase = (t, a, b) => clamp2((t - a) / (b - a));
var ease = (x) => 1 - (1 - clamp2(x)) ** 3;
var env = (t, a, b, c, d) => phase(t, a, b) * (1 - phase(t, c, d));
var mix2 = (a, b, t) => a + (b - a) * t;
var white = "#fffef1";
function rnd(i, j = 0) {
  let x = Math.imul(i + 983, 374761393) ^ Math.imul(j + 89, 668265263);
  x = Math.imul(x ^ x >>> 13, 1274126177);
  return ((x ^ x >>> 16) >>> 0) / 4294967296;
}
function local(g, x, y, angle, alpha, fn) {
  if (alpha <= 0) return;
  g.save();
  g.globalAlpha *= clamp2(alpha);
  g.translate(x, y);
  g.rotate(angle);
  fn();
  g.restore();
}
function path(g, points2, color2, width = 0, alpha = 1) {
  if (!points2.length || alpha <= 0) return;
  const a = g.globalAlpha;
  g.globalAlpha *= clamp2(alpha);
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
  g.globalAlpha *= clamp2(alpha);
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
  g.globalAlpha *= clamp2(alpha);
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
function burst(g, x, y, u, r, count2, colors, gravity = 0, flat = 1) {
  if (u <= 0 || u >= 1) return;
  for (let i = 0; i < count2; i++) {
    const a = rnd(i, 4) * tau, d = (0.32 + 0.68 * rnd(i)) * r, life = clamp2(u / (0.56 + 0.44 * rnd(i, 2)));
    const at = (t) => [
      x + d * cos(a) * (1 - (1 - t) ** 2),
      y + flat * d * sin(a) * (1 - (1 - t) ** 2) + gravity * t * t
    ];
    const [xx, yy] = at(life), c = colors[i % colors.length];
    path(
      g,
      [at(max2(0, life - 0.025 - rnd(i, 6) * 0.12)), [xx, yy]],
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
    g.drawImage(atlas, id % 2 * 192, floor3(id / 2) * 192, 192, 192, -size / 2, -size / 2, size, size);
  });
}
var blue = ["#284cff", "#179bff", "#63edff", white];
var gold = ["#ff5611", "#ffa125", "#ffe85a", white];
var violet = ["#6121eb", "#ae55ff", "#ff9afd", white];
var mint = ["#09ac83", "#46ffc5", "#c7ff79", white];
function crescent([back, g, dust], t) {
  const u = phase(t, 0.04, 0.74), a = env(t, 0, 0.16, 0.52, 0.81);
  const start = -2.85 + 4.85 * phase(u, 0.35, 1) ** 1.55, end = -2.85 + 4.85 * ease(u * 1.54);
  local(g, -3, 3, -0.69, a, () => {
    for (let j = 0; j < 4; j++) {
      const outer = [], inner = [];
      for (let k = 0; k <= 55; k++) {
        const f = k / 55, b = mix2(start, end, f), w = sin(f * PI) ** 0.75 * (1 + 0.32 * f);
        const point = (r) => [cos(b) * r, sin(b) * r * 0.63];
        outer.push(point(51 + (j === 0 ? 4 : 0) * w));
        inner.push(point(51 - [22, 16, 10, 4][j] * w));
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
        start + j * 0.23,
        max2(start + j * 0.23, end - 0.3 * j)
      );
    star(g, 51 * cos(end), 32 * sin(end), 13, "#33cfff", end);
  });
  halo(back, 0, 0, 54, "#0877ff", a * 0.55);
  const hit = env(t, 0.17, 0.24, 0.29, 0.56);
  streak(dust, 1, 1, -0.66, 62, 4, blue, hit);
  star(dust, 1, 1, 23 * hit, "#87faff", 0.28);
  burst(dust, 2, 2, phase(t, 0.2, 0.93), 60, 33, blue, 8, 0.85);
}
function cross([b, g, d], t) {
  const red = ["#970538", "#ff185c", "#ff9f51", white];
  for (let j = 0; j < 2; j++) {
    const u = phase(t, 0.03 + j * 0.21, 0.62 + j * 0.21), a2 = env(u, 0, 0.2, 0.39, 1);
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
      streak(g, min2(0, x), 0, 0, min2(68, x + 64), 10 * (1 - u * u), red);
      star(g, x, 0, 13, "#ff3341", 0.5);
    });
  }
  const a = env(t, 0.23, 0.31, 0.39, 0.8);
  halo(b, 0, 0, 52, "#ec002d", a);
  for (let i = 0; i < 11; i++) streak(d, 0, 0, i * 2.4, 36 * rnd(i) * a, 2 * a, red);
  ring(b, 0, 0, 50 * ease(phase(t, 0.31, 0.72)), 44 * ease(phase(t, 0.31, 0.72)), "#ff435a", 2 * a, a);
  star(d, 0, 0, 26 * a, "#ffce89", 0.12);
  burst(d, 0, 0, phase(t, 0.29, 0.96), 61, 53, red, 15);
}
function lightning([b, g, d], t, i) {
  const u = phase(t, 0.09, 0.27), a = env(t, 0.04, 0.2, 0.39, 0.76);
  const flicker = i === 8 || i === 12 ? 0.52 : 1;
  const seed = floor3(i / 3);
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
  const h = env(t, 0.22, 0.27, 0.37, 0.73);
  star(d, 0, 34, h * 27, "#ffd400", 0.02);
  streak(d, 0, 35, 0, 53, 6, gold, h);
  const r = ease(phase(t, 0.22, 0.89)) * 53;
  ring(b, 0, 35, r, r * 0.22, "#fbb7ff", 2 * (1 - t), h);
  burst(d, 0, 32, phase(t, 0.21, 0.96), 61, 45, gold, 8, 0.6);
}
function ice([b, g, d], t) {
  const f = env(t, 0.07, 0.21, 0.62, 0.86);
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
    const k = ease(phase(t, 0.04 + j * 0.05, 0.31 + j * 0.05)), s = phase(t, 0.56 + j * 0.02, 0.8 + j * 0.02);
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
      if (t > 0.48)
        path(g, [l, [4, -len * 0.48], [-4, -len * 0.35], [w * 0.72, -len * 0.26]], white, 1.2);
      star(g, 0, -len, 4 + 3 * sin(j + 25 * t), "#c4fcff");
    });
  });
  const u = phase(t, 0.54, 0.98);
  for (let i = 0; i < 49; i++) {
    const x = (rnd(i) - 0.5) * (42 + 69 * ease(u)), y = 22 - rnd(i, 2) * 56 - 36 * u + 57 * u * u;
    if (i < 20 && t < 0.6) star(d, x, y, 5 * rnd(i, 7) * f, "#7effff", 0.2 + t);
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
  const i = floor3(x), j = floor3(y), a = x - i, b = y - j;
  return mix2(mix2(rnd(i, j), rnd(i + 1, j), a), mix2(rnd(i, j + 1), rnd(i + 1, j + 1), a), b);
}
function fire([b, g, d], t) {
  const a = env(t, 0, 0.17, 0.5, 0.98), height = 86 * ease(phase(t, 0, 0.47)), y0 = 44 - 52 * phase(t, 0.65, 1);
  halo(b, 0, -1, 52, "#ff3406", a * 0.7, 58);
  const pal = ["#ba183b", "#ff3810", "#ff7210", "#ffb41b", "#fff65f", "#fffcd9"];
  const pixels = g.createImageData(128, 128);
  const colors = pal.map((c) => parseInt(c.slice(1), 16));
  for (let y = 0; y < 128; y++)
    for (let x = 0; x < 128; x++) {
      const z = (y0 + 64 - y) / max2(1, height), r = x - 64;
      if (z < -0.08 || z > 1.2) continue;
      const nx = (r + sin(z * 10 - t * 20) * z * 11) / 10, ny = z * 4 - t * 8;
      const heat = 1.3 - z * 0.78 - abs(nx) * (0.35 + 0.08 * z) - pow(abs(r) / 39, 4) * 0.75 + (noise(nx * 0.72, ny) - 0.5) * 1.09 + (noise(nx * 2, ny * 2) - 0.5) * 0.42 + (noise(nx * 4, ny * 5) - 0.5) * 0.22;
      if (heat < 0.08) continue;
      const offset = (x + y * 128) * 4, c = colors[min2(5, floor3(heat * 5.3))];
      pixels.data[offset] = c >> 16;
      pixels.data[offset + 1] = c >> 8 & 255;
      pixels.data[offset + 2] = c & 255;
      pixels.data[offset + 3] = 255 * a * clamp2((1.2 - z) * 6) * clamp2((z + 0.08 - abs(r) * 3e-3) * 12) * clamp2(heat * 5);
    }
  g.putImageData(pixels, 0, 0);
  halo(d, 0, y0 - 3, 46, "#ff9a16", a, 10);
  for (let i = 0; i < 63; i++) {
    const u = (t * 1.58 + rnd(i)) % 1, x = sin(i * 7 + u * 3) * (0.3 + rnd(i, 2)) * (18 + u * 25);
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
function water([b, g, d], t) {
  const u = phase(t, 0.06, 0.89), v = sin(PI * u) ** 0.8, f = env(t, 0, 0.12, 0.71, 0.99);
  for (let i = 0; i < 4; i++) {
    const r = phase(t, i * 0.1, 0.81 + i * 0.06) * 56;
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
    const w = phase(t, 0.04 + rnd(i, 9) * 0.25, 0.78 + rnd(i, 11) * 0.21);
    const x = (rnd(i) - 0.5) * (26 + 86 * ease(w)), y = 26 - (28 + 54 * rnd(i, 8)) * 4 * w * (1 - w);
    const r = (1.1 + 2.7 * rnd(i, 1)) * sin(w * PI);
    local(d, x, y, -0.1 + x * 0.02, 1, () => {
      orb(d, 0, 0, r, "#1182ff", 1, r * 1.5);
      orb(d, 0, -r * 0.3, 0.73 * r, "#54f3ff", 1, r);
      orb(d, -0.15 * r, -r * 0.7, r * 0.48, white);
    });
  }
}
function wind([b, g, d], t) {
  const f = env(t, 0, 0.23, 0.68, 0.985);
  halo(b, 0, -4, 42, "#18b893", f * 0.54, 54);
  for (let j = 0; j < 10; j++) {
    const edge = [], lower = [];
    for (let k = 0; k <= 42; k++) {
      const n = k / 42, v = (j + n * 1.45) / 11.5, ang = 18 * t + v * 23 + j * 0.38;
      const r = (8 + 42 * v) * (0.55 + 0.45 * f), x = sin(7 * v - 8 * t) * 7 + r * cos(ang), y = 42 - 82 * v + sin(ang) * r * 0.31;
      edge.push([x, y]);
      lower.push([x, y + (3 + j * 0.42) * sin(n * PI)]);
    }
    path(g, edge.concat(lower.reverse()), j % 2 ? "#3bdec9" : "#94fa81", 0, 0.8 * f);
    path(g, edge, j % 2 ? white : "#c1ffae", 1.3, f);
  }
  for (let i = 0; i < 36; i++) {
    const u = (rnd(i) + 1.12 * t) % 1, ang = i + u * 13, x = (18 + u * 38) * cos(ang), y = 50 - u * 92 + 8 * sin(ang);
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
function meteor([b, g, d, blast], t, i, assets) {
  const u = phase(t, 0, 0.5), a = env(t, 0, 0.09, 0.46, 0.54);
  const point = (p) => [-36 + 48 * p, -36 + 63 * p * p];
  const [x, y] = point(u);
  for (let k = 28; k >= 0; k--) {
    const v = k / 28, [xx, yy] = point(max2(0, u - v * 0.55));
    const r2 = 18 * (1 - v * 0.86), dx = sin(k + 18 * t) * r2 * 0.6;
    halo(b, xx, yy, r2 * 1.8, "#ff3300", a * 0.52);
    orb(b, xx + dx, yy, r2, gold[floor3(2.4 * (1 - v))], a * (1 - v * 0.72));
    if (k % 2 === 0) streak(d, xx + sin(k) * 23, yy + cos(k) * 17, 0.97, 7, 1.8, gold, a);
  }
  prop(g, assets.icons, 2, x, y, 47, t * 6.3, a);
  const j = i - 10;
  if (j >= 0 && j < 15) {
    local(blast, 7, 14, 0, env(t, 0.4, 0.48, 0.82, 1), () => {
      blast.imageSmoothingEnabled = false;
      blast.drawImage(assets.burst, j % 5 * 128, floor3(j / 5) * 128, 128, 128, -50, -50, 100, 100);
    });
  }
  burst(d, 7, 26, phase(t, 0.46, 1), 57, 47, gold, 9, 0.71);
  const r = phase(t, 0.44, 0.82) * 55;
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
function heal([b, g, d], t) {
  const f = env(t, 0, 0.22, 0.67, 1);
  seal(b, 0, 33, 43, 0.31, 2 * t, "#6fffaa", f);
  halo(b, 0, 8, 35, "#00e77d", f, 49);
  for (let j = 0; j < 14; j++) {
    const x = cos(j * 2.3) * 31, h = (20 + 67 * rnd(j)) * f;
    streak(b, x, 33 - h / 2, PI / 2, h / 2, 1.4, mint, f * (0.5 + 0.5 * sin(j + t * 10)));
  }
  for (let k = 0; k < 2; k++) {
    const edge = [], inside = [];
    for (let i = 0; i <= 60; i++) {
      const s = i / 60, y = 35 - 79 * s, q = k * PI + s * 6 + 8 * t, r = 31 + 6 * sin(4 * s);
      edge.push([r * sin(q), y + cos(q) * 6]);
      inside.push([(r - 4) * sin(q), y + cos(q) * 6 + 4 * sin(s * PI)]);
    }
    path(g, edge.concat(inside.reverse()), k ? "#4fffc8" : "#a4fa40", 0, 0.75 * f);
    path(g, edge, "#ddffbe", 1.2, f);
  }
  for (let i = 0; i < 19; i++) {
    const u = (t * 1.2 + rnd(i, 3)) % 1, x = 42 * sin(7 * i + u * 0.9), y = 40 - 87 * u;
    star(d, x, y, 6 * sin(u * PI) * f, "#d0ff65", 0.12);
  }
  for (let i = 0; i < 5; i++) {
    const u = phase(t, 0.04 + i * 0.087, 0.72 + i * 0.067), x = [0, 23, -24, 11, -10][i], y = 27 - 64 * u;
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
function shield([b, g, d], t) {
  const f = env(t, 0, 0.23, 0.74, 1), r = (0.32 + 0.68 * ease(t * 4)) * 46;
  halo(b, 0, 1, 60, "#0879fe", 0.66 * f);
  orb(b, 0, 0, r, "#153586", 0.4 * f);
  const strike = phase(t, 0.33, 0.88);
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
      const wave = clamp2(1 - abs(Math.hypot(xx + 16, yy + 14) - strike * 90) / 16);
      const m = env(t, h / 400, 0.13 + h / 400, 0.72 + h / 370, 0.86 + h / 400);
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
  ring(d, 0, 0, r - 3, r - 3, white, 2.2, f, 3.54 + t, 4.42 + t);
  const a = env(t, 0.25, 0.36, 0.4, 0.62);
  streak(d, -32, -32, 0.79, 34, 5, blue, a);
  star(d, -15, -13, 22 * a, "#aaeaff", 0.3);
  burst(d, -15, -13, phase(t, 0.34, 0.85), 42, 25, blue, 5);
}
function poison([b, g, d], t, i, assets) {
  const f = env(t, 0, 0.2, 0.64, 1);
  for (let k = 0; k < 26; k++) {
    const u2 = (rnd(k) + t * 0.87) % 1, x = sin(u2 * 6 + k * 13) * (12 + 29 * rnd(k, 2)), y2 = 32 - 67 * u2;
    const r = (9 + 11 * rnd(k, 3)) * sin(u2 * PI);
    halo(b, x, y2, r * 1.6, k % 2 ? "#aa25ff" : "#52078d", f * 0.85);
  }
  const u = phase(t, 0.08, 0.85);
  const y = 26 - 38 * ease(u * 2.3) + 4 * sin(t * 10);
  prop(
    g,
    assets.icons,
    1,
    0,
    y,
    71 * (0.5 + 0.5 * ease(u * 3)),
    0.06 * sin(8 * t),
    env(t, 0.06, 0.26, 0.64, 0.87)
  );
  for (let k = 0; k < 21; k++) {
    const s = (t * 1.36 + rnd(k, 9)) % 1, x = (k % 2 ? 1 : -1) * (23 + 23 * rnd(k) + sin(k * 16 + s * 3) * 6), yy = 43 - 91 * s;
    const r = (2 + 6 * rnd(k, 11)) * sin(s * PI) ** 0.4;
    const c = k % 3 ? "#b160ff" : "#9dff38";
    orb(d, x, yy, r, c, 0.24 * f);
    ring(d, x, yy, r, r, c, 1.1, f);
    orb(d, x - r * 0.32, yy - r * 0.42, r * 0.22, white, f);
  }
  ring(b, 0, 33, 35, 8, "#73fa3e", 1.2, f);
  for (let k = 0; k < 9; k++)
    orb(d, cos(k * 7) * 28, 32 + sin(k) * 5, (1 + sin(k + t * 20)) * 2, "#b4ff44", f);
}
function rebirth([b, g, d], t, i, assets) {
  const a = env(t, 0.03, 0.22, 0.68, 1), h = phase(t, 0.36, 0.9);
  halo(b, 0, 14, 39, "#ffbf2a", a, 52);
  for (let j = 0; j < 17; j++) {
    const x2 = (rnd(j, 5) - 0.5) * 85, y2 = 28 - (20 + 54 * rnd(j, 4)) * h;
    streak(b, x2, y2, PI / 2, 30 * a, rnd(j) * 3, gold, a * 0.74);
  }
  for (let k = 0; k < 3; k++) {
    const u = phase(t, 0.21 + k * 0.08, 0.76 + k * 0.08);
    ring(b, 0, 37 - 21 * u, 45 * ease(u), 9 * ease(u), "#ffe78a", 1.6, sin(u * PI));
  }
  for (let j of [-1, 1]) {
    for (let n = 0; n < 7; n++) {
      const u = phase(t, 0.31 + n * 0.021, 0.69 + n * 0.023), ang = (0.32 + 0.117 * n) * u;
      const x2 = j * (9 + (1 - n * 0.095) * 31 * ease(u)), y2 = 20 - (36 - n * 5) * ease(u) - 11 * sin(ang);
      local(g, x2, y2, 0, sin(PI * u) * 0.86, () => {
        g.scale(j, 1);
        prop(g, assets.icons, 3, 0, 0, 39 - n * 2, 0.18 * n - 0.51, 1);
      });
    }
  }
  const x = -11 * sin(7 * t), y = -44 + 79 * phase(t, 0, 0.55) - 62 * ease(phase(t, 0.56, 1));
  prop(d, assets.icons, 3, x, y, 48 + 9 * cos(6 * t), -0.5 + 0.64 * sin(11 * t), a);
  star(d, 0, 24, 27 * env(t, 0.43, 0.54, 0.59, 0.76), "#fffcb9");
  for (let k = 0; k < 28; k++) {
    const u = (rnd(k, 5) + t) % 1;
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
function sword([b, g, d], t, i, assets) {
  const f = env(t, 0.01, 0.15, 0.76, 0.99), descent = phase(t, 0.2, 0.42) ** 2;
  const y = -18 + 19 * descent;
  halo(b, 0, -5, 43, "#ffaf13", f, 57);
  seal(b, 0, 40, 48, 0.28, t * 2, "#ffd644", env(t, 0.23, 0.42, 0.74, 0.98));
  for (let j = 0; j < 9; j++) {
    const x = 24 * sin(j * 4), h = env(t, 0.18 + rnd(j) * 0.18, 0.47, 0.51 + rnd(j) * 0.1, 0.91);
    streak(b, x, -3, PI / 2, 53, 1.8, gold, h * 0.85);
  }
  prop(g, assets.icons, 0, 0, y, 78 + 7 * descent, 0, f);
  star(d, 0, y - 15, 9 + 3 * sin(20 * t), "#5be9ff", 0.4, f);
  const hit = env(t, 0.37, 0.43, 0.49, 0.74);
  star(d, 0, 37, 28 * hit, "#ffdf33", 0.2);
  streak(d, 0, 39, 0, 57, 8, gold, hit);
  for (let k = 0; k < 44; k++) {
    const u = phase(t, 0.39, 0.77 + 0.21 * rnd(k)), x = (rnd(k, 2) - 0.5) * 110 * ease(u), yy = 39 - 4 * u * (1 - u) * rnd(k, 9) * 80;
    streak(d, x, yy, 1.58 + x / 110, 7 * (1 - u), 1.6, gold, sin(PI * u));
  }
}
function blossom([b, g, d], t) {
  const f = env(t, 0, 0.21, 0.64, 1);
  halo(b, 0, 0, 49, "#fc4998", 0.55 * f);
  for (let k = 0; k < 3; k++)
    local(b, 0, 0, -0.56 + k * 0.24, f, () => {
      const a = k * 2 + t * 5;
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
  const s = env(t, 0.13, 0.35, 0.52, 0.75);
  for (let i = 0; i < 5; i++) petal(g, 0, 0, (21 + 11 * s) * s, t * 2 + i * tau / 5, "#ff79ae", s);
  for (let i = 0; i < 40; i++) {
    const v = phase(t, 0.28 + 0.14 * rnd(i), 0.83 + 0.17 * rnd(i)), a = i * 2.4 + v * 2 + 3 * t;
    const dist = 52 * (1 - ease(t * 3.1)) + 14 + 37 * ease(v);
    const x = cos(a) * dist, y = sin(a) * dist * 0.84 - x * 0.28;
    const alpha = env(t, 0, 0.19, 0.75, 0.995);
    petal(i % 3 ? b : d, x, y, 5 + 9 * rnd(i, 6), a + 9 * t, "#ff5494", alpha, sin(11 * t + i));
    if (i % 3 === 0) star(d, x, y, 4 * alpha, "#fcbbf3", a);
  }
  star(d, 0, 0, 13 * s, "#fff6ba", t);
}
function gate([b, g, d], t) {
  const a = env(t, 0.01, 0.25, 0.78, 1), r = 54 * ease(phase(t, 0, 0.32)) * (1 - phase(t, 0.77, 1) ** 2);
  halo(b, 0, 0, 57, "#039cad", a * 0.51);
  orb(b, 0, 0, r * 0.72, "#052650", a * 0.81);
  seal(g, 0, 0, r, 1, t * 1.33, "#4bfffa", a);
  seal(g, 0, 0, r * 0.68, 1, -2.1 * t, "#ffc755", a, 8);
  for (let k = 0; k < 8; k++) {
    const h = t * 1.33 + k * PI / 4, x = cos(h) * r * 0.93, y = sin(h) * r * 0.93;
    facet(d, x, y, 3, 6, h + PI / 2, "#fff685", "#ff801e", a);
  }
  for (let k = 0; k < 40; k++) {
    const u = (t * 1.5 + rnd(k)) % 1, v = k * 11.74 + 4 * t + u;
    const r0 = 33 * (1 - u);
    orb(b, r0 * cos(v), r0 * sin(v), 0.7 + 0.9 * rnd(k, 9), "#a7fbff", sin(u * PI) * a);
  }
  const q = env(t, 0.13, 0.39, 0.64, 0.93);
  halo(d, 0, 0, 17 * q, "#68fff6", q, 49);
  streak(d, 0, 0, PI / 2, 58 * q, 4, blue, q);
  star(d, 0, 0, 19 * q, "#b6ffff", t * PI);
}
function voidStar([b, g, d], t) {
  const f = env(t, 0, 0.25, 0.68, 1), size = 15 * f;
  halo(b, 0, 0, 58, "#6320d9", f * 0.8);
  for (let n = 0; n < 63; n++) {
    const u = (t * 1.5 + rnd(n)) % 1, r = 55 - 43 * u, a = n * 2 + 2 * t + u ** 3 * 3;
    const pts = [];
    for (let i = 0; i < 8; i++) {
      const az = a - 0.05 * i * u, r0 = r + i * 0.5;
      pts.push([r0 * cos(az), r0 * sin(az) * 0.89]);
    }
    path(b, pts, violet[n % 4], 0.4 + 0.86 * rnd(n, 8), sin(u * PI) * f);
  }
  for (let j = 0; j < 9; j++) {
    const a = 9 * t + j * 2.4, r = size * (1 + j * 0.075);
    ring(b, 0, 0, r, r, violet[j % 4], 1.6, f, a, a + 4.2);
  }
  halo(g, 0, 0, 30 * f, "#fa79ff", f);
  orb(g, 0, 0, size, "#080015");
  ring(g, 0, 0, size, size, "#ffd1ff", 1.6, f);
  local(d, 0, 0, -0.38 + 0.16 * sin(6 * t), f, () => {
    for (let k = 0; k < 14; k++) {
      const r = (26 + 1.98 * k) * f, a = (t * (6 - k * 0.2) + k * 2.4) % tau;
      ring(d, 0, 0, r, r * 0.26, violet[k % 4], 1.3, 0.8, a, a + 1.95);
      ring(d, 0, 0, r, r * 0.26, k % 2 ? "#c055ff" : "#ff92ce", 1.5, 0.42, 0, PI);
    }
    star(d, 39 * f, 0, 9 * f, "#ff9fe0", t);
  });
  const last = env(t, 0.75, 0.86, 0.88, 1);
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
].map(([id, name, back, core, front, draw, peak]) => ({
  id,
  name,
  names: id === "meteor" ? [back, core, front, "着弾の爆発"] : [back, core, front],
  draw,
  peak
}));
var mask = () => {
  const c = makeCanvas(128, 128), g = c.getContext("2d");
  const ramp = g.createLinearGradient(0, 0, 128, 0);
  for (const [stop, alpha] of [
    [0, 0],
    [2, 0],
    [8, 1],
    [120, 1],
    [126, 0],
    [128, 0]
  ])
    ramp.addColorStop(stop / 128, "rgba(0,0,0," + alpha + ")");
  g.fillStyle = ramp;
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
var num = (value = 0, min5 = -1e4, max5 = 1e4, step = 0.1) => ({ type: "number", value, min: min5, max: max5, step });
var count = (v, max5 = 2048) => num(v, 1, max5, 1);
var color = (value = "#69edff") => ({ type: "color", value });
var vec = (x = 0, y = 0) => ({ type: "vector", value: [x, y] });
var flag = (value = false) => ({ type: "flag", value });
var choice = (...options) => ({ type: "option", options, value: options[0] });
var points = { type: "points" };
var image = { type: "image" };
var list = { type: "list" };
var node = (name, category, inputs, outputs) => ({ name, category, inputs, outputs });
var P = { 点群: "points" };
var I = { 画像: "image" };
var N = { 値: "number" };
var library = {
  time: node(
    "シーン時間",
    "入力",
    {},
    { 周期: "number", 進行度: "number", 秒: "number", コマ: "number", 角度: "number" }
  ),
  value: node("数値", "入力", { 値: num(1) }, N),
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
    N
  ),
  wave: node("波形", "計算", { 周期: num(), 周波数: num(2), 振幅: num(6), 中心: num(12), 位相: num() }, N),
  compare: node(
    "比較",
    "計算",
    { A: num(), 条件: choice("より大きい", "より小さい", "等しい"), B: num(0.5) },
    { 結果: "flag" }
  ),
  choose: node("切り替え", "計算", { 条件: flag(), オン: num(1), オフ: num(0) }, N),
  mix: node(
    "色の補間",
    "計算",
    { 始点: color("#2cefff"), 終点: color("#fd51bd"), 割合: num(0.5, 0, 1, 0.01) },
    { 色: "color" }
  ),
  split: node("ベクトル分離", "計算", { 位置: vec() }, { X: "number", Y: "number", 長さ: "number" }),
  ring: node("円周に配置", "ジオメトリ", { 個数: count(12), 半径: num(42), 角度: num(), 中心: vec() }, P),
  grid: node("格子", "ジオメトリ", { 列: count(9, 64), 行: count(9, 64), 間隔: vec(11, 11) }, P),
  line: node("直線", "ジオメトリ", { 始点: vec(-50, 0), 終点: vec(50, 0), 個数: count(20) }, P),
  scatter: node("点を散布", "ジオメトリ", { 個数: count(72), 半径: num(52), 種: num(0, 0, 1e6, 1) }, P),
  transform: node(
    "点を変形",
    "ジオメトリ",
    { 点群: points, 移動: vec(), 倍率: num(1, -100, 100, 0.01), 角度: num() },
    P
  ),
  warp: node("ゆらぎ", "ジオメトリ", { 点群: points, 強さ: num(6), 周波数: num(0.7), 位相: num() }, P),
  join: node("点群を結合", "ジオメトリ", { 点群A: points, 点群B: points }, P),
  scale: node("サイズを設定", "ジオメトリ", { 点群: points, 倍率列: list }, P),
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
    const { value: fn, line } = tokens[i];
    const out = Object.hasOwn(outputCalls, fn);
    if (!out && !Object.hasOwn(inputCalls, fn) || tokens[i + 1].value !== "(") continue;
    const word = tokens[i + 2].value;
    if (!/^("[^"\\]{1,24}"|'[^'\\]{1,24}')$/.test(word)) {
      if (fn === "param" || fn === "picker") continue;
      throw Error(line + " 行目　端子名は引用符で囲んだ1〜24文字にしてください");
    }
    const key = word.slice(1, -1);
    if (!key.trim() || ["__proto__", "constructor", "prototype"].includes(key) || out && key === "画像")
      throw Error(line + " 行目　別の端子名を使ってください");
    const type = (out ? outputCalls : inputCalls)[fn];
    if (out) {
      if (outputs[key] && outputs[key] !== type) throw Error(key + " の出力型が重複しています");
      outputs[key] = type;
    } else {
      if (inputs[key] && inputs[key].type !== type) throw Error(key + " の入力型が重複しています");
      if (inputs[key]) continue;
      let info = inputsByType[type];
      if (fn === "param" || fn === "picker") {
        const values = [];
        let k = i + 3;
        while (tokens[k]?.value === ",") {
          k++;
          let v = tokens[k++]?.value;
          if (v === "-") v = "-" + tokens[k++]?.value;
          values.push(v);
        }
        if (tokens[k]?.value !== ")") continue;
        if (fn === "picker") {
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
    const [a, from, b, to] = link, source = specs.get(a)?.outputs, inputs = specs.get(b)?.inputs;
    if (!source || !inputs || typeof from !== "string" || typeof to !== "string" || !Object.hasOwn(source, from) || !Object.hasOwn(inputs, to))
      throw Error("接続先の端子が見つかりません");
    const kind = source[from], expected = inputs[to].type;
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

// node-render.js
var { PI: PI2, sin: sin2, cos: cos2, min: min3, max: max3, abs: abs2, round: round2, hypot } = Math;
var tau2 = PI2 * 2;
var rad = (a) => a * PI2 / 180;
var limit = (v, lo, hi) => min3(hi, max3(lo, v));
var lerp2 = (x, y, t) => x + (y - x) * t;
var sequence = (n, fn) => Array.from({ length: limit(round2(n), 1, 4096) }, (_, i) => fn(i));
function numeric(n) {
  if (!Number.isFinite(n)) throw Error("有限の数値を指定してください");
  return n;
}
function mix3(a, b, t) {
  const hex = (c, i) => parseInt(c.slice(i, i + 2) || "ff", 16);
  return "#" + [1, 3, 5, 7].map(
    (i) => round2(lerp2(hex(a, i), hex(b, i), limit(t, 0, 1))).toString(16).padStart(2, "0")
  ).join("");
}
function calculate(v) {
  const a = v.A, b = v.B;
  switch (v.演算) {
    case "乗算":
      return a * b;
    case "加算":
      return a + b;
    case "減算":
      return a - b;
    case "除算":
      return a / b;
    case "余り":
      return a % b;
    case "累乗":
      return a ** b;
    case "最小":
      return min3(a, b);
    case "最大":
      return max3(a, b);
    case "正弦":
      return sin2(a);
    case "余弦":
      return cos2(a);
    case "絶対値":
      return abs2(a);
  }
}
function scriptStep(state, n, spec, v, job, createSketch2, i) {
  state.inputs = v;
  state.outputs = /* @__PURE__ */ Object.create(null);
  const ports = (canvas, rgba2) => {
    function input(key, type) {
      if (spec.inputs[key]?.type !== type) throw Error("入力を確認してください　" + key);
      return state.inputs[key];
    }
    function emit(key, type, value) {
      if (spec.outputs[key] !== type || key === "画像") throw Error("出力を確認してください　" + key);
      state.outputs[key] = value;
    }
    const item = (key, j) => input(key, "points")[j] ?? [0, 0, 0];
    return {
      inNumber: (k) => input(k, "number"),
      inColor: (k) => input(k, "color"),
      inFlag: (k) => input(k, "flag"),
      inX: (k) => input(k, "vector")[0],
      inY: (k) => input(k, "vector")[1],
      pointCount: (k) => input(k, "points").length,
      pointX: (k, j) => item(k, j)[0],
      pointY: (k, j) => item(k, j)[1],
      pointSize: (k, j) => item(k, j)[2] ?? 1,
      listSize: (k) => input(k, "list").length,
      listValue: (k, j) => input(k, "list")[j] ?? 0,
      inImage(k, x = 0, y = 0, w = canvas().width, h = canvas().height) {
        canvas().getContext("2d").drawImage(input(k, "image"), x, y, w, h);
      },
      outNumber: (k, x) => emit(k, "number", numeric(x)),
      outVector: (k, x, y) => emit(k, "vector", [numeric(x), numeric(y)]),
      outFlag: (k, v2) => emit(k, "flag", !!v2),
      outColor: (k, ...args) => emit(k, "color", rgba2(...args)),
      outPoint(k, x, y, size = 1) {
        const points2 = state.outputs[k] || [];
        if (points2.length >= 4096) throw Error("点群は4096点までです");
        points2.push([numeric(x), numeric(y), numeric(size)]);
        emit(k, "points", points2);
      },
      outList(k, values) {
        if (!Array.isArray(values) || values.length > 4096)
          throw Error("4096個以内の数値の配列を指定してください");
        emit(k, "list", values.map(numeric));
      },
      outImage(k) {
        const image2 = state.buffer(k);
        image2.drawImage(canvas(), 0, 0);
        emit(k, "image", image2.canvas);
      }
    };
  };
  if (!state.program) {
    const { w, h, fps, count: count2, seed } = job.graph;
    state.program = createSketch2(
      {
        recipe: { w, h, fps, count: count2, seed, code: n.code },
        inputs: () => state.inputs,
        burst: job.burst
      },
      ports
    );
  }
  const ctx = state.program.step(i);
  state.outputs.画像 = ctx.canvas;
  for (const [key, type] of Object.entries(spec.outputs)) {
    if (Object.hasOwn(state.outputs, key)) continue;
    if (type === "points" || type === "list") state.outputs[key] = [];
    else if (type === "image") state.outputs[key] = state.buffer(key).canvas;
    else
      throw Error(
        "コマ " + (i + 1) + " の「" + key + "」が未出力です。draw() 内で毎回出力してください"
      );
  }
  return state.outputs;
}
function drawSymbol(g, shape, r) {
  g.beginPath();
  switch (shape) {
    case "円":
      g.arc(0, 0, r, 0, tau2);
      break;
    case "リング":
      g.arc(0, 0, r, 0, tau2);
      g.lineWidth = max3(0.7, r * 0.13);
      g.stroke();
      return;
    case "四角":
      g.rect(-r, -r, 2 * r, 2 * r);
      break;
    case "十字":
      g.rect(-r, -r * 0.23, r * 2, r * 0.46);
      g.rect(-r * 0.23, -r, r * 0.46, r * 2);
      break;
    default: {
      const m = shape === "星" ? 8 : 4;
      for (let k = 0; k < m; k++) {
        const a = k * tau2 / m, d = m === 8 && k % 2 ? r * 0.26 : r;
        g.lineTo(d * cos2(a), d * sin2(a));
      }
      g.closePath();
    }
  }
  g.fill();
}
function evaluate(n, v, i, job, state, spec, createSketch2) {
  const { w, h, fps, seed, count: count2 } = job.graph;
  let randomState = seed + Math.imul(v.種 || 0, 7331) >>> 0;
  const random = () => (randomState = Math.imul(randomState, 1664525) + 1013904223 >>> 0) / 4294967296;
  const pts = (点群) => ({ 点群 }), angle = rad(v.角度 || 0);
  switch (n.kind) {
    case "plume": {
      const ctx = state.buffer("main");
      drawPlume(ctx, v, seed, i / max3(1, count2 - 1));
      return { 画像: ctx.canvas };
    }
    case "spell": {
      const spec2 = spells.find((s) => s.name === v.素材);
      const t = v.自動再生 ? i / count2 : v.進行度;
      const layers = spellFrame(spec2, limit(Math.floor(t * 24), 0, 23), job);
      const images = {};
      for (const key of ["画像", "背面", "本体", "前面"]) {
        const ctx = state.buffer(key);
        const d = limit(v.大きさ, 1, 4096);
        ctx.imageSmoothingEnabled = false;
        const selected = key === "画像" ? layers : key === "背面" ? [layers[0]] : key === "本体" ? [layers[1]] : layers.slice(2);
        for (const layer of selected) ctx.drawImage(layer, (w - d) / 2, (h - d) / 2, d, d);
        images[key] = ctx.canvas;
      }
      return images;
    }
    case "script":
      return scriptStep(state, n, spec, v, job, createSketch2, i);
    case "time":
      return {
        周期: i / count2,
        進行度: i / max3(1, count2 - 1),
        秒: i / fps,
        コマ: i,
        角度: 360 * i / count2
      };
    case "value":
    case "color":
    case "output":
      return v;
    case "wave":
      return { 値: v.中心 + v.振幅 * sin2(tau2 * (v.周期 * v.周波数 + v.位相)) };
    case "math":
      return { 値: numeric(calculate(v)) };
    case "compare":
      return {
        結果: v.条件 === "より大きい" ? v.A > v.B : v.条件 === "より小さい" ? v.A < v.B : v.A === v.B
      };
    case "choose":
      return { 値: v.条件 ? v.オン : v.オフ };
    case "mix":
      return { 色: mix3(v.始点, v.終点, v.割合) };
    case "vector":
      return { 位置: [v.X, v.Y] };
    case "split":
      return { X: v.位置[0], Y: v.位置[1], 長さ: hypot(...v.位置) };
    case "random":
      return { 数列: sequence(v.個数, () => lerp2(v.最小, v.最大, random())) };
    case "ring":
      return pts(
        sequence(v.個数, (k) => {
          const a = angle + k * tau2 / max3(1, round2(v.個数));
          return [v.中心[0] + v.半径 * cos2(a), v.中心[1] + v.半径 * sin2(a), 1];
        })
      );
    case "scatter":
      return pts(
        sequence(v.個数, () => {
          const a = tau2 * random(), r = v.半径 * Math.sqrt(random());
          return [r * cos2(a), r * sin2(a), 1];
        })
      );
    case "grid": {
      const x = limit(round2(v.列), 1, 64), y = limit(round2(v.行), 1, 64);
      return pts(
        sequence(x * y, (k) => [
          (k % x - (x - 1) / 2) * v.間隔[0],
          (Math.floor(k / x) - (y - 1) / 2) * v.間隔[1],
          1
        ])
      );
    }
    case "line":
      return pts(
        sequence(v.個数, (k) => [
          ...v.始点.map((x, j) => lerp2(x, v.終点[j], k / max3(1, round2(v.個数) - 1))),
          1
        ])
      );
    case "join":
      return pts([...v.点群A, ...v.点群B]);
    case "transform":
      return pts(
        v.点群.map(([x, y, s]) => [
          v.移動[0] + v.倍率 * (x * cos2(angle) - y * sin2(angle)),
          v.移動[1] + v.倍率 * (x * sin2(angle) + y * cos2(angle)),
          s
        ])
      );
    case "warp":
      return pts(
        v.点群.map(([x, y, s], k) => [
          x + v.強さ * cos2(k * v.周波数 + v.位相 * tau2),
          y + v.強さ * sin2(k * v.周波数 + v.位相 * tau2),
          s
        ])
      );
    case "scale":
      return pts(v.点群.map(([x, y, s], k) => [x, y, s * (v.倍率列[k % v.倍率列.length] ?? 1)]));
  }
  const g = state.buffer("main");
  g.translate(w / 2, h / 2);
  g.imageSmoothingEnabled = false;
  if (v.色) {
    g.strokeStyle = g.fillStyle = g.shadowColor = v.色;
    g.shadowBlur = limit(v.発光, 0, 64);
  }
  switch (n.kind) {
    case "paint":
    case "instance":
      for (const [x, y, s] of v.点群) {
        g.save();
        g.translate(x, y);
        g.rotate(angle);
        if (n.kind === "paint") drawSymbol(g, v.形, limit(s * v.直径 / 2, 0, 4096));
        else {
          const d = limit(v.幅 * s, 0, 4096), height = d * h / w;
          g.drawImage(v.原画, -d / 2, -height / 2, d, height);
        }
        g.restore();
      }
      break;
    case "path":
      g.beginPath();
      g.lineJoin = "round";
      g.lineWidth = limit(v.太さ, 0.1, 100);
      v.点群.forEach(([x, y]) => g.lineTo(x, y));
      if (v.閉じる) g.closePath();
      g.stroke();
      break;
    case "burst": {
      if (v.進行度 < 0 || v.進行度 > 1) break;
      const k = min3(14, Math.floor(15 * v.進行度)), d = v.大きさ;
      g.drawImage(job.burst, k % 5 * 128, Math.floor(k / 5) * 128, 128, 128, -d / 2, -d / 2, d, d);
      break;
    }
    case "blend":
      g.drawImage(v.背景, -w / 2, -h / 2);
      g.globalCompositeOperation = {
        加算: "lighter",
        通常: "source-over",
        スクリーン: "screen",
        乗算: "multiply",
        マスク: "destination-in"
      }[v.方法];
      g.globalAlpha = limit(v.不透明度, 0, 1);
      g.drawImage(v.前景, -w / 2, -h / 2);
      break;
    case "move":
      g.translate(...v.移動);
      g.rotate(angle);
      g.scale(v.倍率, v.倍率);
      g.globalAlpha = limit(v.不透明度, 0, 1);
      g.drawImage(v.画像, -w / 2, -h / 2);
      break;
  }
  return { 画像: g.canvas };
}
function renderGraph(job, createSketch2) {
  const graph = job.graph = validateGraph(job.graph);
  const { active, links, specs } = plan(graph);
  const { w, h, count: count2 } = graph;
  let pixels = 0;
  const states = new Map(
    active.map((n) => {
      const cache = /* @__PURE__ */ new Map();
      return [
        n.id,
        {
          buffer(key) {
            if (!cache.has(key)) {
              if ((pixels += w * h) > 24e6)
                throw Error("中間画像が多すぎます。サイズを下げてください");
              cache.set(
                key,
                new OffscreenCanvas(w, h).getContext("2d", { willReadFrequently: true })
              );
            }
            const g = cache.get(key);
            g.reset();
            return g;
          }
        }
      ];
    })
  );
  const frames = [];
  const still = Number.isInteger(job.posterFrame) && job.posterFrame >= 0 && job.posterFrame < count2;
  const first = still ? job.posterFrame : 0;
  const end = still ? first + 1 : count2;
  for (let i = first; i < end; i++) {
    const output = /* @__PURE__ */ new Map();
    for (const n of active) {
      const spec = specs.get(n.id);
      try {
        const values = { ...n.values };
        for (const [key, port] of Object.entries(spec.inputs)) {
          const link = links.get(n.id).get(key);
          if (link) values[key] = output.get(link[0])[link[1]];
          if (values[key] === void 0) values[key] = port.fallback;
          if (values[key] === void 0) throw Error("「" + key + "」を接続してください");
          if (port.type === "number") numeric(values[key]);
        }
        const value = evaluate(n, values, i, job, states.get(n.id), spec, createSketch2);
        if (value.点群?.length > 4096) throw Error("点群は4096点までです");
        output.set(n.id, value);
      } catch (e) {
        throw Error(spec.name + " #" + n.id + "　" + e.message);
      }
    }
    const image2 = output.get(active.at(-1).id).画像;
    frames.push(image2.getContext("2d").getImageData(0, 0, w, h));
    if (i === 0 && job.preview) self.postMessage({ preview: frames[0] });
  }
  return { frames, graph };
}

// sketch-worker.js
var { PI: PI3, sin: sin3, cos: cos3, floor: floor4, min: min4, max: max4, round: round3, sqrt: sqrt2 } = Math;
var TAU = 2 * PI3;
var clamp3 = (n, lo = 0, hi = 1) => max4(lo, min4(n, hi));
var lerp3 = (a, b, u) => a + (b - a) * u;
function rgba(r, g, b, a = 255) {
  if (typeof r === "string" && /^#[0-9a-f]{6}([0-9a-f]{2})?$/i.test(r)) {
    if (g === void 0) return r;
    return r.slice(0, 7) + channel(g);
  }
  if (b === void 0) {
    a = g ?? 255;
    g = b = r;
  }
  return "#" + [r, g, b, a].map(channel).join("");
}
function channel(x) {
  if (!Number.isFinite(x)) throw Error("色に数値か #rrggbb を指定してください");
  return round3(clamp3(x, 0, 255)).toString(16).padStart(2, "0");
}
function channels(c) {
  c = rgba(c);
  return [1, 3, 5, 7].map((i) => parseInt(c.slice(i, i + 2) || "ff", 16));
}
function check(w, h, count2, fps) {
  if (![w, h, count2].every(Number.isInteger) || w < 1 || h < 1 || w > 1024 || h > 1024 || count2 < 1 || count2 > 300 || !Number.isFinite(fps) || fps < 1 || fps > 120)
    throw Error("幅・高さは 1〜1024、コマ数は 1〜300、fps は 1〜120 です");
  if (w * h * count2 > 16e6) throw Error("合計 1600 万画素以内にしてください");
}
function createSketch(job, ports) {
  const { recipe: r, burst: burst2 } = job;
  const vars = {
    PI: PI3,
    TWO_PI: TAU,
    TAU,
    HALF_PI: PI3 / 2,
    QUARTER_PI: PI3 / 4,
    CLOSE: 1,
    CORNER: 0,
    CENTER: 1,
    ADD: "lighter",
    BLEND: "source-over",
    SCREEN: "screen",
    MULTIPLY: "multiply",
    frameCount: 0,
    frameIndex: 0,
    progress: 0,
    phase: 0,
    seed: r.seed,
    totalFrames: r.count
  };
  let g, rand = generator(r.seed), noise2 = field(r.seed), stack = [], drawing = false, shape = false;
  let style = { stroke: true, fill: true, rectMode: 0, ellipseMode: 1 };
  const controls = /* @__PURE__ */ new Map();
  function setSize(w, h) {
    if (drawing) throw Error("size() は setup() で指定します");
    if (ports && g) return;
    check(w, h, r.count, r.fps);
    r.w = vars.width = w;
    r.h = vars.height = h;
    g = new OffscreenCanvas(w, h).getContext("2d", { willReadFrequently: true });
    g.fillStyle = "white";
    g.strokeStyle = "black";
    g.lineCap = "round";
    g.lineJoin = "round";
    g.imageSmoothingEnabled = false;
  }
  setSize(r.w, r.h);
  function control(key, type, value, lo, hi, step2) {
    if (controls.has(key) && !ports) return controls.get(key).value;
    if (typeof key !== "string" || !key.trim() || key.length > 24 || controls.size >= 12 && !controls.has(key))
      throw Error("パラメータ名は 1〜24 文字、最大 12 項目です");
    const params = ports ? job.inputs() : r.values;
    const input = Object.hasOwn(params, key) ? params[key] : value;
    if (type === "range") {
      if (![lo, hi, step2, value].every(Number.isFinite) || lo >= hi || step2 <= 0)
        throw Error("param の範囲を確認してください");
      value = clamp3(Number.isFinite(input) ? input : value, lo, hi);
    } else {
      if (typeof input === "string" && /^#[0-9a-f]{6}$/i.test(input)) value = input;
      if (!/^#[0-9a-f]{6}$/i.test(value)) throw Error("picker の色は #rrggbb で指定してください");
    }
    controls.set(key, { key, type, value, lo, hi, step: step2 });
    return value;
  }
  function push() {
    if (stack.length > 128) throw Error("push() が多すぎます");
    stack.push({ ...style });
    g.save();
  }
  function pop() {
    if (!stack.length) throw Error("対応する push() がありません");
    style = stack.pop();
    g.restore();
  }
  function paint() {
    if (style.fill) g.fill();
    if (style.stroke) g.stroke();
  }
  function ellipse(x, y, w, h = w, start = 0, end = TAU) {
    if (!style.ellipseMode) {
      x += w / 2;
      y += h / 2;
    }
    g.beginPath();
    g.ellipse(x, y, Math.abs(w / 2), Math.abs(h / 2), 0, start, end);
    paint();
  }
  function poly(x, y, ...rest) {
    g.beginPath();
    g.moveTo(x, y);
    for (let i = 0; i < rest.length; i += 2) g.lineTo(rest[i], rest[i + 1]);
    g.closePath();
    paint();
  }
  function clear() {
    g.save();
    g.resetTransform();
    g.clearRect(0, 0, r.w, r.h);
    g.restore();
  }
  const api = {
    size: setSize,
    createCanvas: setSize,
    frameRate(fps) {
      if (fps === void 0) return r.fps;
      if (ports) return;
      if (drawing) throw Error("frameRate は setup() で指定します");
      check(r.w, r.h, r.count, fps);
      r.fps = fps;
    },
    millis: () => vars.frameIndex * 1e3 / r.fps,
    param: (key, v, lo, hi, step2 = 1) => control(key, "range", v, lo, hi, step2),
    picker: (key, v) => control(key, "color", v),
    randomSeed: (n) => {
      rand = generator(n);
    },
    noiseSeed: (n) => {
      noise2 = field(n);
    },
    random: (a, b) => a === void 0 ? rand() : b === void 0 ? rand() * a : lerp3(a, b, rand()),
    noise: (...args) => noise2(...args),
    cos: cos3,
    sin: sin3,
    ceil: Math.ceil,
    round: round3,
    floor: floor4,
    min: min4,
    max: max4,
    sqrt: sqrt2,
    abs: Math.abs,
    pow: Math.pow,
    log: Math.log,
    exp: Math.exp,
    tan: Math.tan,
    atan2: Math.atan2,
    atan: Math.atan,
    acos: Math.acos,
    asin: Math.asin,
    radians: (a) => a * PI3 / 180,
    degrees: (a) => a * 180 / PI3,
    sq: (a) => a * a,
    float: Number,
    int: Math.trunc,
    constrain: clamp3,
    lerp: lerp3,
    norm: (x, a, b) => (x - a) / (b - a),
    map: (x, a, b, c, d) => lerp3(c, d, (x - a) / (b - a)),
    dist: (x, y, u, v) => Math.hypot(x - u, y - v),
    mag: Math.hypot,
    color: rgba,
    lerpColor(a, b, t) {
      const c = channels(b);
      return rgba(...channels(a).map((v, i) => lerp3(v, c[i], clamp3(t))));
    },
    clear,
    background(...args) {
      clear();
      g.save();
      g.resetTransform();
      g.globalCompositeOperation = "source-over";
      g.shadowBlur = 0;
      g.fillStyle = rgba(...args);
      g.fillRect(0, 0, r.w, r.h);
      g.restore();
    },
    fill(...args) {
      style.fill = true;
      g.fillStyle = rgba(...args);
    },
    stroke(...args) {
      style.stroke = true;
      g.strokeStyle = rgba(...args);
    },
    noFill() {
      style.fill = false;
    },
    noStroke() {
      style.stroke = false;
    },
    strokeWeight(w) {
      g.lineWidth = clamp3(w, 0.01, 4096);
    },
    blendMode(mode) {
      g.globalCompositeOperation = mode;
    },
    glow(c, blur = 0) {
      g.shadowColor = rgba(c);
      g.shadowBlur = clamp3(blur, 0, 64);
    },
    translate: (x, y) => g.translate(x, y),
    rotate: (a) => g.rotate(a),
    scale: (x, y = x) => g.scale(x, y),
    resetMatrix: () => g.resetTransform(),
    push,
    pop,
    pushMatrix: push,
    popMatrix: pop,
    rectMode: (m) => {
      style.rectMode = m;
    },
    ellipseMode: (m) => {
      style.ellipseMode = m;
    },
    ellipse,
    circle: (x, y, d) => ellipse(x, y, d, d),
    arc: ellipse,
    triangle: poly,
    quad: poly,
    rect(x, y, w, h = w, radius = 0) {
      if (style.rectMode) {
        x -= w / 2;
        y -= h / 2;
      }
      g.beginPath();
      if (radius > 0) g.roundRect(x, y, w, h, radius);
      else g.rect(x, y, w, h);
      paint();
    },
    point(x, y) {
      if (!style.stroke) return;
      g.save();
      g.fillStyle = g.strokeStyle;
      if (g.lineWidth <= 1) g.fillRect(floor4(x), floor4(y), 1, 1);
      else {
        g.beginPath();
        g.arc(x, y, g.lineWidth / 2, 0, TAU);
        g.fill();
      }
      g.restore();
    },
    line(x, y, u, v) {
      if (!style.stroke) return;
      g.beginPath();
      g.moveTo(x, y);
      g.lineTo(u, v);
      g.stroke();
    },
    bezier(x, y, ...args) {
      if (!style.stroke) return;
      g.beginPath();
      g.moveTo(x, y);
      g.bezierCurveTo(...args);
      g.stroke();
    },
    beginShape() {
      g.beginPath();
      shape = false;
    },
    vertex(x, y) {
      if (!shape) g.moveTo(x, y);
      else g.lineTo(x, y);
      shape = true;
    },
    bezierVertex: (...args) => g.bezierCurveTo(...args),
    endShape(close) {
      if (close) g.closePath();
      paint();
    },
    explosion(x, y, d, t = vars.progress) {
      if (t < 0 || t > 1) return;
      const n = min4(14, floor4(t * 15));
      g.drawImage(burst2, n % 5 * 128, floor4(n / 5) * 128, 128, 128, x - d / 2, y - d / 2, d, d);
    }
  };
  if (ports)
    Object.assign(
      api,
      ports(() => g.canvas, rgba)
    );
  const draw = compileSketch(r.code, api, vars);
  drawing = true;
  function balanced() {
    if (stack.length) throw Error("push() と pop() の数をそろえてください");
  }
  balanced();
  function step(i) {
    Object.assign(vars, {
      frameIndex: i,
      frameCount: i + 1,
      phase: i / r.count,
      progress: i / max4(1, r.count - 1),
      deltaTime: 1e3 / r.fps
    });
    g.resetTransform();
    draw();
    balanced();
    return g;
  }
  return { step, controls };
}
function render(job) {
  const r = job.recipe, frames = [];
  const { step, controls } = createSketch(job);
  for (let i = 0; i < r.count; i++) {
    const g = step(i);
    frames.push(g.getImageData(0, 0, r.w, r.h));
    if (i === 0 && job.preview) self.postMessage({ preview: frames[0], fields: [...controls.values()] });
  }
  const fields = [...controls.values()];
  r.values = Object.fromEntries(
    fields.filter((f) => Object.hasOwn(r.values, f.key)).map((f) => [f.key, f.value])
  );
  return { frames, fields, recipe: r };
}
self.onmessage = ({ data }) => {
  try {
    const result = data.graph ? renderGraph(data, createSketch) : render(data);
    self.postMessage(
      result,
      result.frames.map((f) => f.data.buffer)
    );
  } catch (e) {
    self.postMessage({ error: e.message });
  } finally {
    data.burst?.close();
    data.icons?.close();
  }
};
