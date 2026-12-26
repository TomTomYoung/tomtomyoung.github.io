import {
  sampleGroups,
  effectPoses,
  pictures,
  paintedStrikes,
  quickPoses,
  drawStrike,
  preparePicture,
  picturePreview,
} from './engine.js';
const $ = (id) => document.getElementById(id);
const options = [...document.querySelectorAll('[data-key]')];
const players = [...document.querySelectorAll('.playcard canvas')].map((c) => c.getContext('2d'));
const names = {
  quickSlash: '斬撃',
  quickHit: '打撃',
  explosions: '爆発',
  lightning: '雷',
  frost: '冷気',
  slash: '斬撃',
  impact: '打撃',
};
const maps = { quickSlash: ['painted-slash', 'quick-slash'], quickHit: ['painted-hit', 'quick-hit'] };
const atlases = new Map();
const targets = [
  ...document.querySelectorAll('.playcard, .controls button, .scrub button, .scrub input, .save'),
];
const motion = matchMedia('(prefers-reduced-motion: reduce)');
let active,
  worker,
  raf,
  serial = 0,
  slow = false,
  dummy = false,
  frame,
  clock,
  startTime;
const tile = () => {
  const c = document.createElement('canvas');
  c.width = c.height = 128;
  return c;
};
function still(i) {
  const s = active;
  if (!s || !s.nodes) return;
  frame = Math.min(s.pic.count - 1, Math.max(i, 0));
  $('seek').value = frame;
  $('position').textContent = String(frame + 1).padStart(2, '0') + ' / ' + s.pic.count + ' コマ';
  players.forEach((g, k) => {
    const image = i >= s.pic.count ? null : k ? s.nodes[frame] : s.pixels(frame);
    if (s.pose && dummy) drawStrike(g, image, i, s.pose);
    else {
      g.clearRect(0, 0, 128, 128);
      if (image) g.drawImage(image, 0, 0);
    }
  });
}
function stop() {
  cancelAnimationFrame(raf);
  raf = null;
  $('play').textContent = '同時再生';
}
function play() {
  stop();
  if (!active?.nodes) return;
  $('play').textContent = '一時停止';
  const s = active;
  const react = dummy && s.pose;
  let last = -1;
  startTime = performance.now();
  clock = 0;
  function tick(now) {
    clock += Math.max(0, now - startTime) * (slow ? 0.5 : 1);
    startTime = now;
    const i = Math.floor((clock * s.pic.fps) / 1000);
    if (i >= s.pic.count + (react ? 18 : 0)) {
      if (i >= s.pic.count + (react ? 25 : 10)) {
        stop();
        still(s.pic.peak);
        return;
      }
    } else if (last !== i) still(i);
    last = i;
    raf = requestAnimationFrame(tick);
  }
  tick(startTime);
}
function jump(i) {
  stop();
  still(i);
}
$('prev').onclick = () => jump(Math.max(frame - 1, 0));
$('next').onclick = () => jump(Math.min(frame + 1, active.pic.count - 1));
$('seek').oninput = (e) => jump(Number(e.target.value));
$('peak').onclick = () => jump(active.pic.peak);
$('play').onclick = () => {
  if (raf) stop();
  else play();
};
$('slow').onclick = () => {
  slow = !slow;
  $('slow').setAttribute('aria-pressed', slow);
};
$('dummy').onclick = () => {
  dummy = !dummy;
  $('dummy').setAttribute('aria-pressed', dummy);
  jump(active.pic.peak);
};
for (const btn of document.querySelectorAll('.playcard')) btn.onclick = play;
function message(s) {
  $('notice').textContent = s;
}
function load(key) {
  const src = key in maps ? 'samples/Strikes-art.png' : 'samples/Battle-art.png';
  if (!atlases.has(src)) {
    const a = new Image();
    a.src = src;
    atlases.set(
      src,
      a
        .decode()
        .then(() => a)
        .catch((e) => {
          atlases.delete(src);
          throw e;
        }),
    );
  }
  return atlases.get(src);
}
function render(graph, id) {
  worker?.terminate();
  worker = new Worker('./worker.js', { type: 'module' });
  worker.onerror = () => {
    if (id === serial) message('ノードの描画に失敗しました。別の技を選ぶか、ページを再読み込みしてください。');
  };
  worker.onmessage = ({ data }) => {
    if (id !== serial) return;
    worker.terminate();
    worker = null;
    if (!data.frames) {
      message('作例を描画できませんでした。別の技を選択してください。');
      return;
    }
    active.nodes = data.frames.map((p) => {
      const c = tile();
      c.getContext('2d').putImageData(p, 0, 0);
      return c;
    });
    targets.forEach((b) => (b.disabled = false));
    $('dummy').disabled = !active.pose;
    $('dummy').setAttribute('aria-pressed', !!active.pose && dummy);
    message('');
    document.querySelector('.lab').setAttribute('aria-busy', 'false');
    if (!motion.matches && active.autoplay) play();
    else still(active.pic.peak);
  };
  worker.postMessage({ graph });
}
async function choose(key, index, autoplay = true) {
  const id = ++serial;
  stop();
  worker?.terminate();
  worker = null;
  const simple = key in maps;
  const group = simple ? paintedStrikes[key] : pictures[key],
    pic = group[index],
    graph = sampleGroups[key][index];
  const previous = active?.key;
  active = { key, index, pic, graph, autoplay, pose: simple ? quickPoses[pic.name] : null };
  document.querySelector('.lab').setAttribute('aria-busy', 'true');
  targets.forEach((b) => (b.disabled = true));
  players.forEach((g) => g.clearRect(0, 0, 128, 128));
  options.forEach((b) => b.setAttribute('aria-pressed', b.dataset.key === key));
  $('group').textContent = names[key] + '　' + (simple ? '同じ技で比較' : '同じ系統で比較');
  $('current').textContent =
    pic.fps + ' fps　' + pic.count + 'コマ　' + (pic.count / pic.fps).toFixed(2) + '秒';
  $('label0').textContent = pic.name;
  $('label1').textContent = graph.name;
  $('seek').max = pic.count - 1;
  $('position').textContent = '準備中';
  $('description').replaceChildren();
  const texts = simple
    ? [
        ['動き', pic.hint],
        [
          '打点',
          (pic.early === undefined ? '' : pic.early + 1 + '、') +
            (pic.peak + 1) +
            'コマ目　止め ' +
            pic.hold +
            'コマ',
        ],
      ]
    : [
        ['画像', pic.hint],
        ['ノード', effectPoses[graph.name][1]],
      ];
  for (const [tag, msg] of texts) {
    const row = document.createElement('div'),
      label = document.createElement('b');
    label.textContent = tag;
    row.append(label, msg);
    $('description').append(row);
  }
  const routes = maps[key] || ['image-' + key, key];
  for (let k = 0; k < 2; k++) {
    $('edit' + k).href = './studio.html?pick=' + index + '#' + routes[k];
  }
  const hash = '#' + key + '-' + (index + 1);
  if (location.hash !== hash && (location.hash !== '#guide' || autoplay)) history.replaceState(null, '', hash);
  const list = $('list');
  if (key !== previous) {
    list.replaceChildren();
    group.forEach((item, j) => {
      const b = document.createElement('button'),
        label = document.createElement('span');
      label.textContent = item.name;
      const other = sampleGroups[key][j].name;
      b.title = simple ? item.name : item.name + ' ／ ' + other;
      b.setAttribute('aria-label', b.title);
      b.append(tile(), label);
      b.onclick = () => {
        if (active?.key === key && active.index === j && active.nodes) play();
        else choose(key, j);
      };
      list.append(b);
    });
  }
  [...list.children].forEach((b, j) => b.setAttribute('aria-pressed', index === j));
  try {
    const atlas = await load(key);
    if (serial !== id) return;
    if (list.dataset.sheet !== key || key !== previous) {
      [...list.children].forEach((b, j) =>
        b.firstChild.getContext('2d').drawImage(atlas, 128 * j, 128 * pic.row, 128, 128, 0, 0, 128, 128),
      );
      list.dataset.sheet = key;
    }
    const paint = picturePreview(preparePicture(atlas, pic)),
      cache = [];
    active.pixels = (i) => (cache[i] ??= paint(i));
    render(graph, id);
  } catch (e) {
    if (serial === id) message('原画を読み込めませんでした。技を押すと再試行します。');
  }
}
for (const b of options) b.onclick = () => choose(b.dataset.key, 0, false);
function restore() {
  const [slug, n] = location.hash.slice(1).split('-');
  if (slug === 'guide') return;
  const key = options.some((b) => b.dataset.key === slug) ? slug : 'quickSlash';
  choose(key, /^([1-9]|10)$/.test(n) ? Number(n) - 1 : 1, false);
}
window.addEventListener('hashchange', restore);
if (location.hash === '#guide') choose('quickSlash', 1, false);
else restore();
document.querySelectorAll('.save').forEach(
  (b, k) =>
    (b.onclick = () => {
      const s = active;
      const sheet = document.createElement('canvas');
      sheet.width = 8 * 128;
      sheet.height = 128 * Math.ceil(s.pic.count / 8);
      const g = sheet.getContext('2d');
      for (let i = 0; i < s.pic.count; i++)
        g.drawImage(k ? s.nodes[i] : s.pixels(i), 128 * (i % 8), 128 * Math.floor(i / 8));
      const link = document.createElement('a');
      link.download = (k ? s.graph.name + '-ノード' : s.pic.name + '-画像') + '-' + s.pic.count + '.png';
      sheet.toBlob((blob) => {
        if (!blob) {
          message('PNGを保存できませんでした。');
          return;
        }
        link.href = URL.createObjectURL(blob);
        link.click();
        setTimeout(() => URL.revokeObjectURL(link.href), 30000);
      });
    }),
);
