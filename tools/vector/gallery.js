const angles = [...document.querySelectorAll('#orbit .angles a')];
const drawing = document.querySelector('#orbit img');
for (const link of angles) {
  link.addEventListener('click', event => {
    if (event.ctrlKey || event.metaKey || event.shiftKey || event.altKey) return;
    event.preventDefault();
    drawing.src = link.href;
    drawing.alt = link.dataset.caption;
    for (const item of angles) item.removeAttribute('aria-current');
    link.setAttribute('aria-current', 'true');
  });
}

// Keep all examples and the five direct image links usable without JavaScript.
const boxing = document.querySelector('#boxing video');
const poses = document.querySelector('#poses');
const prefersStill = matchMedia('(prefers-reduced-motion: reduce)');

if (!prefersStill.matches && 'IntersectionObserver' in window) {
  const observer = new IntersectionObserver(entries => {
    for (const {target: video, isIntersecting} of entries) {
      if (isIntersecting) {
        if (!video.dataset.paused) video.play().catch(() => {}); // Native controls remain available.
      } else if (!video.paused) {
        video.pause();
        delete video.dataset.paused; // Resume only if it was playing on exit.
      } else if (video.played.length) {
        video.dataset.paused = 'true';
      }
    }
  });
  for (const video of document.querySelectorAll('.live-frame video')) {
    video.muted = true;
    observer.observe(video);
  }
}

if (boxing && poses) {
  const clearPose = () => poses.querySelector('[aria-current]')?.removeAttribute('aria-current');
  boxing.addEventListener('play', clearPose);
  boxing.addEventListener('seeking', () => {
    const active = poses.querySelector('[aria-current]');
    if (active && Math.abs(boxing.currentTime - Number(active.dataset.time)) > 0.05) clearPose();
  });
  // A server without byte ranges may report a 12 s duration but allow seeking only to zero.
  // Only fetch a local copy on demand in that case. A later selection takes priority.
  let localClip;
  async function showPose(button) {
    const time = Number(button.dataset.time);
    if (time && !boxing.seekable.length && !boxing.readyState) {
      boxing.addEventListener('loadedmetadata', () => {
        if (button.hasAttribute('aria-current')) showPose(button);
      }, {once:true});
      return;
    }
    const seekable = boxing.seekable;
    if (time && (!seekable.length || seekable.end(seekable.length - 1) < time) && !boxing.src.startsWith('blob:')) {
      localClip ??= fetch(boxing.src).then(response => {
        if (!response.ok) throw new Error('video unavailable');
        return response.blob();
      }).then(clip => URL.createObjectURL(clip));
      try {
        const src = await localClip;
        if (!button.hasAttribute('aria-current')) return;
        if (boxing.src !== src) boxing.src = src;
      } catch {
        localClip = undefined;
        clearPose();
        poses.hidden = true;
        return;
      }
    }
    boxing.currentTime = time;
  }
  for (const button of poses.querySelectorAll('button')) {
    button.addEventListener('click', () => {
      boxing.pause();
      boxing.dataset.paused = 'true';
      clearPose();
      button.setAttribute('aria-current', 'true');
      showPose(button);
    });
  }
  poses.hidden = false;
}

const full = document.querySelector('#full');
const art = full.querySelector('img');
const steps = [...document.querySelectorAll('#steps a')];
for (const link of steps) {
  link.addEventListener('click', event => {
    if (event.ctrlKey || event.metaKey || event.shiftKey || event.altKey) return;
    event.preventDefault();
    steps.forEach(item => item.removeAttribute('aria-current'));
    link.setAttribute('aria-current', 'true');
    art.src = full.href = document.querySelector('#enlarge').href = link.href;
    art.alt = '三方向図　' + link.textContent;
    document.querySelector('#step-note').textContent = link.dataset.note;
  });
}

const finder = document.querySelector('#finder');
const input = finder.querySelector('input');
const choices = [...finder.querySelectorAll('button')];
const empty = document.querySelector('#empty');
const sections = [...document.querySelectorAll('.category')];
const normalize = text => text.normalize('NFKC').toLowerCase()
  .replace(/[ァ-ヶ]/g, c => String.fromCharCode(c.charCodeAt(0) - 96));
const items = sections.flatMap(section => [...section.querySelectorAll('a')].map(link => ({
  link, kind: section.dataset.kind,
  name: normalize([link.querySelector('strong').textContent, section.querySelector('h3').textContent,
    new URL(link.href).searchParams.get('preset')].join(' '))
})));

function filter(kind) {
  const terms = normalize(input.value).trim().split(/\s+/);
  let count = 0;
  for (const item of items) {
    item.link.hidden = (kind !== '' && kind !== item.kind) || !terms.every(term => item.name.includes(term));
    if (!item.link.hidden) count++;
  }
  for (const section of sections) section.hidden = !section.querySelector('a:not([hidden])');
  choices.forEach(btn => btn.setAttribute('aria-pressed', String(btn.dataset.kind === kind)));
  finder.querySelector('output').textContent = count + ' 件';
  empty.hidden = count > 0;
}
const active = () => finder.querySelector('[aria-pressed=true]').dataset.kind;
input.addEventListener('input', () => filter(active()));
choices.forEach(btn => btn.addEventListener('click', () => filter(btn.dataset.kind)));
empty.querySelector('button').addEventListener('click', () => {
  input.value = '';
  filter('');
  input.focus();
});
finder.hidden = false;
window.addEventListener('pageshow', () => filter(active()));

const pair = document.querySelector('#trace .art-pair');
const mix = document.getElementById('trace-mix');
if (pair && mix) {
  const modes = document.querySelector('#trace .trace-modes');
  function showRegistration() {
    const n = mix.valueAsNumber;
    pair.style.setProperty('--amount', n + '%');
    pair.classList.toggle('show-boundary', !pair.classList.contains('fade') && n > 0 && n < 100);
    mix.setAttribute('aria-valuetext', '新版 ' + n + '%、標準原画 ' + (100 - n) + '%');
  }
  pair.classList.add('enhanced');
  modes.hidden = mix.parentElement.hidden = false;
  mix.addEventListener('input', showRegistration);
  for (const button of modes.querySelectorAll('button')) {
    button.addEventListener('click', () => {
      if (button.dataset.mode === 'reset') mix.value = 100;
      else {
        pair.classList.toggle('fade', button.dataset.mode === 'fade');
        if (mix.value === '100' || mix.value === '0') mix.value = 50;
        for (const mode of modes.querySelectorAll('[aria-pressed]')) mode.setAttribute('aria-pressed', String(mode === button));
      }
      showRegistration();
    });
  }
  showRegistration();
}
