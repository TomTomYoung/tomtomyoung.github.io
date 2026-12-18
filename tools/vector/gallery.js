// Keep all examples and the five direct image links usable without JavaScript.
const video = document.querySelector('.live-frame video');
if (!matchMedia('(prefers-reduced-motion: reduce)').matches) {
  video.muted = true;
  video.play().catch(() => {}); // Native controls are available if autoplay is blocked.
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
