'use strict';
(() => {
  const form = document.querySelector('[data-map-search]');
  if (!form) return;
  const query = form.querySelector('input[type="search"]');
  const buttons = Array.from(form.querySelectorAll('[data-purpose]'));
  const groups = Array.from(document.querySelectorAll('[data-map-group]'));
  const entries = Array.from(document.querySelectorAll('[data-map-entry]'));
  const count = document.querySelector('[data-map-count]');
  const empty = document.querySelector('[data-map-empty]');
  const normalize = value => value.normalize('NFKC').toLowerCase().replace(/[ァ-ヶ]/g, ch => String.fromCharCode(ch.charCodeAt(0) - 96));
  const searchable = entries.map(entry => normalize(entry.dataset.search));
  let purpose = '';
  let active = false;
  let savedOpen = [];
  const filter = () => {
    const words = normalize(query.value).trim().split(/\s+/).filter(Boolean);
    const filtering = Boolean(words.length || purpose);
    if (filtering && !active) savedOpen = groups.map(group => group.open);
    let visible = 0;
    entries.forEach((entry, index) => {
      entry.hidden = Boolean(purpose && entry.dataset.purpose !== purpose) || !words.every(word => searchable[index].includes(word));
      if (!entry.hidden) visible++;
    });
    groups.forEach((group, index) => {
      const items = Array.from(group.querySelectorAll('[data-map-entry]'));
      const shown = items.filter(entry => !entry.hidden).length;
      group.hidden = shown === 0;
      group.querySelector('[data-group-count]').textContent = `${shown}件`;
      if (filtering) group.open = shown > 0;
      else if (active) group.open = savedOpen[index];
    });
    active = filtering;
    buttons.forEach(button => button.setAttribute('aria-pressed', String(button.dataset.purpose === purpose)));
    count.textContent = filtering ? `${visible} / ${entries.length}件が見つかりました` : `ページ・作品の入口 ${entries.length}件`;
    empty.hidden = visible !== 0;
  };
  form.addEventListener('submit', event => event.preventDefault());
  query.addEventListener('input', filter);
  buttons.forEach(button => button.addEventListener('click', () => { purpose = button.dataset.purpose; filter(); }));
  form.querySelector('[data-map-clear]').addEventListener('click', () => { query.value = ''; purpose = ''; filter(); query.focus(); });
  form.hidden = false;
  filter();
})();
