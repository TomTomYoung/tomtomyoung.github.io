// A direct link from the comparison opens one stock example in this new editor.
const choice = new URLSearchParams(location.search).get('pick');
if (/^[0-9]$/.test(choice) && location.hash) {
  const grid = document.getElementById('ngCards');
  const watch = new MutationObserver(openExample);
  function openExample() {
    const card = grid.children[Number(choice)];
    if (!card || card.disabled || card.getAttribute('aria-busy') !== 'false') return;
    watch.disconnect();
    card.click();
  }
  watch.observe(grid, {
    childList: true,
    subtree: true,
    attributes: true,
    attributeFilter: ['aria-busy', 'disabled'],
  });
  openExample();
  setTimeout(() => watch.disconnect(), 15000);
  document
    .getElementById('ngSamplesDialog')
    .addEventListener('close', () => watch.disconnect(), { once: true });
}
