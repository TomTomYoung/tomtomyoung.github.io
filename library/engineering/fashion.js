'use strict';
(() => {
  const status = document.getElementById('fashion-status');
  const buttons = document.querySelectorAll('[data-fashion-open]');

  function openViewer(button) {
    if (document.getElementById('dress-room')) return;
    status.textContent = '';
    if (!globalThis.SewStudio || !globalThis.SewWardrobe) {
      status.textContent = '3D表示の準備ができませんでした。ページを再読み込みしてください。下の解説と出典はそのまま読めます。';
      status.scrollIntoView({ block: 'nearest' });
      return;
    }
    const garment = Number(button.dataset.garment || 1);
    const tour = button.dataset.tour === 'true';
    try {
      globalThis.SewStudio.open({ garment, tour });
    } catch (error) {
      const dialog = document.getElementById('dress-room');
      if (dialog) { dialog.close(); dialog.remove(); }
      status.textContent = '3D表示を開けませんでした。ブラウザーのWebGL設定を確認してください。下の解説と出典はそのまま読めます。';
      status.scrollIntoView({ block: 'nearest' });
      console.error('服飾史の3D表示を開けませんでした。', error);
    }
  }

  for (const button of buttons) {
    button.addEventListener('click', () => openViewer(button));
  }
})();
