// Create the single-file editions from the same deployed resources as the game.
// No second playable copy of the game is maintained on the portal.
(() => {
  const files = new Map([['Keshigomu.html', '/keshigomu/'], ['Keshigomu-3D.html', '/keshigomu/3d/']]);

  async function read(url, image) {
    if (url.origin !== location.origin || !url.pathname.startsWith('/keshigomu/')) throw Error('Unexpected asset');
    const response = await fetch(url, {cache:'no-cache', redirect:'error'});
    if (!response.ok) throw Error(url.pathname);
    if (!image) return response.text();
    const blob = await response.blob();
    return new Promise((resolve,reject) => {
      const reader = new FileReader();
      reader.onload = () => resolve(reader.result);
      reader.onerror = () => reject(reader.error);
      reader.readAsDataURL(blob);
    });
  }

  async function bundle(path) {
    const url = new URL(path+'index.html', location.origin);
    const html = await read(url);
    const resources = /<script src="([^"]+)"><\/script>|<link rel="stylesheet" href="([^"]+)">|src="([^"]+\.webp)"/g;
    const parts = [...html.matchAll(resources)];
    if (!parts.some(m => m[1]==='game.js' || m[1]==='play.js')) throw Error('Missing game');
    const replacements = await Promise.all(parts.map(async ([tag,js,css,image]) => {
      const data = await read(new URL(js || css || image, url), image);
      if (image) return 'src="'+data+'"';
      if (css) return '<style>\n'+data+'\n</style>';
      return '<script>\n'+data.replace(/<\/script/gi, '<\\/script')+'\n</script>';
    }));
    let n = 0;
    const result = html.replace(resources, () => replacements[n++]);
    if (/<script\s+src=|<link rel="stylesheet"/i.test(result)) throw Error('Incomplete download');
    return new Blob([result], {type:'text/html;charset=utf-8'});
  }

  document.querySelectorAll('a[data-bundle]').forEach(button => {
    const path = files.get(button.dataset.bundle);
    if (!path || !window.fetch) return;
    button.hidden = false;
    const label = button.textContent;
    button.addEventListener('click', async event => {
      if (event.metaKey || event.ctrlKey || event.shiftKey || event.altKey) return;
      event.preventDefault();
      if (button.hasAttribute('aria-busy')) return;
      button.setAttribute('aria-busy','true');
      button.textContent = '単体版を準備中…';
      try {
        const file = await bundle(path);
        const link = document.createElement('a');
        link.href = URL.createObjectURL(file);
        link.download = button.dataset.bundle;
        document.body.append(link);
        link.click();
        link.remove();
        setTimeout(() => URL.revokeObjectURL(link.href), 60000);
        button.textContent = label;
      } catch (error) {
        console.error(error);
        button.textContent = '保存失敗・再試行';
      } finally {
        button.removeAttribute('aria-busy');
      }
    });
  });
})();
