'use strict';
(() => {
  const expectedPublisher = 'ca-pub-3158661764333175';
  const config = window.ALCHAN_READING_ADS;

  // These account-side settings must be confirmed before loading AdSense.
  // Merely adding a manual unit does not turn off Auto ads.
  if (!config || config.publisher !== expectedPublisher ||
      typeof config.slot !== 'string' || !/^\d{1,20}$/.test(config.slot) ||
      config.autoAdsExcluded !== true || config.existingAdsOptimizationOff !== true ||
      window.self !== window.top) return;

  const markers = document.querySelectorAll('aside.reading-ad[data-reading-ad]');
  if (markers.length !== 1) return;
  const area = markers[0];
  const unit = area.querySelector('ins.adsbygoogle.reading-ad__unit');
  if (!unit || area.dataset.readingAdInitialized === 'true') return;
  area.dataset.readingAdInitialized = 'true';

  const hide = () => { area.hidden = true; };
  const hasWidth = () => unit.getBoundingClientRect().width > 0;

  // Check layout synchronously, then keep the area absent while the loader runs.
  area.hidden = false;
  const usable = hasWidth();
  hide();
  if (!usable) return;

  unit.setAttribute('data-ad-client', config.publisher);
  unit.setAttribute('data-ad-slot', config.slot);
  // CSS sets a fluid width and a fixed, modest height, as supported by AdSense.
  // Do not enable automatic/full-width expansion for this reading-area unit.
  unit.removeAttribute('data-ad-format');
  unit.removeAttribute('data-full-width-responsive');

  const statusObserver = new MutationObserver(() => {
    if (unit.getAttribute('data-ad-status') === 'unfilled') {
      hide();
      statusObserver.disconnect();
    } else if (unit.getAttribute('data-ad-status') === 'filled') {
      statusObserver.disconnect();
    }
  });

  const request = () => {
    if (area.dataset.readingAdRequested === 'true') return;
    area.hidden = false;
    if (!hasWidth()) { hide(); return; }
    area.dataset.readingAdRequested = 'true';
    statusObserver.observe(unit, { attributes: true, attributeFilter: ['data-ad-status'] });
    try {
      (window.adsbygoogle = window.adsbygoogle || []).push({});
    } catch (_) {
      statusObserver.disconnect();
      hide();
    }
  };

  const existingLoader = Array.from(document.scripts).find(script => {
    if (!script.src) return false;
    try {
      const url = new URL(script.src, document.baseURI);
      return url.hostname === 'pagead2.googlesyndication.com' &&
        url.pathname === '/pagead/js/adsbygoogle.js';
    } catch (_) { return false; }
  });

  if (existingLoader) {
    // The documented queue also accepts this request while an existing async
    // loader is pending. Never insert a second Google loader or retry the ad.
    existingLoader.addEventListener('error', () => { statusObserver.disconnect(); hide(); }, { once: true });
    request();
    return;
  }

  const loader = document.createElement('script');
  loader.async = true;
  loader.crossOrigin = 'anonymous';
  loader.src = 'https://pagead2.googlesyndication.com/pagead/js/adsbygoogle.js?client=' + config.publisher;
  loader.addEventListener('load', request, { once: true });
  loader.addEventListener('error', () => { statusObserver.disconnect(); hide(); }, { once: true });
  document.head.append(loader);
})();
