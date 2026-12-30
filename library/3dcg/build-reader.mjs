import {chapters,books} from './course.js';
import {writeFileSync} from 'node:fs';
const doc=`<!doctype html>
<html lang="ja"><head>
<meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>3DCGの歴史　全20章を通して読む｜アルちゃんの技術室</title>
<meta name="description" content="3DCGの歴史とアルゴリズムを年代順に読むテキスト版。各章から比較実験へ移動できます。">
<link rel="canonical" href="https://tomtomyoung.github.io/library/3dcg/reader.html">
<link rel="icon" href="/altchan-pages/assets/cat.png"><link rel="stylesheet" href="study.css">
<link rel="stylesheet" href="/assets/site-navigation.css?v=20261230">
<!-- READING-AD:STYLE --><link rel="stylesheet" href="/assets/reading-ads.css?v=20261230-2"><style data-reading-ad-size>body aside.reading-ad[data-reading-ad] > ins.reading-ad__unit{display:block;width:100%;height:100px}@media(min-width:800px){body aside.reading-ad[data-reading-ad] > ins.reading-ad__unit{height:90px}}</style><!-- /READING-AD:STYLE --></head><body><main class="reader wrap">
<nav class="site-trail" aria-label="現在位置">
  <ol>
    <li><a href="/" data-google-vignette="false">ホーム</a></li>
    <li><a href="/library/" data-google-vignette="false">資料室</a></li>
    <li><a href="/library/3dcg/" data-google-vignette="false">3DCGの比較実験</a></li>
    <li><span aria-current="page">全20章を通して読む</span></li>
  </ol>
  <a class="site-trail-map" href="/sitemap/" data-google-vignette="false">サイトマップ</a>
</nav>
<h1>3DCGの歴史</h1>
<p>平面に立体を描くには、形を作り、視点を決め、手前の面を探し、その色を求めます。この四つの仕事に、研究者や制作者がどんな方法を持ち込んできたのか、順に見ていきましょう。各章の「実験を開く」から左右の違いを確かめられます。</p>
<ol>${chapters.slice(1).map(c=>`<li><a href="#${c.id}">${c.year}年　${c.short}</a></li>`).join('')}</ol>
${chapters.map((c,i)=>`<article id="${c.id}"><div class="eyebrow">${i?'第'+i+'章　'+c.year+'年':'序章'}　 /　${c.short}</div>
<h2>${c.title}</h2>
<p>${c.story}</p><p>${c.how}</p><div class="eq">${c.eq}</div>
<p>${c.example}</p><p><a href="./#${c.id}">実験を開く　${c.pair.join(' と ')} →</a><br>${c.tip}</p>
${c.train?'<p><a href="train/" data-google-vignette="false">写真から学習する →</a>　<a href="train/#'+c.train+'" data-google-vignette="false">学習の計算式と実装</a></p>':''}<p class="limit"><strong>実験の範囲</strong>${c.limit}</p>${c.note?'<p>'+c.note+'</p>':''}
<div class="refs">${c.refs.map(k=>`<a href="${books[k][1]}">${books[k][0].replaceAll('&','&amp;')}</a>`).join('')}</div></article>`).join('\n')}
<a href="#">目次へ戻る ↑</a>
<nav class="site-trail" aria-label="本文を読んだ後の移動先">
  <ol>
    <li><a href="/" data-google-vignette="false">ホーム</a></li>
    <li><a href="/library/" data-google-vignette="false">資料室</a></li>
    <li><a href="/library/3dcg/" data-google-vignette="false">3DCGの比較実験</a></li>
    <li><span aria-current="page">全20章を通して読む</span></li>
  </ol>
  <a class="site-trail-map" href="/sitemap/" data-google-vignette="false">サイトマップ</a>
</nav>
</main>
<!-- READING-AD:START -->
<aside class="reading-ad" data-reading-ad hidden aria-label="広告">
  <p class="reading-ad__label">広告</p>
  <ins class="adsbygoogle reading-ad__unit"></ins>
</aside>
<script defer src="/assets/reading-ads-config.js?v=20261230-2"></script>
<script defer src="/assets/reading-ads.js?v=20261230-2"></script>
<!-- READING-AD:END --></body></html>`;
writeFileSync(new URL('./reader.html',import.meta.url),doc+'\n');
