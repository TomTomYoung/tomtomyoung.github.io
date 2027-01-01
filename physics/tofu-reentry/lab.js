'use strict';
(() => {
  const $ = id => document.getElementById(id);
  // 10 mm of tofu weighs 0.300 g. Water is stored as integer nanograms.
  const measure = h => {
    const mass = .300 * (h / 1000) ** 3;
    const solid = .141 * mass;
    const water = tofuWater.end[h - 1000] / 1e9;
    return {mass, solid, water, pct: 100 * water / (water + solid)};
  };
  const X = h => 53 + (h - 1000) * 395 / 1500;
  const Y = w => 262 - w * 6.3;
  function svg(tag, attrs, label) {
    const el = document.createElementNS('http://www.w3.org/2000/svg',tag);
    for (const [k,v] of Object.entries(attrs)) el.setAttribute(k, v);
    if (label) el.textContent = label;
    $('grid').append(el);
  }
  for (let y of [0,10,20,30]) {
    svg('line',{x1:53,y1:Y(y),x2:448,y2:Y(y),stroke:'#cedde1'});
    svg('text',{x:40,y:Y(y)+6,'text-anchor':'end'},String(y));
  }
  for(let h of [1000,1500,2000,2500]){
    svg('text',{x:X(h),y:289,'text-anchor':'middle'},String(h/100));
    svg('line',{x1:X(h),x2:X(h),y1:47,y2:262,stroke:'#e1e9ec'});
  }
  svg('text',{x:7,y:28},'水分率 (%)');
  svg('text',{x:252,y:316,'text-anchor':'middle'},'長辺 (mm)');
  svg('line',{x1:53,x2:448,y1:Y(7.2),y2:Y(7.2),stroke:'#99601c','stroke-width':2,'stroke-dasharray':'6 5'});
  svg('text',{x:60,y:Y(7.2)-10,fill:'#885417'},'目標 7.2%');
  $('curve').setAttribute('d',tofuWater.end.map((_,i)=>{
    const h=i+1000;
    return (i?'L':'M') + X(h).toFixed(2)+' '+Y(measure(h).pct).toFixed(3);
  }).join(''));
  const presets=[...document.querySelectorAll('[data-l]')];
  function select(h){
    const {mass, solid, water, pct}=measure(h);
    $('length').value=h;
    $('less').disabled=h===1000;
    $('more').disabled=h===2500;
    $('length').setAttribute('aria-valuetext',(h/100).toFixed(2)+'ミリメートル');
    $('mm').textContent=(h/100).toFixed(2);
    $('start').textContent=mass.toFixed(4)+' g';
    $('solid').textContent=(solid*1000).toFixed(2)+' mg';
    $('water').textContent=(water*1000).toFixed(2)+' mg';
    $('pct').textContent=pct.toFixed(2);
    $('state').textContent=pct.toFixed(1)==='7.2'?'小数第1位で目標と一致':(pct>7.2?'目標より水が多い':'目標より乾いている');
    $('pin').setAttribute('cx',X(h));$('pin').setAttribute('cy',Y(pct));
    $('marker').setAttribute('d','M'+X(h)+' '+Y(pct)+'V262');
    presets.forEach(b=>b.setAttribute('aria-pressed',Number(b.dataset.l)===h?'true':'false'));
  }
  $('length').addEventListener('input',e=>select(Number(e.target.value)));
  $('less').onclick=()=>select(Number($('length').value)-1);
  $('more').onclick=()=>select(Number($('length').value)+1);
  presets.forEach(b=>b.addEventListener('click',()=>select(Number(b.dataset.l))));
  select(2024);
  $('export').addEventListener('click',()=>{
    const data=['長辺_mm,初期質量_g,固形分_g,終了時の水_g,終了時水分率_pct'];
    for(let h=1000;h<=2500;h++){
      const d=measure(h);
      data.push([(h/100).toFixed(2), d.mass.toFixed(9), d.solid.toFixed(9),d.water.toFixed(9),d.pct.toFixed(6)].join(','));
    }
    const url=URL.createObjectURL(new Blob(['\ufeff'+data.join('\r\n')+'\r\n'],{type:'text/csv;charset=utf-8'}));
    const link=document.createElement('a');
    link.href=url;link.download='Alchan-Tofu-Water.csv';
    document.body.append(link);link.click();link.remove();setTimeout(()=>URL.revokeObjectURL(url),5000);
  });

  const {hist,n}=tofuWater.series[1000];
  const pieces=Array.from({length:n},()=>$('layers').appendChild(document.createElement('i')));
  function cross(sec){
    const ms=sec*1000;
    const k=hist.findIndex(row=>row[0]>=ms);
    let remain=0;
    if(k===0)remain=hist[0][1];
    else if(k>0){
      const [s0,m0]=hist[k-1],[s1,m1]=hist[k];
      remain=m0+(m1-m0)*(ms-s0)/(s1-s0);
    }
    $('stamp').textContent=sec.toFixed(1);
    $('wet').textContent='残る水 '+(remain/1e6).toFixed(2)+' mg';
    $('seconds').setAttribute('aria-valuetext',sec.toFixed(1)+'秒');
    const dry=(1-remain/hist[0][1])*n;
    pieces.forEach((el,i)=>{
      const share=Math.max(0,Math.min(1,dry-i))*100;
      el.style.background='linear-gradient(to right,#ecba61 '+share+'%,#138ab0 '+share+'%)';
    });
  }
  let timer=null;
  function pause(){cancelAnimationFrame(timer);timer=null;$('go').textContent='▶ 再生'}
  $('seconds').oninput=e=>{pause();cross(e.target.value/10)};
  $('go').onclick=()=>{
    if(timer!=null){pause();return}
    const t0=performance.now();
    const start=+$('seconds').value>=845?0:+$('seconds').value;
    $('go').textContent='一時停止';
    function frame(now){
      const pos=Math.min(845,start+Math.round((now-t0)/12));
      $('seconds').value=pos;cross(pos/10);
      if(pos>=845){pause();return}
      timer=requestAnimationFrame(frame);
    }
    timer=requestAnimationFrame(frame);
  };
  document.addEventListener('visibilitychange',()=>{if(document.hidden)pause()});
  cross(50);
  // Use the video's unrounded midpoint runs, independent of the 0.01 mm slider grid.
  const trace=[
 {
  "lo": 10,
  "hi": 25,
  "mid": 17.5,
  "p": 0
 },
 {
  "lo": 17.5,
  "hi": 25,
  "mid": 21.25,
  "p": 13.218696665524341
 },
 {
  "lo": 17.5,
  "hi": 21.25,
  "mid": 19.375,
  "p": 1.4774602214448544
 },
 {
  "lo": 19.375,
  "hi": 21.25,
  "mid": 20.3125,
  "p": 7.667636259052692
 },
 {
  "lo": 19.375,
  "hi": 20.3125,
  "mid": 19.84375,
  "p": 4.659978124019118
 },
 {
  "lo": 19.84375,
  "hi": 20.3125,
  "mid": 20.078125,
  "p": 6.1853111468991395
 },
 {
  "lo": 20.078125,
  "hi": 20.3125,
  "mid": 20.1953125,
  "p": 6.931972717251739
 },
 {
  "lo": 20.1953125,
  "hi": 20.3125,
  "mid": 20.25390625,
  "p": 7.301155978285862
 },
 {
  "lo": 20.1953125,
  "hi": 20.25390625,
  "mid": 20.224609375,
  "p": 7.116659148482992
 },
 {
  "lo": 20.224609375,
  "hi": 20.25390625,
  "mid": 20.2392578125,
  "p": 7.209104392831015
 },
 {
  "lo": 20.224609375,
  "hi": 20.2392578125,
  "mid": 20.23193359375,
  "p": 7.163174912870677
 },
 {
  "lo": 20.23193359375,
  "hi": 20.2392578125,
  "mid": 20.235595703125,
  "p": 7.186125132928234
 },
 {
  "lo": 20.235595703125,
  "hi": 20.2392578125,
  "mid": 20.2374267578125,
  "p": 7.197522213947567
 },
 {
  "lo": 20.2374267578125,
  "hi": 20.2392578125,
  "mid": 20.23834228515625,
  "p": 7.20313865374071
 }
];
  let i=0;
  function bisect(j){
    i=Math.max(0,Math.min(j,trace.length-1));
    const {lo,hi,mid,p}=trace[i],end=i===trace.length-1;
    const digits=i<4?3:4;
    const len=x=>Number(x.toFixed(digits));
    $('iteration').textContent=(i+1)+' / '+trace.length+' 回';
    $('bracket').style.left=(lo-10)*100/15+'%';
    $('bracket').style.width=(hi-lo)*100/15+'%';
    $('center').style.left=(mid-10)*100/15+'%';
    const a=document.createElement('strong');
    a.textContent=len(mid)+' mm → 水分率 '+p.toFixed(3)+'％';
    const how=end?'小数第1位で目標の 7.2％ に一致しました。':p<7.2?'乾きすぎたので、次は長辺を少し大きくします。':'水が多いので、次は長辺を少し小さくします。';
    $('narrow').replaceChildren(a,'探索範囲 '+len(lo)+'〜'+len(hi)+' mm。'+how);
    $('prev').disabled=i===0;$('next').disabled=end;
    $('last').textContent=end?'最初に戻る':'結果まで進む';
  }
  $('next').onclick=()=>bisect(i+1);$('prev').onclick=()=>bisect(i-1);
  $('last').onclick=()=>bisect(i===trace.length-1?0:trace.length-1);
  bisect(0);
})();
