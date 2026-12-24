'use strict';
(()=>{
  const rnd=(x,n=3)=>Number(x.toFixed(n)),limit=x=>Math.min(1,Math.max(0,x)),s=x=>limit(x)**2*(3-2*limit(x));
  // 入力の名称、単位、最小値、最大値、初期値、刻み、出力と比較用の長さ。
  const labs={
    clock:['フレームレート',' fps',20,120,60,1,x=>[Math.floor(240/x)+' 回進める（繰越なし）',Math.floor(240/x)/12]],
    length:['現在長',' cm',.5,1.5,1.2,.01,x=>['補正後 '+rnd(x-.4*(x-1))+' cm（率 0.4）',(x-.4*(x-1))/1.5]],
    plate:['中心からの距離',' cm',0,10.6,9.25,.01,x=>['皿の高さ '+rnd(.067*Math.max(0,x-7.25)**2)+' cm',Math.max(0,x-7.25)**2/3.35**2]],
    contact:['距離の項','',0,17,3.8,.1,x=>['接触の重み '+rnd(Math.exp(-x/3.8)),Math.exp(-x/3.8)]],
    crush:['豆腐の硬さ','',0,100,28,1,x=>['圧縮の限界 '+rnd(.54+.00385*x)+'（被覆率 1）',.54+.00385*x]],
    tear:['一定の張力比','',.5,3,1.5,.05,x=>x<=1?['蓄積せず、損傷は回復',0]:['破断まで約 '+rnd(1/Math.min(5.9,4.9*(x-1)),2)+' 秒',Math.min(5.9,4.9*(x-1))/5.9]],
    clip:['端点 A の距離',' cm',.1,2.9,2,.1,x=>['辺の '+rnd(100*x/3,1)+' % で交差（辺長 3 cm・垂直）',x/3]],
    egg:['挟む力','',0,100,52,1,x=>[x/100>.507?'持続すると膜が破れる':'圧縮のしきい値以下',x/100]],
    liquid:['重なる粒子',' 粒',1,6,2,1,x=>['合計 '+rnd(x*.125)+(x>1?'　塗る':'　塗らない'),x/6]],
    gesture:['上への移動',' px',0,60,30,1,x=>[x>1.26*20?'持ち上げる（横 20 px）':'撫でる（横 20 px）',x/60]],
    spring:['角振動数',' rad/s',4,24,12,1,x=>['最初の位置 '+rnd(x*x/14400,5),x*x/576]],
    support:['挟む力','',0,52,17,1,x=>['目標高 '+rnd(4*s((x-3)/28),2)+' cm（指定 4 cm）',s((x-3)/28)]],
    gaze:['周期',' 秒',4,10,6.5,.1,x=>['正面 '+rnd(x*.8,2)+' 秒 ／ よそ見 '+rnd(x*.2,2)+' 秒',x*.8/10]],
    wakeReach:['タップから',' 秒',0,3.32,2.1,.01,x=>{
      const pc=v=>rnd(100*v,0)+'％';
      const near=s((x-.26)/.94)*(1-s((x-1.67)/.77));
      const far=s((x-.45)/.87)*(1-s((x-2.20)/.67));
      const open=.79*s((x-2.09)/1.02);
      return ['手前の足 '+pc(near)+'　奥の足 '+pc(far)+'　目の開き '+pc(open),open];
    }],
    dozePath:['片道の長さ',' cm',0,7,4,.1,x=>{const n=2*Math.min(x,4.6);return ['加算 '+rnd(n,1)+' cm　'+(n>=7.6?'うとうと':'まだ起きている'),n/7.6]}],
    dozeGap:['あくびの開始から',' 秒',0,1.46,1.02,.01,x=>{const n=s(x/1.02)*(1-s((x-1.19)/.27));return ['口の開き '+rnd(100*n,1)+'％',n]}],
    dozeAir:['一呼吸の進み具合','％',0,100,39,.5,x=>{const n=s(x/39)*(1-s((x-43.5)/51));return [(x<39?'吸う':x<=43.5?'保つ':x<94.5?'吐く':'休む')+'　胸のふくらみ '+rnd(n*100,1)+'％',n]}],
    roll:['片道の長さ',' cm',0,4,2.4,.01,x=>['往復 '+rnd(2*x,2)+' cm　'+(2*x>=4.53?'寝返り開始':'まだ起きている'),2*x/4.53]],
    ease:['進行率',' %',0,100,30,1,x=>['曲線の出力 '+rnd(s(x/100)*100,2)+' %',s(x/100)]],
    belly:['右への距離',' px',0,145,63,1,x=>{const r=(x/126)**2+.25;return ['下に53 pxのとき '+rnd(r)+(r<=1?'　楕円の内側':'　楕円の外側'),r]}],
    release:['撫で終わってから',' 秒',0,1.6,.85,.01,x=>['目標の強さ '+rnd(1-s((x-.59)/.72))+'（基準 1）',1-s((x-.59)/.72)]],
    feedMove:['縦の移動',' px',0,20,8,1,x=>{const d=Math.hypot(6,x);return ['横6 pxで '+rnd(d,2)+' px　'+(d>9?'ドラッグ':'ボタン操作'),d/21]}],
    feedTouch:['1 cmの画素数',' px',10,60,34,1,x=>{const r=Math.max(1.24,29/x);return ['入口 '+rnd(r,2)+' cm ／ 出口 '+rnd(r+.48,2)+' cm',r/2.9]}],
    feedAmount:['食べた回数',' 回',0,15,6.5,.1,x=>['残り '+rnd(100*(1-x/15),1)+' %',1-x/15]],
    feedMelon:['残りの割合',' %',0,100,50,1,x=>{const v=x?Math.sqrt(.16+.0084*x):0;return ['半幅 '+rnd(1.13*v,2)+' cm',v]}],
    paws:['波の位相','°',0,360,90,1,x=>{const v=Math.sin(x*Math.PI/180);return ['奥 '+rnd(.18*v)+' ／ 手前 '+rnd(-.25*v),.5+.5*v]}]
  };
  for(const box of document.querySelectorAll('[data-lab]')){
    const [label,unit,min,max,start,step,calc]=labs[box.dataset.lab];
    box.innerHTML='<label><b><span></span><span></span></b><input type="range"></label><div><output aria-live="polite"></output><span class="px-bar" aria-hidden="true"><i></i></span></div>';
    const slider=box.querySelector('input');
    Object.assign(slider,{min,max,step,value:start});
    box.querySelector('span').textContent=label;
    const update=()=>{
      const [caption,f]=calc(+slider.value);
      box.querySelector('b span:last-child').textContent=slider.value+unit;
      box.querySelector('output').textContent=caption;
      box.querySelector('i').style.width=limit(f)*100+'%';
    };
    slider.oninput=update;update();
  }
  const select=document.querySelector('.px-jump');
  select.onchange=()=>{if(select.value)location.hash=select.value};
  function navigate(){
    const id=location.hash.slice(1),a=document.querySelectorAll('.px-menu a');
    for(const link of a)link.setAttribute('aria-current',String(link.hash===location.hash));
    select.value=Array.from(select.options).some(o=>o.value===id)?id:'';
    const current=document.querySelector('.px-menu [aria-current=true]');
    if(current && current.offsetHeight){
      const menu=current.closest('.px-menu'), box=menu.getBoundingClientRect(), r=current.getBoundingClientRect();
      if(r.top<box.top || r.bottom>box.bottom)menu.scrollTop+=r.top-box.top-(box.height-r.height)/2;
    }
  }
  window.addEventListener('hashchange',navigate);navigate();
  for(const b of document.querySelectorAll('[data-copy]'))b.onclick=async()=>{
    try{await navigator.clipboard.writeText(b.closest('article').querySelector('code').textContent);b.textContent='コピー済み'}
    catch{b.textContent='コードを選択してコピー'}
  };
})();
