import {chapters,books} from './course.js';
import * as geo from './geometry.js';
import * as raster from './raster.js';
import * as pixels from './pixels.js';
import * as light from './light.js';
import * as shader from './shader.js';

const $=id=>document.getElementById(id);
const code={...geo,...raster,...pixels,...light,...shader};

const sources=keys=>keys.map(k=>'<a href="'+books[k][1]+'">'+books[k][0]+'</a>').join('');
const labels=chapters.map((c,i)=>i?'第'+i+'章　'+c.year+'　'+c.short:'序章　'+c.short);
$('timeline').innerHTML=chapters.map((c,i)=>'<a href="#'+c.id+'" aria-label="'+labels[i]+'"><span>'+c.year+'</span>'+c.short+'</a>').join('');
$('select').innerHTML=labels.map((s,i)=>'<option value="'+i+'">'+s+'</option>').join('');
$('bibliography').innerHTML=sources(Object.keys(books));
let index=-1,c,worker,scheduled,settle,playFrame,resizeTimer,renderToken=0;
const saved=new Map(),ctx=['a','b'].map(id=>$(id).getContext('2d',{willReadFrequently:true}));
const rays=new Set(['reflect','shadow','path','volume']);
const stats=[$('leftN'),$('rightN')];

function compare(p){
  p=Number(p);$('wipe').value=p;
  $('stage').style.setProperty('--split',p+'%');
  $('wipe').setAttribute('aria-valuetext','左 '+p+'% ・ 右 '+(100-p)+'%');
  $('boundary').hidden=p===100||p===0;
  for(const b of document.querySelectorAll('[data-p]')){
    const v=+b.dataset.p;
    b.setAttribute('aria-pressed',v===50?p>0&&p<100:p===v);
  }
  for(const k of ['left','leftN'])$(k).style.visibility=p===0?'hidden':'visible';
  for(const k of ['right','rightN'])$(k).style.visibility=p===100?'hidden':'visible';
}
$('wipe').oninput=e=>compare(e.target.value);
document.querySelectorAll('[data-p]').forEach(b=>b.onclick=()=>compare(b.dataset.p));
function displayValues(){
  $('valueN').textContent=$('value').value+c.control[5];
  $('yawN').textContent=$('yaw').value+'°';
}
function stopWorker(){
  if(worker)worker.terminate();
  worker=null;
}
function draw(preview=false){
  const token=++renderToken;
  stopWorker();
  let {id}=c,t=+$('value').value,yaw=+$('yaw').value;
  const box=$('stage').getBoundingClientRect();
  const base=Math.min(box.width*Math.min(1.5,devicePixelRatio),1040);
  const cap=id==='path'?330:id==='volume'?424:rays.has(id)?690:1040;
  const W=Math.round(Math.min(base,preview?Math.min(cap,410):cap)),H=Math.round(W*box.height/box.width);
  for(const o of ctx){
    if(o.canvas.width!==W||o.canvas.height!==H){o.canvas.width=W;o.canvas.height=H}
  }
  function ready(){
    $('stage').setAttribute('aria-busy','false');
    $('waiting').hidden=true;
  }
  if(rays.has(id)){
    const fill=({buf,side,n})=>{
      if(token!==renderToken)return;
      ctx[side].putImageData(new ImageData(buf,W,H),0,0);
      stats[side].textContent=id==='path'?n+' / '+(side?t:1)+' 本':
        id==='volume'?(side?t:6)+' 標本':id==='reflect'?'最大 '+(side?t:0)+' 回':'光源 '+t+'°';
      if(side===1)ready();
      if(side===1&&(id!=='path'||n===t))stopWorker();
    };
    $('waiting').hidden=false;
    stats.forEach(el=>el.textContent='');
    const fallback=()=>{
      stopWorker();
      const sum=id==='path'?new Float32Array(W*H*3):null;
      let j=0;
      function pass(){
        if(token!==renderToken)return;
        if(id==='path'){
          const buf=light.rayFrame(W,H,id,t,true,j,sum);
          if(!j)fill({buf,side:0,n:1});
          fill({buf,side:1,n:++j});
          if(j<t)requestAnimationFrame(pass);
        }else for(let side=0;side<2;side++)fill({buf:light.rayFrame(W,H,id,t,side),side,n:1});
      }
      requestAnimationFrame(pass);
    };
    try{
      worker=new Worker(new URL('worker.js',import.meta.url),{type:'module'});
      worker.onmessage=e=>fill(e.data);
      worker.onerror=e=>{e.preventDefault();if(token===renderToken)fallback()};
      worker.postMessage({W,H,id,t});
    }catch{fallback()}
    return;
  }
  ready();
  for(let j=0;j<2;j++){
    const o=ctx[j],side=j===1;
    stats[j].textContent=['uv','mip'].includes(id)?pixels.floorLab(o,W,H,id,t,side):
      id==='alpha'?pixels.alphaLab(o,W,H,t,side):
      id==='edge'?pixels.edgeLab(o,W,H,t,side):
      id==='splat'?pixels.splat(o,W,H,t,side,yaw):
      id==='shader'?shader.shaderLab(o,W,H,t,side):
      raster.objectLab(o,W,H,id,t,side,yaw);
  }
}
function refresh(preview=false){
  clearTimeout(settle);
  cancelAnimationFrame(scheduled);
  displayValues();
  scheduled=requestAnimationFrame(()=>draw(preview));
  if(preview)settle=setTimeout(()=>refresh(false),170);
}
function stopPlay(){
  cancelAnimationFrame(playFrame);playFrame=0;$('play').textContent='▶ 再生';
}
$('play').onclick=()=>{
  if(playFrame){stopPlay();return}
  $('play').textContent='Ⅱ 停止';
  const start=performance.now(),begin=+$('value').value===100?0:+$('value').value;
  function play(now){
    const t=Math.min(100,Math.max(0,begin+(now-start)/38));
    $('value').value=Math.round(t);displayValues();
    if(t===100){stopPlay();refresh();return}
    draw(true);playFrame=requestAnimationFrame(play);
  }
  playFrame=requestAnimationFrame(play);
};
for(const el of [$('value'),$('yaw')]){
  el.oninput=()=>{stopPlay();refresh(true)};
  el.onchange=()=>{stopPlay();refresh()};
}
function reset(state){
  stopPlay();
  $('yaw').value=state?.yaw??c.yaw??0;
  $('value').value=state?.value??c.control[4];
  compare(state?.split??50);
  refresh();
}
$('reset').onclick=()=>reset();
function jump(i,write=true,scroll=true){
  if(!chapters[i])return;
  if(index!==i){
    if(c)saved.set(c.id,{yaw:$('yaw').value,value:$('value').value,split:$('wipe').value});
    c=chapters[i];index=i;
    $('select').value=i;
    [...$('timeline').children].forEach((a,j)=>{
      if(i===j)a.setAttribute('aria-current','step');else a.removeAttribute('aria-current');
    });
    document.title=(i?c.year+'年　'+c.short+'｜':'')+'3DCGの歴史｜アルちゃんの技術室';
    $('year').textContent=i?c.year+'年':'序章';
    $('title').textContent=c.title;
    $('wipe').setAttribute('aria-label',c.pair[0]+'と'+c.pair[1]+'を比較。左右で境界を移動');
    $('prev').disabled=i===0;
    $('next').textContent=i===0?'第1章へ →':i===20?'序章へ ↺':'次の章 →';
    $('previous').textContent=i?'← '+chapters[i-1].short:'← 技術室';
    $('advance').textContent=i===20?'序章へ戻る ↺':chapters[i+1].short+' →';
    $('left').textContent=c.pair[0];$('right').textContent=c.pair[1];
    $('tip').textContent=c.tip;
    $('trainLink').hidden=!c.train;
    $('trainFormula').href='train/#'+(c.train||'math');
    $('rotate').hidden=c.yaw===undefined||c.id==='depth';
    $('play').hidden=c.id!=='motion';
    const [label,min,max,step]=c.control;
    $('variable').textContent=label;Object.assign($('value'),{min,max,step});
    $('lesson').innerHTML='<h3>'+(i?'この技術が生まれた背景':'なぜティーポット？')+'</h3><p>'+c.story+'</p>'+
      '<h3>計算のしくみ</h3><p>'+c.how+'</p><div class="eq">'+c.eq+'</div><p>'+c.example+'</p>'+
      '<p class="limit"><strong>実験の範囲</strong>'+c.limit+'</p>'+(c.note?'<h3>その後の発展</h3><p>'+c.note+'</p>':'');
    $('localRefs').innerHTML=sources(c.refs);
    $('code').open=false;
    $('source').replaceChildren(...c.code.map(key=>{
      const p=document.createElement('pre');p.textContent=String(code[key]);return p;
    }));
    $('source').insertAdjacentHTML('beforeend','<a href="https://github.com/TomTomYoung/tomtomyoung.github.io/tree/master/library/3dcg">ソース一式をGitHubで見る ↗</a>');
    stopWorker();renderToken++;
    $('stage').setAttribute('aria-busy','true');
    $('waiting').hidden=false;
    reset(saved.get(c.id));
  }
  if(write&&location.hash!=='#'+c.id)history.pushState({},'', '#'+c.id);
  if(scroll&&($('desk').getBoundingClientRect().top<0||$('tip').getBoundingClientRect().bottom>innerHeight))
    $('desk').scrollIntoView({block:'start'});
}
$('timeline').onclick=e=>{
  const link=e.target.closest('a');if(!link||e.ctrlKey||e.metaKey||e.shiftKey)return;
  e.preventDefault();jump([...$('timeline').children].indexOf(link));
};
$('select').onchange=e=>jump(+e.target.value);
$('prev').onclick=()=>jump(index-1);
$('previous').onclick=()=>index?jump(index-1):location.assign('/library/#tech');
$('next').onclick=$('advance').onclick=()=>jump((index+1)%chapters.length);
function route(first=false){
  const id=location.hash.slice(1);
  if(id==='papers'&&!first)return;
  jump(Math.max(0,chapters.findIndex(ch=>ch.id===id)),false,!first&&!!id);
  if(id==='papers')requestAnimationFrame(()=>$('papers').scrollIntoView());
}
addEventListener('hashchange',()=>route());
addEventListener('resize',()=>{clearTimeout(resizeTimer);resizeTimer=setTimeout(()=>refresh(),180)});
route(true);
