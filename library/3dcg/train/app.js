import {bytes,normalize,clip} from './common.js';
import {fileset,readSet,manualCams} from './photos.js';
import {budgets,ids} from './models.js';
import {Field,trilinear} from './nerf.js';
import {Splats,footprint,composite,refine} from './splat.js';
import {demo} from './demo.js';

const $=id=>document.getElementById(id);
const names={nerf:'NeRF',gs:'3DGS'},colors={nerf:'#02766b',gs:'#5367b4'};
let data,set,source='demo',token=0,worker,busy=false,running=false;
let curves={},frames={},jobId='',frameTimer,queue=[];
const send=(type,args={})=>worker.postMessage({type,token,...args});
const error=message=>{$('message').textContent=message;$('message').hidden=!message};
const status=text=>$('status').textContent=text;
const chosen=()=>$('mode').value==='both'?ids:[$('mode').value];
function plan(){
  const steps=budgets[+$('budget').value];
  $('plan').textContent=chosen().map(id=>names[id]+' '+steps[ids.indexOf(id)]+' 回').join(' → ');
}
function controls(){
  for(const id of ['demo','open','choose','hold','mode','budget','arc','elev','fov','reverse','addpose','run','view','home']){
    $(id).disabled=busy||running||!data;
  }
  $('demo').disabled=$('choose').disabled=$('open').disabled=busy||running;
  $('budget').disabled||=source==='saved';
  $('hold').disabled||=source==='saved';
  $('save').disabled=busy||running||!Object.keys(curves).length;
  $('run').hidden=running;$('running').hidden=!running;
  for(const b of $('strip').children)b.disabled=running||busy;
}
function paint(canvas,rgb,n){
  canvas.width=canvas.height=n;
  canvas.getContext('2d').putImageData(new ImageData(rgb,n,n),0,0);
}
function plot(){
  const canvas=$('graph'),W=canvas.clientWidth,H=canvas.clientHeight,dpr=window.devicePixelRatio||1;
  canvas.width=W*dpr;canvas.height=H*dpr;
  const ctx=canvas.getContext('2d');ctx.scale(dpr,dpr);
  const all=Object.values(curves).flat().map(v=>v.psnr);
  const bottom=all.length?Math.floor((Math.min(...all)-.25)/5)*5:0;
  const top=all.length?Math.ceil((Math.max(...all)+.25)/5)*5:30;
  const X=t=>44+(W-65)*t,Y=p=>H-29-(H-47)*(p-bottom)/(top-bottom);
  ctx.font='12px system-ui';ctx.lineWidth=1;ctx.textAlign='right';
  for(let p=bottom;p<=top;p+=(top-bottom)/4){
    ctx.fillStyle='#465b69';ctx.fillText((+p.toFixed(1))+'',36,Y(p)+4);
    ctx.strokeStyle='#d2dfdc';ctx.beginPath();ctx.moveTo(X(0),Y(p));ctx.lineTo(X(1),Y(p));ctx.stroke();
  }
  ctx.fillText('dB',36,10);ctx.textAlign='center';
  for(const x of [0,.25,.5,.75,1])ctx.fillText(x*100+'%',X(x),H-6);
  for(const id of ids){
    const list=curves[id];
    if(!list){$(id+'Stat').textContent='未学習';continue}
    const ratio=v=>v.step/budgets[data.size][ids.indexOf(id)];
    ctx.strokeStyle=ctx.fillStyle=colors[id];ctx.lineWidth=2.5;
    ctx.beginPath();for(const v of list)ctx.lineTo(X(ratio(v)),Y(v.psnr));ctx.stroke();
    for(const v of list){ctx.beginPath();ctx.arc(X(ratio(v)),Y(v.psnr),3.2,0,Math.PI*2);ctx.fill()}
    const v=list.at(-1);
    $(id+'Stat').textContent=list[0].psnr.toFixed(2)+' → '+v.psnr.toFixed(2)+' dB  /  MSE '+v.mse.toFixed(5)+'　'+$(id+'N').title;
  }
}
function show(id,rgb){
  $(id+'Empty').hidden=!!rgb;$(id).hidden=!rgb;
  if(rgb)paint($(id),rgb,data.size);
}
function drawInput(){
  const pos=+$('view').value,i=Math.round(pos),actual=Number.isInteger(pos);
  $('refType').textContent=!actual?'撮影位置の間':i===data.hold?'検証画像':'学習画像';
  $('refN').textContent=actual?(i+1)+' / '+data.images.length:'補間';
  $('camera').textContent=(+((pos+1).toFixed(2)))+' 番';
  $('name').textContent=actual?data.names[i]:'新しい視点';
  $('name').title=$('name').textContent;
  $('target').hidden=!actual;$('noRef').hidden=actual;
  if(actual)paint($('target'),bytes(data.images[i]),data.size);
  [...$('strip').children].forEach((b,k)=>b.setAttribute('aria-pressed',k===pos));
  for(const id of ids){
    const v=curves[id]?.at(-1);
    $(id+'Metric').textContent=!v?'未学習':pos===data.hold?'PSNR '+v.psnr.toFixed(2)+' dB':'推定画像';
    if(pos===data.hold)show(id,frames[id]);
  }
}
function look(pos){
  clearTimeout(frameTimer);$('view').value=pos;drawInput();
  if(pos!==data.hold&&Object.keys(curves).length){
    for(const id in curves){show(id,null);$(id+'Empty').textContent='描画中…'}
    frameTimer=setTimeout(()=>send('view',{pos}),85);
  }
}
function thumbnails(){
  $('hold').replaceChildren();$('strip').replaceChildren();
  data.images.forEach((im,i)=>{
    $('hold').add(new Option((i+1)+'　'+data.names[i],i));
    const b=document.createElement('button'),c=document.createElement('canvas'),s=document.createElement('span');
    b.title=(i===data.hold?'検証用　':'学習用　')+data.names[i];
    b.setAttribute('aria-label',b.title);
    s.textContent=i===data.hold?'検証':i+1;
    b.classList.toggle('test',i===data.hold);
    b.onclick=()=>look(i);paint(c,bytes(im),data.size);
    b.append(c,s);$('strip').append(b);
  });
  $('hold').value=data.hold;$('view').max=data.images.length-1;
  $('view').value=data.hold;$('budget').value=data.size;
  $('dataset').textContent=source==='demo'?'灯台の見本 ・ 合成画像':source==='saved'?'保存した学習データ':'手持ちの写真 ・ '+set.mode;
  $('context').textContent='学習 '+(data.images.length-1)+' 枚 ＋ 検証 1 枚　'+data.size+' × '+data.size+' 画素';
  $('settings').hidden=source!=='photos';
  if(source==='photos'){
    $('camtype').textContent='撮影位置　'+set.mode;
    $('orbit').hidden=!!set.views;
  }
  for(const id of ids){
    $(id+'N').textContent='';$(id+'Empty').textContent='学習すると表示されます';show(id,null);
  }
  plan();plot();drawInput();controls();
}
function createWorker(){
  clearTimeout(frameTimer);worker?.terminate();token++;
  busy=true;running=false;curves={};frames={};$('progress').value=0;controls();
  worker=new Worker(new URL('./worker.js',import.meta.url),{type:'module'});
  worker.onmessage=e=>{if(e.data.token===token)eventFromWorker(e.data)};
  worker.onerror=()=>failed('学習用プログラムが起動できません。ブラウザを更新して再試行してください。');
}
function eventFromWorker(m){
  const id=m.id;
  switch(m.type){
    case 'data':
      data=m.data;thumbnails();break;
    case 'ready':
      busy=false;controls();
      if(Object.keys(curves).length){
        $('progress').value=1;
        status(source==='saved'?'保存した結果を表示しています。':'学習済みの見本です。下の折れ線で変化を確認できます。');
      }else status('画像を用意しました。学習を開始できます。');
      break;
    case 'begin':
      jobId=id;status(names[id]+' を初期化しています…');break;
    case 'sample':
      curves[id]=m.curve;frames[id]=m.rgb;
      $(id+'N').textContent=m.curve.at(-1).step+' 回';$(id+'N').title=m.description;
      drawInput();plot();break;
    case 'progress':
      $('progress').value=(queue.indexOf(id)+m.step/m.total)/queue.length;
      status(names[id]+'　'+m.step+' / '+m.total+' 回');break;
    case 'pause':
      $('pause').textContent=m.paused?'再開':'一時停止';
      if(m.paused)status(names[jobId]+' を一時停止しました。');break;
    case 'done':
      running=false;controls();
      if(!m.stopped)$('progress').value=1;
      status(m.stopped?'ここまでの結果を表示しています。':'学習完了。見る位置を動かして確認できます。');break;
    case 'view':
      if(!running&&m.pos===+$('view').value)show(id,m.rgb);
      break;
    case 'file':{
      const a=document.createElement('a');a.download='Altchan-3DCG.cgtrain';
      a.href=URL.createObjectURL(new Blob([m.buffer],{type:'application/octet-stream'}));
      a.click();setTimeout(()=>URL.revokeObjectURL(a.href),15000);break;
    }
    case 'error':failed(m.message);break;
  }
}
function failed(e){
  busy=running=false;controls();error(e?.message||String(e));
  status('入力を確認してください。');
}
function reset(next,kind,input){
  createWorker();data=next;source=kind;set=input;
  thumbnails();send('reset',{data});
}
function settings(){
  const opts={reverse:$('reverse').checked};
  for(const k of ['arc','elev','fov']){
    if(!$(k).reportValidity()||$(k).value==='')throw Error('撮影条件を範囲内で入力してください。');
    opts[k]=+$(k).value;
  }
  return opts;
}
async function photos(files,keep=false){
  if(!files.length)return;
  busy=true;controls();error('');
  try{
    const input=await fileset(files),hold=keep?data.hold:Math.floor(input.files.length/2);
    const next=await readSet(input,+$('budget').value,hold,input.views?{}:settings(),
      (n,total)=>status('写真を読み込み中　'+n+' / '+total));
    reset(next,'photos',input);
  }catch(e){if(data)$('budget').value=data.size;plan();failed(e)}
}
async function load(file){
  try{
    busy=true;error('');controls();status('学習結果を読み込んでいます…');
    if(file&&file.size>6000000)throw Error('ファイルが大きすぎます。');
    const buf=file?await file.arrayBuffer():await fetch('lighthouse.cgtrain').then(r=>{
      if(!r.ok)throw Error('見本を読み込めません。');return r.arrayBuffer();
    });
    const {unpack}=await import('./models.js');unpack(buf);
    source=file?'saved':'demo';set=null;createWorker();send('load',{buffer:buf});
  }catch(e){
    if(!file){
      reset(demo(56),'demo',null);error('学習済みの見本を取得できなかったため、未学習の灯台画像から開始します。');
    }else failed(e);
  }
}
$('choose').onclick=()=>$('photos').click();
$('open').onclick=()=>$('restore').click();
$('addpose').onclick=()=>$('metadata').click();
$('demo').onclick=()=>load();
$('photos').onchange=e=>{const list=[...e.target.files];e.target.value='';photos(list)};
$('metadata').onchange=e=>{const list=[...e.target.files];e.target.value='';if(list.length)photos([...set.files,...list])};
$('restore').onchange=e=>{const f=e.target.files[0];e.target.value='';if(f)load(f)};
$('mode').onchange=plan;
$('budget').onchange=()=>{
  error('');if(source==='photos')photos([...set.files,...(set.aux||[])],true);
  else {const next=demo(+$('budget').value);next.hold=data.hold;reset(next,'demo',null)}
};
$('hold').onchange=()=>{
  const hold=+$('hold').value;
  try{
    const cams=set?.views?normalize(data.cams,hold):data.cams;
    error('');reset({...data,hold,cams},source,set);
  }catch(e){$('hold').value=data.hold;failed(e)}
};
for(const k of ['arc','elev','fov','reverse'])$(k).onchange=()=>{
  try{
    const cams=manualCams(data.images.length,settings());
    error('');reset({...data,cams},source,set);
  }catch(e){failed(e)}
};
$('view').oninput=()=>look(+$('view').value);
$('home').onclick=()=>look(data.hold);
$('run').onclick=()=>{
  if(!data||busy||running)return;
  if(source==='photos'&&!set.views)try{settings()}catch(e){failed(e);return}
  error('');running=true;queue=chosen();controls();
  for(const id of queue){
    delete curves[id];delete frames[id];$(id+'N').textContent='';
    $(id+'Empty').textContent='学習を待っています';
  }
  look(data.hold);plot();$('pause').textContent='一時停止';
  $('progress').value=0;status('学習を始めています…');send('run',{queue});
};
$('pause').onclick=()=>send('pause');
$('stop').onclick=()=>send('stop');
$('save').onclick=()=>send('save');
for(const [id,parts] of [['nerf',[trilinear,Field]],['gs',[footprint,composite,refine,Splats]]]){
  for(const fn of parts){
    const p=document.createElement('pre');p.textContent=fn.toString();$(id+'Source').append(p);
  }
}
window.addEventListener('resize',plot);
const chosenMode=new URLSearchParams(location.search).get('method');
if(ids.includes(chosenMode))$('mode').value=chosenMode;
load();
