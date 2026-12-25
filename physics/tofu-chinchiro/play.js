'use strict';
const modal=$('dialog'),players=[$('p0'),$('p1')],text=(id,s)=>{$(id).textContent=s};

let points,round,dealer,turn,attempt,bet=2,paid,results,past,phase='',duo=false,combo=loadCombo(),current,live=combo,waiting=0,elapsed=0,rolling,spinTimer=0;
let pressPhase="",lockedUntil=0,stamp=0,held=false,holdTime=0,power=0,skip=false,cpuFast=false,requestDuo=false,call='',tone='',outcome=null;
const isCPU=()=>!duo&&turn===1,name=i=>duo?(i?'2P':'1P'):(i?'招き猫':'あなた');
function resize(){
 width=innerWidth;height=innerHeight;compact=width/height<1.14;
 const f=document.documentElement;f.classList.toggle('compact',compact);
 S=Math.min(width/1280,height/800);
 CX=width/2;CY=height/2;
 if(compact){
  const top=players[0].getBoundingClientRect().bottom,bottom=$('controls').getBoundingClientRect().top;
  CY=(top+bottom)*.5;S=Math.min(width/727,(bottom-top-15)/600);S=Math.max(.16,S)
 }
 f.style.setProperty('--u',S+'px');f.style.setProperty('--cx',CX+'px');f.style.setProperty('--cy',CY+'px');
 DPR=Math.min(devicePixelRatio||1,2.6,2300/width);
 for(const item of [board,stage]){item.width=Math.round(width*DPR);item.height=Math.round(height*DPR)}
 ctx=board.getContext('2d');paintTable(live.ware);renderDice(current,live.ware)
}
function diceView(values=[]){
 return Array.from({length:3},(_,i)=>{
  const n=values[i];
  if(!n)return '<i class="die unknown" aria-label="'+(n===0?'場外':'未確定')+'">'+(n===0?'外':'?')+'</i>';
  let str='<i class="die '+(n===1?'single':'')+'" aria-label="'+n+'">';
  for(const [x,y] of pipGrid[n])str+='<span style="grid-column:'+(x+2)+';grid-row:'+(y+2)+'"></span>';
  return str+'</i>'
 }).join('')
}
function helpTable(){
 let entries=[[[1,1,1],'ピンゾロ','1が3個','5倍勝ち'],[[3,3,3],'ゾロ目','2〜6の同じ目が3個','3倍勝ち'],[[4,5,6],'シゴロ','4・5・6','2倍勝ち'],[[2,2,5],'通常の目','例は5の目','1倍'],[[1,2,4],'目なし','3投目も目なしなら','1倍負け'],[[1,2,3],'ヒフミ','1・2・3','2倍負け'],[[3,5,0],'ションベン','器の外に落ちる','1倍負け']];
 $('chart').innerHTML=entries.map(([v,n,detail,result])=>'<div><div class="pips">'+diceView(v)+'</div><div>'+n+'<span class="desc">'+detail+'</span></div><b>'+result+'</b></div>').join('')
}
function update(){
 text('number',round);text('modeText',duo?'2人戦':'CPU戦');
 const completed=phase==='match'||phase==='end',isRoll=phase==='rolling'||phase==='wait';
 const options=phase==='ready'||phase==='end';
 bet=clamp(bet,1,Math.min(5,...points)||1);
 for(let i=0;i<2;i++){
  const el=players[i],r=results[i],acting=turn===i&&!completed;
  if(!completed)el.classList.remove('cheer');
  el.classList.toggle('turn',acting);
  el.querySelector('.score b').textContent=points[i];
  el.querySelector('.name b').textContent=name(i);el.querySelector('.name i').textContent=dealer===i?'親':'子';
  if(i)el.querySelector('em').hidden=duo;
  el.querySelector('.rolls').innerHTML=diceView(r?.values);
  el.querySelector('.hand').textContent=r?r.name:acting?(phase==='rolling'?'投げています':attempt+'投目'):(completed?'出番なし':'待機中');
  portrait(i,completed&&outcome.winner!=null?(i===outcome.winner?'win':'lose'):isRoll&&acting?'roll':'idle')
 }
 text('stakeName',phase==='end'?'次の賭け点':'賭け点');text('stake',phase==='match'?paid+'点':bet+'点');
 $('less').disabled=!options||bet<=1;$('more').disabled=!options||bet>=Math.min(5,...points);
 updateControls(options);
 const main=$('roll');
 main.classList.toggle('wait',isRoll);
 let label='サイコロを振る',note='長押しで強く振れます';
 if(duo)label=name(turn)+' が振る';
 if(isRoll){label='早送り';note=name(turn)+'　'+attempt+'投目 ／ 3投まで'}
 else if(phase==='retry'){label=duo?name(turn)+' が振り直す':'もう一度振る';note='あと'+(4-attempt)+'回振れます'}
 else if(phase==='child'){label=duo?name(turn)+' が振る':'サイコロを振る';note='親の'+results[dealer].name+'より大きければ勝ち'}
 else if(phase==='end'){
  const next=1-dealer;
  label='第'+(round+1)+'番を始める';note='次は'+name(next)+'が親です'
 }else if(phase==='match'){label='対戦結果を見る';note='最終結果　'+name(0)+' '+points[0]+'点 ／ '+name(1)+' '+points[1]+'点'}
 main.querySelector('b').textContent=label;
 if(phase==='end'||phase==='match'){
  const row=results[turn],both=results[1-turn];
  let why='';
  if(outcome.winner===null)why='どちらも'+row.name;
  else if(!both)why='親の'+name(turn)+'が'+row.name;
  else if(row.rank>=2&&row.rank<=6)why=name(turn)+'は'+row.name+'、親は'+both.name;
  else why=name(turn)+'が'+row.name;
  if(outcome.rate>1)why+='（'+outcome.rate+'倍）';
  text('message',why);
  if(phase==='end')note='次は'+name(1-dealer)+'が親です'
 }else text('message','');
 text('hint',note);
 $('headline').textContent=call;$('headline').className=tone;
}
function start(fresh=true){
 cancel();modal.close();
 if(fresh){round=1;points=[20,20];past=[];bet=2;dealer=0}
 else {round++;dealer=1-dealer}
 attempt=1;turn=dealer;paid=bet;outcome=null;results=[null,null];phase='ready';tone='';skip=false;cpuFast=false;rolling=null;
 live=combo;current=tableau(live.types);call=name(turn)+'の番　1投目';update();resize()
}
function queue(seconds,msg){
 phase='wait';waiting=cpuFast?.16:seconds;call=msg;tone='';update()
}
function launch(force){
 if(phase==='ready')paid=bet;
 phase='rolling';rolling=new Throw(live.types,force,Math.random,true,live.ware);
 current=rolling.dice;elapsed=spinTimer=0;results[turn]=null;
 call=name(turn)+'　'+attempt+'投目';tone='';play('jiggle',.53);update();renderDice(current,live.ware)
}
function finishRoll(){
 lockedUntil=performance.now()+300;
 if(rolling.cocked){
  rolling=null;call='斜めに停止　投数に含めず振り直し';
  queue(1.02,call);return
 }
 const values=rolling.values,r={...judge(values,attempt===3),values,attempt};
 results[turn]=r;rolling=null;
 play(r.rank<0?'slip':r.rank>=7?'snap':'firm',.69);
 if(r.retry){
  attempt++;call=name(turn)+'　目なし・あと'+(4-attempt)+'回';
  if(isCPU())queue(.93,call);
  else {phase='retry';update()}
  return
 }
 const decision=settle(results[dealer],results[1-dealer]);
 if(!decision){
  turn=1-dealer;attempt=1;call='親は'+results[dealer].name+'　'+name(turn)+'の番';
  if(isCPU())queue(1.08,call);else{phase='child';update()}
  return
 }
 const winner=decision.dealer===null?null:decision.dealer?dealer:1-dealer;
 const transfer=winner===null?0:Math.min(paid*decision.rate,points[1-winner]);
 if(winner!=null){points[winner]+=transfer;points[1-winner]-=transfer}
 outcome={winner,transfer,rate:decision.rate,round,dealer,paid,results:results.slice(),points:points.slice()};past.push(outcome);
 tone=winner===null?'':winner===0?'win':'loss';
 call=winner===null?'第'+round+'番　引き分け':'第'+round+'番　'+name(winner)+' ＋'+transfer+'点';
 phase=round===5||Math.min(...points)===0?'match':'end';update();
 if(winner!==null){
  const el=players[winner];el.classList.add('cheer');
  if(r.rank>=7)celebrate(winner)
 }

}
function celebrate(winner){
 if(matchMedia('(prefers-reduced-motion: reduce)').matches)return;
 for(let k=0;k<28;k++){
  const tag=document.createElement('i');tag.className='paper';document.body.append(tag);
  tag.style.background=['#f9c23e','#f09619','#ffed9f','#fb6334'][k%4];
  tag.style.left=(CX+S*(winner?385:-385))+'px';
  tag.style.top=(CY-60*S)+'px';
  let a=k*2.4,dx=(winner?-1:1)*S*(240+212*Math.cos(a)),dy=S*(230+130*Math.sin(a));
  const fx=tag.animate([{transform:'translate(0,0) rotate(0deg)'},{transform:'translate('+dx*.6+'px,'+(-dy*.49)+'px) rotate('+k*63+'deg)',offset:.43},{transform:'translate('+dx+'px,'+dy+'px) rotate('+k*119+'deg)',opacity:0}],{duration:1100+k*16,easing:'ease-out'});
  fx.onfinish=()=>tag.remove()
 }
}
function action(force=.37){
 if(modal.open||performance.now()<lockedUntil)return;
 prime();
 if(phase==='match'){record();return}
 if(phase==='end'){
  start(false);if(isCPU()){launch(.34+Math.random()*.32);return}
 }
 if(phase==='rolling'||phase==='wait'){
  skip=true;cpuFast=true;waiting=0;return
 }
 if(['ready','child','retry'].includes(phase))launch(force)
}
function charge(){
 if(held||modal.open||performance.now()<lockedUntil)return;
 prime();
 held=true;pressPhase=phase;holdTime=performance.now();power=.37;
 $('roll').classList.add('charging');
}
function cancel(){
 held=false;$('gauge').hidden=true;$('roll').classList.remove('charging')
}
function release(){
 if(!held)return;
 const f=power;cancel();if(pressPhase===phase)action(f)
}
function bind(target,bowl=false){
 target.addEventListener('pointerdown',e=>{
  if(e.button!==0||held||!e.isPrimary)return;
  if(bowl&&profile(bowls[live.ware],e.clientX-CX,(e.clientY-CY)/sY)[0]>352*S)return;
  e.preventDefault();target.setPointerCapture(e.pointerId);charge()
 });
 target.onpointerup=e=>{if(target.hasPointerCapture(e.pointerId))release()};
 target.onpointercancel=target.onlostpointercapture=cancel;target.oncontextmenu=e=>e.preventDefault()
}
function tickFrame(now){
 let dt=stamp?Math.min(.12,(now-stamp)*.001):0;stamp=now;
 if(!document.hidden&&modal.open&&trial)moveTrial(dt);
 if(!document.hidden&&!modal.open){
  if(held){
   let age=(now-holdTime)*.001;
   if(phase===pressPhase&&age>.16&&['ready','retry','child','end'].includes(phase)&&!(phase==='end'&&dealer===0&&!duo)){
    power=clamp(.37+(age-.16)*.7,.37,1);
    $('gauge').hidden=false;
    $('bar').style.clipPath='inset(0 '+((1-power)*100)+'% 0 0)';
   }
  }
  if(phase==='wait'&&(waiting-=dt)<0){launch(.34+Math.random()*.32);skip=cpuFast}
  if(phase==='rolling'&&rolling){
   elapsed+=dt*1.18;spinTimer-=dt;
   while((skip||elapsed>=tick)&&!rolling.done){rolling.step();elapsed-=tick}
   if(rolling.sound>1.25&&spinTimer<0){
    play(rolling.sound>7.5?'thud':rolling.hitType||'soft',Math.min(.92,.18+rolling.sound*.084));spinTimer=.095;
   }
   rolling.sound=0;
   if(rolling.done){
    for(let d of current){d.mesh.active=0;if(d.out){d.p[0]=10;d.p[1]=0}}
    renderDice(current,live.ware);finishRoll();skip=false
   }else renderDice(current,live.ware);
  }
 }
 requestAnimationFrame(tickFrame)
}
function openBox(id,title){
 cancel();$('title').textContent=title;
 modal.classList.toggle('customize',id==='pick');
 for(const n of ['settings','rules','record','confirm','pick'])$(n).hidden=n!==id;
 if(!modal.open)modal.showModal();modal.scrollTop=0
}
function settings(){
 text('modeNote',duo?'2人対戦　同じ端末で交互に振ります':'CPU対戦　あなたと招き猫の勝負です');
 $('cpuGame').setAttribute('aria-pressed',!duo);$('duoGame').setAttribute('aria-pressed',duo);
 $('history').disabled=!past.length;openBox('settings','対戦設定')
}
function change(next,reset=false){
 if(duo===next&&!reset){modal.close();return}
 requestDuo=next;
 if(phase==='ready'&&round===1||phase==='match'){duo=next;start();return}
 text('warn','今の対戦記録を消して、'+(next?'2人での対戦':'CPU対戦')+'を第1番から始めます。');openBox('confirm','新しい勝負を始めますか？')
}
function record(){
 const done=phase==='match',w=points[0]===points[1]?null:points[0]>points[1]?0:1;
 text('totals',name(0)+'　'+points[0]+'点　／　'+name(1)+'　'+points[1]+'点');
 $('matches').innerHTML='<div><b>番</b><b>'+name(0)+'</b><b>'+name(1)+'</b><b>増減</b></div>'+past.map(row=>'<div><b>'+row.round+'</b>'+row.results.map((r,i)=>'<span>'+(r?r.name:'—')+'</span>').join('')+'<b>'+(row.winner==null?'±':row.winner?'−':'＋')+row.transfer+'</b></div>').join('');
 text('legend','増減は'+name(0)+'の持ち点の変化です。— は出番なし。');
 $('again').hidden=!done;$('return').hidden=done;
 openBox('record',done?(w===null?'引き分け':name(w)+'の総合勝利！'):'これまでの勝負')
}
$('close').onclick=$('understood').onclick=$('return').onclick=()=>modal.close();
$('help').onclick=()=>openBox('rules','遊び方・役表');
$('menuBtn').onclick=settings;
$('cpuGame').onclick=()=>change(false);$('duoGame').onclick=()=>change(true);$('restart').onclick=()=>change(duo,true);$('history').onclick=record;
$('no').onclick=settings;$('yes').onclick=()=>{duo=requestDuo;start()};$('again').onclick=()=>start();
$('sound').onclick=soundToggle;
$('less').onclick=()=>{bet--;update();play('tick')};
$('more').onclick=()=>{bet++;update();play('tick')};
setupChooser();
bind($('roll'));bind(stage,true);
$('roll').onclick=e=>{if(!e.detail)action()};
document.addEventListener('keydown',e=>{
 if(modal.open||e.altKey||e.metaKey||e.ctrlKey)return;
 if(e.code==='Space'||e.key==='Enter'&&e.target===document.body){e.preventDefault();if(!e.repeat)charge()}
});
document.addEventListener('keyup',e=>{if(e.code==='Space'||e.key==='Enter'&&e.target===document.body){e.preventDefault();release()}});
window.addEventListener('blur',cancel);document.addEventListener('visibilitychange',()=>{stamp=0;if(document.hidden){music.pause();cancel()}});
window.addEventListener('resize',resize);helpTable();start();requestAnimationFrame(tickFrame);
