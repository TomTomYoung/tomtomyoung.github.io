// 各音の開始秒・長さ（秒）・名前。録音の間には40ミリ秒の無音を置く。
const clips={
  tick:[0.04,0.159,"箸先"],
  clack:[0.239,0.242,"箸先"],
  slice:[0.521,0.303,"包丁"],
  board:[0.864,0.271,"包丁"],
  soft:[1.175,0.406,"豆腐"],
  firm:[1.621,0.355,"木綿豆腐"],
  thud:[2.016,0.316,"皿に着地"],
  jiggle:[2.372,0.348,"プリン"],
  snap:[2.76,0.73,"弾ける音"],
  strand:[3.53,0.412,"ところてん"],
  stretch:[3.982,1.068,"伸びる音"],
  bubble:[5.09,0.321,"気泡"],
  slip:[5.451,0.407,"白身"]
};
const portable=window.tofuPack||{};
const asset=name=>portable[name]||name;
const music=$('music'),box=$('box'),content=$('content');
let ac,fx,loading,sound=true;
music.volume=.29;
function prime(){
 if(!sound)return;
 if(!ac&&window.AudioContext)ac=new AudioContext();
 if(ac?.state==='suspended')ac.resume().catch(()=>{});
 if(ac&&!loading){
   loading=fetch(asset('effects.wav')).then(r=>r.arrayBuffer()).then(buf=>ac.decodeAudioData(buf)).then(x=>fx=x).catch(()=>loading=null)
 }
 if(music.paused&&!document.hidden)music.play().catch(()=>{});
}
function play(clip,vol=.66){
 if(!sound||!fx||!ac)return;
 const [offset,dur]=clips[clip],s=ac.createBufferSource(),g=ac.createGain();
 s.buffer=fx;g.gain.value=vol;s.connect(g).connect(ac.destination);s.start(0,offset,dur);
}
function soundToggle(){
 sound=!sound;
 $('sound').querySelector('use').setAttribute('href',sound?'#speaker':'#quiet');
 $('sound').setAttribute('aria-label',sound?'音を消す':'音を出す');$('sound').setAttribute('aria-pressed',sound);
 if(sound){prime();play('clack')}else{music.pause();ac?.suspend().catch(()=>{})}
}
document.addEventListener('pointerdown',e=>{if(!e.target.closest('#sound'))prime()},{capture:true});
$('sound').onclick=soundToggle;
let mode='home',duo=false,level=1,game,models=[],types=['silk','cotton'],score=[0,0],round=1;
let record=[],age=0,accum=0,last=0,holdOverlay='',bannerTime=0,finish=false,paused=false;
let input=[new Set(),new Set()],edgeKey=[{},{}],pointers=new Map(),down=new Set(),keys={};
const tipDefault='突進を長押しして離そう！　傷み100%で破断';
const sounds={silk:'soft',cotton:'firm',pudding:'jiggle',konjac:'snap',slime:'stretch',agar:'strand',egg:'slip'};
const styles={silk:'小回り・速攻',cotton:'重さ・粘り腰',pudding:'跳躍・弾力',konjac:'強い反発',slime:'吸収・伸び',agar:'連続突進',egg:'滑走・速攻'};
function announce(str='',duration=0){
 let el=$('banner');
 el.hidden=!str;el.textContent=str;
 el.classList.remove('show');
 if(str){void el.offsetWidth;el.classList.add('show')}
 bannerTime=duration;
}
function event(name,p,b,dir,power,tag){
 if(name==='hit'){
   const mid=(p.x+b.x)/2;
   play(sounds[b.type],.87);play('thud',.41);
   if(power>.75)play('snap',.56);
   quiver=power*6+3;
   pop(mid,-40-Math.min(p.z,b.z),'hit',20,p.i);
   pop(mid,-35,'splash',13);
   if(tag)announce(tag+'！',.45);
 }else if(name==='jump'){play('jiggle',.58)}
 else if(name==='land'||name==='slam'){
   const big=name==='slam';
   play(big?'firm':'thud',big?.83:.46);
   pop(p.x,0,'splash',big?15:5);
   particles.push({kind:'ring',x:p.x,y:0,vx:0,vy:-68,age:0,life:.22});
 }else if(name==='bump'){
   play('soft',.34)
 }else if(name==='dash'){
   play(p.type==='slime'?'stretch':'slip',.72);
   pop(p.x-p.face*76,3,'splash',7)
 }else if(name==='guard'){play('tick',.42)}
 else if(name==='full'){play('clack',.62)}
 else if(name==='wind'){play('bubble',.51)}
}
function create(){
 const bodies=types.map((k,i)=>{
   if(!models[i]||models[i].type!==k)models[i]={type:k,body:createFood(k)};
   else models[i].body.reset();
   return models[i].body;
 });
 game=new Bout(types,event,Math.random,bodies);
}
function home(){
 closeBox();mode='home';finish=false;age=0;duo=false;particles=[];quiver=0;
 $('screen').className='home';$('lobby').hidden=false;$('match').hidden=true;$('stop').hidden=true;
 clearInput();create();arrange();resize();announce();
}
function arrange(){
 game.f.forEach((p,i)=>{
   $('pick'+i).querySelector('b').textContent=p.name;
   $('pick'+i).querySelector('small').textContent=styles[p.type];
   $('pick'+i).setAttribute('aria-label',(i?'相手':'1P')+'の食材を変更　現在は'+p.name);
   p.x=i?212:-212;p.z=0;
 });
}
function player(i){return i?duo?'2P':'CPU':'1P'}
function updateHud(){
 for(let i=0;i<2;i++){
   $('hud'+i).innerHTML='<b>'+player(i)+'</b><span>'+game.f[i].name+'</span><div class="score" aria-label="'+score[i]+'本">'+[0,1].map(j=>'<i class="'+(score[i]>j?'won':'')+'"></i>').join('')+'</div><div class="wear" id="wear'+i+'"><span>傷み</span><div><i></i></div><strong></strong></div>';
 }
 updateWear();
}
function updateWear(){
 for(const p of game.f){
   const n=Math.floor(p.damage*100),w=$('wear'+p.i);
   if(+w.dataset.value===n)continue;
   w.dataset.value=n;w.classList.toggle('danger',n>=70);
   w.querySelector('strong').textContent=n+'%';
   w.querySelector('i').style.width=n+'%';
 }
}
function begin(two){
 prime();closeBox();duo=two;record=[];score=[0,0];round=1;finish=false;
 $('screen').className='playing'+(duo?' duo':'');$('lobby').hidden=true;$('match').hidden=false;$('stop').hidden=false;
 pads();nextRound();
}
function nextRound(){
 mode='ready';createCountdown();age=0;accum=0;quiver=0;particles=[];
 clearInput();create();resize();updateHud();
 $('clock').style.color='';$('clock').textContent=30;$('tip').textContent=tipDefault;

 play('board');
}
function createCountdown(){announce('第'+round+'番',.66)}
function live(){return mode==='play'||mode==='ready'}
function roundEnd(){
 mode='over';age=0;clearInput();
 const {win,reason}=game.result;
 record.push({win,reason,sec:game.elapsed.toFixed(1),wear:game.f.map(p=>Math.floor(100*p.damage))});
 if(win>=0)score[win]++;
 finish=score.some(n=>n===2);
 updateHud();play('snap',.94);quiver=6;
 for(const p of game.f){
   p.spin=0;p.fall=0;p.victor=p.i===win;p.charge=0;p.wind=false;p.dash=0;p.guard=false;p.dives=false;
   if(p.broken){
     p.v=0;p.z=0;p.squash=0;p.flash=0;
     play(sounds[p.type],.96);pop(p.x,-32,'splash',25);pop(p.x,-44,'hit',16,p.i)
   }else if(p.out){p.v=240*Math.sign(p.x);p.vz=254;p.z=Math.min(108,p.z)}
   else {p.v=0;p.z=0;p.model.impulse(0,74)}
 }
 announce(win<0?'取り直し！':player(win)+' の勝ち！');
 if(innerHeight<=640&&!small()){
   const note=document.createElement('small');
   note.textContent=reason;$('banner').append(note);
 }
 $('tip').textContent=(win<0&&reason==='時間切れ'?'時間切れ・同点':reason)+(reason==='時間切れ'&&win>=0?'　皿の中央に近い方が勝ち':'')+(finish?'': '　／　次の取組へ');
}
function fall(dt){
 for(const p of game.f){
   if(p.out){
     if(!p.broken){
       p.x+=p.v*dt;p.vz-=2800*dt;p.z+=p.vz*dt;p.spin+=Math.sign(p.x)*dt*2.36;
       if(p.z<=-66){p.z=-66;p.broken=true;p.model.burst();play(p.type==='egg'?'strand':'firm');pop(p.x,59,'splash',22)}
     }
   }else if(p.victor)p.z=Math.abs(Math.sin(age*7))*65;
 }
 if(age>1.91){if(finish)showResult();else{if(game.result.win>=0)round++;nextRound()}}
}
function pads(){
 const names=['左','右','跳ぶ','ふんばり','突進'];
 const act=['left','right','jump','block','hit'];
 const two=[['A','D','W','S','F'],['←','→','↑','↓','Enter']];
 const one=['←','→','↑','↓','Space'];
 $('pads').innerHTML='';
 keys={};
 for(let i=0;i<(duo?2:1);i++){
   const el=document.createElement('div');el.className='pad '+(i?'blue':'red');
   if(duo)el.innerHTML='<span class="padmark">'+player(i)+'</span>';
   act.forEach((a,j)=>{
     const b=document.createElement('button');
     b.className='key'+(a==='hit'?' launch':'');b.id='key'+i+a;
     b.innerHTML='<b>'+(duo?two[i]:one)[j]+'</b><span>'+names[j]+'</span>';
     b.setAttribute('aria-label',player(i)+' '+names[j]);
     b.addEventListener('pointerdown',ev=>{
       if(paused||!live()||ev.button>0)return;
       ev.preventDefault();b.setPointerCapture(ev.pointerId);pointers.set(ev.pointerId,[i,a]);
       apply(i,a,true);
     });
     b.addEventListener('lostpointercapture',removeTouch);
     el.append(b);
   });
   $('pads').append(el);
 }
 ['KeyA','KeyD','KeyW','KeyS','KeyF'].forEach((c,j)=>keys[c]=[0,act[j]]);
 ['ArrowLeft','ArrowRight','ArrowUp','ArrowDown','Enter'].forEach((c,j)=>keys[c]=[duo?1:0,act[j]]);
 keys.Space=[0,'hit'];keys.Slash=[duo?1:0,'hit'];
}
function apply(i,a,on){
 if(on&&!input[i].has(a)){edgeKey[i][a]=true;input[i].add(a)}
 if(!on){
   if([...pointers.values()].some(([j,k])=>j===i&&a===k)||[...down].some(c=>keys[c]?.[0]===i&&keys[c]?.[1]===a))return;
   input[i].delete(a)
 }
 $('key'+i+a)?.classList.toggle('hot',on);
}
function removeTouch(e){
 const entry=pointers.get(e.pointerId);if(!entry)return;
 pointers.delete(e.pointerId);apply(...entry,false)
}
window.addEventListener('pointerup',removeTouch);
window.addEventListener('pointercancel',removeTouch);
$('screen').oncontextmenu=e=>e.preventDefault();
function clearInput(){
 input.forEach(a=>a.clear());edgeKey=[{},{}];pointers.clear();down.clear();
 document.querySelectorAll('.key').forEach(k=>k.classList.remove('hot','charged'));
}
function consume(i){
 const q=input[i],e=edgeKey[i];
 const ans={move:+q.has('right')-q.has('left'),press:!!e.hit,hold:q.has('hit'),block:q.has('block')||!!e.block,jump:!!e.jump};
 edgeKey[i]={};return ans
}
window.addEventListener('keydown',e=>{
 if(e.ctrlKey||e.altKey||e.metaKey)return;
 if(box.open){
   if(e.repeat&&(e.code==='Space'||e.code==='Enter')){e.preventDefault();return}
   if(e.code==='Escape'||(e.code==='KeyP'&&holdOverlay==='pause')){
     e.preventDefault();if(!e.repeat&&holdOverlay!=='result')closeBox()
   }
   return;
 }
 if(mode==='home'){
    if((e.code==='Space'||e.code==='Enter')&&!e.repeat&&!e.target.closest('button')){e.preventDefault();begin(false)}
    return;
 }
 if(e.code==='Escape'||e.code==='KeyP'){
   e.preventDefault();if(!e.repeat)pause();return
 }
 if(!keys[e.code])return;
 e.preventDefault();if(!live()||e.repeat)return;
 down.add(e.code);apply(...keys[e.code],true);
});
window.addEventListener('keyup',e=>{
 down.delete(e.code);if(keys[e.code])apply(...keys[e.code],false)
});
function popup(name,title,html,closable=true){
 clearInput();paused=mode!=='home';holdOverlay=name;
 $('heading').textContent=title;content.innerHTML=html;
 $('close').hidden=!closable;
 if(!box.open)box.showModal();
 box.dataset.view=name;
 box.scrollTop=0;
 for(const details of content.querySelectorAll('details'))details.ontoggle=()=>{if(details.open)details.scrollIntoView({block:'nearest'})};
}
function closeBox(){
 if(box.open)box.close();
 if(holdOverlay==='help-pause'){holdOverlay='';pause();return}
 holdOverlay='';paused=false;last=performance.now();
 if(live())document.activeElement?.blur();
}
box.oncancel=e=>{e.preventDefault();if(holdOverlay!=='result')closeBox()};
box.onclick=e=>{if(e.target===box&&holdOverlay!=='result')closeBox()};
$('close').onclick=closeBox;
function stats(){
 const rows=Object.keys(roster).map(k=>{
   const [mu,e,tough]=material[k];
   const values=[roster[k][2],mu,e,foodMenu[k].damp/100,tough];
   return '<tr><td>'+roster[k][0]+'</td>'+values.map(v=>'<td>'+v.toFixed(2)+'</td>').join('')+'</tr>'
 }).join('');
 return '<details><summary>7素材の性能を比べる</summary><table class="stats"><thead><tr><th>食材</th><th>重さ</th><th>摩擦</th><th>反発</th><th>粘性</th><th>強度</th></tr></thead><tbody>'+rows+'</tbody></table>'+
 '<p>ゲーム内の相対値です。重いほど押し返しやすく、摩擦が高いほど早く止まります。反発はぶつかった時の勢い、粘性は揺れの収まりやすさ、強度は割れにくさを表します。</p></details>';
}
function rosterMenu(i){
 const html=Object.entries(roster).map(([k,[name,style]])=>'<button data-kind="'+k+'" aria-pressed="'+(k===types[i])+'"><img alt="" src="'+asset(k+'.webp')+'"><span>'+name+'<small>'+style+'</small></span><span class="check">'+(k===types[i]?'選択中':'')+'</span></button>').join('');
 popup('roster',(i?'相手':'1P')+'の食材を選ぶ','<div class="list '+(i?'blue':'red')+'">'+html+'</div>'+stats());
 content.querySelectorAll('[data-kind]').forEach(btn=>btn.onclick=()=>{
   const k=btn.dataset.kind;
   if(k!==types[i]){types[i]=k;create();arrange()}
   closeBox();game.f[i].model.impulse(0,97);play(sounds[k])
 });
}
function mechanics(){
 return '<details><summary>変形と勝敗の計算</summary>'+
 '<p>1体につき432個の質点を使います。豆腐は格子、ところてんは24本の鎖、生卵は黄身と白身です。格子では近くの点どうしの距離と、小さな区画の体積を保つように位置を補正します。</p>'+
 '<p>1秒に120回、両者の形を高さごとに測ります。同じ高さで面が重なると、軽い側ほど大きく押し戻されます。飛び越えたときは左右が入れ替わります。上から落ちてきたときは相手の上面で支えます。</p>'+
 '<p>衝突が速く、力が狭い範囲に集中すると傷みが増えます。傷むほど一部のつながりが弱まり、100%でつながりを切ります。割れても質点の合計は432個です。皿の端は食材の中心で判定し、薬味やはみ出した端だけでは負けません。</p></details>';
}
function help(){
 const fromPause=holdOverlay==='pause';
 popup(fromPause?'help-pause':'help','遊び方',
 '<p><b>相手の中心を皿の外に出す</b>か、<br><b>相手の傷みを100%にする</b>と1本。先に2本で勝ち！</p>'+
 '<table><thead><tr><th>操作</th><th>CPU戦</th><th>1P</th><th>2P</th></tr></thead><tbody>'+
 '<tr><td>移動</td><td>←　→</td><td>A　D</td><td>←　→</td></tr>'+
 '<tr><td>跳ぶ</td><td>↑</td><td>W</td><td>↑</td></tr>'+
 '<tr><td>ふんばり</td><td>↓</td><td>S</td><td>↓</td></tr>'+
 '<tr><td>突進</td><td>Space</td><td>F</td><td>Enter</td></tr></tbody></table>'+
 '<div class="how"><p>最初の画面で食材を押すと選手を交代できます。試合では相手の方へ自動で向きます。まずは<b>左右で近づき、突進ボタンを押して離して</b>みましょう。</p>'+
 '<p><b>突進</b>は長押しで威力が上がります。少しためると弱い突進を吸収し、ためたまま反撃できます。相手にかわされて自分が落ちると負けです。</p>'+
 '<p><b>ふんばり</b>を押している間は押されにくくなります。突進が当たる直前に押すと切り返せます。</p>'+
 '<p><b>ジャンプ中に突進</b>で、のしかかり！ 最大までためた突進やのしかかりは、ふんばりを崩せます。</p>'+
 '<p><b>破断</b>　当たった瞬間の勢いと変形で傷みが増えます。自分にも反動があります。100%になると、塊は割れ、ところてんは束が切れ、生卵は黄身が破れます。傷みは次の取組で元に戻ります。</p>'+
 '<p><b>判定</b>　時間とともに打撃が強くなり、30秒で中央に近い方が勝ちです。ほぼ等距離の場合や、同時に勝敗条件を満たした場合は取り直しです。</p>'+
 '<p>画面のボタンでも遊べます。2人対戦は同じ端末を使います。P または Esc で一時停止。</p></div>'+stats()+mechanics()+
 '<button class="primary red" id="ok">戻る</button>'+(window.tofuPack?'':'<a download="Tofu-Sumo.html" href="Tofu-Sumo.html" id="offline">オフライン版を保存（HTML）</a>'));
 $('ok').onclick=closeBox;
}
function outcomes(){
 const rows=record.slice(-5).map(r=>'<tr><td>'+r.sec+'秒</td><td>'+(r.win<0?'取り直し':player(r.win))+'</td><td>'+r.reason+'</td><td>'+r.wear[0]+'%</td><td>'+r.wear[1]+'%</td></tr>').join('');
 return '<table class="recap"><caption>取組ごとの決まり手と傷み'+(record.length>5?'（直近5番）':'')+'</caption><thead><tr><th>時間</th><th>勝者</th><th>決まり手</th><th>1P</th><th>'+player(1)+'</th></tr></thead><tbody>'+rows+'</tbody></table>';
}
function showResult(){
 mode='result';const winner=score[0]>score[1]?0:1;
 const name=player(winner)+'　'+roster[types[winner]][0];
 announce();play('clack');
 popup('result',name+' 優勝！','<div class="final"><span>'+score[0]+'</span> 対 <span>'+score[1]+'</span></div><p>'+game.result.reason+'で決着</p>'+outcomes()+'<button id="rematch" class="primary red">もう一度対戦</button><button id="exit" class="minor">食材選びに戻る</button>',false);
 $('rematch').onclick=()=>begin(duo);$('exit').onclick=home;
}
function pause(){
 if(mode==='home'||mode==='result')return;
 popup('pause','一時停止','<p>'+(duo?'ふたりで対戦':'CPU戦　'+['やさしい','ふつう','強い'][level])+'　／　第'+round+'番</p><button class="primary blue" id="resume">対戦に戻る</button><div class="secondary"><button class="minor" id="how">遊び方</button><button class="minor" id="restart">最初から</button></div><button id="exit" class="minor">食材選びに戻る</button>');
 $('resume').onclick=closeBox;$('restart').onclick=()=>begin(duo);$('exit').onclick=home;$('how').onclick=help
}
$('stop').onclick=pause;$('help').onclick=help;
$('solo').onclick=()=>begin(false);$('pair').onclick=()=>begin(true);
$('pick0').onclick=()=>rosterMenu(0);$('pick1').onclick=()=>rosterMenu(1);
const levels=[...document.querySelectorAll('.levels button')];
levels.forEach((b,i)=>b.onclick=()=>{level=i;levels.forEach((btn,j)=>btn.setAttribute('aria-pressed',i===j));play('tick')});
window.addEventListener('resize',resize);
function inactive(){
 clearInput();if(!box.open&&live())pause()
}
document.addEventListener('visibilitychange',()=>{
 if(document.hidden){inactive();music.pause()}else{last=performance.now();if(sound&&ac)prime()}
});
window.addEventListener('blur',inactive);
const tickSize=1/120;
let lag=0;
function frame(now){
 requestAnimationFrame(frame);
 const wall=(now-last)/1000;last=now;
 if(document.hidden||paused)return;
 const dt=cutTo(wall,0,.067);
 t+=dt;age+=dt;
 lag=cutTo(lag+(dt>.029?1:-.27),0,30);if(lag>8)low=true;else if(lag<1)low=false;
 if(bannerTime>0&&(bannerTime-=dt)<=0)announce();
 if(mode==='home'){
   for(const p of game.f){
     const phase=t*2.93+p.i*2;
     p.z=2+Math.pow(Math.max(0,Math.sin(phase)),5)*10;
     if(Math.sin(phase)<-.35&&p.bob){p.model.impulse(0,36);p.bob=false}
     if(Math.sin(phase)>.82)p.bob=true;
   }
 }else if(mode==='ready'){
   if(age>.68&&age<1.28&&!$('banner').textContent)announce('見合って…',.60);
   if(age>=1.3){
    announce('はっけよい！',.53);play('clack',.95);mode='play';age=0;accum=0;
   }
 }else if(mode==='play'){
   accum+=dt;

   while(accum>=tickSize&&!game.result){
     const controls=game.freeze>0?[neutral(),neutral()]:[consume(0),consume(1)];
     game.tick(tickSize,controls,duo?null:level);accum-=tickSize
   }
   updateWear();
   const remain=Math.max(0,Math.ceil(30-game.elapsed));
   if(+$('clock').textContent!==remain)$('clock').textContent=remain;
   $('clock').style.color=remain<=5?'#ffb686':'';
   const tip=game.f.some(p=>p.damage>=.70)?'傷みが70%以上！　100%で破断負け':game.f.some((p,i)=>(duo||i===0)&&Math.abs(p.x)>335)?'皿のふちに注意！　中央に戻ろう':!duo&&Math.abs(game.f[1].x)>335?'あと一押し！':remain<=7?'時間切れなら中央に近い方が勝ち！':round===1?tipDefault:round===2?'突進が当たる直前にふんばると切り返し！':'ジャンプ中に突進で、のしかかり！';
   if($('tip').textContent!==tip)$('tip').textContent=tip;
   for(let i=0;i<(duo?2:1);i++)$('key'+i+'hit').classList.toggle('charged',game.f[i].charge===1);
   if(game.result)roundEnd();
 }else if(mode==='over'){fall(dt)}
 if(mode==='home'||mode==='over')for(const p of game.f){
   const push=(p.i?-1:1)*cutTo(-p.v*.0032,-3,3);
   p.model.animate(dt,push,p.guard?.78:p.charge);
 }
 draw(dt);
}
document.querySelectorAll('#touchFaces span').forEach((el,i)=>el.onclick=()=>rosterMenu(i));
home();
draw(0);
document.body.classList.remove('boot');
requestAnimationFrame(frame);
