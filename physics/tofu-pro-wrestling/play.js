const $=id=>document.getElementById(id);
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
let scene='select',duo=false,level=1,game,models,bannerTime=0,startTime=0,resultWait=0,acc=0,freeze=0,states=[],types=['silk','cotton'],input=[],pressed=[],active=new Map(),keymap={};
const modal=$('modal'),levels=['やさしい','ふつう','強い'],names=[$('red'),$('blue')],bars=[$('bar0'),$('bar1')];
const actions=['left','right','jump','block','z','x'],commands=['左','右','ジャンプ','ガード','打撃','つかみ'];
function clearKeys(){
 input=[{},{}];pressed=[{},{}];active.clear();
 for(const b of document.querySelectorAll('.pressed'))b.classList.remove('pressed')
}
function inputs(i){
 const h=input[i],t=pressed[i];
 return {d:(h.right||t.right?1:0)-(h.left||t.left?1:0),jump:t.jump,block:h.block||t.block,blockTap:t.block,x:t.x,z:t.z}
}
function touch(code,i,k,b){
 if(active.has(code)||scene!=='fight'||modal.open)return;
 active.set(code,{i,k,b});input[i][k]=true;pressed[i][k]=true;b.classList.add('pressed');
}
function up(code){
 let v=active.get(code);if(!v)return;active.delete(code);
 if(![...active.values()].some(x=>x.b===v.b)){v.b.classList.remove('pressed');delete input[v.i][v.k]}
}
function pad(){
 $('pad').replaceChildren();$('pad').classList.toggle('duo',duo);keymap={};
 const groups=duo?[['a','d','w','s','f','g'],['ArrowLeft','ArrowRight','ArrowUp','ArrowDown','k','l']]:[['ArrowLeft','ArrowRight','ArrowUp','ArrowDown','z','x']];
 states=groups.map((group,i)=>{
  const panel=document.createElement('div');panel.className='control';
  if(duo){let label=document.createElement('span');label.textContent=(i+1)+'P';panel.append(label)}
  $('pad').append(panel);
  return group.map((code,j)=>{
   const b=document.createElement('button'),k=actions[j];panel.append(b);
   b.setAttribute('aria-label',(duo?(i+1)+'P ':'')+commands[j]);
   b.innerHTML='<kbd>'+(code.startsWith('Arrow')?'←→↑↓'[j]:code.toUpperCase())+'</kbd><b>'+(j<=1?'':commands[j])+'</b>';
   b.onpointerdown=e=>{e.preventDefault();b.setPointerCapture(e.pointerId);touch(e.pointerId,i,k,b)};
   b.onlostpointercapture=b.onpointercancel=b.onpointerup=e=>up(e.pointerId);
   b.onclick=e=>{if(e.detail===0){touch('key',i,k,b);up('key')}};
   keymap[code]={i,k,b};return b
  })
 });
 $('keys').textContent=duo?'1P　A・D 移動 ／ W ジャンプ ／ S ガード ／ F 打撃 ／ G つかみ　　2P　← → 移動 ／ ↑ ジャンプ ／ ↓ ガード ／ K 打撃 ／ L つかみ':'← → 移動　 ↑ ジャンプ　 ↓ ガード　 Z 打撃　 X つかみ・フォール';
}
function popup(section,title){
 clearKeys();$('headline').textContent=title;for(let k of ['how','roster','levels','end'])$(k).hidden=k!==section;
 $('close').hidden=section==='end';modal.showModal();modal.scrollTop=0;
}
function select(i){
 const list=$('roster');list.replaceChildren();
 for(const [key,m] of Object.entries(roster)){
  const b=document.createElement('button');b.setAttribute('aria-pressed',types[i]===key);
  b.innerHTML='<img alt="" src="'+asset(key+'.webp')+'"><div><b>'+m.name+'</b><em>'+signature[key]+'</em><span>'+m.tip+'</span></div>';
  b.onclick=()=>{types[i]=key;play('jiggle');modal.close();setup()};list.append(b)
 }
 popup('roster',(i===0?'1P':duo?'2P':'CPU')+' の選手を選択')
}
function setup(){
 game=new Fight(types,duo,level);models=types.map(createFood);clearKeys();
 for(let i=0;i<2;i++){
  const id=i?duo?'2P':'CPU':'1P',n=roster[types[i]].name;
  names[i].querySelector('strong').textContent=bars[i].querySelector('b').textContent=n;
  names[i].querySelector('i').textContent=bars[i].querySelector('i').textContent=id;
  names[i].setAttribute('aria-label',id+'の選手を変更　'+n)
 }
 $('solo').setAttribute('aria-pressed',!duo);$('pair').setAttribute('aria-pressed',duo);
 $('level').hidden=duo;$('local').hidden=!duo;$('level').innerHTML='強さ　'+levels[level]+' <span>▾</span>';
 if(scene==='select'){game.p[0].x=-254;game.p[1].x=254}
 sparks.length=0;flash=rumble=freeze=acc=0;pressure.fill(0);pad()
}
function announce(s,d=.75,big=false){
 $('banner').textContent=s;$('banner').classList.toggle('big',big);bannerTime=d
}
function begin(home=false){
 modal.close();scene=home?'select':'fight';$('home').hidden=!home;$('match').hidden=home;$('pause').hidden=home;$('help').hidden=!home;
 setup();startTime=home?0:.83;
 if(!home){announce('FIGHT!',1.03,true);prime();play('board');hud()}
}
function endMenu(pause){
 const r=game.result;clearKeys();music.pause();
 $('verdict').textContent=pause?'':r.reason+'　／　'+Math.floor(r.time)+'秒'+(r.reason==='TKO'?'　'+r.move:'');
 $('again').textContent=pause?'試合を再開':'もう一度対戦';$('retry').hidden=!pause;
 popup('end',pause?'一時停止':r.winner<0?'引き分け':(r.winner===0?'1P':duo?'2P':'CPU')+'　'+roster[types[r.winner]].name+' の勝利');
 $('again').focus({preventScroll:true})
}
function pauseGame(){if(scene==='fight'&&!modal.open)endMenu(true)}
function dismiss(){if(scene==='result')return;modal.close();if(scene==='fight')prime()}
modal.oncancel=e=>{e.preventDefault();dismiss()};
modal.onclick=e=>{if(e.target===modal){let r=modal.getBoundingClientRect();if(e.clientX<r.left||e.clientX>r.right||e.clientY>r.bottom||e.clientY<r.top)dismiss()}};
$('close').onclick=$('understood').onclick=dismiss;
$('help').onclick=()=>popup('how','遊び方');
$('red').onclick=()=>select(0);$('blue').onclick=()=>select(1);
$('solo').onclick=()=>{duo=false;setup();play('tick')};$('pair').onclick=()=>{duo=true;setup();play('tick')};
$('level').onclick=()=>{
 $('levels').replaceChildren();
 levels.forEach((name,j)=>{let b=document.createElement('button');b.textContent=name;b.setAttribute('aria-pressed',level===j);
 b.onclick=()=>{level=j;modal.close();play('tick');setup()};$('levels').append(b)});
 popup('levels','CPUの強さ')
};
$('start').onclick=$('retry').onclick=()=>begin();
$('again').onclick=()=>scene==='fight'?dismiss():begin();
$('back').onclick=()=>begin(true);$('pause').onclick=pauseGame;
document.addEventListener('keydown',e=>{
 if(e.altKey||e.ctrlKey||e.metaKey||modal.open)return;
 const code=e.key.length===1?e.key.toLowerCase():e.key;
 if(scene==='select'&&code==='Enter'&&document.activeElement===document.body){e.preventDefault();if(!e.repeat)begin();return}
 if(scene!=='fight')return;
 if(code==='Escape'||code==='p'){e.preventDefault();if(!e.repeat)pauseGame();return}
 let a=keymap[code];if(!a)return;e.preventDefault();if(!e.repeat)touch(code,a.i,a.k,a.b)
});
document.addEventListener('keyup',e=>up(e.key.length===1?e.key.toLowerCase():e.key));
window.addEventListener('blur',()=>{clearKeys();pauseGame()});
document.addEventListener('visibilitychange',()=>{t0=0;if(document.hidden){pauseGame();music.pause()}});
window.addEventListener('resize',resize);canvas.oncontextmenu=e=>e.preventDefault();
function processEvents(){
 for(let e of game.events){
  const {kind,i,x,h,name,value}=e,p=game.p[i],m=models[i],other=models[1-i],side=Math.sign(value)||1;
  if(kind==='hit'){
   const power=Math.abs(value),big=power>13;
   m.weaken((100-p.hp)/100);m.loadSurface(-side*p.dir,m.skinProfile().height*.57,37+power*2,big?58:18);m.impulse(side*p.dir*(big?57:38),big?68:24);
   other.impulse(-24,15);
   burst(x-side*48,415-h,big?31:15,'#ffd026');rumble=big?10:5;flash=big?.23:.09;freeze=big?.067:.032;
   play(big?'thud':m.hard>.55?'firm':'soft',.9);
   if(big||p.state==='down')announce(name+'！',.67)
  }else if(kind==='break'){m.burst(side);burst(x,407,41,'#f9edc1');play('snap')}
  else if(kind==='land'){m.impulse(0,59);play('soft',.41)}
  else if(kind==='rope'){m.impulse(-66,12);pressure[side<0?0:1]=24;play('stretch',.32)}
  else if(kind==='whip'){play('slip');announce(name)}
  else if(kind==='special'){play('snap');announce(name+'！',1.16);flash=.25;burst(x,360,29,'#ffba19')}
  else if(kind==='lift'){play('stretch',.38);announce(name+'！',.57)}
  else if(kind==='guard'){m.impulse(-33,12);play('clack');announce(name,.36)}
  else if(kind==='grab'){play('firm');other.impulse(-41,9)}
  else if(kind==='jump'||kind==='swing')play('tick',.33)
  else if(kind==='whiff'&&(!i||duo))announce(name,.34)
  else if(kind==='escape'||kind==='cover'){play('jiggle');announce(name,.66);m.impulse(56,45)}
  else if(kind==='count'){play('board',.87);announce(name,.73,true);rumble=4}
  else if(kind==='miss'&&(!i||duo))announce('タイミング失敗',.28);
 }
 game.events.length=0
}
function txt(el,str){if(el.textContent!==str)el.textContent=str}
function hud(){
 txt($('time'),String(Math.ceil(game.time)).padStart(2,'0'));
 game.p.forEach((p,i)=>{
  txt(bars[i].querySelector('em'),String(Math.ceil(p.hp)));
  bars[i].querySelector('span s').style.width=p.hp+'%';
  bars[i].querySelector('small s').style.width=p.power+'%';
  bars[i].classList.toggle('ready',p.power>=100);
 });
 const g=game.hold,a=game.p[0],b=game.p[1],pin=g?.kind==='pin',btn=i=>duo?(i?'L':'G'):'X',hit=i=>duo?(i?'K':'F'):'Z';
 let hint='近づいて打撃、またはつかんで投げよう';
 $('kick').hidden=!pin;
 if(pin){
  const {cursor,target,width}=game.pinData();
  const zone=$('kick').querySelector('span');zone.style.left=(target-width/2)*100+'%';zone.style.width=width*100+'%';
  $('kick').querySelector('i').style.left=cursor*100+'%';
  const user=duo||!g.b.i;
  txt($('kickhint'),user?g.tried?'次のカウントで再挑戦':'緑に合わせて打撃 '+hit(g.b.i)+' で返す！':'CPU がフォールを返せるか…');
  hint=(g.a.i?duo?'2P':'CPU':'1P')+' がフォール中　'+g.count+' / 3'
 }else if(g?.kind==='grab'){
  hint=!duo&&g.b.i===0?(g.a.type==='slime'?'スライムのつかみは返せない！':'すぐに ↓ ガードで切り返せ！'):(duo?(g.a.i?'2P　':'1P　'):'')+'つかみで投げる ／ 方向＋つかみでロープへ'
 }else if(b.state==='down'||a.state==='down'){
  const index=b.state==='down'?0:1;
  hint=!duo&&index===1?'フォールされたら緑に合わせて打撃で返そう':(duo?(index?'2P　':'1P　'):'')+'相手に近づき '+btn(index)+' でフォール！'
 }else if([a,b].some(p=>p.state==='whip'||p.state==='bounce'))hint='ロープから戻る相手に打撃でラリアット！';
 else if(a.power>=100||duo&&b.power>=100)hint=(a.power>=100?'1P':'2P')+' 必殺技！ 近づいてつかみを2回';
 else if(a.run>0)hint='今だ！ 打撃でラリアット';
 else if(a.h>0&&a.state==='idle')hint='打撃でボディプレス！';
 txt($('tip'),hint);
 states.forEach((row,i)=>{
   let grab=g?.kind==='grab'&&g.a.i===i,def=pin&&g.b.i===i;
   txt(row[4].lastElementChild,def?'返す':grab?'スラム':commands[4]);txt(row[5].lastElementChild,game.p[1-i].state==='down'?'フォール':grab?game.p[i].power>=100?'必殺技':'投げる':commands[5]);
 })
}
let slow=0;
function loop(now){
 const dt=t0?Math.min(.082,(now-t0)*.001):0;t0=now;
 slow+=((dt>.027?1:0)-slow)*.045;if(slow>.44)thin=true;
 if(!modal.open&&!document.hidden){
  if(scene==='fight'){
   if(startTime>0)startTime-=dt;
   else if(freeze>0)freeze-=dt;
   else{
    game.sampleBodies(models);acc+=dt;
    while(acc>=1/60&&!game.result&&freeze<=0){
     game.step([inputs(0),inputs(1)]);pressed=[{},{}];processEvents();acc-=1/60
    }
   }
   hud();
   if(game.result){scene='result';resultWait=1.16;txt($('tip'),'試合終了');announce(game.result.reason==='3カウント'?'3 ！':game.result.reason,1.59,true);play('clack')}
  }else if(scene==='result'&&(resultWait-=dt)<=0)endMenu(false);
  if((bannerTime-=dt)<=0)txt($('banner'),'');
  for(let p of game.p){
   const squeeze=p.state==='finisher'&&p.type==='pudding'?.7*Math.sin(p.age*9)**2:p.guard?.58:p.state==='pinned'?1:p.state==='held'?.4:0;
   models[p.i].animate(dt,limit(p.v*p.dir*.004,-3,3),squeeze);
  }
  paint(dt)
 }
 requestAnimationFrame(loop)
}
resize();setup();requestAnimationFrame(loop);
