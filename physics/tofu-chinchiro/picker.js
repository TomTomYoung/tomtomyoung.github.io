'use strict';
// The current roll always uses a snapshot. A choice made after settlement
// belongs to the following round, so the last result remains visible.
const defaultCombo=()=>({ware:'blue',types:['silk','silk','silk']});
const copyCombo=v=>({ware:v.ware,types:[...v.types]});
const comboKey='tofu-chinchiro-selection-v2';
function loadCombo(){
 try{
  const v=JSON.parse(localStorage.getItem(comboKey));
  if(v&&Object.hasOwn(bowls,v.ware)&&Array.isArray(v.types)&&v.types.length===3&&v.types.every(k=>Object.hasOwn(materials,k)))return copyCombo(v)
 }catch{}
 return {ware:'blue',types:['silk','pudding','slime']}
}
const thumbs=new Map();
function withPen(el,scale,draw){
 const previous=ctx;ctx=el.getContext('2d');
 ctx.save();ctx.setTransform(1,0,0,1,0,0);ctx.clearRect(0,0,el.width,el.height);
 ctx.translate(el.width/2,el.height/2);ctx.scale(scale,scale);ctx.lineCap='round';ctx.lineJoin='round';
 try{draw()}finally{ctx.restore();ctx=previous}
}
function paintCube(d){
 const ids=[1,2,3,4,5,6].sort((a,b)=>dot(rot(d.q,normals[a]),cam)-dot(rot(d.q,normals[b]),cam));
 for(const id of ids)faceDie(d,id)
}
function thumbnail(key,bowl){
 const id=(bowl?'b':'d')+key;
 if(!thumbs.has(id)){
  const el=document.createElement('canvas');el.width=260;el.height=174;
  withPen(el,bowl?.264:1.05,()=>{
   if(bowl){ctx.translate(0,-15);paintVessel(bowls[key],true)}
   else{
    ctx.translate(0,-18);shadow(7,70,78,12,.4);
    paintCube(makeDie(0,key,key==='pudding'?1:key==='egg'?4:5,-.36,0,0))
   }
  });thumbs.set(id,el)
 }
 const src=thumbs.get(id),out=document.createElement('canvas');out.width=src.width;out.height=src.height;out.getContext('2d').drawImage(src,0,0);out.setAttribute('aria-hidden','true');return out
}
let lastControls='',draft=null,selectBowl=true,slot=-1,trial=null,trialClock=0,previewTable=null;
const display=$('display');
function updateControls(options){
 const vessel=$('chooseBowl'),dice=$('chooseDice'),ware=combo.ware,types=combo.types;
 const future=phase==='end';
 vessel.disabled=dice.disabled=!options;
 vessel.querySelector('span').textContent=future?'次の器':'どんぶり';
 dice.querySelector('span').textContent=future?'次の素材':'サイコロ';
 const key=[ware,...types].join('/');
 if(lastControls===key)return;
 lastControls=key;
 vessel.querySelector('b').textContent=bowls[ware].name;
 const mix=new Set(types).size>1;
 dice.querySelector('b').textContent=mix?'ミックス':materials[types[0]].name;
 vessel.setAttribute('aria-label','どんぶりを選ぶ　'+bowls[ware].name);
 dice.setAttribute('aria-label','サイコロを選ぶ　'+types.map(m=>materials[m].name).join('、'));
 withPen(vessel.querySelector('canvas'),.187,()=>{ctx.translate(0,-17);paintVessel(bowls[ware],true)});
 withPen(dice.querySelector('canvas'),mix?.44:.73,()=>{
  ctx.translate(0,-17);
  if(mix){
   paintCube(makeDie(0,types[0],1,-.26,-.98,.45));paintCube(makeDie(1,types[1],5,.28,.98,.45));paintCube(makeDie(2,types[2],3,-.2,0,-.71))
  }else paintCube(makeDie(0,types[0],types[0]==='pudding'?1:3,-.33,0,0))
 })
}
function sampleStill(){
 trial=null;trialClock=0;
 text('tryLabel','持ち点は変わりません');$('tryRoll').disabled=$('tryHard').disabled=false;
 text('wareName',bowls[draft.ware].name);
 text('diceNames',draft.types.map(m=>materials[m].name).join('・'));
 if(!previewTable||previewTable.dataset.bowl!==draft.ware){
  previewTable=document.createElement('canvas');previewTable.width=display.width;previewTable.height=display.height;previewTable.dataset.bowl=draft.ware;
  withPen(previewTable,.89,()=>{ctx.translate(0,-13);paintVessel(bowls[draft.ware])})
 }
 paintSample(tableau(draft.types))
}
function paintSample(items){
 withPen(display,1,()=>{
  ctx.drawImage(previewTable,-display.width/2,-display.height/2);
  ctx.scale(.89,.89);ctx.translate(0,-13);placeInBowl(items,bowls[draft.ware])
 })
}
function tryRoll(power){
 if(trial)return;
 prime();trial=new Throw(draft.types,power,Math.random,true,draft.ware);trialClock=0;
 $('tryRoll').disabled=$('tryHard').disabled=true;text('tryLabel','試し振り中…');play('jiggle',.38)
}
function moveTrial(dt){
 trialClock+=dt*1.2;
 while(trialClock>=tick&&!trial.done){trial.step();trialClock-=tick}
 if(trial.sound>3.85)play(trial.hitType||'soft',.33);
 trial.sound=0;
 paintSample(trial.dice);
 if(trial.done){
  const v=trial.values;text('tryLabel',trial.cocked?'斜めに止まりました':v.map(x=>x||'外').join('・')+'　'+judge(v).name);
  trial=null;$('tryRoll').disabled=$('tryHard').disabled=false
 }
}
function refreshChoice(){
 const selection=selectBowl?draft.ware:slot<0?(new Set(draft.types).size===1?draft.types[0]:null):draft.types[slot];
 const picked=(selectBowl?bowls:materials)[selection];
 for(const item of $('gallery').children)item.setAttribute('aria-pressed',item.dataset.item===selection);
 Array.from($('slots').children).forEach((b,i)=>{
  b.setAttribute('aria-pressed',slot===i-1);
  if(i){
   b.querySelector('canvas')?.remove();
   b.prepend(thumbnail(draft.types[i-1],false));
   b.setAttribute('aria-label',i+'個目　'+materials[draft.types[i-1]].name)
  }
 });
 const message=$('traits');message.replaceChildren();
 const label=document.createElement('b');label.textContent=picked?picked.name+'　'+picked.tag:'ミックス';
 message.append(label,document.createTextNode(picked?picked.desc:'3個をまとめて変えるか、上の番号を選んで1個ずつ変えられます。'));
 sampleStill()
}
function showCatalog(isBowl){
 selectBowl=isBowl;slot=-1;
 $('wareTab').setAttribute('aria-pressed',isBowl);$('diceTab').setAttribute('aria-pressed',!isBowl);$('slots').hidden=isBowl;
 const grid=$('gallery');grid.replaceChildren();grid.className=isBowl?'vessels':'cubes';
 const src=isBowl?bowls:materials;
 for(let [key,def] of Object.entries(src)){
  const el=document.createElement('button');el.dataset.item=key;
  const title=document.createElement('span');title.textContent=def.name;
  el.append(thumbnail(key,isBowl),title);
  el.onclick=()=>{
   if(isBowl)draft.ware=key;
   else if(slot<0)draft.types.fill(key);
   else draft.types[slot]=key;
   play(isBowl?'clack':def.fx,.48);refreshChoice()
  };
  grid.append(el)
 }
 refreshChoice()
}
function openChooser(bowl){
 if(!['ready','end'].includes(phase))return;
 draft=copyCombo(combo);showCatalog(bowl);
 openBox('pick',phase==='end'?'次の勝負の器とサイコロ':'器とサイコロを選ぶ')
}
function setupChooser(){
 $('chooseBowl').onclick=()=>openChooser(true);
 $('chooseDice').onclick=()=>openChooser(false);
 $('wareTab').onclick=()=>showCatalog(true);$('diceTab').onclick=()=>showCatalog(false);
 Array.from($('slots').children).forEach((el,i)=>el.onclick=()=>{slot=i-1;refreshChoice()});
 $('tryRoll').onclick=()=>tryRoll(.37);$('tryHard').onclick=()=>tryRoll(1);
 $('randomize').onclick=()=>{
  const draw=items=>{const keys=Object.keys(items);return keys[Math.floor(keys.length*Math.random())]};
  draft={ware:draw(bowls),types:[draw(materials),draw(materials),draw(materials)]};
  slot=-1;refreshChoice();play('tick')
 };
 $('plain').onclick=()=>{draft=defaultCombo();slot=-1;refreshChoice();play('soft')};
 $('use').onclick=()=>{
  if(phase!=='ready'&&phase!=='end')return;
  combo=copyCombo(draft);
  try{localStorage.setItem(comboKey,JSON.stringify(combo))}catch{}
  if(phase==='ready'){live=combo;current=tableau(live.types)}
  modal.close();update();resize();play('clack',.64)
 };
 modal.addEventListener('close',()=>{trial=null})
}
