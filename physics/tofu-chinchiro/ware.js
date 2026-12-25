'use strict';
// One outline is used both for the miniature and the full-sized vessel.
const contourCache={};
function edge(b,r,fill,line,l=1,y=0){
 if(b.shape==='round'){oval(0,y,r,r,fill,line,l);return}
 const pts=contourCache[b.key]||(contourCache[b.key]=Array.from({length:240},(_,i)=>{
  const u=i*TAU/240,x=Math.cos(u),v=Math.sin(u),m=profile(b,x,v)[0];return [x/m,v/m]
 }));
 ctx.beginPath();for(const [x,z] of pts)ctx.lineTo(r*x,r*z+y);ctx.closePath();finish(fill,line,l)
}
function repeatAround(n,r,cb){
 for(let i=0;i<n;i++){ctx.save();ctx.rotate(TAU*i/n);ctx.translate(0,-r);cb(i);ctx.restore()}
}
function speckle(n,r,light,dark){
 const rnd=seed(259);
 for(let j=0;j<n;j++){
  const x=(rnd()-.5)*r*2,y=(rnd()-.5)*r*2;
  if(x*x+y*y<r*r)oval(x,y,.35+rnd()**3*1.18,.45+rnd()*.98,rnd()<.58?dark:light)
 }
}
const fired={
 red:['#270909','#a9200d','#e64b20','#80180e','#380707'],
 sakura:['#bb7274','#fee6d4','#fff7f4','#efc0ca','#8c4448'],
 mortar:['#371808','#843910','#b15720','#7d3110','#371508'],
 square:['#4c2414','#b7703a','#ca8548','#9f5928','#4c230e'],
 celadon:['#377574','#6bb8b3','#c8f5e0','#83cbc2','#316462'],
 black:['#080914','#27253a','#3c3443','#171524','#080815'],
 metal:['#202838','#838c96','#e2edf8','#8697a7','#344252','#fbfafa','#6f8092']
};
function sideWall(b,thumb){
 const side=grad(-355,0,355,0,...fired[b.key]),drop=b.rimH*65;
 shadow(11,55+drop*.12,397,354,.74);
 if(b.shape==='square'){
  edge(b,339,'#250e09',null,0,34);edge(b,346,side,'#42190c',2,31);edge(b,346,side,'#f8b66b8c',2,13)
 }else for(let y=drop;y>=0;y-=thumb?8:2){
  edge(b,346-(b.key==='red'?76:89)*Math.pow(y/drop,1.8),side,null,0,y)
 }
 edge(b,348,side,'#251609',3)
}
function crane(){
 const ivory='#fff1c9',gold='#f3b347';
 shape([-27,1,-57,13,-18,9,2,3],gold);
 shape([-25,4,-60,8,-33,10],ivory);
 oval(-4,3,24,7,ivory,null,1,-.16);
 curve([8,1,29,-1,26,-22,48,-20],ivory,4.5);
 oval(47,-20,6.5,3,ivory);oval(47,-22,4,1.8,'#ce2116');oval(50,-20,1.1,1.1,'#211424');
 shape([51,-21,68,-17,51,-19],gold);
 for(let i=0;i<8;i++){
  const x=-43+6*i,y=-31-Math.sin(i*.48)*11;
  curve([5-i,4,x+19,y+29,x,y],'#5f1617',1.4,i%2?ivory:'#ffd28b');
  curve([6-i,4,x+13,y+10,x,y],i%2?ivory:'#ffd28b',3)
 }
 for(let i=0;i<7;i++)curve([4,-1,-9,20,-33+i*6,31+7*Math.sin(i*.6)],i%2?gold:ivory,2.8)
}
function redBowl(b,small){
 edge(b,346,'#530d09','#ffc367',5);
 edge(b,337,radial(24,53,380,'#c1351e','#ae1b0c','#86150e','#540906','#230808'),'#6a190e',5);
 for(let r of [327,321,222,218])edge(b,r,null,r>300?'#f7bc50':'#e88a396b',r===327?4:1.5);
 repeatAround(8,270,i=>{
  if(i%2===0)crane();else{
   for(let j=0;j<3;j++){
    let x=26*j-33,y=9-j*11;
    for(let k=0;k<3;k++)rect(x-27,y+5*k,47-k*7,2.1,'#f6ba4e',2);
   }
   flower(48,24,13,'#ffe09a','#9e1a10');flower(-42,-26,9,'#ffcf66','#c33916')
  }
 });
 if(!small)speckle(1700,325,'#ffb9452e','#5a0c0b2c');
 arc(0,0,333,3.69,5.38,'#fff7c568',4);arc(0,0,308,.52,1.9,'#ff6e2440',9)
}
function sakuraBowl(b,small){
 edge(b,347,'#fff1ed','#cb8e68',4);
 edge(b,339,radial(18,27,362,'#fff9e9','#fff3e1','#ffefdf','#f6ced6','#e8a8ad'),'#e0ae62',3);
 repeatAround(40,324,i=>{
  ctx.rotate(.25*Math.sin(i));brushLeaf(0,8,22,0,i%2?'#fff8f3bb':'#ffe5dda3')
 });
 for(const r of [306,234,230])edge(b,r,null,'#ba697c69',1.6);
 repeatAround(5,266,i=>{
  curve([-118,11,-36,-47,49,49,114,1],'#a05744',3.3);
  for(let j=0;j<5;j++){
   const x=j*42-87,y=13*Math.sin(j*3.7+i);
   curve([x,2,x+3,0,x+14,y*1.7],'#8c4937',1.4);
   brushLeaf(x-6,0,23,1.15+j*2.7,'#678c66');
   flower(x+13,y*1.6,j%2?23:16,j%2?'#fff9e8':'#cc4a77','#e0a137',j*.22);
   flower(x+16,y*1.6+8,6,'#f494b0','#fff5c5')
  }
 });
 if(!small)speckle(3800,335,'#ffffff57','#ba606c21');
 repeatAround(11,200,i=>{ctx.translate(0,Math.sin(i*4)*10);ctx.rotate(i);oval(0,0,5,11,'#efa3b594')})
}
function mortarBowl(b,small){
 edge(b,347,'#7f3214','#ed853b',4);edge(b,338,'#512311','#351206',2);
 edge(b,325,radial(10,29,339,'#efbf90','#eec49b','#ddb78f','#b97e54','#68381e'),'#f1a968',6);
 const rnd=seed(142);
 for(let r of [311,166,158,101,92])edge(b,r,null,'#4022176b',1.6);
 repeatAround(24,0,i=>{
  for(let j=0;j<13;j++){
   const x=(j-6)*6.1;
   curve([x+(i%2?10:-10),-304+rnd()*6,x*.9,-220,x*.51+(i%2?-3:3),-172+rnd()*5],'#74371d75',2.6);
   curve([x+2+(i%2?10:-10),-304,x*.9+2,-220,x*.51+2+(i%2?-3:3),-172],'#fff1bf8c',1.5);
  }
 });
 repeatAround(18,0,k=>{for(let i=-3;i<4;i++)curve([i*7,-151,i*6,-121,i*4,-106],'#94552c66',2)});
 if(!small)speckle(7400,338,'#ffd5a658','#531d0865');
 arc(0,0,344,3.1,4.88,'#ffdfa7a0',4);arc(0,0,331,.2,1.8,'#d8895090',3)
}
function squareBowl(b,small){
 const rnd=seed(732);
 edge(b,348,'#6e3819','#371d0d',4);
 edge(b,342,grad(-350,-320,311,334,'#e6a261','#f0bf7c','#c38043','#ffca7f'),'#f5cb86',3);
 for(let i=0;i<4;i++){
  ctx.save();ctx.rotate(i*Math.PI*.5);
  for(let j=0;j<16;j++)curve([-245,-338+1.6*j,-23,-339+1.4*j,240,-338+1.68*j],'#6c270e48',.87);
  shape([313,-311,260,-260],null,'#62290a',2);
  rect(-273,-320,15,12,'#7f441e',2);rect(257,-320,15,12,'#7f441e',2);
  ctx.restore()
 }
 edge(b,309,grad(-289,0,288,0,'#82431c','#d28038','#aa5924','#f3b969','#743b17'),'#663816',3);
 edge(b,293,grad(0,-305,0,303,'#48210d','#e8a152','#f9ce88','#f6c387','#a75923'));
 ctx.save();ctx.clip();
 for(let i=0;i<(small?90:490);i++){
  let y=rnd()*621-310;curve([-360,y,70,y+Math.sin(i*14)*15,198,y+3,366,y-3],i%3?'#914f2025':'#fff3a844',.3+rnd()*1.3)
 }
 ctx.restore();
 for(let r of [285,281,218])edge(b,r,null,'#84411376',2);
 for(let j=0;j<4;j++){
  ctx.save();ctx.rotate(j*Math.PI*.5);
  for(let i=0;i<11;i++){
   const x=i*36-180;
   shape([x-17,-259,x+17,-259,x+17,-226,x-17,-226,x-17,-259,x+17,-226],null,'#6e310c75',1.5);
   shape([x+17,-259,x-17,-226,x,-241,x,-258,x,-225,x,-241,x-17,-241,x+17,-241],null,'#6e310c75',1.5)
  }
  ctx.restore()
 }
}
function flowerBowl(b,small){
 edge(b,347,'#9adbd2','#ffda87',5);
 edge(b,338,radial(31,35,347,'#e4fff1','#c6f5e7','#a0dbd6','#5ba7aa','#256473'),'#e8fff2',5);
 edge(b,322,null,'#e3fff47f',3);
 for(let i=0;i<6;i++){
  ctx.save();ctx.rotate(i*TAU/6);
  const p=new Path2D('M 95 0 Q 204 -78 312 0 Q 204 78 95 0');
  ctx.lineWidth=2;ctx.strokeStyle='#32848e66';ctx.fillStyle=grad(0,-48,0,52,'#114e623e','#e9fff124','#ecffff77');ctx.fill(p);ctx.stroke(p);
  for(let k=-4;k<=4;k++)curve([224,k*8,277,k*5,310,0],'#edffe5a0',1.5);
  ctx.rotate(TAU/12);
  curve([150,0,245,-11,298,0],'#31798375',4);
  flower(268,0,15,'#f5fff2','#66beb9',i*.5);oval(267,0,3,3,'#d1b46e');
  ctx.restore()
 }
 edge(b,212,null,'#276a7959',2);
 if(!small)speckle(5100,293,'#f6ffef55','#1d767529');
}
function koi(){
 const tail=grad(-79,0,-27,0,'#ea5a19','#ffcc63','#ffe3a1');
 ctx.beginPath();ctx.moveTo(-29,0);ctx.quadraticCurveTo(-50,-19,-76,-7);ctx.quadraticCurveTo(-61,-2,-56,5);ctx.quadraticCurveTo(-56,10,-68,25);ctx.quadraticCurveTo(-38,23,-29,0);finish(tail,'#b06226',1);
 for(let j=0;j<5;j++)curve([-40,3,-48,j*5-8,-62,j*7-8],'#bf4713',.7);
 oval(4,0,50,18,'#ffe0a1',null,0,-.07);
 for(let sign of [-1,1]){oval(13,sign*18,16,5,tail,null,1,sign*-.51);oval(36,sign*10,2.5,2.5,'#261223')}
 for(let i=-3;i<=3;i++)for(let j=-1;j<=1;j++)arc(i*9,j*8,5,1.38,4.88,'#c58743',1.4);
 oval(27,-4,12,9,'#dc3d13');oval(-4,6,10,9,'#e54b1e');oval(-17,-4,7,7,'#f77622');
 for(let s of [-1,1])curve([50,3*s,59,1*s,68,12*s],'#fceb9d',1.3)
}
function blackBowl(b,small){
 edge(b,346,'#25212c','#f5ce7e',5);
 edge(b,333,radial(36,41,364,'#383949','#282831','#171726','#0f0d16','#39343f'),'#9a6329',4);
 for(let r of [326,320,208,203])edge(b,r,null,'#d1a451c9',1.6);
 if(!small)speckle(7200,339,'#fdc95e73','#04051061');
 repeatAround(4,264,i=>{
  koi();for(let j=0;j<4;j++)arc(177,52,19+j*9,3.45,5.83,'#e9ba6e90',1.9);
  for(let j=0;j<9;j++)oval(99+6*j,16-13*Math.cos(j*.7),1.8,1.8,'#fff0be');
 });
 arc(0,0,339,3.32,4.81,'#fff2cc88',4)
}
function metalBowl(b,small){
 edge(b,347,'#f9fcff','#263341',4);
 const g=ctx.createConicGradient(.27,0,0);
 ['#516278','#f7ffff','#7f94ab','#b5c6d0','#526174','#f3f6fc','#728191','#e1ecfe','#5e7287','#ebeeff','#899da8','#62798e','#c2d4df','#516278'].forEach((col,i)=>g.addColorStop(i/13,col));
 edge(b,342,g);edge(b,334,null,'#fff',4);edge(b,327,null,'#293448',4);
 edge(b,322,grad(0,-328,0,303,'#111a2f88','#fcffff11','#ecf8ff66','#0d162c77'));
 edge(b,214,grad(-140,-200,157,165,'#617789','#a9bfcc','#e0ecf1','#879da8'),'#65798e',4);
 const rand=seed(917);for(let i=204;i<326;i+=small?6:1.56)oval(0,0,i,i,null,rand()<.5?'#6a767c40':'#ffffff55',.86);
 for(let s of [-1,1]){
  for(let j of [-1,1]){
   let x=280*s,y=j*32;oval(x,y,10,10,grad(x-6,y-6,x+7,y+5,'#fff','#c5d5d9','#3d4d62'),'#29323b',1.4)
  }
 }
 arc(0,0,344,2.88,4.8,'#ffffffc0',4);
}
function paintVessel(b,small=false){
 if(b.key==='blue'){bowlArt();return}
 ctx.save();ctx.scale(1,sY);sideWall(b,small);
 ({red:redBowl,sakura:sakuraBowl,mortar:mortarBowl,square:squareBowl,celadon:flowerBowl,black:blackBowl,metal:metalBowl})[b.key](b,small);
 ctx.restore()
}
// Surface detail is projected with each face, including the moving pip grid.
const palettes={
 cotton:[[195,155,99],[253,243,212]],
 pudding:[[191,85,12],[255,215,95]],konjac:[[66,57,62],[135,128,128]],
 agar:[[97,145,117],[207,235,185]],slime:[[0,92,96],[63,225,190]],
 egg:[[188,169,111],[252,247,201]],ice:[[69,135,179],[192,239,255]],
 cedar:[[132,67,21],[242,180,94]],steel:[[22,40,66],[147,176,212]]
};
function tintFor(d,tone,l){
 const key=d.mat.key;
 if(key==='silk')return 'rgb('+[206+56*tone+l,175+84*tone+l,128+118*tone+l].map(Math.round).join(',')+')';
 const [s,e]=palettes[key],u=clamp((tone-.25)*1.41,0,1);
 return 'rgb('+s.map((v,i)=>Math.round(v+(e[i]-v)*u+l)).join(',')+')'
}
function finishTexture(d,id,pos,mid,scale,tone,tint){
 const key=d.mat.key,x=mid[0],y=mid[1],moving=d.mesh.active>0;
 if(scale<.045)return;
 function line(u0,v0,u1,v1,c,w){
  const a=pos(u0,v0),b=pos(u1,v1),p=pos((u0+u1)/2,(v0+v1)/2);
  curve([...a,...p,...b],c,w)
 }
 function glaze(col){
  line(-.4,.43,.38,.43,col,1.5);line(-.43,-.35,-.43,.34,col,1.65);
  const a=pos(-.33,.34),b=pos(-.12,.38);
  curve([...a,...pos(-.32,.39),...b],col,3.5)
 }
 if(key==='cotton'){
  for(let i=-9;i<=9;i++){
   line(i/20,-.5,i/20,.5,'#855c301f',1);line(-.5,i/20,.5,i/20,'#855c301b',1)
  }
 }
 if(key==='pudding'){
  const cream=grad(x,y-49,x,y+37,tint(2),'#ffe995b0','#f4882c44');
  rect(x-115,y-110,230,220,cream);
  // The caramel is attached to face 1, even when that face lands underneath.
  if(id===1){
   rect(x-90,y-100,180,200,grad(x-19,y-36,x+30,y+33,'#b04a19','#e98329','#8f320e'));glaze('#fff1b3b0')
  }else if(id!==6){
   const ay=cross(normals[id],XYZ[0])[2]||cross(normals[id],XYZ[1])[2],dir=Math.sign(ay);
   const v=dir*.5;
   const points=[...pos(-.54,v),...pos(.54,v)];
   for(let i=12;i>=0;i--)points.push(...pos(i/12-.5,dir*(.381+.03*Math.sin(id*4+i*1.55))));
   shape(points,'#a84612');line(-.43,v*.93,.43,v*.93,'#f39b41',2);
   line(-.4,.3,-.4,-.2,'#fff3b087',4)
  }
 }
 if(key==='slime'||key==='ice'||key==='agar'||key==='egg'){
  rect(x-96,y-96,192,192,radial(x-8,y-23,91,'#ffffff57','#ffffff00',key==='slime'?'#0063687a':'#13203536'));
  if(key==='slime'||key==='ice'){
   shape([...pos(-.51,.09),...pos(.07,.5),...pos(.5,.5),...pos(.5,.41),...pos(-.45,-.24)],'#ecffff57');
   for(let k=0;k<12;k++){
    const [u,v,r]=grain[(k*5+id*9)%150],p=pos(u,v);
    oval(...p,r*1.87,r*1.54,'#ffffff45','#fefff688',.6)
   }
  }
  if(key==='ice'){
   for(let k=0;k<3;k++){
    const f=(k===1?-1:1),z=k===0?-.23:.25;
    shape([...pos(z,-f*.49),...pos(z+.11,-f*.30),...pos(z+.08,-f*.22),...pos(z-.02,-f*.07)],null,'#edffffc4',1.8)
   }
   shape([...pos(.5,-.5),...pos(.14,-.46),...pos(.37,-.16)],'#edffff61');
  }
  if(key==='agar'){
   for(let k=-6;k<=6;k++){
    const j=k*.074;
    line(-.51,j,.51,j,'#275b5499',2.4);line(-.51,j+.018,.51,j+.018,'#faffd9dc',1.5);
    if(id===2||id===5)line(j,-.5,j,.5,'#436457a8',1.6)
   }
  }
  if(key==='egg'){
   const center=project(d.p);
   const x0=x*.43+center[0]*.57,y0=y*.43+center[1]*.57;
   oval(x0,y0,33,32,radial(x0-8,y0-11,44,'#fff492','#ffc119','#fc8906','#de5900'),'#fffcce94',2);
   oval(x0-10,y0-15,8,4,'#fffcd795',null,1,-.3)
  }
  glaze('#fffef4ba')
 }
 if(key==='cedar'){
  for(let n=0;n<21;n++){
   const y=(n-10)*.048,amp=Math.cos(n*20+id*14)*.042;
   const p0=pos(-.52,y),p1=pos(-.15,y+amp),p2=pos(.13,y-amp),p3=pos(.52,y+amp);
   curve([...p0,...p1,...p2,...p3],n%4===0?'#97401388':n%2?'#83350d38':'#ffefd46c',n%4===0?1.9:.87)
  }
 }
 if(key==='steel'){
  const g=grad(x-43,y-11,x+43,y+22,tint(-26),tint(38),tint(-31),tint(-4),tint(47),tint(-46),tint(23));
  rect(x-100,y-100,200,200,g);
  for(let i=-21;i<=21;i++)line(-.5,i/44,.5,i/44,i%2?'#b5ecff36':'#17294836',.9);
  for(let k=0;k<4;k++){let a=k%2?1:-1,b=k<2?1:-1;line(a*.452,-.451,a*.452,.451,'#efffff92',1.35);line(-.451,b*.451,.451,b*.451,'#1a395c9c',1.1)}
 }
 if(['silk','cotton','konjac','cedar'].includes(key)){
  const limit=key==='cedar'?30:moving?55:grain.length;
  for(let j=0;j<limit;j++){
   const [u,v,s,l]=grain[j],p=pos(u,v);
   if(key==='konjac'){oval(...p,s*.82,s*1.24,l>.76?'#fffae597':'#281c24b8',null,1,j);continue}
   ctx.fillStyle=l>.52?'#ffffff91':(key==='silk'?'#b99b6038':'#956a389b');
   ctx.fillRect(...p,s*(key==='silk'?1.28:1.72),s*(key==='silk'?.83:1.6))
  }
 }
}
