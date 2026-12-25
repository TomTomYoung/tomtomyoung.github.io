'use strict';
const board=document.getElementById('board'),stage=document.getElementById('stage');
let ctx=board.getContext('2d'),DPR=1,width=0,height=0,S=1,CX=0,CY=0,compact=false,modeWide=false;
const sY=.817,sZ=Math.sqrt(1-sY*sY),cam=[0,-sZ,sY];
function rect(x,y,w,h,fill,r=0,stroke=null,l=1){
 ctx.beginPath();ctx.roundRect(x,y,w,h,r);finish(fill,stroke,l)
}
function finish(fill,stroke,w=1){
 if(fill){ctx.fillStyle=fill;ctx.fill()}
 if(stroke){ctx.strokeStyle=stroke;ctx.lineWidth=w;ctx.stroke()}
}
function shape(points,fill,line=null,l=1){
 ctx.beginPath();for(let i=0;i<points.length;i+=2)ctx.lineTo(points[i],points[i+1]);if(fill)ctx.closePath();finish(fill,line,l)
}
function oval(x,y,a,b,fill,line=null,l=1,angle=0){
 ctx.beginPath();ctx.ellipse(x,y,a,b,angle,0,TAU);finish(fill,line,l)
}
function curve(pts,line,l=1,fill=null){
 ctx.beginPath();ctx.moveTo(...pts.slice(0,2));
 if(pts.length===6)ctx.quadraticCurveTo(...pts.slice(2));else ctx.bezierCurveTo(...pts.slice(2));
 finish(fill,line,l)
}
function arc(x,y,r,lo,hi,col,w=1){
 ctx.beginPath();ctx.arc(x,y,r,lo,hi);finish(null,col,w)
}
function grad(x,y,X,Y,...colors){
 const g=ctx.createLinearGradient(x,y,X,Y);
 colors.forEach((c,i)=>g.addColorStop(i/(colors.length-1),c));return g
}
function radial(x,y,r,...colors){
 const g=ctx.createRadialGradient(x,y,0,x,y,r);
 colors.forEach((c,i)=>g.addColorStop(i/(colors.length-1),c));return g
}
function seed(n){return ()=> (n=n*48271%2147483647)/2147483647}
function waves(x,y,w,h,r,col,step=3){
 ctx.save();ctx.beginPath();ctx.rect(x,y,w,h);ctx.clip();
 for(let j=0;j<h/r*2+3;j++)for(let i=-1;i<=w/r/2+1;i++){
  let px=x+(i*2+j%2)*r,py=y+j*r*.61;
  for(let k=1;k<=step;k++)arc(px,py,r*k/step,-2.56,-.58,col,1)
 }
 ctx.restore()
}
function flower(x,y,r,c,cc,angle=0){
 ctx.save();ctx.translate(x,y);ctx.rotate(angle);
 for(let i=0;i<5;i++){ctx.rotate(TAU/5);oval(0,-r*.52,r*.41,r*.51,c)}
 oval(0,0,r*.23,r*.23,cc);
 for(let j=0;j<7;j++){ctx.rotate(TAU/7);oval(0,r*.36,r*.054,r*.054,cc)}
 ctx.restore()
}
function shadow(x,y,a,b,alpha){
 ctx.save();ctx.translate(x,y);ctx.scale(a,b);oval(0,0,1,1,radial(0,0,1,'rgba(24,5,0,'+alpha+')','rgba(29,9,0,'+(alpha*.85)+')','rgba(20,5,0,0)'));ctx.restore()
}
function wood(){
 const rng=seed(2852),W=1536,H=1120;
 const tile=document.createElement('canvas');tile.width=W;tile.height=H;
 const t=tile.getContext('2d'),im=t.createImageData(W,H),p=im.data;
 for(let y=0;y<H;y++){
  let row=Math.floor(y/224),s=y%224,shade=[-4,1,-3,5,-4][row];
  let v=0;
  for(let x=0;x<W;x++){
   const u=y+6*Math.sin(x*.0053+y*.011)+Math.sin(x*.012+.033*y)*3+Math.sin(x*.0025-y*.016)*9;
   let r=Math.sin(u*.19+Math.sin(u*.067)*2)+.38*Math.sin(u*1.35)+.33*Math.sin(u*2.8);
   v=v*.94+(rng()-.5)*3.3;
   let q=shade+v+r*7+(rng()-.5)*13+Math.sin(y*8.045)*3;
   if(s===0)q-=58;else if(s===1)q+=21;else if(s>220)q-=(s-220)*11;
   const i=(y*W+x)*4;p[i]=134+q;p[i+1]=68+q*.74;p[i+2]=34+q*.54;p[i+3]=255
  }
 }
 t.putImageData(im,0,0);return tile
}
let tile;
function table(){
 tile=tile||wood();
 const rng=seed(8431),ex=width/S/2,ey=height/S/2;
 ctx.save();ctx.translate(width/2,height/2);ctx.scale(S,S);
 const pat=ctx.createPattern(tile,'repeat');
 rect(-ex-2,-ey-2,2*ex+4,2*ey+4,pat);
 for(let i=0;i<1950;i++){
  let x=rng()*ex*2-ex,y=rng()*ey*2-ey;
  curve([x,y,x+17,y-.8,x+rng()*80+20,y+rng()*2],rng()>.5?'#210e0315':'#ffcfa516',rng()*1.6)
 }
 const bright=radial(-90,-110,750,'#ffbf6e56','#ed90312a','#3b150544','#210e0abf');
 rect(-ex-2,-ey-2,2*ex+4,2*ey+4,bright);
 ctx.restore()
}
function cloth(x,y,angle,col,dir){
 ctx.save();ctx.translate(x,y);ctx.rotate(angle);ctx.scale(dir,1);
 rect(-490,7,500,810,'#140b0373',6);
 rect(-490,0,500,810,col,6);
 waves(-490,1,500,810,23,'#ffcc9126',4);
 for(let d of [1,6])rect(d-12,0,1,800,'#ffd99185');
 for(let i=0;i<64;i++)rect(-23,i*13,1.4,8,'#ffe39668',1);ctx.restore()
}
function chopsticks(x,y,ang){
 ctx.save();ctx.translate(x,y);ctx.rotate(ang);
 shadow(1,33,64,26,.8);
 rect(-52,15,104,26,grad(-49,0,52,0,'#2a374c','#9bbcc8','#5e7ea3','#324970'),9);
 rect(-53,7,106,27,grad(-53,0,53,0,'#98c9d9','#eefbfc','#d6ebee','#83a7bd'),10,'#193556',1);
 for(let s of [-1,1]){
  rect(s*41-2,8,4,25,'#21548f');
  ctx.save();ctx.translate(s*14,0);ctx.rotate(s*.023);
  shape([-8,241,8,241,6,-226,-2,-226],'#1c050284');
  shape([-8,235,8,235,3,-236,-3,-236],grad(-8,0,8,0,'#2c1310','#692816','#34140c','#130b0b'));
  rect(-8,56,16,177,grad(-8,0,8,0,'#6e1614','#d8492f','#8b1615','#45180d'),3);
  for(let k of [61,68,192,203,209,222])rect(-8,k,16,k===192?5:2,'#f9ba57');
  rect(-4,82,1.3,102,'#ffdfa85c');ctx.restore()
 }
 ctx.restore()
}
function springOnions(x,y,r){
 const rng=seed(3631);
 shadow(x+7,y+12,r*1.38,r*1.12,.79);
 oval(x,y+7,r,r*.78,'#42221b','#291007',4);
 oval(x,y,r,r*.78,'#ac3727','#68231b',3);
 oval(x,y,r-5,r*.78-5,radial(x-14,y-24,r,'#291008','#602413','#32120e'),'#ec8b53',1.6);
 for(let i=0;i<78;i++){
  let a=rng()*TAU,k=Math.sqrt(rng())*(r-21);
  ctx.save();ctx.translate(x+k*Math.cos(a),y+k*Math.sin(a)*.69);ctx.rotate(rng()*TAU);
  const rad=5+rng()*4;
  oval(0,2,rad,rad*.66,null,'#23370c',3.3);
  oval(0,0,rad,rad*.66,null,['#60902c','#709443','#98bc42','#39702a'][i%4],3.3);
  oval(.5,-.7,rad-1.3,rad*.66-1.3,null,'#d6e889',1.4);ctx.restore()
 }
}
function noren(){
 ctx.save();ctx.translate(640,0);
 for(let j=-2;j<=2;j++){
  ctx.save();ctx.translate(j*133,0);ctx.rotate(j*.007);
  let h=123-Math.abs(j)*4;
  rect(-64,-600,132,602+h,'#1f0b07a6',5);
  rect(-66,-600,131,h+600,grad(-66,0,65,0,'#142742','#263c56','#21365a','#122744'),4);
  waves(-64,-250,128,h+245,17,'#b0c3d311');
  for(let k=0;k<31;k++)rect(k*4-61,-600,1,595+h,'#e2ebfb09');
  for(let i=0;i<17;i++)rect(i*7.5-62,h-6,4,1,'#e6d5a291');
  ctx.restore()
 }
 ctx.restore()
}
function brushLeaf(x,y,r,angle,col){
 ctx.save();ctx.translate(x,y);ctx.rotate(angle);
 ctx.beginPath();ctx.moveTo(0,0);ctx.bezierCurveTo(-r*.33,-r*.47,-r*.1,-r*.79,r*.2,-r);
 ctx.bezierCurveTo(r*.08,-r*.78,r*.32,-r*.44,0,0);finish(col);ctx.restore()
}
function bowlArt(){
 const blue='#173f83',sky='#3267a5',hi='#fffef1',rng=seed(7234);
 // Stoneware base and rolled porcelain lip.
 ctx.save();ctx.translate(0,18);shadow(12,72,396,319,.83);shadow(0,61,353,314,.86);ctx.restore();
 ctx.save();ctx.scale(1,sY);
 for(let i=99;i>=0;i-=3){
  const r=348-79*(i/100)**2;
  oval(0,i,r,r,grad(-350,0,350,0,'#071d43','#235296','#4d7cae','#264571','#0b1c3d'))
 }
 oval(0,2,350,350,hi,blue,6);
 oval(0,-1,346,346,'#f5f6e8','#9fcae5',3);
 oval(0,-1,339,339,blue);
 for(let a=0;a<68;a++){
  ctx.save();ctx.rotate(TAU*a/68);
  for(let j=0;j<4;j++)arc(0,-317,5+j*4,Math.PI*1.056,Math.PI*1.944,'#e4f1ef',1.8);
  ctx.restore()
 }
 oval(0,0,316,316,'#f8f9ef');oval(0,0,310,310,null,sky,3);
 const inn=radial(22,65,370,'#fff9e9','#fffbea','#edf2e8','#bdccd2','#8594a9');
 oval(0,0,305,305,inn,blue,2);
 ctx.save();ctx.beginPath();ctx.arc(0,0,304,0,TAU);ctx.clip();
 oval(0,0,305,305,grad(0,-305,0,305,'#10275240','#41609411','#f9f7de0a','#fffdf238'));
 for(let a=0;a<15;a++){
  ctx.save();ctx.rotate(TAU*(a+.25)/15);ctx.translate(0,-275);
  const blue2=a%2?'#245884':'#274e87';
  curve([-57,-1,-23,29,24,-19,59,-1],blue2,2.5);
  for(let i=0;i<3;i++){
   const q=i*10-44;brushLeaf(q,8,20-i*2,-1.12+i*.1,blue2);
   brushLeaf(-q,-2,16+i*2,2.26-i*.1,sky)
  }
  flower(0,-1,15,blue2,'#e3f1ea',a);
  for(let s of [-1,1]){oval(s*15,-17,3,3,blue2);oval(s*23,-18,2,2,sky);oval(s*13,18,2,2,blue2)}
  ctx.restore()
 }
 for(let a=0;a<11000;a++){
  let x=rng()*612-306,y=rng()*612-306;oval(x,y,rng()*.8,rng()*.82,a%3?'#3446650e':'#e5ebf657')
 }
 for(let r of [244,249,188,184])oval(0,0,r,r,null,r>230?'#16478590':'#3362a337',r===249?3:1.5);
 for(let k=0;k<34;k++){
  ctx.save();ctx.rotate(TAU*k/34);
  oval(0,-235,1.7,1.7,'#295d9f7f');ctx.restore()
 }
 for(let a=0;a<23;a++){
  let r=206+rng()*35,phi=rng()*TAU,x=Math.cos(phi)*r,y=Math.sin(phi)*r,s=1+rng()*3.2;
  oval(x,y+1,s,s*1.1,'#618ca443');oval(x-.6,y-.5,s*.63,s*.65,'#ffffffb0')
 }
 ctx.restore();
 arc(0,0,342,3.57,4.8,'#ffffffc2',5);
 arc(0,0,342,4.84,5.24,'#ffffff99',3);arc(0,0,341,.22,1.52,'#c0d0d8a3',4);
 arc(0,0,302,3.24,4.11,'#ffffff88',3);arc(0,0,296,3.47,3.88,'#ffffff6e',5);
 ctx.restore()
}
function paintTable(ware){
 ctx.setTransform(DPR,0,0,DPR,0,0);ctx.lineCap='round';ctx.lineJoin='round';table();
 ctx.save();ctx.translate(CX,CY);ctx.scale(S,S);
 cloth(-398,111,.46,'#8d261a',1);cloth(545,-453,-.39,'#12324e',-1);
 if(!compact){
  springOnions(-628,236,93);
  chopsticks(537,248,-.92);
  ctx.save();ctx.translate(-640,-399);noren();ctx.restore()
 }
 paintVessel(bowls[ware]);ctx.restore()
}
const ink='#3e231e',gold='#f7ad32',verm='#ca3821',cream='#fff2ce';
function portrait(i,state='idle'){
 const target=document.getElementById('mascot'+i);ctx=target.getContext('2d');ctx.setTransform(2,0,0,2,0,0);ctx.clearRect(0,0,210,170);
 ctx.translate(105,91);ctx.lineJoin=ctx.lineCap='round';
 shadow(1,52,101,40,.63);
 const happy=state==='win',sad=state==='lose',acting=state==='roll';
 if(i===0){
  ctx.save();ctx.rotate(-.05);
  for(let s of [-1,1]){
   shape([s*45,-19,s*104,-33,s*95,-16,s*102,-4,s*52,1],verm,ink,3)
  }
  rect(-62,17,124,65,'#be2c20',31,ink,4);
  shape([-34,41,-20,40,12,76,0,80],cream,ink,2);
  shape([33,39,20,38,-16,79,0,79],cream,ink,2);
  rect(-72,-51,144,102,grad(0,-35,0,51,'#fffce8','#fff9df','#f4d79c'),20,ink,4.4);
  rect(-71,-51,142,35,'#fffdf2',20,ink,3);
  rect(-69,-44,137,16,'#fffdf4',12);
  const r=seed(462);
  for(let j=0;j<143;j++)oval(-65+r()*130,-40+r()*80,.4+r()*1.5,.8,'#b9924e44');
  rect(-74,-30,148,21,grad(-74,0,74,0,'#bb231c','#fb5232','#c9261b'),7,ink,3);
  rect(-68,-26,135,2,'#ffaf68');
  oval(0,-19,17,17,cream,ink,3);oval(0,-19,10,10,verm);
  for(let j=0;j<12;j++)oval(-15+r()*26,-50-r()*8,6.2,4,gold,'#c96b22',1.4);
  for(let j=0;j<7;j++)oval(22-7*j,-57-r()*9,8,5.9,'#bbd764','#3d782e',3.7,r()-.5);
  ctx.restore()
 }else{
  rect(-62,16,124,64,'#255790',28,ink,4);
  for(let s of [-1,1]){
   ctx.save();ctx.scale(s,1);
   ctx.beginPath();ctx.moveTo(28,-38);ctx.quadraticCurveTo(73,-91,70,-57);ctx.lineTo(69,-10);finish(cream,ink,4);
   shape([40,-38,63,-61,63,-20],'#f48968');ctx.restore()
  }
  rect(-73,-45,146,103,grad(0,-43,0,58,'#fff9e1','#fff5d0','#ebc585'),44,ink,4);
  for(let s of [-1,1]){
   ctx.save();ctx.scale(s,1);
   curve([13,-44,29,-38,29,-18,61,-36],null,0,s===1?'#3e3841':'#e47b2a');
   for(let j=0;j<3;j++)curve([52,16+j*6,69,14+j*7,82,11+j*11],ink,2.6);
   ctx.restore()
  }
  rect(-52,47,104,12,verm,5,ink,3);oval(0,61,14,14,gold,ink,3);rect(-13,56,26,4,'#ffe578',1.6,ink,2);
  oval(0,65,3,3,ink);rect(-1.5,66,3,7,ink)
 }
 for(let s of [-1,1]){
  ctx.save();ctx.scale(s,1);ctx.translate(31,i?5:14);
  oval(13,14,11,6,'#ef796288');
  if(happy)curve([-9,3,0,-14,9,3],ink,4.7);
  else if(sad)curve([-8,-1,0,5,8,-2],ink,4);
  else{oval(0,0,5.8,8.6,ink);oval(-1.2,-3.3,2.1,2.6,'#fff');if(!i)curve([-10,-11,0,-13,5,-17],ink,3)}
  if(sad)oval(6,9,3.6,6,'#84ceed','#32628d',1.4);
  ctx.restore()
 }
 if(i){oval(0,14,5.3,3.6,'#bd5340',ink,1.4);curve([-13,20,-5,28,0,17],ink,2.7);curve([0,17,5,28,13,20],ink,2.7)}
 else if(!happy&&!acting)curve([-10,27,0,sad?18:34,10,27],ink,3);
 if(happy||acting){oval(0,i?32:28,9,8,ink);oval(0,i?35:31,5.5,4,'#f17d61')}
 for(let s of [-1,1]){
  ctx.save();ctx.translate(52*s,65-(acting||happy?16:0));ctx.rotate(s*.2);
  oval(0,0,20,15,'#fff2cf',ink,3.5);
  if(i)for(let t of [-5,5])curve([t,12,t-2,6,t,4],ink,1.9);
  ctx.restore()
 }
 if(happy||acting){
  for(let s of [-1,1]){ctx.save();ctx.translate(85*s,-50);shape([0,-13,4,-3,13,0,4,3,0,13,-4,3,-13,0,-4,-3],gold,'#fff3c5',2);ctx.restore()}
 }
 ctx=board.getContext('2d')
}
const pipGrid=[null,[[0,0]],[[-1,1],[1,-1]],[[-1,1],[0,0],[1,-1]],[[-1,-1],[-1,1],[1,-1],[1,1]],[[-1,-1],[-1,1],[0,0],[1,-1],[1,1]],[[-1,-1],[-1,0],[-1,1],[1,-1],[1,0],[1,1]]];
const grain=(()=>{let r=seed(5231);return Array.from({length:158},()=>[r()*.91-.455,r()*.91-.455,.28+r()*.97,r()])})();
const size=100;
function project(a){return [size*a[0],48-size*(sY*a[1]+sZ*a[2])]}
function faceDie(d,id){
 const n=normals[id],normal=rot(d.q,n),depth=dot(normal,cam);
 if(depth<-.0008)return;
 const ax=id===1||id===6?XYZ[0]:id===2||id===5?XYZ[0]:XYZ[1],ay=cross(n,ax);
 const half=mul(n,.5),origin=d.p,m=d.mesh;
 function pos(u,v){
  const p=add(half,add(mul(ax,u),mul(ay,v)));
  const a=m.active>0?m.node(p):p;
  return project(add(origin,rot(d.q,a)))
 }
 let tone=clamp(dot(normal,[-.42,.03,.83])*.38+.64,.32,1);
 function tint(l){return tintFor(d,tone,l)}
 const points=[];
 for(const [a,b,c,f] of [[-1,-1,1,0],[1,-1,0,1],[1,1,-1,0],[-1,1,0,-1]]){
  for(let j of [.048,.235,.5,.765,.952])points.push(pos(a*.475+c*j*.95,b*.475+f*j*.95))
 }
 const mid=pos(0,0),scale=Math.abs(depth);
 ctx.beginPath();
 for(let k=0;k<points.length;k++){
  let a=points[k],b=points[(k+1)%points.length];
  if(!k)ctx.moveTo(...a);
  ctx.quadraticCurveTo(a[0],a[1],(a[0]+b[0])/2,(a[1]+b[1])/2)
 }
 ctx.closePath();
 const fill=grad(mid[0]-32,mid[1]-40,mid[0]+31,mid[1]+46,tint(7),tint(1),tint(-8));
 finish(fill,tint(-4),6.8);ctx.save();ctx.clip();
 finishTexture(d,id,pos,mid,scale,tone,tint);
 ctx.restore();
 if(scale>.08){
  const bright=d.mat.key==='konjac'||d.mat.key==='steel';
  for(const [u,v] of pipGrid[id]){
   const du=u*.261,dv=v*.261,o=pos(du,dv),x=pos(du+.022,dv),y=pos(du,dv+.022);
   ctx.save();ctx.transform((x[0]-o[0])/2.2,(x[1]-o[1])/2.2,(y[0]-o[0])/2.2,(y[1]-o[1])/2.2,o[0],o[1]);
   const r=id===1?13.6:8.25;
   oval(0,-.79,r+1,r+1,'#fffff1b0');
   oval(0,.34,r+.71,r+.71,bright?'#28202f':d.mat.key==='silk'?'#a28357':'#fff9dc');
   oval(0,0,r,r,id===1?grad(0,-r,0,r,'#f4532b','#cf2619','#871716'):bright?grad(0,-r,0,r,'#ffffff','#fff9dc','#fff0c0'):grad(0,-r,0,r,'#423832','#241d1b','#100e10'));
   oval(1,-r*.62,r*.42,r*.096,'#ffffff48');ctx.restore()
  }
 }
}
function renderDice(list,ware){
 ctx=stage.getContext('2d');ctx.setTransform(DPR,0,0,DPR,0,0);ctx.lineJoin='round';ctx.lineCap='round';ctx.clearRect(0,0,width,height);ctx.save();ctx.translate(CX,CY);ctx.scale(S,S);placeInBowl(list,bowls[ware]);
 ctx.restore();ctx=board.getContext('2d')
}
function placeInBowl(list,surface){
 const scale=3.12/surface.rimR;ctx.save();ctx.translate(0,clamp(48*(surface.rimH/1.34-1),-30,12));ctx.scale(scale,scale);
 for(const d of list){
  if(d.out)continue;
  const t=Math.max(0,d.p[2]-.5),[x,y]=project([d.p[0],d.p[1],bowlFloor(surface,d.p[0],d.p[1])]);
  shadow(x+11+t*3,y+7,88+t*6,69+t*8,.45/(1+t*1.7));shadow(x+3,y+2,72,56,.54/(1+9*t))
 }
 const sorted=list.slice().sort((a,b)=>dot(a.p,cam)-dot(b.p,cam));
 for(const d of sorted){
  ctx.save();
  if(d.out){ctx.globalAlpha*=clamp((surface.rimR+1.4-profile(surface,d.p[0],d.p[1])[0])/.75,0,1)}
  const ids=[1,2,3,4,5,6].sort((a,b)=>dot(rot(d.q,normals[a]),cam)-dot(rot(d.q,normals[b]),cam));
  for(const id of ids)faceDie(d,id);
  ctx.restore()
 }
 ctx.restore()
}
