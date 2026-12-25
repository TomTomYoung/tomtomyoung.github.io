'use strict';
const canvas=document.querySelector('canvas'),c=canvas.getContext('2d',{alpha:false});
const team=[['#ff503c','#ec2036','#81132e','#ffdcd5'],['#40caff','#1365ef','#1a288c','#c5f6ff']];
let w,h,sc,off,dpi,short,portrait,clock=0,t0=0,layer,flash=0,rumble=0,frameNo=0,thin=false;
const sparks=[],pressure=[0,0];
function resize(){
 w=innerWidth;h=innerHeight;portrait=w/h<1.04;short=h<480&&!portrait;
 sc=Math.min(w/1280,h/720);
 if(portrait)sc=Math.min(w/1150,h/875);
 off=portrait?.464*h-sc*399:(h-sc*720)/2;
 dpi=Math.min(devicePixelRatio||1,Math.max(1,1920/w),2.75);
 canvas.width=w*dpi;canvas.height=h*dpi;
 const r=document.documentElement;r.style.setProperty('--u',sc+'px');r.style.setProperty('--off',off+'px');
 r.classList.toggle('tall',portrait);r.classList.toggle('short',short);
 layer=null
}
function path(fill,points,line,weight=1){
 c.beginPath();for(let j=0;j<points.length;j+=2)c.lineTo(points[j],points[j+1]);
 if(fill){c.closePath();c.fillStyle=fill;c.fill()}
 if(line){c.strokeStyle=line;c.lineWidth=weight;c.stroke()}
}
function oval(fill,x,y,a,b=a,line,n=1){
 c.beginPath();c.ellipse(x,y,a,b,0,0,Math.PI*2);if(fill){c.fillStyle=fill;c.fill()}
 if(line){c.strokeStyle=line;c.lineWidth=n;c.stroke()}
}
function rect(fill,x,y,a,b,r=0,line,n=1){
 c.fillStyle=fill;c.beginPath();c.roundRect(x,y,a,b,r);c.fill();if(line){c.strokeStyle=line;c.lineWidth=n;c.stroke()}
}
function grad(x,y,u,v,...arr){
 const g=c.createLinearGradient(x,y,u,v);arr.forEach((a,i)=>g.addColorStop(i/(arr.length-1),a));return g
}
function glow(x,y,r,rgb,alpha=1){
 let g=c.createRadialGradient(x,y,0,x,y,r);
 g.addColorStop(0,'rgba('+rgb+','+alpha+')');g.addColorStop(1,'rgba('+rgb+',0)');
 oval(g,x,y,r)
}
function type(text,x,y,sz,col,border,thick=4,italic=false){
 c.save();c.textAlign='center';c.textBaseline='middle';c.font='900 '+sz+'px "Arial Black","Arial","Noto Sans CJK JP",sans-serif';c.translate(x,y);
 if(italic)c.transform(1,0,-.18,1,0,0);
 if(border){c.strokeStyle=border;c.lineWidth=thick;c.strokeText(text,0,0)}
 c.fillStyle=col;c.fillText(text,0,0);c.restore()
}
function star(x,y,r,color){
 const pts=[];for(let j=0;j<10;j++){let a=j*.62832,d=j%2?r*.45:r;pts.push(x+d*Math.sin(a),y-d*Math.cos(a))}
 path(color,pts)
}
function stadium(){
 const ex=Math.max(710,w/sc/2+3),top=-off/sc,btm=(h-off)/sc;
 rect(grad(0,top,0,btm,'#070921','#211842','#131b3b','#070e23','#040818'),-ex,top,2*ex,btm-top+2);
 let seed=2348;function rnd(){seed=(seed*16807)%2147483647;return seed/2147483647}
 for(let i=0;i<260;i++){
  let x=ex*(rnd()*2-1),y=top+rnd()*(359-top);oval('rgba(173,206,255,'+(rnd()*.42)+')',x,y,rnd()*1.5);
 }
 for(let side of [-1,1]){
  c.save();c.scale(side,1);let rgb=side<0?'241,33,85':'29,103,255';
  glow(510,262,570,rgb,.57);glow(390,140,290,'94,85,225',.46);
  for(let i=0;i<3;i++){
   path(null,[0,259+i*7,355,215+i*7,ex,131+i*7],i===0?'#131933':'#525a85',i?3:14);
  }
  for(let x=15;x<ex;x+=30){
   const y=x<355?259-.124*x:215-(x-355)*84/(ex-355);
   rect(side<0?'#ff6179':'#60bfff',x,y-3,18,5,2);
  }
  for(let r=0;r<6;r++){
   for(let x=(r%2)*16;x<ex;x+=26+r*3){
    const y=302+r*34-.126*x+rnd()*13;
    const a=11+r*1.45,b=11+r*1.35;
    c.save();c.translate(x,y);c.rotate(rnd()*.26-.13);
    const tone=(rnd()>.56?'#73799e':rnd()>.18?'#40436e':'#8687a1');
    rect('#101332',-a-4,-b-4,2*a+8,2*b+18,7);
    rect(tone,-a,-b,2*a,2*b,5);rect('#c2cffc64',-a,-b,a*2,5,5);
    for(let z of [-1,1])oval('#0d1132',a*z*.4,2,1.7,3.4);
    if(rnd()>.32)rect(side<0?'#bb3655':'#245fc3',-a-2,-b+3,a*2+4,4);
    if(rnd()>.55){c.rotate(rnd()-.5);rect(side<0?'#ff5e7c':'#60e7ff',a-4,-b-23,4,21,2)}
    c.restore()
   }
  }
  rect(grad(0,146,0,413,'#15133340','#0f0f3555','#101331aa'),0,170,ex,330);
  c.restore();
 }
 for(const side of [-1,1]){
  c.save();c.scale(side,1);
  for(let k=0;k<2;k++){
   c.save();c.translate(473+156*k,98+86*k);c.rotate(.29);
   for(const s of [-1,1])path(null,[s*76,-31,s*83,-500],'#252942',13);
   rect('#0c1028',-95,-34,190,72,8,'#576194',3);
   for(let i=0;i<7;i++)for(let j=0;j<2;j++){
    let x=i*25-75,y=j*29-12;glow(x,y,45,'142,170,255',.61);oval('#eefaff',x,y,9);oval('#fff',x,y,6)
   }
   c.restore();
  }
  c.restore()
 }
 if(top<-86)glow(0,-72,470,'59,54,143',.55);
 rect(grad(0,560,0,880,'#202858','#0c122c','#060919'),-ex,566,2*ex,btm-566+30);
 for(const d of [-1,1]){
  c.save();c.scale(d,1);
  for(let i=0;i<4;i++)path('rgba(93,111,181,'+(.04+i*.018)+')',[300+i*89,574,355+i*89,574,ex,btm-90-i*70,ex,btm-i*70]);
  c.restore()
 }
}
function backdrop(){
 if(!layer){
  stadium();layer=document.createElement('canvas');layer.width=canvas.width;layer.height=canvas.height;layer.getContext('2d').drawImage(canvas,0,0)
 }else{c.save();c.resetTransform();c.drawImage(layer,0,0);c.restore()}
 c.save();c.globalCompositeOperation='lighter';
 for(let s of [-1,1]){
  c.save();c.scale(s,1);
  for(let j=0;j<3;j++){
   const x=420+64*j,u=x-380+203*Math.sin(clock*(.37+j*.08)+j*3.83+s);
   path(grad(x,126,u,464,'#9bdbff46','#7294ee12','#788cdd00'),[x-14,122,x+10,125,u+117,495,u-70,495]);
   glow(x,113,82,'146,188,255',.38);
  }
  c.restore();
 }
 for(let i=0;i<5;i++){
  let n=clock*1.06+.412*i,a=Math.pow(1-n%1,6),x=Math.sin(Math.floor(n)*221.82+39*i)*660,y=325-70*Math.abs(x/660)+38*Math.cos(i*6.62+n*.4);
  if(a<.02)continue;c.save();c.globalAlpha=a;glow(x,y,53,'235,246,255');rect('#fff',x-18,y-1,36,2);rect('#fff',x-1,y-14,2,28);c.restore()
 }
 c.restore()
}
function ring(){
 const wide=Math.max(w/sc*.5+2,680);
 path(grad(0,404,0,592,'#658ccc','#b3d5fd','#d7eeff','#89b2e2'),[-536,402,536,402,817,594,-817,594],'#91c4ff',6);
 for(let i of [-1,1]){
  path(i<0?'#bb2735':'#205cbd',[i*531,402,i*567,402,i*814,594,i*742,594]);
  path('#eef5ff',[i*522,402,i*529,402,i*732,594,i*718,594])
 }
 c.save();c.translate(0,501);c.scale(1,.32);
 oval(null,0,0,191,191,'#507dcf55',9);oval(null,0,0,207,207,'#507dcf55',3);
 for(let j=0;j<3;j++)star((j-1)*74,-82,j===1?33:23,'#436ab958');
 type('TPW',0,21,127,'#557dcc61',null,0,true);
 for(let j=0;j<2;j++)rect('#4468b743',-106,80+j*16,212,9);c.restore();
 rect('#0a1029',-wide,589,2*wide,12);rect('#476292',-wide,602,2*wide,3);
 for(let s of [-1,1]){
  c.save();c.scale(s,1);
  const pal=team[s>0?1:0];
  rect(grad(523,0,573,0,'#0b102c','#7283ac','#394166','#15172b'),524,189,53,223,7,'#101028',3);
  oval('#707ba0',550,191,26,7);
  for(let j=0;j<3;j++){
   const y=243+j*68;
   if(s===-1){
    let sag=9+pressure[0]+pressure[1];
    for(let k=0;k<3;k++){
     c.beginPath();c.moveTo(-531,y+2-k*2);c.quadraticCurveTo(0,y+sag+2-k*2,531,y+2-k*2);
     c.strokeStyle=[['#4a0c26','#df2c4b','#ff848e'],['#4e5679','#d6e0f7','#fcfdff'],['#11194a','#2e65e3','#80d7ff']][j][k];c.lineWidth=[14,9,2][k];c.stroke()
    }
   }
   const t=pressure[s===1?1:0];
   for(let k=0;k<3;k++){
    c.beginPath();c.moveTo(550,y+2-k*2);c.quadraticCurveTo(575+t*2,y+40-k*2,790,324+100*j-k*2);
    c.strokeStyle=[pal[2],pal[1],pal[3]][k];c.lineWidth=[15,10,3][k];c.stroke();
   }
   rect(grad(479,0,562,0,pal[2],pal[1],pal[0],pal[2]),480,y-27,86,55,12,'#0d1236',3);
   rect('#ffffff5f',491,y-22,53,3,2);star(523,y,13,'#f4f8ffdb');
  }
  c.restore()
 }
}
function glove(x,y,pal,side,angle){
 c.save();c.translate(x,y);c.rotate(angle);c.scale(side,1);
 const ink='#141125';
 rect('#f9f6eb',-1.12,.02,1.81,1.13,.29,ink,.15);
 path(null,[-1.04,.68,.64,.69],'#a5a6ab',.08);
 rect(grad(0,-1.56,.15,.89,pal[0],pal[1],pal[2]),-1.24,-1.51,2.41,2.04,.74,ink,.16);
 oval('#ffffff62',-.45,-1.09,.46,.14);
 oval(pal[1],.86,-.19,.54,.65,ink,.12);
 c.restore()
}
function mask(p,m,teamColor,t){
 const block=['silk','cotton','konjac'].includes(p.type),q=m.point;
 let x=0,y=.15,f=1,angle=0;
 if(block){
  const a=q(4,0,0),b=q(4,0,4),l=q(1,0,2),r=q(7,0,2);
  x=.47*a[0]+.53*b[0];y=.47*a[1]+.53*b[1];f=limit((a[1]-b[1])/3.55,.67,1.13);angle=Math.atan2(r[1]-l[1],r[0]-l[0]);
 }else if(p.type==='pudding'){x=q(4,0,2)[0];y=q(4,0,3)[1]-.15}
 else if(p.type==='slime'){x=q(4,0,2)[0];y=q(4,0,2)[1]-.58}
 else if(p.type==='egg'){[x,y]=m.yolkPos();f=.68}
 else if(p.type==='agar'){y=-.16;f=.82}
 c.save();c.translate(x,y);c.rotate(angle);c.scale(p.type==='egg'?.6:block?.99:.84,f);
 const hurt=['down','pinned','stun','thrown'].includes(p.state),ink='#190f25';
 const fill=grad(0,-1.51,0,1.15,teamColor[0],teamColor[1],teamColor[2]);
 path(fill,[-4.71,-1.89,-1.64,-1.18,0,-.71,1.64,-1.18,4.71,-1.89,4.48,-.89,4.22,.09,3.37,.74,1.79,.76,0,.13,-1.79,.76,-3.37,.74,-4.22,.09,-4.48,-.89],ink,.113);
 for(let d of [-1,1]){
  c.save();c.scale(d,1);path('#ffcf36',[.18,-.63,1.29,-1.03,4.54,-1.73,3.43,-1.03,3.81,-.97,1.63,-.62]);
  c.rotate(-.176);oval('#fff9e8',2.15,.199,1.3,.62,ink,.083);
  if(hurt)path(null,[2.47,-.18,1.78,.17,2.47,.5],ink,.21);
  else if(p.guard||Math.sin(t*2.35+p.i)>.997)path(null,[1.51,.26,2.77,.26],ink,.22);
  else {oval(ink,2.04+d*.31,.2,.34,.51);oval('white',2.12+d*.31,.018,.108)}
  c.restore()
 }
 star(0,-.71,.46,'#fff7b1');
 if(hurt||p.state==='attack'){oval(ink,0,1.01,.57,.44);oval('#ff7575',0,1.19,.34,.16)}
 else path(null,[-.56,.98,-.26,1.11,.17,1.09,.61,.81],ink,.177);
 c.restore()
}
function fighter(p,m,home){
 let x=p.x,y=home?402:422,t=clock+p.i*2.7,pal=team[p.i],s=home?21.3:17.75;
 const {state:st,dir,age}=p,dizzy=st==='down'||st==='pinned',dash=st==='whip'||st==='bounce'||p.run>0;
 const motion=Math.min(1,Math.abs(p.v)/218),walk=Math.sin(t*20)*motion,breath=Math.sin(t*3.7)*.14;
 let lean=dizzy||st==='thrown'?0:home?.052:limit(p.v*dir*.00031,-.17,.17);
 let lift=home?breath*s:Math.abs(walk)*6;
 if(dash||st==='attack'&&p.skill==='ラリアット'){
  for(let j=0;j<7;j++){
   const d=68+j*9,y1=y-p.h-67+j*19;
   path(pal[j%2]+'85',[x-dir*d,y1,x-dir*(233+61*Math.sin(t*12+j)),y1+2,x-dir*d,y1+7])
  }
 }
 const pressed=st==='pinned',cover=st==='cover',blend=limit(p.age/.22,0,1);
 c.save();c.translate(x,y-p.h-lift+(pressed?12*blend:0));
 if(pressed)c.scale(1+.14*blend,1-.46*blend);
 if(cover)c.scale(1+.07*blend,1-.26*blend);
 c.rotate(cover?dir*.23*blend:p.rot+dir*lean);c.scale(s*dir,s*(p.guard?.85:1));
 if(game.hold?.kind==='special'&&st==='finisher'){
  c.save();c.globalCompositeOperation='lighter';glow(0,-.65,10,'255,184,15',.43);c.restore()
 }
 if(st!=='broken'){
  for(let z of [-1,1]){
   c.save();c.translate(z*3.12+z*walk*.31,p.type==='egg'?2.5:3.02);c.rotate(-.08-z*walk*.31);
   rect(pal[2],-1,-.64,1.69,1.51,.32,'#17132b',.11);
   rect(grad(0,.03,0,1.54,pal[0],pal[1],pal[2]),-1,.06,2.53,1.35,.51,'#17132b',.14);
   rect('#fff9e8',-1.06,1.08,2.65,.43,.2,'#17132b',.115);
   rect('#fff5e7',-.47,.34,.91,.19,.1);c.restore()
  }
 }
 const rs=thin?14:Math.min(24,Math.max(11,sc*dpi*s));
 c.drawImage(m.image(rs,clock,thin&&frameNo%2!==p.i?Infinity:.029),-11,-13,22,21);
 if(st!=='broken'){
  mask(p,m,pal,t);
  const strike=st==='attack'?Math.sin(Math.PI*Math.min(1,age/.31)):0;
  const near=['clinch','whiff','lift'].includes(st),def=p.guard;
  for(let d of [-1,1]){
   const reach=d===1?strike*(p.skill==='ラリアット'?5.8:4.15):0;
   const gy=(cover?2.13:p.type==='egg'?1.61:.32)+.27*Math.sin(5*t+d*2)-(def?.69:0)-reach*.15;
   const gx=(near?5.9+d*.96:def?2+d*1.54:d>0?5.87:-4.16)+reach;
   if(reach>0||near)path(null,[near?4.23:d*4.61,.68,gx,gy],'#f6efd8',1.15);
   glove(gx,gy,pal,-d,d*.26+reach*.21+(near?.92:0))
  }
 }
 c.restore();
 if(st==='down')for(let j=0;j<3;j++)star(x+Math.sin(t*5+j*2.09)*66,y-111-11*Math.cos(t*5+j*2.09),12,'#ffd533');
 if(!home&&!['held','clinch','cover','pinned','lift','thrown','broken'].includes(st)){
  const z=portrait?1.52:1,ty=Math.max(104,y-165-p.h);
  c.save();c.translate(x,ty);c.scale(z,z);let text=p.guard?'守':p.i?(duo?'2P':'CPU'):'1P';
  rect(pal[1],-31,-20,62,27,5,'white',2);path(pal[1],[-8,6,0,15,8,6]);type(text,0,-5,19,'white');c.restore()
 }
}
function burst(x,y,n,color){
 for(let j=0;j<n;j++){
  let a=j*2.4,d=110+Math.random()*532;
  sparks.push({x,y,vx:Math.cos(a)*d,vy:Math.sin(a)*d-141,life:.34+Math.random()*.28,color:j%2?color:'#fffadc'})
 }
}
function paint(dt){
 frameNo++;clock+=dt;const home=scene==='select';
 c.setTransform(sc*dpi,0,0,sc*dpi,w*dpi/2,off*dpi);c.lineCap='round';c.lineJoin='round';
 backdrop();c.save();
 if(rumble>0)c.translate(Math.sin(clock*110)*rumble,Math.cos(clock*89)*rumble*.62);
 ring();
 if(game.hold?.kind==='special'){
   c.save();c.translate(0,341);c.globalAlpha=.8;
   for(let j=0;j<60;j++){
    c.rotate(Math.PI/30);let radius=317+108*Math.sin(j*196+clock*26);
    path(j%2?'#ffe772b0':'#fff6cd9c',[radius,0,903,-7,902,7])
   }c.restore()
 }
 const order=[...game.p].sort((a,b)=>a.h-b.h||(a.state==='down'?-1:1));
 for(let p of order){
  let r=home?166:141;if(p.state==='cover')continue;oval('#19285539',p.x,home?487:495,r,28);oval('#151c4344',p.x,home?488:496,r*.79,19)
 }
 for(let p of order)fighter(p,models[p.i],home);
 if(home){
  c.save();c.translate(0,397);c.rotate(-.113);
  for(const d of [-1,1]){c.save();c.scale(d,1);
   path('#ffcf29',[23,-14,131,-39,73,-13,111,-10,42,7]);c.restore()}
  type('VS',0,6,97,'#ee2536','#180e26',14,true);
  type('VS',0,0,97,grad(0,-42,0,35,'#fffbdc','#ffe83b','#f77a0c'),'#211229',9,true);
  c.restore()
 }
 for(let i=sparks.length-1;i>=0;i--){
  let b=sparks[i];b.x+=b.vx*dt;b.y+=b.vy*dt;b.vy+=718*dt;b.life-=dt;
  if(b.life<=0){sparks.splice(i,1);continue}
  c.save();c.globalAlpha=Math.min(1,b.life*3.6);
  path(null,[b.x,b.y,b.x-b.vx*.064,b.y-b.vy*.064],b.color,b.life*13);c.restore()
 }
 c.restore();if(flash>0)rect('rgba(255,250,209,'+flash+')',-700,0,1400,690);
 rumble=Math.max(0,rumble-dt*43);flash=Math.max(0,flash-dt*2.2);
 pressure[0]*=Math.exp(-dt*10);pressure[1]*=Math.exp(-dt*10)
}
