const $=id=>document.getElementById(id);
const art=$('stage'),pen=art.getContext('2d');
const teams=[['#d52c19','#ff5537','#97170c'],['#1356b8','#388ffc','#0d3181']];
const tau=Math.PI*2;
let cssW,cssH,dpr,dish,cx,cy,t=0,particles=[],quiver=0,low=false,drawTurn=0;
const small=()=>innerWidth<=innerHeight;
function resize(){
 cssW=innerWidth;cssH=innerHeight;dpr=Math.min(devicePixelRatio||1,2,Math.max(1,Math.sqrt(2100000/(cssW*cssH))));
 const portrait=small(),short=cssH<=445&&!portrait;
 const home=mode==='home';
 dish=Math.min(cssW*(home?.955:.859),cssH*(home?1.035:1.05));
 cx=cssW/2;cy=cssH*(home?.515:.491);
 if(portrait){
   dish=Math.min(cssW*(home?.987:.864),cssH*(home?1.005:.895));
   cy=cssH*(home?(cssW/cssH>.78?.501:.485):duo?.451:.49);
 }else if(short){
   dish=cssH*(home?.94:1.018);cy=cssH*(home?.49:.495);
 }
 // The image plane must cover very wide desktops and tall phones alike.
 const w=dish*3.30435,h=dish*2.26087;
 const screen=$('screen');
 for(let [k,v] of Object.entries({dish,x:cx,y:cy}))screen.style.setProperty('--'+k,v+'px');
 screen.style.background='url("'+$('table').src+'") center/cover no-repeat';
 if(w<cssW||h<2*Math.max(cy,cssH-cy)){
    $('table').style.maskImage='radial-gradient(ellipse,#000 55%,transparent 70%)';
 }else $('table').style.maskImage='';
 art.width=Math.round(cssW*dpr);art.height=Math.round(cssH*dpr);
}
function line(c,w,pts,loop=false,fill=false){
 pen.beginPath();
 pts.forEach(([x,y],i)=>i?pen.lineTo(x,y):pen.moveTo(x,y));
 if(loop)pen.closePath();
 if(fill){pen.fillStyle=fill;pen.fill()}
 if(w){pen.lineWidth=w;pen.strokeStyle=c;pen.stroke()}
}
function oval(c,x,y,rx,ry,a=0){pen.beginPath();pen.ellipse(x,y,rx,ry,a,0,tau);pen.fillStyle=c;pen.fill()}
function curve(c,w,x,y,a,b,u,v){
 pen.beginPath();pen.moveTo(x,y);pen.quadraticCurveTo(a,b,u,v);pen.strokeStyle=c;pen.lineWidth=w;pen.stroke();
}
function glint(x,y,r,col='#ffcd2e'){
 pen.save();pen.translate(x,y);pen.rotate(.17);
 line('#fff7d7',3,[[0,-r],[.23*r,-r*.23],[.83*r,0],[.2*r,.22*r],[0,r],[-.22*r,.19*r],[-.8*r,0],[-.22*r,-.23*r]],true,col);
 pen.restore();
}
function label(text,x,y,size,ink,border,thickness=5){
 pen.fillStyle=ink;pen.strokeStyle=border;pen.lineWidth=thickness;
 pen.textAlign='center';pen.textBaseline='middle';pen.font='900 '+size+'px "Yu Gothic","Noto Sans CJK JP",sans-serif';
 pen.strokeText(text,x,y);pen.fillText(text,x,y);
}
function versus(){
 pen.save();pen.translate(0,-46+Math.sin(t*3)*3);pen.rotate(-.12);
 for(let j=0;j<2;j++){
   const sign=j?1:-1;
   for(let i=0;i<3;i++){
     let dx=sign*(36-i*22),dy=-67+11*i;
     pen.save();pen.translate(dx,dy);pen.rotate(sign*(.84-.32*i));
     line('#fff8d5',3,[[0,0],[-6,-31+3*i],[5,-35+3*i]],true,'#ffaa16');pen.restore();
   }
 }
 pen.transform(1,0,-.16,1,0,0);
 pen.textAlign='center';pen.textBaseline='middle';pen.font='1000 81px Arial, sans-serif';
 pen.lineJoin='round';
 const g=pen.createLinearGradient(0,-31,0,26);
 g.addColorStop(0,'#fffad7');g.addColorStop(.35,'#ffed79');g.addColorStop(1,'#ff9910');
 for(const [y,c,w] of [[6,'#fff8d6',21],[6,'#142341',14],[0,'#142341',12],[0,'#f8ad22',2]]){
   pen.lineWidth=w;pen.strokeStyle=c;pen.strokeText('VS',0,y)
 }
 pen.fillStyle=g;pen.fillText('VS',0,0);
 pen.restore();
}
function shadow(p){
 const size=mode==='home'?1.24:1;
 pen.save();pen.translate(p.x+7+(p.z*.08),7+Math.min(40,p.z*.06));pen.scale(1,.44);
 pen.globalAlpha=cutTo(1-p.z/319,.16,1);
 const r=(p.radius+50)*size;
 const g=pen.createRadialGradient(1,1,3,0,0,r);
 g.addColorStop(0,'#321c13a5');g.addColorStop(.51,'#14203b8a');g.addColorStop(.80,'#30232c39');g.addColorStop(1,'#23345200');
 oval(g,0,0,r,r);
 pen.restore()
}
function tail(x,y,team,wave){
 pen.save();pen.translate(x,y);
 for(let j=0;j<2;j++){
   pen.save();pen.rotate(-.49+j*.68+.1*Math.sin(wave+1.7*j));
   pen.beginPath();pen.moveTo(.4,.15);pen.quadraticCurveTo(-1.22,-.78,-2.49,-.06);
   pen.lineTo(-2.18,-.72);pen.lineTo(-2.9,-1.05);pen.quadraticCurveTo(-1.3,-1.59,.18,-.39);pen.closePath();
   pen.fillStyle=team[j];pen.fill();pen.strokeStyle=team[2];pen.lineWidth=.066;pen.stroke();pen.restore();
 }
 oval(team[2],-.13,-.01,.52,.47);oval(team[0],-.17,-.13,.42,.41);
 pen.restore()
}
function band(p,team){
 const q=p.model.point;
 const upper=[],lower=[],shade=[];
 // Bind the coloured cloth to the front and left faces of the live solid.
 for(let j=7;j>=0;j--){
   const a=q(0,j,5),b=q(0,j,4);
   const x=a[0]-.03,y=a[1]+.22;
   shade.push([x,y]);if(j===0)upper.push([x,y-.06]);
 }
 for(let i=1;i<=8;i++){let [x,y]=q(i,0,5);upper.push([x+(i===8?.018:0),y+.14])}
 for(let i=0;i<=8;i++){let [x,y]=q(i,0,4);lower.push([x,y+.03])}
 const r=shade.map(([x,y],j)=>[x,q(0,7-j,4)[1]+.02]);
 line(team[2],.06,[...shade,...r.reverse()],true,team[2]);
 const grad=pen.createLinearGradient(0,upper[3][1],.1,lower[3][1]+.24);
 grad.addColorStop(0,team[1]);grad.addColorStop(.5,team[0]);grad.addColorStop(1,team[2]);
 line(team[2],.045,[...upper,...lower.slice().reverse()],true,grad);
 line('#ffffff65',.062,upper.map(([x,y])=>[x,y+.09]));
}
function face(p,dir){
 const block=['silk','cotton','konjac'].includes(p.type),q=p.model.point;
 let x=0,y=.15,h=1,angle=0;
 if(block){
   const a=q(4,0,0),b=q(4,0,4),l=q(1,0,2),r=q(7,0,2);
   x=.47*a[0]+.53*b[0];y=.47*a[1]+.53*b[1];
   h=cutTo((a[1]-b[1])/3.55,.67,1.14);angle=Math.atan2(r[1]-l[1],r[0]-l[0]);
 }else if(p.type==='pudding'){x=q(4,0,2)[0];y=q(4,0,3)[1]-.15}
 else if(p.type==='slime'){x=q(4,0,2)[0];y=q(4,0,2)[1]-.58}
 else if(p.type==='egg'){[x,y]=p.model.yolkPos();h=.66}
 else if(p.type==='agar'){y=-.16;h=.82}
 const ink='#281d24',red='#e2504b';
 pen.save();pen.translate(x,y);pen.rotate(angle);pen.scale(p.type==='egg'?.58:block?1:.92,h);
 const pain=p.stun>0||p.out;
 const closed=Math.sin(t*2.37+p.i*1.7)>.996||p.guard;
 const excited=p.dash>0||p.dives||p.victor;
 pen.lineCap='round';pen.lineJoin='round';
 const shift=dir*.45;
 if(!block||p.type==='konjac'){
   pen.shadowColor='#fffceaa1';pen.shadowBlur=1.2;pen.shadowOffsetY=1;
 }
 for(const sign of [-1,1]){
   let a=sign*2.09+shift;
   pen.save();pen.translate(a,0);pen.scale(sign,1);
   if(p.type!=='agar'){
     oval('#ff7c6980',.78,.49,.76,.31);oval('#ff6c5d4c',.78,.48,.53,.23);
     for(let i=0;i<3;i++)line('#ca544b96',.061,[[.43+i*.25,.39],[.35+i*.25,.57]]);
   }
   if(pain)line(ink,.24,[[.48,-.48],[-.37,-.04],[.54,.35]]);
   else if(p.victor)curve(ink,.26,-.45,.12,0,-.61,.46,.12);
   else{
     if(closed)line(ink,.22,[[-.42,.02],[.45,.05]]);
     else{
       oval(ink,0,-.004,.283,.477,-.04);
       oval('#fff9dc',-.065,-.176,.07,.088);
     }
     if(p.i===1||excited||p.wind||p.guard)line(ink,.21,[[-.46,-.54],[.45,-.92]]);
   }
   pen.restore();
 }
 pen.translate(shift,0);
 if(pain||excited){
   oval(ink,0,.43,pain?.36:.6,pain?.53:.52);
   oval('#ee7966',0,.63,pain?.21:.39,.18);
 }else if(p.wind||p.guard)line(ink,.2,[[-.51,.45],[.51,.45]]);
 else if(!p.i){
   curve(ink,.172,-.67,.22,-.3,.78,0,.27);curve(ink,.172,0,.27,.3,.78,.67,.22)
 }else curve(ink,.18,-.54,.53,0,.14,.54,.53);
 pen.restore();
}
function fighter(p,b){
 const team=teams[p.i],home=mode==='home',dir=(b.x>p.x?1:-1)*(p.i?-1:1);
 const phase=t*3+p.i*2;
 const base=(home?1.22:1)*p.unit;
 const breathe=(home?.017:.008)*Math.sin(phase);
 const [wide,rise]=scaleBody(p),fac=rise+breathe;
 const y=-p.z+(p.out?p.fall||0:0);
 pen.save();pen.translate(p.x,y);
 if(p.dash>0){
   for(let j=0;j<7;j++){
     let d=p.face*(104+36*Math.sin(t*65+j*7));
     const y2=j*15-92;
     line('',0,[[0,y2],[-d*1.9,y2+7],[-d*.24,y2+12]],true,j%2?'#fffcedc0':team[0]+'7a');
   }
 }
 if(p.guard){
   pen.save();pen.scale(p.face,1);
   for(let j=0;j<2;j++){
     pen.beginPath();pen.ellipse(50,-40,90-j*14,94-j*9,0,-1.05,1.05);
     pen.strokeStyle=p.parry?'#ffbe08':j?'#fffce8':team[0];pen.lineWidth=7-j*3;pen.stroke()
   }
   pen.restore();
 }
 pen.rotate((p.out&&!p.broken?(p.spin||0):0)+(p.dash>0?p.face*.095:0));
 pen.scale((p.i?-1:1)*base*wide,base*fac);
 const block=['silk','cotton','konjac'].includes(p.type);
 if(!p.broken){
   if(block){let [x,y1]=p.model.point(0,3,5);tail(x,y1+.42,team,phase)}
   else if(p.type!=='egg')tail(-3.43,-1.75,team,phase);
 }
 if(p.charge>.02||p.flash>0){
    pen.shadowColor=p.flash>0?'#ff9320':p.charge>.99?'#ffb700':team[1];
    pen.shadowBlur=12+14*p.charge;
 }
 // Keep collision steps independent of rendering. On a slow device
 // alternate the expensive surface rasterization, maintaining both poses.
 const stagger=low&&drawTurn!==p.i&&!p.broken&&mode!=='ready';
 const res=Math.min(low?15:26,base*dish*dpr/1000*1.06);
 const img=p.model.image(res,t,stagger?Infinity:low?.030:.023);
 pen.drawImage(img,-11,-13,22,21);
 pen.shadowBlur=0;
 if(!p.broken){
   if(block)band(p,team);
   if(p.damage>.24&&block){
     // Crack starts beneath the headband, on the side that took the load.
     const s=p.crackSide,x=s>0?7:1;
     const q=p.model.point(x,0,4),r=p.model.point(x,0,0);
     const steps=Math.ceil(p.damage*7),pts=[];
     for(let i=0;i<=steps;i++){
       const f=i/8;
       pts.push([q[0]*(1-f)+r[0]*f+(i%2?.24:-.08)*s,q[1]*(1-f)+r[1]*f]);
     }
     line('#fffbe0a1',.19,pts);line('#703824bc',.105,pts);
   }
   face(p,dir);
 }
 pen.restore();
 if(home||p.out||mode==="over"||mode==="result")return;
 const compact=!small()&&cssH<=450;
 const size=cutTo(1000/dish,.85,compact?1.84:2.46),top=y-(p.height+39)*fac;
 const x=cutTo(p.x,-466,466);
 pen.save();pen.translate(x,Math.max(top-28*size,(-cy+(compact?88:cssH*(small()?.24:.168)))*1000/dish+(compact?19:36)*size));pen.scale(size,size);
 const text=p.guard?'守':p.i?(duo?'2P':'CPU'):'1P';
 const w=text==='CPU'?58:47;
 pen.fillStyle=team[0];pen.strokeStyle='#fffaeb';pen.lineWidth=2.6;pen.beginPath();
 pen.roundRect(-w/2,-18,w,29,10);pen.fill();pen.stroke();
 line('',0,[[-7,9],[0,19],[7,9]],true,team[0]);
 label(text,0,-5,17,'#fff',team[0],.1);
 if(p.wind){
    pen.fillStyle='#152236';pen.beginPath();pen.roundRect(-38,-31,76,10,5);pen.fill();
    pen.fillStyle=p.charge===1?'#ffb912':'#fff3ad';pen.beginPath();pen.roundRect(-36,-29,72*p.charge,6,3);pen.fill();
    if(p.charge===1)glint(39,-25,9);
 }
 pen.restore();
}
function pop(x,y,kind,n,idx=0){
 for(let i=0;i<n;i++){
   const a=Math.random()*tau,v=(kind==='splash'?330:490)*(.33+Math.random());
   particles.push({kind,x,y,vx:v*Math.cos(a),vy:v*Math.sin(a)-(kind==='splash'?240:0),
     r:3+Math.random()*8,c:['#fff9df','#ffae17','#f96c2b',teams[idx][0]][i%4],
     life:.24+Math.random()*.27,age:0});
 }
}
function sparks(dt){
 for(const q of particles){
   q.x+=q.vx*dt;q.y+=q.vy*dt;q.vy+=820*dt;q.age+=dt;
   pen.save();pen.globalAlpha=Math.max(0,1-(q.age/q.life)**2);
   if(q.kind==='hit'){
     pen.translate(q.x,q.y);pen.rotate(Math.atan2(q.vy-q.age*820,q.vx));
     line('',0,[[0,0],[-q.r*5,q.r*.54],[-q.r*4,-q.r*.64]],true,q.c);
   }else if(q.kind==='ring'){
     pen.beginPath();pen.ellipse(q.x,q.y,50+q.age*389,12+q.age*102,0,0,tau);
     pen.lineWidth=8*(1-q.age/q.life);pen.strokeStyle='#fffee8';pen.stroke();
   }else{
     oval('#ffffffc7',q.x,q.y,q.r*.72,q.r,1.03*q.vx);
     oval('#9ecada8c',q.x+1,q.y+2,q.r*.5,q.r*.68);
   }
   pen.restore();
 }
 particles=particles.filter(p=>p.age<p.life);
}
function draw(dt){
 drawTurn^=1;
 const home=mode==='home';
 pen.setTransform(1,0,0,1,0,0);pen.clearRect(0,0,art.width,art.height);
 const s=dpr*dish/1000;
 pen.setTransform(s,0,0,s,cx*dpr,cy*dpr);
 pen.lineCap='round';pen.lineJoin='round';
 quiver=Math.max(0,quiver-dt*63);
 if(quiver>0)pen.translate(Math.sin(173*t)*quiver,Math.sin(281*t)*quiver*.61);
 const [a,b]=game.f;
 if(!home){
   for(let d of [-1,1]){
     line('#b3895769',12,[[53*d,-52],[53*d,52]]);
     line('#fffefa',8,[[53*d,-52],[53*d,52]]);
     const threat=game.f.some(p=>d*p.x>320);
     if(threat){
       pen.beginPath();pen.ellipse(0,-31,491,275,0,(d<0?Math.PI:0)-.39,(d<0?Math.PI:0)+.39);
       pen.strokeStyle='rgba(236,48,14,'+(.65+.25*Math.sin(t*26))+')';pen.lineWidth=12;pen.stroke();
     }
   }
 }else{
  for(const [x,y,r] of [[-314,-177,19],[-347,-147,10],[300,-177,13],[339,-148,19],[-107,57,9],[107,57,9]]){
    glint(x,y,r*(1+.19*Math.sin(t*4+x)));
  }
 }
 for(const p of game.f)shadow(p);
 if(a.z>b.z){fighter(b,a);fighter(a,b)}else{fighter(a,b);fighter(b,a)}
 if(home)versus();
 sparks(dt);
}
