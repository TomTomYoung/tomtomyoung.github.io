'use strict';
/* Coordinates in die widths. The bowl's flat bottom lies at z = 0.
   Faces use fixed local normals, with opposite faces adding up to 7. */
const V=(x=0,y=0,z=0)=>[x,y,z], add=(a,b)=>[a[0]+b[0],a[1]+b[1],a[2]+b[2]],sub=(a,b)=>[a[0]-b[0],a[1]-b[1],a[2]-b[2]],mul=(a,s)=>[a[0]*s,a[1]*s,a[2]*s],
 dot=(a,b)=>a[0]*b[0]+a[1]*b[1]+a[2]*b[2],cross=(a,b)=>[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]],
 len=a=>Math.sqrt(dot(a,a)),unit=a=>mul(a,1/(len(a)||1)),clamp=(x,min,max)=>Math.min(max,Math.max(min,x));
const XYZ=[[1,0,0],[0,1,0],[0,0,1]],Z=XYZ[2],TAU=Math.PI*2;
function quaternionAxis(a,theta){const s=Math.sin(theta*.5);return [...mul(a,s),Math.cos(theta*.5)]}
function compose(a,b){
 let p=add(add(mul(a,b[3]),mul(b,a[3])),cross(a,b)),w=a[3]*b[3]-dot(a,b),l=1/Math.sqrt(dot(p,p)+w*w);
 return [...mul(p,l),w*l]
}
function rot(q,p){const t=mul(cross(q,p),2);return add(p,add(mul(t,q[3]),cross(q,t)))}
function randomRotation(r){
 let a=r(),b=TAU*r(),c=TAU*r();return [Math.sqrt(1-a)*Math.sin(b),Math.sqrt(1-a)*Math.cos(b),Math.sqrt(a)*Math.sin(c),Math.sqrt(a)*Math.cos(c)]
}
const normals=[null,Z,XYZ[1],XYZ[0],[-1,0,0],[0,-1,0],[0,0,-1]];
function upper(d){
 let score=-2,n=1;
 for(let i=1;i<=6;i++){const v=rot(d.q,normals[i]);if(v[2]>score){score=v[2];n=i}}
 return n
}
// Game tuning values in die-width units, not measured food densities.
function matter(name,tag,desc,mass,bounce,friction,softness,stiff,drag,fx){
 return {name,tag,desc,mass,bounce,friction,softness,stiff,drag,fx}
}
const materials={
 silk:matter('絹ごし','ぷるぷる','着地でふわっと潰れて、ゆっくり元に戻る。',1,.30,.41,1,.099,7.3,'soft'),
 cotton:matter('木綿','しっかり','絹ごしより硬く、細かく跳ねて止まる。',1.16,.45,.53,.56,.194,9.8,'firm'),
 pudding:matter('プリン','ふるふる','軽くて柔らかい。大きく揺れて弾き飛ばされやすい。',.73,.51,.34,1.18,.072,4.5,'jiggle'),
 konjac:matter('こんにゃく','高反発','弾力が強く、器の縁でも大きく跳ね返る。',1.21,.78,.29,.66,.169,4.2,'snap'),
 agar:matter('ところてん','つるつる','細い束を固めたサイコロ。滑りやすく、よく回転する。',.82,.24,.11,.83,.103,5.7,'strand'),
 slime:matter('スライム','ねばねば','床に吸い付くように潰れ、転がりがすぐ止まる。',.92,.1,.92,1.38,.066,14,'stretch'),
 egg:matter('生卵','とろとろ','黄身を包んだ白身が滑る。衝撃を吸収しやすい。',.88,.18,.17,1.29,.072,10.4,'slip'),
 ice:matter('氷','低摩擦','硬くて滑らか。底を長く滑って壁に届く。',.86,.48,.057,.025,.24,11,'clack'),
 cedar:matter('ひのき','軽量','軽くて硬い。重いサイコロに当たると弾かれる。',.55,.55,.50,.045,.24,14,'board'),
 steel:matter('鋼','重量級','ずっしり重い。衝突すると軽いサイコロを押しのける。',3.45,.64,.26,0,.25,16,'clack')
};
for(const [key,m] of Object.entries(materials))m.key=key;
function vessel(name,tag,desc,rimR,flat,rimH,power,grip,rebound,shape='round'){
 return {name,tag,desc,rimR,flat,rimH,power,grip,rebound,shape,slope:rimH/Math.pow(rimR-flat,power)}
}
const bowls={
 blue:vessel('染付鉢','標準','広さも深さもほどよい、いつもの青いどんぶり。',3.12,1.82,1.34,2,1,1),
 red:vessel('朱塗り椀','深い','縁が高く、飛び出しにくい。内側の急な壁で中央へ戻る。',2.89,1.71,2.03,2.45,.74,.82),
 sakura:vessel('桜の平鉢','浅い','広い底でよく転がる。強く振ると低い縁を越えやすい。',3.53,2.45,.51,1.78,.84,1.02),
 mortar:vessel('すり鉢','ざらざら','内側の筋に引っかかり、勢いが落ちやすい。',3.23,1.69,1.45,1.55,1.84,.59),
 square:vessel('木の角鉢','四角い','直線の壁で反射する。四隅では続けて壁に当たる。',3.04,1.91,1.19,2.55,1.24,.79,'square'),
 celadon:vessel('青磁の花鉢','花びら形','六つのくぼみに沿って、戻る向きが変わる。',3.26,1.97,1.29,2.1,.81,1.08,'petal'),
 black:vessel('黒金の鉢','狭い','底が小さく、中央に集まった3個がぶつかりやすい。',2.7,1.63,1.60,2.22,1.02,.98),
 metal:vessel('ステンレス','よく弾む','摩擦が小さく硬いボウル。勢いよく滑って跳ね返る。',3.27,1.93,1.03,1.84,.42,1.36)
};
for(const [key,b] of Object.entries(bowls))b.key=key;
// Boundary shared by the drawn lip and the solver. g is a homogeneous
// distance, equal to rimR at the lip. Its gradient gives the contact normal.
function profile(b,x,y){
 const r=Math.hypot(x,y);
 if(!r)return [0,0,0];
 if(b.shape==='square'){
  const a=x*x*x,c=y*y*y,g=(a*a+c*c)**(1/6),pow=g**5;
  return [g,a*x*x/pow,c*y*y/pow]
 }
 if(b.shape==='petal'){
  const angle=Math.atan2(y,x)*6,scale=.946+.054*Math.cos(angle),u=1/scale,du=.324*Math.sin(angle)*u*u;
  return [r*u,(x*u-y*du)/r,(y*u+x*du)/r]
 }
 return [r,x/r,y/r]
}
function heightAt(b,g){return b.slope*Math.max(0,Math.min(g,b.rimR)-b.flat)**b.power}
function bowlFloor(b,x,y){return heightAt(b,profile(b,x,y)[0])}
function orderedDice(type){return Array.isArray(type)?type:[type,type,type]}
/* Local version of the tofu lattice. Constraint lengths, diagonal braces,
   signed volume of each eight-node cell and rest-shape memory are solved
   after a collision impulse. Translation and rotation are solved separately. */
const baseNodes=[],links=[],cells=[],I=(x,y,z)=>3*(x+5*y+25*z);
for(let z=0;z<5;z++)for(let y=0;y<5;y++)for(let x=0;x<5;x++){
 const j=I(x,y,z);baseNodes.push(x*.25-.5,y*.25-.5,z*.25-.5);
 for(let a=-1;a<=1;a++)for(let b=-1;b<=1;b++)for(let c=0;c<=1;c++){
  if(Math.min(x+a,y+b,z+c)<0||Math.max(x+a,y+b,z+c)>4||I(x+a,y+b,z+c)<=j)continue;
  links.push(j,I(x+a,y+b,z+c),.25*Math.hypot(a,b,c))
 }
 if(Math.max(x,y,z)<4)for(let k=0;k<8;k++)cells.push(I(x+(k&1),y+((k>>1)&1),z+(k>>2)))
}
class Curd{
 constructor(mat){
  this.p=Float64Array.from(baseNodes);this.prev=this.p.slice();this.v=new Float64Array(this.p.length);this.mat=mat;this.active=0;this.axis=[0,0,1];this.squeeze=0;this.rate=0
 }
 impulse(normal,contact,speed){
  if(speed<.82||!this.mat.softness)return;
  const s=Math.min(5.10,speed*.52)*this.mat.softness;
  this.active=1.02;
  if(speed>3.4){
   this.axis=normal;this.rate=Math.min(8.4,Math.min(6.8,this.rate*.2+speed*.86)*this.mat.softness)
  }
  for(let i=0;i<this.p.length;i+=3){
   const x=baseNodes[i],y=baseNodes[i+1],z=baseNodes[i+2],r=x*normal[0]+y*normal[1]+z*normal[2];
   const h=Math.max(0,-r+.34),dist=(x-contact[0])**2+(y-contact[1])**2+(z-contact[2])**2;
   for(let k=0;k<3;k++){
    const o=i+k;
    this.v[o]=clamp(this.v[o]+s*(normal[k]*(h*(.66+.7/(1+dist*3))-.32)+.51*(baseNodes[o]-normal[k]*r)),-7,7)
   }
  }
 }
 move(dt){
  if(this.active<=0)return;
  const p=this.p,v=this.v,t=this.prev,s=this.mat.stiff;t.set(p);this.active-=dt;
  // The lowest elastic mode is compression along the impact normal.
  // Equal lateral expansion keeps the volume of this mode constant.
  this.rate+=dt*(-(310+this.mat.stiff*2000)*this.squeeze-(3+this.mat.drag)*this.rate);
  this.squeeze=clamp(this.squeeze+dt*this.rate,-.15,.24);
  for(let i=0;i<p.length;i++)p[i]+=v[i]*dt+(baseNodes[i]-p[i])*.008;
  for(let n=0;n<links.length;n+=3){
   const i=links[n],j=links[n+1],x=p[i]-p[j],y=p[i+1]-p[j+1],z=p[i+2]-p[j+2],r=(links[n+2]/Math.sqrt(x*x+y*y+z*z+1e-10)-1)*s*.5;
   p[i]+=x*r;p[i+1]+=y*r;p[i+2]+=z*r;p[j]-=x*r;p[j+1]-=y*r;p[j+2]-=z*r;
  }
  for(let n=0;n<cells.length;n+=8){
   let ax=0,ay=0,az=0,bx=0,by=0,bz=0,cx=0,cy=0,cz=0;
   for(let k=0;k<8;k++){
    const j=cells[n+k],a=k&1?1:-1,b=k&2?1:-1,c=k&4?1:-1,x=p[j],y=p[j+1],z=p[j+2];
    ax+=a*x;ay+=a*y;az+=a*z;bx+=b*x;by+=b*y;bz+=b*z;cx+=c*x;cy+=c*y;cz+=c*z
   }
   const ux=by*cz-bz*cy,uy=bz*cx-bx*cz,uz=bx*cy-by*cx,
   vx=cy*az-cz*ay,vy=cz*ax-cx*az,vz=cx*ay-cy*ax,
   wx=ay*bz-az*by,wy=az*bx-ax*bz,wz=ax*by-ay*bx;
   const vol=ax*ux+ay*uy+az*uz;
   const e=(1-vol)*.18/(8*(ux*ux+uy*uy+uz*uz+vx*vx+vy*vy+vz*vz+wx*wx+wy*wy+wz*wz)+1e-8);
   for(let k=0;k<8;k++){
    const j=cells[n+k],a=k&1?e:-e,b=k&2?e:-e,c=k&4?e:-e;
    p[j]+=a*ux+b*vx+c*wx;p[j+1]+=a*uy+b*vy+c*wy;p[j+2]+=a*uz+b*vz+c*wz
   }
  }
  let x=0,y=0,z=0;
  for(let i=0;i<p.length;i+=3){x+=p[i];y+=p[i+1];z+=p[i+2]}
  for(let j=0;j<p.length;j+=3){
   p[j]-=x/125;p[j+1]-=y/125;p[j+2]-=z/125;
   for(let i=j;i<j+3;i++){
    p[i]=baseNodes[i]+clamp(p[i]-baseNodes[i],-.18,.18);
    v[i]=(p[i]-t[i])*(1-this.mat.drag*dt)/dt;
    if(this.active<=0){p[i]=baseNodes[i];v[i]=0}
   }
  }
 }
 node(a){
  const x=clamp(4*a[0]+2,0,4),y=clamp(4*a[1]+2,0,4),z=clamp(4*a[2]+2,0,4),i=Math.min(3,x|0),j=Math.min(3,y|0),k=Math.min(3,z|0),r=V();
  for(let c=0;c<8;c++){
   const q=I(i+(c&1),j+((c>>1)&1),k+(c>>2)),f=(c&1?x-i:1-x+i)*(c&2?y-j:1-y+j)*(c&4?z-k:1-z+k);
   r[0]+=this.p[q]*f;r[1]+=this.p[q+1]*f;r[2]+=this.p[q+2]*f
  }
  const axis=this.axis,h=1-this.squeeze,lateral=1/Math.sqrt(h);
  return add(mul(r,lateral),mul(axis,(h-lateral)*dot(axis,r)))
 }
}
const corners=Array.from({length:8},(_,j)=>[(j&1?.5:-.5),(j&2?.5:-.5),(j&4?.5:-.5)]);
const tick=1/180;
function makeDie(i,type,face,angle,x,y){
 const n=normals[face],a=cross(n,Z),r=len(a)>.01?unit(a):XYZ[0];
 const q=compose(quaternionAxis(Z,angle),quaternionAxis(r,Math.acos(n[2])));
 return {i,p:[x,y,.5],q,w:V(),v:V(),out:false,mat:materials[type],mesh:new Curd(materials[type]),rest:0,impact:0,hitTime:-5}
}
function tableau(type){
 const [a,b,c]=orderedDice(type);
 return [makeDie(0,a,1,-.32,-.98,.5),makeDie(1,b,5,.28,.79,.57),makeDie(2,c,3,.19,.13,-.89)]
}
function push(d,j,arm){
 d.v=add(d.v,j);d.w=add(d.w,mul(cross(arm,j),5.4))
}
function at(d,arm){return add(d.v,cross(d.w,arm))}
function impulse(d,arm,n,v){
 if(v<=d.impact)return;
 d.impact=v;d.normal=n;d.arm=arm
}
function bowl(d,surface){
 if(d.out)return;
 const {rimR,rimH,flat,power,slope}=surface,r=profile(surface,d.p[0],d.p[1])[0];
 if(r>rimR+.12&&d.p[2]>rimH+.24){d.out=true;return}
 let peak=0,arm=null,normal=Z;
 for(const q of corners){
  const a=rot(d.q,q),x=d.p[0]+a[0],y=d.p[1]+a[1],z=d.p[2]+a[2],[R,gx,gy]=profile(surface,x,y),u=Math.max(0,Math.min(R,rimR)-flat),pen=heightAt(surface,R)-z;
  if(pen<=0)continue;
  const k=R>rimR&&z>rimH-.17?0:power*slope*u**(power-1),mag=Math.sqrt(1+k*k*(gx*gx+gy*gy));
  if(pen/mag<=peak)continue;
  peak=pen/mag;arm=a;normal=k?[-k*gx/mag,-k*gy/mag,1/mag]:Z
 }
 if(!arm)return;
 d.p=add(d.p,mul(normal,peak*.82));
 const vel=at(d,arm),inward=-dot(vel,normal);
 if(inward<0)return;
 // Dissipate tiny rebounds at low speed rather than letting contact
 // chatter keep an almost flat face moving on a very springy surface.
 const av=cross(arm,normal),b=inward>.78?Math.min(.88,d.mat.bounce*surface.rebound)*clamp((inward-.78)/2.15,0,1):0;
 const j=inward*(1+b)/(1+5.4*dot(av,av));
 push(d,mul(normal,j),arm);
 const tangent=add(vel,mul(normal,inward)),t=len(tangent);
 if(t>.0001){
  const u=unit(tangent),a=cross(arm,u);
  push(d,mul(u,-Math.min(d.mat.friction*surface.grip*j,t/(1+5.4*dot(a,a)))),arm)
 }
 d.contact=true;impulse(d,arm,normal,inward)
}
function collide(a,b){
 if(a.out||b.out)return;
 const diff=sub(b.p,a.p);
 if(dot(diff,diff)>3.15)return;
 const A=XYZ.map(v=>rot(a.q,v)),B=XYZ.map(v=>rot(b.q,v));
 let axis,best=5;
 function rad(axes,v){return .5*(Math.abs(dot(axes[0],v))+Math.abs(dot(axes[1],v))+Math.abs(dot(axes[2],v)))}
 function check(u){
  const length=len(u);if(length<.001)return true;
  const n=mul(u,1/length),s=dot(diff,n),p=rad(A,n)+rad(B,n)-Math.abs(s);
  if(p<0)return false;
  if(p<best){best=p;axis=s<0?mul(n,-1):n}return true
 }
 for(const n of A)if(!check(n))return;
 for(const n of B)if(!check(n))return;
 for(const n of A)for(const m of B)if(!check(cross(n,m)))return;
 const im=1/a.mat.mass,jm=1/b.mat.mass;
 a.p=sub(a.p,mul(axis,best*im/(im+jm)));b.p=add(b.p,mul(axis,best*jm/(im+jm)));
 const arm=mul(diff,.5),opp=mul(arm,-1),rel=sub(at(a,arm),at(b,opp)),inward=dot(rel,axis);
 if(inward<=0)return;
 const u=cross(arm,axis),j=inward*(inward<1?1:1+Math.sqrt(a.mat.bounce*b.mat.bounce))/((im+jm)*(1+5.4*dot(u,u)));
 const t=sub(rel,mul(axis,inward)),J=add(mul(axis,j),mul(unit(t),Math.min(len(t)*.28/(im+jm),Math.sqrt(a.mat.friction*b.mat.friction)*j)));
 push(a,mul(J,-im),arm);push(b,mul(J,jm),opp);
 impulse(a,arm,mul(axis,-1),inward*2*im/(im+jm));impulse(b,opp,axis,inward*2*jm/(im+jm))
}
class Throw{
 constructor(type='silk',power=.45,rng=Math.random,soft=true,ware="blue"){
  this.surface=bowls[ware];this.hitType=null;
  this.t=0;this.soft=soft;this.sound=0;this.dice=tableau(type);this.done=false;this.stable=0;
  const a=rng()*TAU;
  for(const d of this.dice){
   const m=a+d.i*TAU/3,rad=.84+rng()*.29;
   d.p=[rad*Math.cos(m),rad*Math.sin(m)-.52,2.67+rng()*.46];
   d.q=randomRotation(rng);
   d.w=mul(unit([rng()-.5,rng()-.5,rng()-.5]),(8+power*18)*(.76+.45*rng()));
   d.v=[(rng()-.5)*(1.4+power*3.9),.94+power*1.66+(rng()-.5)*(1.5+power*3.9),-1.6+rng()*.8];
   // An unusually oblique release can carry the die over the lip.
   const spread=9*Math.pow(rng(),86-75*power**3);
   d.v=add(d.v,mul(unit([d.p[0],d.p[1],0]),spread));
  }
 }
 step(){
  if(this.done)return;
  this.t+=tick;
  for(const d of this.dice){
   d.impact=0;d.contact=false;
   d.v[2]-=20.6*tick;d.v=mul(d.v,.998);d.w=mul(d.w,.9972);
   d.p=add(d.p,mul(d.v,tick));
   const spin=len(d.w);
   if(spin>.00001)d.q=compose(quaternionAxis(mul(d.w,1/spin),tick*spin),d.q);
   if(d.out&&d.p[2]<-.45){
    d.p[2]=-.45;d.v=mul(d.v,.79);d.w=mul(d.w,.92)
   }
  }
  const [a,b,c]=this.dice;
  for(let n=0;n<3;n++){
   collide(a,b);collide(b,c);collide(c,a);
   for(const d of this.dice)bowl(d,this.surface)
  }
  let ready=true;
  for(const d of this.dice){
   if(d.impact>1.25&&this.t-d.hitTime>.062){
    if(d.impact>this.sound){this.sound=d.impact;this.hitType=d.mat.fx}d.hitTime=this.t;
    const inverse=[-d.q[0],-d.q[1],-d.q[2],d.q[3]];
    if(this.soft)d.mesh.impulse(rot(inverse,d.normal),rot(inverse,d.arm),d.impact)
   }
   if(this.soft)d.mesh.move(tick);
   if(d.out){if(this.t<1.22)ready=false;continue}
   const face=rot(d.q,normals[upper(d)]);
   if(d.contact){
    const loss=clamp(d.mat.friction*this.surface.grip,.06,.94);
    d.w=mul(d.w,.993-.042*loss);d.v[0]*=.997-.029*loss;d.v[1]*=.997-.029*loss;
   }
   if(this.t>1.02&&d.p[2]<1.18){
    const t=clamp((this.t-1.02)*1.5,0,1);
    const torque=cross(face,Z);
    d.w=add(mul(d.w,1-.087*t),mul(torque,155*t*tick));
    d.v[0]*=1-.035*t;d.v[1]*=1-.035*t;
   }
   const [radius,dx,dy]=profile(this.surface,d.p[0],d.p[1]);
   const basin=this.surface.flat-.33;
   if(this.t>1.17&&radius>basin&&d.p[2]>.53){
    const drift=Math.min(.11,(radius-basin)*.19)*clamp(this.t-1.17,0,1);
    d.v[0]-=dx*drift;d.v[1]-=dy*drift;
   }
   if(d.p[2]>1.1&&radius<this.surface.flat-.04&&this.t>1.38){
    // A die balanced on another one slides toward the nearest free side.
    let away=V();
    for(const e of this.dice)if(e!==d&&!e.out&&e.p[2]<d.p[2]-.66){
     const dx=d.p[0]-e.p[0],dy=d.p[1]-e.p[1];if(dx*dx+dy*dy<1.22)away=add(away,unit([dx,dy,0]))
    }
    d.v=add(d.v,mul(away,tick*12))
   }
   if(face[2]<.986||len(d.v)>.345||len(d.w)>.85||d.p[2]>.69)ready=false;
  }
  this.stable=ready?this.stable+tick:0;
  if((this.stable>.088&&this.t>.94)||this.t>4.2){
   this.done=true;
   this.values=this.dice.map(d=>d.out?0:upper(d));
   this.cocked=!this.values.includes(0)&&this.dice.some(d=>rot(d.q,normals[upper(d)])[2]<.963||d.p[2]>.85||len(d.v)>.56||len(d.w)>1.35);
  }
 }
}
function judge(values,last=false){
 if(values.includes(0))return {rank:-3,name:'ションベン',rate:1,loss:true};
 const [a,b,c]=[...values].sort((x,y)=>x-y);
 if(a===c)return a===1?{rank:14,name:'ピンゾロ',rate:5}:{rank:7+a,name:a+'のゾロ目',rate:3};
 if(a===1&&b===2&&c===3)return {rank:-2,name:'ヒフミ',rate:2,loss:true};
 if(a===4&&b===5&&c===6)return {rank:7,name:'シゴロ',rate:2};
 if(a===b||b===c){const n=a===b?c:a;return {rank:n,name:n+'の目',rate:1}}
 return {rank:0,name:'目なし',rate:1,retry:!last,loss:last}
}
function settle(parent,child){
 if(parent.retry)return null;
 if(parent.rank<=1)return {dealer:false,rate:parent.rate};
 if(parent.rank>=6)return {dealer:true,rate:parent.rate};
 if(!child||child.retry)return null;
 return {dealer:child.rank===parent.rank?null:child.rank<parent.rank,rate:child.rate}
}
if(typeof module!=='undefined')module.exports={V,Throw,upper,tableau,judge,settle,materials,normals,rot,len,sub,tick,bowls,profile,bowlFloor,makeDie,collide};
