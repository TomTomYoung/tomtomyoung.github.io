'use strict';
(()=>{

// ── physics.js ──
/* SI time, centimetres, z up. Each point has the same lumped mass.
   Internal forces are a position-based approximation, not a food measurement. */
const S=Math.sin(34*Math.PI/180), C=Math.cos(34*Math.PI/180);
const nx=9,ny=8,nz=6,n=nx*ny*nz,A=10.95,B=8.7,H=5.85,dt=1/240;
const pos=new Float64Array(3*n),prev=pos.slice(),vel=pos.slice(),ref=pos.slice(),w=pos.slice();
const clamp=(x,a,b)=>Math.min(b,Math.max(a,x)), idx=(i,j,k)=>3*(i+nx*(j+ny*k));
let stiffness=28,damping=33,gravity=1,grab=null,shake=0,impact=0,slow=false;
const turn=-.444,cs=Math.cos(turn),sn=Math.sin(turn);
const ties=[],cells=[];
for(let k=0;k<nz;k++) for(let j=0;j<ny;j++) for(let i=0;i<nx;i++){
  const l=idx(i,j,k),x=A*(i/(nx-1)-.5),y=B*(j/(ny-1)-.5),z=H*k/(nz-1);
  ref[l]=cs*x-sn*y;ref[l+1]=sn*x+cs*y;ref[l+2]=z;
  for(let h=0;h<=1;h++) for(let f=-1;f<=1;f++)for(let g=-1;g<=1;g++){
    let m=idx(i+g,j+f,k+h);
    if(m<=l||k+h>=nz||j+f<0||j+f>=ny||i+g<0||i+g>=nx)continue;
    ties.push(l,m,Math.hypot(g*A/(nx-1),f*B/(ny-1),h*H/(nz-1)),[0,1,.64,.38][g*g+f*f+h*h]);
  }
  if(i<nx-1&&j<ny-1&&k<nz-1)
    for(let h=0;h<8;h++)cells.push(idx(i+(h&1),j+((h>>1)&1),k+(h>>2)));
}
const edges=new Float64Array(ties),hex=new Uint16Array(cells);
const vol0=A*B*H/((nx-1)*(ny-1)*(nz-1));
function resetBody(up=0){
  fresh();setShape();grab=null;shake=0;impact=0;pos.set(ref);vel.fill(0);
  for(let l=0;l<pos.length;l+=3)pos[l+2]+=up;
  newMaterial(up);
}
// Signed volume at each cell's centre, using averaged edge vectors.
// For J=[a b c], the gradients of det J are b x c, c x a, a x b.
function volume(relax){
  const p=pos;
  outer:for(let t=0;t<hex.length;t+=8){
    if(bodies.length){
      const id=label[hex[t]/3];
      for(let l=1;l<8;l++)if(label[hex[t+l]/3]!==id)continue outer;
    }
    let ax=0,ay=0,az=0,bx=0,by=0,bz=0,cx=0,cy=0,cz=0;
    for(let q=0;q<8;q++){
      let j=hex[t+q],a=(q&1)?1:-1,b=(q&2)?1:-1,c=(q&4)?1:-1;
      let x=p[j],y=p[j+1],z=p[j+2];
      ax+=a*x;ay+=a*y;az+=a*z;bx+=b*x;by+=b*y;bz+=b*z;cx+=c*x;cy+=c*y;cz+=c*z;
    }
    const ux=by*cz-bz*cy,uy=bz*cx-bx*cz,uz=bx*cy-by*cx,
          vx=cy*az-cz*ay,vy=cz*ax-cx*az,vz=cx*ay-cy*ax,
          wx=ay*bz-az*by,wy=az*bx-ax*bz,wz=ax*by-ay*bx;
    const v=ax*ux+ay*uy+az*uz;
    const goal=molded?restVolume[t/8]:vol0*64;
    const s=(goal-v)*(v<goal*.390625?.9:relax)/(8*(ux*ux+uy*uy+uz*uz+vx*vx+vy*vy+vz*vz+wx*wx+wy*wy+wz*wz)+1e-6);
    for(let q=0;q<8;q++){
      let j=hex[t+q],a=(q&1)?s:-s,b=(q&2)?s:-s,c=(q&4)?s:-s;
      p[j]+=a*ux+b*vx+c*wx;p[j+1]+=a*uy+b*vy+c*wy;p[j+2]+=a*uz+b*vz+c*wz;
    }
  }
}
function distances(stiff,reverse){
  const p=pos,e=edges;
  for(let t=reverse?e.length-4:0;t>=0&&t<e.length;t+=reverse?-4:4){
    const i=e[t],j=e[t+1],x=p[i]-p[j],y=p[i+1]-p[j+1],z=p[i+2]-p[j+2];
    if(bodies.length&&label[i/3]!==label[j/3])continue;
    let r=Math.sqrt(x*x+y*y+z*z)+1e-9,ratio=r/e[t+2];
    let rate=stiff*e[t+3];
    rate+=Math.max(0,.44-rate)*clamp((Math.abs(1-ratio)-(kind==='slime'&&ratio>1?1.72:.32))*6,0,1);
    let f=.5*rate*(1/ratio-1);
    p[i]+=x*f;p[i+1]+=y*f;p[i+2]+=z*f;
    p[j]-=x*f;p[j+1]-=y*f;p[j+2]-=z*f;
  }
}
function floor(x,y){
  const q=Math.max(0,Math.sqrt(x*x+y*y)-7.25);
  return q*q*.067;
}
function tap(x=-1.6,y=-1.1,z=H,force=1){
  kitchen.touch(force);const norm=Math.hypot(x,y)||1;
  const lat=z>H*.75?.12:.64;
  for(let i=0;i<pos.length;i+=3){
    const r2=(pos[i]-x)**2+(pos[i+1]-y)**2+(pos[i+2]-z)**2;
    const u=force*190*Math.exp(-r2/11);
    vel[i]-=u*lat*x/norm;vel[i+1]-=u*lat*y/norm;vel[i+2]-=u*(1-lat*.59);
  }
}
function hold(hit){
  let weight=new Float32Array(n),piece=hit.part??label[nearest(...hit)];
  for(let i=0;i<pos.length;i+=3){
    let r=(pos[i]-hit[0])**2+(pos[i+1]-hit[1])**2+(pos[i+2]-hit[2])**2;
    if(label[i/3]===piece)weight[i/3]=Math.exp(-r/6.5);
  }
  grab={piece,weight,at:pos.slice(),dx:0,dz:0,x:0,z:0,hit};
  shake=0;
}
function step(){
  if(freeMode())return freeStep();
  const p=pos,v=vel;
  let mx=0,my=0,mz=0,ux=0,uy=0,uz=0;
  for(let i=0;i<p.length;i+=3){
    mx+=p[i];my+=p[i+1];mz+=p[i+2];ux+=v[i];uy+=v[i+1];uz+=v[i+2];
  }
  mx/=n;my/=n;mz/=n;ux/=n;uy/=n;uz/=n;
  // Weak shape matching keeps very large pulls bounded. A soft lateral
  // stop keeps the centre on the plate even after an off-screen fling.
  const rad=Math.hypot(mx,my),side=rad>2.25?(rad-2.25)*1550/rad:0;
  const [rigid,memory,bulk]=adjustSolids();
  const hard=stiffness*.01,stiff=(.04+.33*hard*hard)*rigid,match=(.008+.022*hard*hard)*memory;
  const drag=Math.exp(-(.22+damping*.16)*dt),air=Math.exp(-.41*dt);
  let ax=-side*mx,ay=-side*my,az=-981*gravity;
  if(mz>H*.5+6.8)az-=(mz-H*.5-6.8)*1800;
  if(grab){
    const a=grab;
    a.x+=clamp((a.dx-a.x)*.32,-.241,.241);a.z+=clamp((a.dz-a.z)*.32,-.251,.251);
  }
  if(shake>0){
    if([144,110,76,42].includes(shake)){
      let amp=shake===144||shake===76?1:-1;
      for(let i=0;i<p.length;i+=3)v[i]+=amp*103*(ref[i+2]/H-.16);
    }
    shake--;
  }
  if(notice)noticeAge+=dt;
  const splitBody=bodies.length>0;
  if(splitBody)for(let b of bodies)bodyPose(b);
  prev.set(p);
  for(let i=0;i<p.length;i+=3){
    let body;
    if(splitBody){
      body=bodies[label[i/3]];
      ux=body.u;uy=body.v;uz=body.w;
      const r=Math.sqrt(body.x*body.x+body.y*body.y);
      const back=body.main&&!knifeCells?(r>2.25?(r-2.25)*1300/r:0):(r>9?(r-9)*800/r:0);
      ax=-body.x*back;ay=-body.y*back;az=-981*gravity;
    }
    p[i]+=dt*((v[i]-ux)*drag+ux*air+ax*dt);
    p[i+1]+=dt*((v[i+1]-uy)*drag+uy*air+ay*dt);
    p[i+2]+=dt*((v[i+2]-uz)*drag+uz*air+az*dt);
    if(kind==='slime'&&p[i+2]<.21&&grab){p[i]=prev[i]+(p[i]-prev[i])*.43;p[i+1]=prev[i+1]+(p[i+1]-prev[i+1])*.43}
    if(grab&&grab.piece===label[i/3]){
      const a=grab,b=kind==='slime'?a.weight[i/3]**1.72:a.weight[i/3];
      p[i]+=clamp(a.at[i]+a.x-p[i],-1,1)*.295*b;
      p[i+1]+=clamp(a.at[i+1]-p[i+1],-1,1)*.295*b;
      p[i+2]+=clamp(a.at[i+2]+a.z-p[i+2],-1,1)*.295*b;
      // A wide grip transmits the lifting force beyond the local pinch.
      if(kind!=='slime'){
      p[i]+=clamp(a.at[i]+a.x*.7-p[i],-2,2)*.005;
      p[i+2]+=clamp(a.at[i+2]+a.z*.80-p[i+2],-5,5)*.0042;
      }
    }
    if(Math.abs(p[i])>10.7)p[i]+=(Math.sign(p[i])*10.7-p[i])*.32;
    if(splitBody){
      const rate=body.main?match:(.052+.038*hard)*memory;
      p[i]+=rate*(body.x+restPos[i]-p[i]+ux*dt);
      p[i+1]+=rate*(body.y+restPos[i+1]-p[i+1]+uy*dt);
      p[i+2]+=rate*(body.z+restPos[i+2]-p[i+2]+uz*dt);
      continue;
    }
    p[i]+=match*(mx+ref[i]-p[i]+ux*dt);
    p[i+1]+=match*(my+ref[i+1]-p[i+1]+uy*dt);
    p[i+2]+=match*(mz+ref[i+2]-H*.5-p[i+2]+uz*dt);
  }
  if(grip)updateGrip();
  if(bodies.length>1)contactList();
  impact=0;
  for(let pass=0;pass<2;pass++){
    distances(stiff,pass===1);
    volume((.48+.13*hard)*bulk);
    if(bodies.length>1)collide();
    for(let i=0;i<p.length;i+=3){
      let bottom=0;
      if(bodies.length){
        const r2=p[i]*p[i]+p[i+1]*p[i+1];
        if(r2>10.6*10.6){
          const f=10.6/Math.sqrt(r2);
          p[i]*=f;p[i+1]*=f;
        }
        bottom=heightRad[i/3];
      }
      if(p[i+2]>2+bottom)continue;
      const q=floor(p[i],p[i+1])+bottom,depth=q-p[i+2];
      if(depth>0){
        impact=Math.max(impact,-v[i+2]);
        const dx=p[i]-prev[i],dy=p[i+1]-prev[i+1];
        const f=Math.min(1,.56*depth/(Math.sqrt(dx*dx+dy*dy)+.00001));
        p[i]-=f*dx;p[i+1]-=f*dy;p[i+2]=floor(p[i],p[i+1])+bottom;
      }
    }
  }
  let energy=0;
  for(let i=0;i<p.length;i++){
    v[i]=clamp((p[i]-prev[i])/dt,-182,182);
    energy+=v[i]*v[i];
  }
  return energy/n;
}

// ── fracture.js ──
/* Each mass owns its surrounding half-cell. A fracture partitions masses;
   no new mass is introduced. Broken links, volumes and shape-matching
   constraints never cross the two new surfaces. All pieces remain pickable. */
const label=new Uint16Array(n), radius=new Float32Array(n),centerOffset=pos.slice();
let bodies=[],revision=0,grip=null,pressure=52,notice='',noticeAge=0,demo=null;
const gapX=.55,gapY=-.835,oneG=981*dt*dt;
const countX=nx-1,countY=ny-1,countZ=nz-1;
const adj=Array.from({length:n},()=>[]);
for(let j=0;j<n;j++){
  const x=j%nx,y=(j/nx|0)%ny,z=j/(nx*ny)|0;
  if(x>0)adj[j].push(j-1);
  if(x<countX)adj[j].push(j+1);
  if(y>0)adj[j].push(j-nx);
  if(y<countY)adj[j].push(j+nx);
  if(z>0)adj[j].push(j-nx*ny);
  if(z<countZ)adj[j].push(j+nx*ny);
  const u=(x===0?1:x===countX?-1:0)*A/(4*countX);
  const v=(y===0?1:y===countY?-1:0)*B/(4*countY);
  centerOffset[j*3]=cs*u-sn*v;centerOffset[j*3+1]=sn*u+cs*v;
  centerOffset[j*3+2]=(z===0?1:z===countZ?-1:0)*H/(4*countZ);
  radius[j]=.627*(.57+.43*(adj[j].length-3)/3);
}
function fresh(){
  clearKnife();
  if(bodies.length>1)revision++;
  bodies=[];label.fill(0);grip=null;notice='';demo=null;
}
const restPos=pos.slice(),centers=pos.slice(),heightRad=new Float32Array(n);
const dirs=[1,0,0,0,1,0,0,0,1];
function orient(b,i,x,y,z,out){
  const R=b.R;
  out[i]=R[0]*x+R[3]*y+R[6]*z;out[i+1]=R[1]*x+R[4]*y+R[7]*z;out[i+2]=R[2]*x+R[5]*y+R[8]*z;
}
function bodyPose(b){
  const ids=b.ids,l=ids.length,r=b.R;
  let x=0,y=0,z=0,u=0,v=0,w=0;
  for(let h of ids){
    let i=3*h;
    x+=pos[i];y+=pos[i+1];z+=pos[i+2];u+=vel[i];v+=vel[i+1];w+=vel[i+2];
  }
  b.x=x/=l;b.y=y/=l;b.z=z/=l;b.u=u/l;b.v=v/l;b.w=w/l;
  // Fit the rest frame to a freely tumbling fragment by iterating the
  // polar rotation of its mass covariance. Keep the main body upright.
  if(!b.main&&l>1){
    const Q=b.Q;Q.fill(0);
    for(let j of ids){
      let i=j*3,dx=pos[i]-x,dy=pos[i+1]-y,dz=pos[i+2]-z;
      for(let k=0;k<3;k++){
        let f=ref[i+k]-b.origin[k];
        Q[3*k]+=dx*f;Q[3*k+1]+=dy*f;Q[3*k+2]+=dz*f;
      }
    }
    for(let iter=0;iter<4;iter++){
      let a=0,c=0,d=0,e=0;
      for(let i=0;i<9;i+=3){
        a+=r[i+1]*Q[i+2]-r[i+2]*Q[i+1];c+=r[i+2]*Q[i]-r[i]*Q[i+2];d+=r[i]*Q[i+1]-r[i+1]*Q[i];
        e+=r[i]*Q[i]+r[i+1]*Q[i+1]+r[i+2]*Q[i+2];
      }
      let h=Math.sqrt(a*a+c*c+d*d);
      if(h<1e-8)break;
      let angle=Math.min(.55,h/(Math.abs(e)+1e-10)),s=Math.sin(angle),co=Math.cos(angle);
      a/=h;c/=h;d/=h;
      for(let i=0;i<9;i+=3){
        let xx=r[i],yy=r[i+1],zz=r[i+2],t=(1-co)*(a*xx+c*yy+d*zz);
        r[i]=xx*co+(c*zz-d*yy)*s+a*t;r[i+1]=yy*co+(d*xx-a*zz)*s+c*t;r[i+2]=zz*co+(a*yy-c*xx)*s+d*t;
      }
    }
  }
  for(let j of ids){
    let i=j*3;
    orient(b,i,ref[i]-b.origin[0],ref[i+1]-b.origin[1],ref[i+2]-b.origin[2],restPos);
    orient(b,i,centerOffset[i],centerOffset[i+1],centerOffset[i+2],centers);
    if(knifeCells){heightRad[j]=supportBottom(j,r);continue}
    const c=centerOffset;
    const rx=c[i]*cs+c[i+1]*sn,ry=c[i+1]*cs-c[i]*sn;
    const half=Math.abs(r[2]*cs+r[5]*sn)*(A/(2*countX)-Math.abs(rx))+
      Math.abs(r[5]*cs-r[2]*sn)*(B/(2*countY)-Math.abs(ry))+Math.abs(r[8])*(H/(2*countZ)-Math.abs(c[i+2]));
    heightRad[j]=Math.max(0,half-centers[i+2]-.073);
  }
}
function partition(tags,parent,byKnife=false){
  const oldLabels=knifeCells&&!byKnife?label.slice():null;
  const old=bodies;
  bodies=[];
  const seen=new Uint8Array(n);
  for(let s=0;s<n;s++){
    if(seen[s])continue;
    const lst=[s],origin=[0,0,0],from=old[label[s]];
    seen[s]=1;
    // A sliver can cross cells between sparse nodes. Keep it connected
    // unless a fracture is actually breaking this piece.
    if(byKnife||knifeCells&&label[s]!==parent){
      for(let k=s+1;k<n;k++)if(!seen[k]&&tags[k]===tags[s]){lst.push(k);seen[k]=1}
    }
    for(let h=0;h<lst.length;h++){
      let j=lst[h];
      for(let k of adj[j])if(!seen[k]&&tags[k]===tags[s]){lst.push(k);seen[k]=1}
      for(let k=0;k<3;k++)origin[k]+=ref[j*3+k];
    }
    const R=(from?from.R:dirs).slice();
    bodies.push({ids:lst,origin:origin.map(x=>x/lst.length),R,Q:new Float64Array(9),main:lst.length>n*.42,from:label[s],tag:tags[s]});
  }
  bodies.sort((a,b)=>b.ids.length-a.ids.length);
  for(let k=0;k<bodies.length;k++){
    const b=bodies[k];
    for(let j of b.ids)label[j]=k;
    bodyPose(b);
  }
  if(oldLabels)markTears(oldLabels);
  revision++;
}
function nearest(x,y,z,id=-1){
  let min=1e9,q=0;
  for(let j=0;j<n;j++){
    if(id>=0&&label[j]!==id)continue;
    const i=3*j,d=(pos[i]-x)**2+(pos[i+1]-y)**2+(pos[i+2]-z)**2;
    if(d<min){min=d;q=j}
  }
  return q;
}
function startGrip(hit,id=-1){
  if(freeMode())return gripFree(hit,id);
  const j=nearest(...hit,id);
  const piece=label[j],ids=bodies.length?bodies[piece].ids:null;
  const m=ids?ids.length:n;
  let x=hit[0],y=hit[1],z=Math.min(hit[2],pos[3*j+2]+.25);
  // Set the two contact patches just inside the visible surface, with
  // reduced separation for small fragments. No force acts on empty space.
  let bx=0,by=0,bz=0,count=0;
  for(let q=0;q<n;q++)if(label[q]===piece){
    let l=q*3,r=(pos[l]-x)**2+(pos[l+1]-y)**2+(pos[l+2]-z)**2;
    let w=Math.exp(-r/5);bx+=pos[l]*w;by+=pos[l+1]*w;bz+=pos[l+2]*w;count+=w;
  }
  x+=.55*(bx/count-x);y+=.55*(by/count-y);z+=.31*(bz/count-z);
  const span=clamp(Math.cbrt(m)*.34,.36,1.72),weights=new Float32Array(n),side=new Float32Array(n);
  let sum=0,pairs=[0,0],closest=j,near=1e9;
  for(let q=0;q<n;q++)if(label[q]===piece){
    let i=q*3,u=pos[i]-x,v=pos[i+1]-y,h=pos[i+2]-z;
    let a=u*gapX+v*gapY,b=v*gapX-u*gapY;
    let s=a<0?-1:1,dist=((Math.abs(a)-span)**2+.72*b*b+1.07*h*h);
    let w=Math.exp(-dist/3.8);
    if(w<.013)continue;
    weights[q]=w;side[q]=clamp(a/span,-1,1);
    sum+=w;pairs[s>0?1:0]+=w;
    if(u*u+v*v+h*h<near){closest=q;near=u*u+v*v+h*h}
  }
  grab=null;shake=0;notice='';
  grip={piece,closest,weights,side,sum,span,m,at:pos.slice(),point:[x,y,z],squeeze:0,
    x:0,z:0,dx:0,dz:0,shear:0,load:0,damage:0,crush:0,time:0,broken:false,slip:0,failed:'',coverage:clamp(2*Math.min(...pairs)/Math.max(sum,.01),.34,1)};
  return grip;
}
function notifyBreak(message){
  notice=message;noticeAge=0;
}
function endGrip(){grip=null;demo=null}
function centerHit(piece=0){
  if(freeMode())return centerFree(piece);
  if(!bodies.length){let i=idx(4,3,nz-1),j=idx(4,4,nz-1);return [(pos[i]+pos[j])*.5,(pos[i+1]+pos[j+1])*.5,(pos[i+2]+pos[j+2])*.5]}
  let b=bodies[piece],id=b.ids[0],best=-1e5;
  for(let j of b.ids){
    let i=3*j,r=pos[i+2]-.21*((pos[i]-b.x)**2+(pos[i+1]-b.y)**2);
    if(r>best){best=r;id=j}
  }
  return Array.from(pos.slice(id*3,id*3+3));
}
function liftDemo(piece=0){
  startGrip(centerHit(piece),piece);demo={t:0};
}
function updateGrip(){
  const g=grip;
  if(!g)return;
  if(demo){
    demo.t+=dt;
    let t=clamp((demo.t-.28)/.68,0,1);
    g.dz=t*t*(3-2*t)*6.1;g.dx=.78*t;if(g.broken){const r=clamp((demo.t-1.32)/.78,0,1);g.dx-=6.85*r*r*(3-2*r)}
    if(demo.t>2.22){endGrip();return}
  }
  g.time+=dt;
  const target=pressure*.01;
  g.squeeze+=(target-g.squeeze)*.145;
  g.x+=clamp((g.dx-g.x)*.17,-.14,.14);
  g.z+=clamp((g.dz-g.z)*.17,-.133,.133);
  if(g.failed)return;
  const p=g.squeeze;
  // Friction capacity scales with normal pressure and the available
  // contact area. Measure the actual upward constraint impulse at both tips.
  const area=clamp(g.sum/17,.035,1.1);
  const cap=oneG*n*(.08+4.45*p)*Math.min(area*1.65,1)*(.85+.15*g.coverage)*Math.min(1,p*16);
  const max=cap/g.sum;
  let up=0,requested=0,sq=0,slip=0;
  const closing=Math.min(g.span*.76,p*1.48);
  for(let j=0;j<n;j++){
    const w=g.weights[j];if(!w)continue;
    let i=3*j,offset=closing*g.side[j],x=g.at[i]+g.x-pos[i],y=g.at[i+1]-pos[i+1],z=g.at[i+2]+g.z-pos[i+2];
    const force=.38*w*Math.min(1,p*8),horizontal=x*gapX+y*gapY;
    let nx=clamp(x-offset*gapX,-1.2,1.2)*force,ny=clamp(y-offset*gapY,-1.2,1.2)*force;
    const dz=clamp(z*.45,-.67,max)*w;
    pos[i]+=nx;pos[i+1]+=ny;pos[i+2]+=dz;
    up+=Math.max(dz,0);requested+=Math.max(0,z*.45*w);slip+=w*Math.max(0,z);
    sq+=Math.max(0,(offset-horizontal)*g.side[j])*force;
  }
  // Shear fatigue is the time integral of overload. The plate supports
  // what is still resting on it. A small contact patch tears more readily.
  g.load+=.063*(up/(oneG*n)-g.load);
  g.shear+=.065*(sq/Math.max(.01,g.sum)-g.shear);
  if(pressure<=2||requested>cap*1.08&&slip/g.sum>.82)g.slip+=dt;
  else g.slip=Math.max(0,g.slip-dt*2);
  const hard=stiffness*.01;
  const limit=(kind==='slime'?1.28:kind==='konjac'?.948:kind==='pudding'?.49+.377*hard:.54+.385*hard)*(.92+.08*g.coverage);
  const compress=p*(.93+.07*clamp(g.shear/.027,0,1.3));
  g.crush=Math.max(0,g.crush+dt*(compress>limit?3.8+17*(compress-limit):-3));
  if(g.crush>=1){
    if(g.m>1)split(g,true);
    g.failed='crush';notifyBreak('力が強すぎて、箸先で崩れました');return;
  }
  if(g.slip>(kind==='slime'?.19:.064)){g.failed='slip';notifyBreak('滑り落ちました。挟む力を少し上げてください');return}
  const strength=(kind==='slime'?3.5:kind==='konjac'?1.75:kind==='pudding'?.27+.95*hard:.36+1.14*hard)*(.62+.38*g.coverage)*clamp(area*1.15,.15,1.09)*clamp(1-.76*Math.max(0,p-.48),.68,1);
  const tension=g.load/strength;
  if(!g.broken&&g.m>3&&g.z>.15&&g.slip===0){
    g.damage=Math.max(0,g.damage+dt*(tension>1?Math.min(5.9,(tension-1)*4.9):-.44));
    if(g.damage>=1){split(g,false);notifyBreak('自重で千切れました')}
  }
}
function rough(j){return Math.sin(13.12*j+.456)*Math.cos(j*2.149)}
function split(g,crushing){
  const tags=new Int32Array(label),scored=[],target=g.piece,at=g.at,[x,y,z]=g.point;
  // Material-space fracture front around the pinched volume. The local
  // separation of adjoining masses lowers the cost of extending a crack.
  const cutoff=crushing?3.62:2.86;
  for(let j=0;j<n;j++)if(label[j]===target){
    let i=j*3,u=at[i]-x,v=at[i+1]-y,h=at[i+2]-z;
    const a=u*gapX+v*gapY,b=v*gapX-u*gapY;
    let strain=0;
    for(let k of adj[j])if(label[k]===target){
      const l=k*3;
      strain=Math.max(strain,Math.hypot(pos[i]-pos[l],pos[i+1]-pos[l+1],pos[i+2]-pos[l+2])-Math.hypot(ref[i]-ref[l],ref[i+1]-ref[l+1],ref[i+2]-ref[l+2]));
    }
    const cost=Math.hypot(.79*a,1.11*b,1.13*h)+.36*rough(j)-.64*strain-.3*g.weights[j];
    scored.push({j,cost,a,b,h});
  }
  scored.sort((a,b)=>a.cost-b.cost);
  let count=clamp(scored.filter(q=>q.cost<cutoff).length,1,Math.floor(scored.length*(crushing?.85:.53)));
  if(scored.length<5)count=Math.max(1,Math.floor(scored.length*.5));
  let patch=scored.slice(0,count);
  // A squeeze produces many irregular cells, while tension peels off
  // the load-bearing patch in one piece. Split disconnected islands too.
  let seeds=[patch[0]],num=crushing?clamp(Math.ceil(count/8),2,14):1;
  const dist=(p,t)=>(p.a-t.a)**2+(p.b-t.b)**2+(p.h-t.h)**2;
  while(seeds.length<Math.min(count,num)){
    let best=-1,t;
    for(let q of patch){
      let cost=Math.min(...seeds.map(s=>dist(q,s)))*(1+.35*rough(q.j));
      if(cost>best){best=cost;t=q}
    }
    seeds.push(t);
  }
  const tagBase=n+1;
  for(let q of patch){
    let min=1e5;
    for(let k=0;k<seeds.length;k++){
      let c=dist(q,seeds[k]);
      if(c<min){min=c;tags[q.j]=tagBase+k}
    }
  }
  partition(tags,target);kitchen.tear(crushing);
  if(crushing){
    for(let b of bodies)if(b.tag>=tagBase){
      let dir=Math.atan2(b.y-y,b.x-x-g.x)+rough(b.ids[0])*.57;
      let speed=(25+13*g.squeeze)*(1+.32*rough(b.ids[0]));
      for(let j of b.ids){
        let i=3*j;prev[i]=pos[i]-dt*(vel[i]*.25+Math.cos(dir)*speed);prev[i+1]=pos[i+1]-dt*(vel[i+1]*.25+Math.sin(dir)*speed);
        prev[i+2]=pos[i+2]-dt*(Math.max(3,37+26*rough(b.ids[0])+g.z*.8)+rough(j)*7);
      }
    }
  }else{
    let held=bodies.find(b=>b.tag===tagBase);
    g.piece=bodies.indexOf(held);g.m=held.ids.length;g.sum=0;
    for(let j=0;j<n;j++){
      if(label[j]!==g.piece)g.weights[j]=0;
      g.sum+=g.weights[j];
    }
    if(g.sum<.01){g.weights[held.ids[0]]=1;g.sum=1}
    g.broken=true;g.damage=0;g.load=0;g.slip=0;
  }
}
// Broad phase for independent fragments, with short-range friction between
// contacting masses. The neighbour list is rebuilt for every substep.
const buckets=new Int32Array(32768),links=new Int32Array(n),pairs=new Int32Array(n*n);
let pairCount=0;
function contactList(){
  buckets.fill(-1);pairCount=0;
  for(let j=0;j<n;j++){
    const i=j*3;
    const x=pos[i]+centers[i],y=pos[i+1]+centers[i+1],z=pos[i+2]+centers[i+2];
    const cell=(Math.floor(x/1.53)+16)+32*(Math.floor(y/1.53)+16)+1024*(Math.floor(z/1.53)+4);
    for(let a=-1024;a<=1024;a+=1024)for(let b=-32;b<=32;b+=32)for(let c=-1;c<=1;c++){
      let k=buckets[(cell+a+b+c)&32767];
      while(k!==-1){
        if(label[k]!==label[j]){
          let l=3*k,r=radius[j]+radius[k]+.25;
          let u=x-pos[l]-centers[l],v=y-pos[l+1]-centers[l+1],w=z-pos[l+2]-centers[l+2];
          if(u*u+v*v+w*w<r*r){pairs[pairCount++]=i;pairs[pairCount++]=l}
        }
        k=links[k];
      }
    }
    links[j]=buckets[cell&32767];buckets[cell&32767]=j;
  }
}
function collide(){
  const p=pos;
  for(let k=0;k<pairCount;k+=2){
    let i=pairs[k],j=pairs[k+1],s=radius[i/3]+radius[j/3];
    let x=p[i]-p[j]+centers[i]-centers[j],y=p[i+1]-p[j+1]+centers[i+1]-centers[j+1],z=p[i+2]-p[j+2]+centers[i+2]-centers[j+2];
    let d=Math.sqrt(x*x+y*y+z*z)+1e-8;
    if(d>=s)continue;
    x/=d;y/=d;z/=d;
    let a=(s-d)*.415;
    let u=p[i]-prev[i]-p[j]+prev[j],v=p[i+1]-prev[i+1]-p[j+1]+prev[j+1],w=p[i+2]-prev[i+2]-p[j+2]+prev[j+2];
    let dot=x*u+y*v+z*w;
    u-=x*dot;v-=y*dot;w-=z*dot;
    let f=Math.min(.3,a*.59/(Math.sqrt(u*u+v*v+w*w)+1e-7));
    x=x*a-u*f;y=y*a-v*f;z=z*a-w*f;
    p[i]+=x;p[j]-=x;p[i+1]+=y;p[j+1]-=y;p[i+2]+=z;p[j+2]-=z;
  }
}

// ── cut.js ──
/* A blade sweeps a vertical plane. Clipping is performed on convex
   material cells; the surface does not snap to mass lattice edges.
   Distances are in cm. The rest frame uses horizontal world axes. */
const vAdd=(a,b)=>[a[0]+b[0],a[1]+b[1],a[2]+b[2]];
const vSub=(a,b)=>[a[0]-b[0],a[1]-b[1],a[2]-b[2]];
const vMul=(a,k)=>[k*a[0],k*a[1],k*a[2]];
const vDot=(a,b)=>a[0]*b[0]+a[1]*b[1]+a[2]*b[2];
const vCross=(a,b)=>[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]];
const vUnit=a=>vMul(a,1/(Math.sqrt(vDot(a,a))||1));
const vAvg=arr=>vMul(arr.reduce(vAdd,[0,0,0]),1/arr.length);
const vLerp=(a,b,t)=>[a[0]+t*(b[0]-a[0]),a[1]+t*(b[1]-a[1]),a[2]+t*(b[2]-a[2])];
const vKey=a=>Math.round(a[0]*1e6)+','+Math.round(a[1]*1e6)+','+Math.round(a[2]*1e6);
const nPos=(a,j)=>[a[3*j],a[3*j+1],a[3*j+2]];
const knifeEps=1e-7;
let knifeCells=null,knifeStack=[],stroke=null,knifeAction=null;
const baseRadii=radius.slice(),baseCenters=centerOffset.slice();
const supportPoints=Array(n),knifeMass=new Float64Array(n);
const bladeProjection=p=>[p[0],-S*p[1]-C*p[2]];
function clearKnife(){
  knifeStack.length=0;knifeCells=null;stroke=knifeAction=null;
  radius.set(baseRadii);centerOffset.set(baseCenters);
}
function solid(home,owner,faces){
  const points=[...new Map(faces.flatMap(f=>f.p.map(p=>[vKey(p),p]))).values()];
  let vol=0;
  for(let f of faces)for(let i=1;i<f.p.length-1;i++)
    vol+=vDot(f.p[0],vCross(f.p[i],f.p[i+1]));
  return {home,owner,faces,points,vol:Math.abs(vol/6),mid:vAvg(points)};
}
function materialCells(){
  const all=[];
  for(let j=0;j<n;j++){
    const box=[j%nx,j/nx%ny|0,j/(nx*ny)|0],dim=[countX,countY,countZ],size=[A,B,H];
    let pts=[],faces=[];
    for(let k=0;k<8;k++){
      let [x,y,z]=box.map((s,i)=>(clamp(s+((k>>i)&1)-.5,0,dim[i])/dim[i]-(i===2?0:.5))*size[i]);
      pts.push(mold(x,y,z));
    }
    for(let d=0;d<3;d++)for(let sign=0;sign<2;sign++){
      let m=sign<<d,u=1<<((d+1)%3),v=1<<((d+2)%3);
      let p=[pts[m],pts[m+u],pts[m+u+v],pts[m+v]];
      if(!sign)p.reverse();
      const edge=sign?box[d]===dim[d]:box[d]===0;
      let mate=edge?-1:j+(2*sign-1)*[1,nx,nx*ny][d];
      if(mate>=0&&label[mate]!==label[j])mate=-2;
      faces.push({mate,p});
    }
    all.push(solid(j,j,faces));
  }
  return all;
}
function clipSolid(cell,N,d){
  const dist=p=>vDot(N,p)-d;
  let low=Infinity,high=-Infinity;
  for(let p of cell.points){let s=dist(p);low=Math.min(low,s);high=Math.max(high,s)}
  if(high<=knifeEps)return [cell,null];
  if(low>=-knifeEps)return [null,cell];
  let halves=[[],[]],loop=new Map();
  for(const {mate,p} of cell.faces){
    let polys=[[],[]];
    for(let i=0;i<p.length;i++){
      let a=p[i],b=p[(i+1)%p.length],u=dist(a),v=dist(b);
      if(u<=knifeEps)polys[0].push(a);
      if(u>=-knifeEps)polys[1].push(a);
      if(Math.abs(u)<=knifeEps)loop.set(vKey(a),a);
      if((u< -knifeEps&&v>knifeEps)||(u>knifeEps&&v< -knifeEps)){
        let q=vLerp(a,b,u/(u-v));
        loop.set(vKey(q),q);polys[0].push(q);polys[1].push(q);
      }
    }
    for(let k=0;k<2;k++)if(polys[k].length>=3)halves[k].push({mate,p:polys[k]});
  }
  let rim=[...loop.values()];
  if(rim.length<3)return high> -low?[null,cell]:[cell,null];
  const o=vAvg(rim),u=vUnit(vSub(rim[0],o)),v=vCross(N,u);
  function angle(p){let a=vSub(p,o);return Math.atan2(vDot(a,v),vDot(a,u))}
  rim.sort((a,b)=>angle(a)-angle(b));
  halves[0].push({mate:-3,p:rim});halves[1].push({mate:-3,p:[...rim].reverse()});
  return halves.map(f=>solid(cell.home,cell.owner,f));
}
// Resolve hidden neighbours in the same parent before replacing labels.
// A cut exactly on an existing cell boundary also gets a new planar face.
function showSeams(ledger,parents,side,mark){
  const byHome=new Map();
  for(let k=0;k<ledger.length;k++){
    const old=parents[k]*n+ledger[k].home;
    let entries=byHome.get(old);if(!entries)byHome.set(old,entries=[]);
    entries.push(side[k]);
  }
  return ledger.map((s,i)=>{
    let changed=false;
    const faces=s.faces.map(f=>{
      if(f.mate<0||byHome.get(parents[i]*n+f.mate)?.includes(side[i]))return f;
      changed=true;return {mate:mark,p:f.p};
    });
    return changed?{...s,faces}:s;
  });
}
function markTears(old){
  if(!knifeCells)return;
  knifeCells=showSeams(knifeCells,knifeCells.map(s=>old[s.owner]),knifeCells.map(s=>label[s.owner]),-2);
}
function proxies(){
  const sums=Array.from({length:n},()=>[0,0,0]);
  knifeMass.fill(0);
  for(let j=0;j<n;j++)supportPoints[j]=[];
  for(let s of knifeCells){
    const j=s.owner;
    knifeMass[j]+=s.vol;
    sums[j]=vAdd(sums[j],vMul(s.mid,s.vol));
    for(let p of s.points) supportPoints[j].push(...vSub(p,nPos(ref,j)));
  }
  for(let j=0;j<n;j++){
    if(knifeMass[j]>1e-10){
      centerOffset.set(vSub(vMul(sums[j],1/knifeMass[j]),nPos(ref,j)),3*j);
      radius[j]=clamp(Math.cbrt(knifeMass[j])*.525,.165,.825);
    }
  }
}
function supportBottom(j,R){
  const pts=supportPoints[j];let z=0;
  for(let k=0;k<pts.length;k+=3)z=Math.min(z,pts[k]*R[2]+pts[k+1]*R[5]+pts[k+2]*R[8]);
  return Math.max(0,-z-.045);
}
// Map the blade plane into each piece's rest coordinates. Fit an affine
// transform from the live lattice, regularizing thin splinters by their pose.
function materialFrame(ids,R){
  const origin=vAvg(ids.map(j=>nPos(ref,j))),center=vAvg(ids.map(j=>nPos(pos,j)));
  const aa=[[.2,0,0],[0,.2,0],[0,0,.2]],bb=aa.map((_,i)=>[R[i]*.2,R[3+i]*.2,R[6+i]*.2]);
  for(let j of ids){
    let a=vSub(nPos(ref,j),origin),b=vSub(nPos(pos,j),center);
    for(let i=0;i<3;i++)for(let k=0;k<3;k++){
      aa[i][k]+=a[i]*a[k];bb[i][k]+=b[i]*a[k];
    }
  }
  let rows=aa.map((a,k)=>vCross(aa[(k+1)%3],aa[(k+2)%3])),det=vDot(aa[0],rows[0]);
  const M=bb.map(b=>rows.map(r=>vDot(b,r)/det));
  const map=p=>{const v=vSub(p,origin);return [center[0]+vDot(M[0],v),center[1]+vDot(M[1],v),center[2]+vDot(M[2],v)]};
  return {origin,center,M,map};
}
function beginBlade(a){
  if(freeMode())return {a,b:a,cuts:[],free:true};
  let solids=knifeCells||materialCells();
  const list=bodies.length?bodies:[{ids:Array.from({length:n},(_,j)=>j),R:dirs}];
  let groups=list.map((b,id)=>({id,ids:b.ids,shape:[],...materialFrame(b.ids,b.R)}));
  for(let s of solids)groups[label[s.owner]].shape.push(s);
  for(let g of groups){
    let pts=new Map();
    for(let s of g.shape)for(let f of s.faces)if(f.mate<0)for(let p of f.p)pts.set(vKey(p),g.map(p));
    g.pts=[...pts.values()];g.top=-Infinity;g.low=Infinity;
    for(let p of g.pts){g.top=Math.max(g.top,p[2]);g.low=Math.min(g.low,p[2])}
    // Estimate the local top for a slightly bulged or tilted face.
    const top=g.pts.filter(p=>p[2]>g.top-.29);
    if(top.length)g.top=vAvg(top)[2];
  }
  return {a,b:a,groups,cuts:[],solids};
}
function previewBlade(s,b,only=-1){
  if(freeMode())return previewFree(s,b);
  s.b=b;s.cuts=[];s.reason='';
  const a=s.a,dx=b[0]-a[0],dy=b[1]-a[1],len=Math.hypot(dx,dy);
  if(len<.24){s.reason='豆腐の上面に線を引いてください';return s}
  const normal=vUnit([-dy,-S*dx,0]),tangent=[-normal[1],normal[0],0];
  for(let g of s.groups){
    if(only>=0&&g.id!==only)continue;
    if(!g.pts.length)continue;
    const p0=[a[0],(-a[1]-g.top*C)/S,g.top],offset=vDot(p0,normal);
    let min=Infinity,max=-Infinity,begin=Infinity,end=-Infinity;
    const pDir=bladeProjection(tangent);
    let denom=pDir[0]*dx+pDir[1]*dy;
    const all=g.pts;
    // Intersections of the line with the projected horizontal footprint.
    for(let p of all){
      let d=vDot(p,normal)-offset;
      max=Math.max(max,d);min=Math.min(min,d);
      const u=vDot(vSub(p,p0),tangent);
      const r=u*denom/len;
      begin=Math.min(begin,r);end=Math.max(end,r);
    }
    if(min>-.012||max<.012||end<-.025||begin>len+.025)continue;
    let lo=Infinity,hi=-Infinity;
    for(let cell of g.shape)for(let f of cell.faces)if(f.mate<0){
      let prev=g.map(f.p[f.p.length-1]),d=vDot(prev,normal)-offset;
      for(let a of f.p){
        const p=g.map(a),q=vDot(p,normal)-offset;
        if((q>=0)!==(d>=0)||Math.abs(q)<1e-8){
          let t=vDot(vSub(Math.abs(q)<1e-8?p:vLerp(prev,p,d/(d-q)),p0),tangent);
          lo=Math.min(lo,t);hi=Math.max(hi,t);
        }
        prev=p;d=q;
      }
    }
    if(!Number.isFinite(lo)||hi-lo<.05)continue;
    const t1=lo*denom/len,t2=hi*denom/len;
    if(Math.min(t1,t2)>len-.015||Math.max(t1,t2)<.015)continue;
    if(g.ids.length<2){s.reason='この一切れは、これ以上細かく切れません';continue}
    const nLocal=vAdd(vMul(g.M[0],normal[0]),vMul(g.M[1],normal[1]));
    const scale=Math.sqrt(vDot(nLocal,nLocal));if(scale<1e-7)continue;
    const N=vMul(nLocal,1/scale),d=(offset-vDot(g.center,normal))/scale+vDot(g.origin,N);
    const c=vAdd(p0,vMul(tangent,lo)),e=vAdd(p0,vMul(tangent,hi));
    s.cuts.push({g,N,d,normal,a:bladeProjection(c),b:bladeProjection(e),height:Math.max(.1,g.top-g.low)});
  }
  if(!s.reason&&!s.cuts.length)s.reason='豆腐の上面を通るように線を引いてください';
  return s;
}
function rememberCut(){
  knifeStack.push({cells:knifeCells,labels:label.slice(),p:pos.slice(),v:vel.slice(),
    parts:bodies.map(b=>({ids:b.ids.slice(),R:b.R.slice(),origin:b.origin.slice(),main:b.main,from:b.from,tag:b.tag}))});
  if(knifeStack.length>16)knifeStack.shift();
}
function undoCut(){
  if(freeMode())return undoFree();
  let h=knifeStack.pop();if(!h)return false;
  knifeCells=h.cells;
  if(knifeCells)proxies();else{radius.set(baseRadii);centerOffset.set(baseCenters)}
  pos.set(h.p);prev.set(h.p);vel.set(h.v);label.set(h.labels);
  bodies=h.parts.map(b=>({...b,Q:new Float64Array(9)}));for(let b of bodies)bodyPose(b);
  grip=grab=demo=knifeAction=stroke=null;shake=0;revision++;
  return true;
}
function executeBlade(s){
  if(freeMode())return cutFree(s);
  if(!s?.cuts.length)return 0;
  const tags=new Int32Array(label),next=[],parents=[],sides=[],kicks=new Map();
  let changed=0;
  for(let g of s.groups){
    let cut=s.cuts.find(c=>c.g===g);
    let halves=[[],[]],vol=[0,0];
    if(cut){
      for(let src of g.shape){
        let chunks=clipSolid(src,cut.N,cut.d);
        for(let i=0;i<2;i++)if(chunks[i]&&chunks[i].vol>1e-9){
          halves[i].push(chunks[i]);vol[i]+=chunks[i].vol;
        }
      }
    }
    if(!cut||Math.min(...vol)<.022){
      for(let c of g.shape){next.push(c);parents.push(g.id);sides.push(g.id)}
      continue;
    }
    const mark=[g.id,g.id+n+1];
    const members=[[],[]],pts=g.ids.map(j=>[j,vDot(nPos(ref,j),cut.N)-cut.d]).sort((a,b)=>a[1]-b[1]);
    // Even an oblique slice that passes between nodes must retain at
    // least one independent mass. Every mass has exactly one owner.
    for(let k=0;k<pts.length;k++){
      const [j,dist]=pts[k],part=(k===pts.length-1||k!==0&&dist>=0)?1:0;
      members[part].push(j);tags[j]=mark[part];
    }
    for(let i=0;i<2;i++){
      for(let cell of halves[i]){
        let j=cell.owner;
        if(tags[j]!==mark[i]){
          let best=Infinity;
          for(let l of members[i]){
            const q=vSub(nPos(ref,l),cell.mid),r=vDot(q,q);
            if(r<best){best=r;j=l}
          }
        }
        next.push(j===cell.owner?cell:{...cell,owner:j});parents.push(g.id);sides.push(mark[i]);
      }
      let fraction=vol[1-i]/(vol[0]+vol[1]);
      kicks.set(mark[i],vMul(cut.normal,(i===0?-1:1)*(.47+.52*fraction)));
    }
    changed++;
  }
  if(!changed)return 0;
  rememberCut();
  knifeCells=showSeams(next,parents,sides,-3);
  proxies();
  partition(tags,-1,true);
  // A small outward displacement models the wedge swept by the blade.
  for(let body of bodies){
    const d=kicks.get(body.tag);if(!d)continue;
    for(let j of body.ids){
      const i=3*j;
      pos[i]+=.34*d[0];pos[i+1]+=.34*d[1];
      vel[i]=vel[i]*.15+6.4*d[0];vel[i+1]=vel[i+1]*.15+6.4*d[1];vel[i+2]*=.15;
    }
    bodyPose(body);
  }
  return changed;
}
// Divide the largest remaining volume. Choose a short cut through it and
// bisect its *volume*, so the button also works on asymmetric wedges.
function bisectLargest(){
  if(freeMode())return quickFree();
  const s=beginBlade([0,0]);
  const g=s.groups.filter(g=>g.ids.length>1).map(g=>{
    g.volume=g.shape.reduce((a,c)=>a+c.vol,0);return g;
  }).sort((a,b)=>b.volume-a.volume)[0];
  if(!g){s.reason='これ以上細かく切れません';return s}
  const extent=i=>Math.max(...g.pts.map(p=>p[i]))-Math.min(...g.pts.map(p=>p[i]));
  const axis=extent(0)>=extent(1)?0:1;
  const N=vUnit(g.M[axis]);
  const cells=g.shape.map(cell=>{
    let d=cell.points.map(p=>vDot(p,N));
    return {cell,min:Math.min(...d),max:Math.max(...d)};
  });
  let lo=Math.min(...cells.map(x=>x.min)),hi=Math.max(...cells.map(x=>x.max));
  for(let i=0;i<13;i++){
    const d=(lo+hi)*.5;
    let v=0;
    for(let item of cells){
      if(item.max<=d)v+=item.cell.vol;
      else if(item.min<d)v+=clipSolid(item.cell,N,d)[0]?.vol||0;
    }
    if(Math.abs(v-g.volume/2)<.00001){lo=hi=d;break}
    if(v<g.volume/2)lo=d;else hi=d;
  }
  const target=g.map(vMul(N,(lo+hi)*.5))[axis];
  const y=-S*target-C*g.top;
  s.a=axis?[-16,y]:[target,-22];
  return previewBlade(s,axis?[16,y]:[target,12],g.id);
}

// ── surface.js ──
/* The deformed skin and condiments share the same depth buffer. No WebGL,
   libraries or network connections are needed. */
let garnish=true,wire=false,kind='silk';
let seed=18251;
function random(){seed=Math.imul(seed,1664525)+1013904223|0;return (seed>>>0)/4294967296}
const PI=Math.PI,T=2*PI;
const fs=[],vs=[],skinIndices=[],skinWeights=[],extra=[],mapV=new Map();
function spline(u,nc){
  let a=Math.floor(u+.5),f=u-a,m=new Map();
  function add(i,w){m.set(i,(m.get(i)||0)+w)}
  for(let i=a-1;i<=a+1;i++){
    let w=i===a?.75-f*f:.5*(.5+(i-a)*f)**2;
    if(i<0){add(0,2*w);add(1,-w)}
    else if(i>=nc){add(nc-1,2*w);add(nc-2,-w)}
    else add(i,w);
  }return [...m];
}
const offsets=[0];
function bind(u,v,t){
  let x=spline((u/A+.5)*(nx-1),nx),y=spline((v/B+.5)*(ny-1),ny),z=spline(t*(nz-1)/H,nz);
  for(const [a,wi] of x)for(const [b,wj] of y)for(const [c,wk] of z){
    let q=wi*wj*wk;
    if(Math.abs(q)>1e-7){skinIndices.push(idx(a,b,c));skinWeights.push(q)}
  }
  offsets.push(skinIndices.length);
}
function samples(L){
  const N=Math.ceil(L/.32);
  let r=[-L/2,-L/2+.075,-L/2+.177];
  for(let i=0;i<=N;i++)r.push(-L/2+.32+(L-.64)*i/N);
  return [...r,L/2-.177,L/2-.075,L/2];
}
const axes=[samples(A),samples(B),samples(H)];
function skin(i,j,k){
  const key=i+j*100+k*10000;
  if(mapV.has(key))return mapV.get(key);
  let a=axes[0][i],b=axes[1][j],c=axes[2][k],r=.278;
  let u=clamp(a,-A/2+r,A/2-r),v=clamp(b,-B/2+r,B/2-r),t=clamp(c,-H/2+r,H/2-r);
  const h=r/Math.hypot(a-u,b-v,c-t);
  u+=(a-u)*h;v+=(b-v)*h;t+=(c-t)*h;
  let wav=.014*Math.sin(3*u+b*.3+c)*Math.sin(4.2*v+.72*t)+.004*(random()-.5);
  u+=wav*(a-u)*4;v+=wav*(b-v)*4;t+=wav*(c-t)*3;
  t+=H/2;
  const q=vs.length;mapV.set(key,q);
  vs.push([u,v,t]);
  bind(u,v,t);return q;
}
function quad(a,b,c,d){fs.push(a,b,c,a,c,d)}
for(let d=0;d<3;d++)for(let sign=0;sign<2;sign++){
  const x=(d+1)%3,y=(d+2)%3;
  const nv=(i,j)=>{let ix=[0,0,0];ix[d]=sign*(axes[d].length-1);ix[x]=i;ix[y]=j;return skin(...ix)};
  for(let i=1;i<axes[x].length;i++)for(let j=1;j<axes[y].length;j++){
    let a=nv(i-1,j-1),b=nv(i,j-1),c=nv(i,j),f=nv(i-1,j);
    if(sign)quad(a,b,c,f);else quad(a,f,c,b);
  }
}
const tofuCount=vs.length,bodyEnd=fs.length;
const dots=[],anchors=[];let anchor;
function ingredient(x,y,z,r,g,b){
  const q=vs.length;
  vs.push([x,y,z,r,g,b]);anchors.push(anchor);
  bind(x,y,H);
  return q;
}
function ring(x,y,z,r,sy,rz,tilt,thick,col){
  anchor=[x,y];
  const co=Math.cos(rz),si=Math.sin(rz),ct=Math.cos(tilt),st=Math.sin(tilt),rows=[];
  const steps=28,phase=random()*T;
  const profile=[[.83,0,.59],[1,.04,.83],[1,.9,.92],[.99,1,1.28],[.74,1,1.38],[.69,.91,.95],[.68,.14,.57],[.69,.01,.55]];
  for(let j=0;j<steps;j++){
    let a=T*j/steps,row=[],rr=r*(1+.054*Math.sin(3*a+phase)+.043*Math.sin(2*a));
    for(let l=0;l<profile.length;l++){
      let [m,t,k]=profile[l];
      let u=m*rr*Math.cos(a),v=sy*m*rr*Math.sin(a),h=(t-.5)*thick+.032*Math.cos(2*a+phase);
      let X=x+co*u-si*(ct*v-st*h),Y=y+si*u+co*(ct*v-st*h),Z=z+st*v+ct*h;
      let b=(.85+.25*Math.cos(a+rz+2.8)+.14*Z)*k;
      row.push(ingredient(X,Y,Z,col[0]*b+(k>1?51:0),col[1]*b+(k>1?19:0),col[2]*b+(k>1?30:0)));
      if(!(j%3)&&l===4)dots.push([X+.22*Z,Y-.17*Z,.235+Z*.19,.38]);
    }rows.push(row);
  }
  for(let j=0;j<steps;j++)for(let l=0;l<profile.length;l++){
    let a=rows[j],b=rows[(j+1)%steps],k=(l+1)%profile.length;quad(a[l],a[k],b[k],b[l]);
  }
}
function ginger(){
  const x=-1.02,y=.82;
  for(let i=0;i<334;i++){
    const a=T*random(),r=.96*Math.sqrt(random()),X=x+Math.cos(a)*r,Y=y+Math.sin(a)*r*.81;
    const h=Math.sqrt(1-r*r)*.74+random()*.16-.03,sz=.075+.114*random(),br=.77+random()*.3+.12*h;
    anchor=[X,Y];
    const vert=(dx,dy,z,b)=>ingredient(X+dx,Y+dy,h+z,b*br*246,b*br*(171+32*h),b*br*(36+48*h));
    const t=vert(0,0,sz,1.18),bt=vert(0,0,-sz,.66),pr=[];
    for(let j=0;j<5;j++){
      const k=j*T/5+a;pr.push(vert(Math.cos(k)*sz*1.1,Math.sin(k)*sz*.83,random()*.08,.9-.16*Math.cos(k+.52)));
    }
    for(let j=0;j<5;j++)fs.push(t,pr[j],pr[(j+1)%5],bt,pr[(j+1)%5],pr[j]);
  }
  dots.push([x+.1,y-.1,1.17,.75]);
}
ginger();
const greens=[[51,128,26],[97,160,34],[135,181,52],[30,117,31],[70,146,25],[165,202,84]];
[
  [-1.28,-.4,.18,.49,.72,-.8,.11,.26,1],[.35,-.86,.17,.48,.72,.05,-.1,.24,5],
  [1.11,.35,.26,.51,.72,.1,.22,.33,3],[.69,-.24,.33,.47,.83,-.42,.45,.28,4],
  [-.66,-.73,.42,.48,.7,.84,.65,.28,3],[-.12,-.46,.54,.41,.75,.73,-.73,.36,1],
  [-1.24,-.21,.51,.51,.67,-.44,.85,.28,4],[1.38,-.31,.18,.385,.8,.85,-.1,.25,2],
  [.51,.24,.71,.55,.74,1.13,.83,.26,0],[.89,-.32,.67,.42,.78,.2,.77,.34,1],
  [-.39,-.15,.90,.49,.76,-.33,1.12,.27,4],[.16,.03,1.03,.5,.82,.55,-.47,.22,3],
  [-1.83,.45,.17,.32,.74,-.77,.16,.22,5],[1.92,.05,.10,.25,.8,.3,.02,.19,0]
].forEach(a=>ring(...a.slice(0,-1),greens[a[8]]));
const V=vs.length,I=new Uint16Array(skinIndices),W=new Float32Array(skinWeights),F=new Uint16Array(fs);
const X=new Float32Array(V),Y=X.slice(),Z=X.slice(),NX=X.slice(),NY=X.slice(),NZ=X.slice(),U=X.slice(),Vt=X.slice(),R=X.slice(),G=X.slice(),Bl=X.slice();
const AO=X.slice(),edgeGlow=X.slice();
for(let q=0;q<vs.length;q++){
  let [a,b,c,r,g,bl]=vs[q];U[q]=42*(a+.27*b+.17*c);Vt[q]=42*(b-.25*a-.93*c);
  if(q>=tofuCount){R[q]=r;G[q]=g;Bl[q]=bl;continue}
  const d1=A/2-Math.abs(a),d2=B/2-Math.abs(b),d3=Math.min(c,H-c);
  edgeGlow[q]=Math.exp(-3.6*(d1+d2))+Math.exp(-3.6*(d1+d3))+Math.exp(-3.6*(d2+d3));
  if(c>=H-.3){
    let occlusion=0;
    for(let [x,y,rad,f] of dots){
      let d=((x-a)**2+(y-b)**2)/(rad*rad);
      if(d<8)occlusion+=f*Math.exp(-1.35*d);
    }
    AO[q]=Math.min(1,1-Math.exp(-occlusion));
  }
}
const noiseSize=512;
function texels(cotton){
  let m=new Float32Array(512*512);
  for(let i=0;i<m.length;i++){
    let x=i&511,y=i>>9;
    let g=(random()+random()+random()-1.5)*(cotton?13:5);
    m[i]=g+(Math.sin(x*.14+Math.sin(y*.13))*Math.sin(y*.085+x*.095))*(cotton?4.2:1.4);
    if(cotton)m[i]+=Math.sin(x*.94+.6*Math.sin(y*.11))*2.5+Math.sin(y*1.16+.6*Math.sin(x*.11))*2.9;
  }
  for(let i=0;i<(cotton?4700:1190);i++){
    let x=random()*512|0,y=random()*512|0,r=(.45+random()**3*1.7)*(cotton?1.44:1),dark=(cotton?38:26)*(.4+random()*.8);
    for(let j=-4;j<=4;j++)for(let k=-4;k<=4;k++){
      let s=(k*k+j*j)/(r*r);if(s<1.7)m[((y+j&511)<<9)+(x+k&511)]-=dark*Math.exp(-s*1.48)*(.9-j/r*.96);
    }
  }
  return m;
}
const silkTex=texels(false),cottonTex=texels(true);
function deform(){
  if(freeMode()){if(kind==="agar")strandSkin();return}
  if(bodies.length){deformFragments();return}
  const stop=garnish?V:tofuCount;
  NX.fill(0);NY.fill(0);NZ.fill(0);
  for(let q=0;q<stop;q++){
    let x=0,y=0,z=0;
    for(let l=offsets[q],end=offsets[q+1];l<end;l++){
      let i=I[l],b=W[l];
      x+=pos[i]*b;y+=pos[i+1]*b;z+=pos[i+2]*b;
    }
    X[q]=x;Y[q]=y;Z[q]=z;
  }
  for(let k=0;k<bodyEnd;k+=3){
    const a=F[k],b=F[k+1],c=F[k+2];
    let x=X[b]-X[a],y=Y[b]-Y[a],z=Z[b]-Z[a],u=X[c]-X[a],v=Y[c]-Y[a],w=Z[c]-Z[a];
    let i=y*w-z*v,j=z*u-x*w,l=x*v-y*u;
    NX[a]+=i;NX[b]+=i;NX[c]+=i;NY[a]+=j;NY[b]+=j;NY[c]+=j;NZ[a]+=l;NZ[b]+=l;NZ[c]+=l;
  }
  const cotton=kind==='cotton';
  for(let q=0;q<tofuCount;q++){
    let x=NX[q],y=NY[q],z=NZ[q],r=1/(Math.sqrt(x*x+y*y+z*z)+1e-12);
    x*=r;y*=r;z*=r;
    NX[q]=x;NY[q]=y;NZ[q]=z;
    let up=Math.max(z,0),key=Math.max(0,-.59*x+.255*y+.76*z);
    let glint=Math.pow(Math.max(0,-.43*x-.4*y+.809*z),46);
    let view=Math.min(1,Math.max(0,-C*y+S*z)),fres=(1-view)**3;
    let near=Math.exp(-Z[q]*1.54),occ=garnish?AO[q]:0;
    let light=188+34*up+24*key-22*x-13*y+12*edgeGlow[q]-25*near-76*occ;
    light+=(cotton?15:54)*glint+fres*15;
    let cream=cotton?1.23:1;
    R[q]=light+8.5*cream-11*near;
    G[q]=light+4.5-5*near-occ*1.5;
    Bl[q]=light-8*cream+6*near-8*occ+Math.max(0,x)*9;
  }
  if(garnish)for(let q=tofuCount;q<stop;q++){
    let a=vs[q][2],x=clamp(vs[q][0]/A+.5,0,1)*(nx-1),y=clamp(vs[q][1]/B+.5,0,1)*(ny-1),i=Math.round(x),j=Math.round(y);
    const m=idx(i,j,nz-1),l=m-3*nx*ny;
    let dx=pos[m]-pos[l],dy=pos[m+1]-pos[l+1],dz=pos[m+2]-pos[l+2];
    let r=a/(Math.sqrt(dx*dx+dy*dy+dz*dz)+1e-7);
    X[q]+=dx*r;Y[q]+=dy*r;Z[q]+=dz*r;
  }
}
// Perspective-free z-buffer. Depth and the projected coordinates recover
// the exact 3D point under a finger, even when the tofu is in mid-air.
const sx=X.slice(),sy=X.slice(),sz=X.slice();
let buffer,depth,owners,bw,bh,px,ox,oy;
function rasterize(pixels,width,height,scale,cx,cy){
  if(!depth||depth.length!==width*height)depth=new Float32Array(width*height);
  if(!owners||owners.length!==depth.length)owners=new Uint16Array(depth.length);
  depth.fill(-1000);pixels.fill(0);
  buffer=pixels;bw=width;bh=height;px=scale;ox=cx;oy=cy;
  if(kind==="egg"){drawEgg();return}
  if(bodies.length){drawTriangles(fragmentMesh,pixels,width,height,scale,cx,cy);return}
  drawTriangles(intact,pixels,width,height,scale,cx,cy);
}
const intact={X,Y,Z,R,G,Bl,U,Vt,sx,sy,sz,V,F,bodyEnd,tofuCount};
function drawTriangles(mesh,pixels,width,height,scale,cx,cy){
  const {X,Y,Z,R,G,Bl,U,Vt,sx,sy,sz,V,F,bodyEnd,tofuCount,ids,crust}=mesh;
  let stop=garnish?V:tofuCount;
  for(let i=0;i<stop;i++){
    sx[i]=cx+X[i]*scale;sy[i]=cy-scale*(S*Y[i]+C*Z[i]);sz[i]=S*Z[i]-C*Y[i];
  }
  const tex=texture();
  for(let k=0,end=garnish?F.length:bodyEnd;k<end;k+=3){
    let i=F[k],j=F[k+1],l=F[k+2],x=sx[i],y=sy[i];
    let a=sx[j]-x,b=sy[j]-y,c=sx[l]-x,d=sy[l]-y,det=a*d-c*b;
    if(k<bodyEnd?det>-.001:Math.abs(det)<.001)continue;
    const lo=Math.max(0,Math.ceil(Math.min(x,sx[j],sx[l]))),hi=Math.min(width-1,Math.floor(Math.max(x,sx[j],sx[l]))),
          y0=Math.max(0,Math.ceil(Math.min(y,sy[j],sy[l]))),y1=Math.min(height-1,Math.floor(Math.max(y,sy[j],sy[l])));
    a/=det;b/=det;c/=det;d/=det;
    for(let v=y0;v<=y1;v++){
      let j1=(lo-x)*d-(v-y)*c,j2=(v-y)*a-(lo-x)*b;
      for(let u=lo,p=v*width+lo;u<=hi;u++,p++,j1+=d,j2-=b){
        let j0=1-j1-j2;
        if(j1<-.00001||j2<-.00001||j0<-.00001)continue;
        let z=sz[i]*j0+sz[j]*j1+sz[l]*j2;
        if(z<=depth[p])continue;
        depth[p]=z;if(ids)owners[p]=ids[i];
        let tx=Math.floor(U[i]*j0+U[j]*j1+U[l]*j2)&511,ty=Math.floor(Vt[i]*j0+Vt[j]*j1+Vt[l]*j2)&511;
        let delta=tex[(ty<<9)+tx];
        if(k>=bodyEnd)delta*=.75;
        else if(crust&&crust[i]>.2)delta+=cottonTex[(ty<<9)+tx]*1.12;
        const q=p*4;
        pixels[q]=R[i]*j0+R[j]*j1+R[l]*j2+delta;
        pixels[q+1]=G[i]*j0+G[j]*j1+G[l]*j2+delta;
        pixels[q+2]=Bl[i]*j0+Bl[j]*j1+Bl[l]*j2+delta;
        pixels[q+3]=mesh.alpha?mesh.alpha[i]*j0+mesh.alpha[j]*j1+mesh.alpha[l]*j2:255;
      }
    }
  }
}
function pick(x,y){
  if(!depth)return;
  let u=Math.round(ox+x*px),v=Math.round(oy+y*px);
  if(u<0||u>=bw||v<0||v>=bh)return;
  let d=depth[u+v*bw];
  if(d< -500)return;
  const h=[x,-S*y-C*d,S*d-C*y];h.part=bodies.length?owners[u+v*bw]:0;return h;
}

// ── materials.js ──
/* Distinct reference geometries and constitutive parameters. Grips & tool
   controls use the same centimetre coordinates for all seven choices. */
const menu={
  silk:{name:'絹ごし豆腐',en:'Tofu',hard:28,damp:33},
  cotton:{name:'木綿豆腐',en:'Tofu',hard:81,damp:69},
  pudding:{name:'プリン',en:'Pudding',hard:22,damp:17},
  konjac:{name:'こんにゃく',en:'Konjac',hard:72,damp:11},
  agar:{name:'ところてん',en:'Tokoroten',hard:37,damp:31},
  slime:{name:'スライム',en:'Slime',hard:9,damp:81},
  egg:{name:'生卵',en:'Raw egg',hard:31,damp:49}
};
function tofu(){return kind==='silk'||kind==='cotton'}
function freeMode(){return kind==='egg'||kind==='agar'}
const regularRef=ref.slice(),regularEdges=edges.slice(),restVolume=new Float64Array(hex.length/8);
let molded=false;
function mold(x,y,z){
  if(!molded)return [cs*x-sn*y,sn*x+cs*y,z];
  let a=x*2/A,b=y*2/B,t=z/H;
  if(kind==='konjac'){
    const X=6.07*a,Y=3.76*b;
    return [cs*X-sn*Y,sn*X+cs*Y,3.83*t];
  }
  // Map the square lattice to a circular cross section, keeping its
  // Jacobian positive inside each element.
  const u=a*Math.sqrt(1-b*b*.5),v=b*Math.sqrt(1-a*a*.5);
  const r2=u*u+v*v;
  if(kind==='pudding'){
    const r=5.32-1.43*t+.09*Math.sin(PI*t)-.15*t**12;
    return [r*u,r*v,6.04*t-.11*t**10*r2];
  }
  const r=6.38*Math.sqrt(1-.88*t*t)*(.986+.032*Math.sin(2*a+1.8*b)+.043*Math.sin(5*b-2*a)*(1-t));
  return [r*u+.49*t,v*r*.91-.19*t,5.39*t*(1-.074*r2)];
}
function setShape(){
  molded=!tofu()&&!freeMode();
  ref.set(regularRef);edges.set(regularEdges);
  if(!molded)return;
  for(let j=0;j<n;j++){
    const [x,y,z]=nPos(regularRef,j);
    ref.set(mold(cs*x+sn*y,cs*y-sn*x,z),j*3);
  }
  for(let k=0;k<edges.length;k+=4){
    const i=edges[k],j=edges[k+1];
    edges[k+2]=Math.hypot(ref[i]-ref[j],ref[i+1]-ref[j+1],ref[i+2]-ref[j+2]);
  }
  for(let k=0;k<hex.length;k+=8){
    const d=[[0,0,0],[0,0,0],[0,0,0]];
    for(let j=0;j<8;j++)for(let l=0;l<3;l++)for(let i=0;i<3;i++)
      d[l][i]+=(j&(1<<l)?1:-1)*ref[hex[k+j]+i];
    restVolume[k/8]=vDot(d[0],vCross(d[1],d[2]));
  }
}
function newMaterial(up){
  if(freeMode()){startFree(up);return}
  if(molded){
    knifeCells=materialCells();proxies();partition(label.slice(),-1,true);
  }
}
function adjustSolids(){
  if(kind==='slime')return [.40,.29,.77];
  if(kind==='konjac')return [1.19,1.22,1.1];
  if(kind==='pudding')return [.97,1.01,.97];
  return [1,1,1];
}
function wetTexture(k){
  const a=new Float32Array(512*512);
  if(k==='pudding'||k==='slime'||k==='agar')for(let q=0;q<a.length;q++)a[q]=2.6*(random()-.5);
  if(k==='konjac')for(let q=0;q<a.length;q++)a[q]=(random()+random()-1)*9+Math.sin((q&511)*.51)*Math.cos((q>>9)*.14)*1.5;
  const count=k==='slime'?240:k==='konjac'?3450:k==='pudding'?230:130;
  for(let i=0;i<count;i++){
    const cx=random()*512|0,cy=random()*512|0,r=.5+(k==='slime'?4.6:2.75)*random()**3;
    const v=.45+random()*.65,tilt=random()-.5;
    for(let j=-7;j<=7;j++)for(let z=-7;z<=7;z++){
      const yy=j/r,xx=(z+tilt*j)/r;
      const q=((cy+j&511)<<9)+(cx+z&511);
      const t=yy*yy+xx*xx*(k==='konjac'?1.49:1);
      if(k==='konjac')a[q]+=v*(i%7===0?48:-114)*clamp(1.12-t,0,1);
      else if(k==='slime')a[q]+=v*(-24*Math.exp(-t)+Math.exp(-9*(t-.68)**2)*(-57*yy+14)+86*Math.exp(-15*((xx+.3)**2+(yy+.43)**2)));
      else a[q]-=v*(k==='pudding'?12:18)*Math.exp(-t);
    }
  }
  return a;
}
const flavors={};
function texture(){
  if(tofu())return kind==='cotton'?cottonTex:silkTex;
  return flavors[kind]||(flavors[kind]=wetTexture(kind));
}
// Half-vector highlights and broad window reflections on wet surfaces.
function wetLight(x,y,z){
  const h=.45*x+.18*y;
  const band=Math.max(0,1-Math.abs(x+.39-.09*y)*7.4);
  const arc=Math.max(0,1-Math.abs(z-.885-.09*x)*20);
  return 126*Math.max(0,-.42*x-.495*y+.761*z)**79
    +82*Math.max(0,.631*x-.459*y+.625*z)**132+
    27*Math.max(0,-.24*x-.18*y+.954*z)**18+
    54*band**3*clamp(1.85*z+.46,0,1)*clamp(-y*2.2,0,1)+
    37*arc*clamp(.16-h*5,0,1)*clamp(-y*3,0,1);
}
function shadeMold(m,q,x,y,z){
  const view=clamp(-C*y+S*z,0,1),rim=(1-view)**3;
  const sky=Math.max(0,z),key=Math.max(0,-.59*x+.255*y+.76*z);
  const foot=Math.exp(-Math.max(0,m.Z[q])*1.65);
  const r=m.rest[q],torn=m.crust[q],gloss=wetLight(x,y,z)*(1-.86*torn);
  let R,G,B;
  if(kind==='pudding'){
    const h=r/6.04,u=m.U[q]*.04,v=m.Vt[q]*.045;
    const wave=.013*Math.sin(u+v)+.019*Math.cos(1.92*u-.7*v)+.01*Math.sin(4*u-2.7*v);
    const edge=h+wave-.882,car=clamp((edge+.021)*17,0,1);
    let l=.827+.115*sky+.17*key-.11*x-.03*y-.146*foot-.115*torn;
    const amber=clamp((edge+.13)*6.1,0,1);
    let light=gloss*(.34+.77*car)+rim*17;
    const syrup=.69+.35*sky+.29*key-.083*x+.015*Math.sin(1.2*u-.48*v);
    // Window glint on the curved caramel meniscus.
    const ax=m.X[q],ay=m.Y[q];
    light+=car*(31*Math.exp(-.82*((ax+1.65)**2+(ay-1.57)**2))+
      61*Math.exp(-1.2*(ax+1.71)**2-13*(ay-1.82-.2*ax)**2));
    R=l*(266-14*amber)*(1-car)+(109+16*sky)*syrup*car+light;
    G=l*(211-62*amber)*(1-car)+(32+10*sky)*syrup*car+light*.90;
    B=l*(121-65*amber)*(1-car)+(9+6*sky)*syrup*car+light*.84;
  }else if(kind==='konjac'){
    const base=102+32*sky+23*key-13*x-21*foot-19*torn+27*rim;
    R=base+10+gloss*.81;G=base+4+gloss*.87;B=base-5+gloss*.95;
  }else{
    const l=clamp(.42+.26*sky+.23*key-.28*x+.18*y-.11*foot,0,1);
    const trans=clamp(1-r/4.8,0,1),light=gloss*1.36+rim*68;
    R=4+20*l+25*trans+light*.9;G=99+112*l+40*trans+light;B=109+96*l+17*trans+light;
    m.alpha[q]=clamp(211+46*rim+gloss-65*trans,130,255);
  }
  m.R[q]=R;m.G[q]=G;m.Bl[q]=B;
}
function caramel(ctx){
  ctx.save();ctx.scale(1,S);
  const g=ctx.createRadialGradient(-1,1,.3,0,0,6.4);
  g.addColorStop(0,'#4e120b');g.addColorStop(.8,'#882602');g.addColorStop(.95,'#b74508');g.addColorStop(1,'#d2782c');
  ctx.beginPath();
  for(let i=0;i<160;i++){
    const a=i*T/160,r=6.01+.15*Math.sin(a*5)+.068*Math.cos(3*a);
    ctx.lineTo(Math.cos(a)*r,Math.sin(a)*r);
  }
  ctx.closePath();ctx.fillStyle=g;ctx.fill();ctx.strokeStyle='#80350ba1';ctx.lineWidth=.054;ctx.stroke();
  ctx.lineWidth=.057;ctx.strokeStyle='#ffdc9d';ctx.lineCap='round';
  for(let [a,b] of [[1.9,2.34],[2.39,2.46],[.15,.27],[3.52,3.84]]){
    ctx.beginPath();
    for(let i=a;i<=b;i+=.012){let r=5.925+.15*Math.sin(i*5)+.068*Math.cos(3*i);ctx.lineTo(r*Math.cos(i),r*Math.sin(i))}
    ctx.stroke();
  }
  ctx.restore();
}

// ── free.js ──
/* The noodles are elastic rods, not a block. Egg white and spilled yolk
   use a constrained particle fluid. Unbroken yolk has a cohesive rest
   shape that can be removed independently of the viscous albumen. */
const perRod=18,rodCount=n/perRod,yolkSize=126;
let eggRest, yolkOpen=false,fluidTime=0;
function freeGroups(lists){
  bodies=lists.map((ids,k)=>{
    for(let j of ids)label[j]=k;
    return {ids,R:dirs.slice()};
  });
  for(let b of bodies)freeCenter(b);
  revision++;
}
function freeCenter(b){
  let x=0,y=0,z=0,u=0,v=0,w=0;
  for(let j of b.ids){let i=j*3;x+=pos[i];y+=pos[i+1];z+=pos[i+2];u+=vel[i];v+=vel[i+1];w+=vel[i+2]}
  const m=1/b.ids.length;
  b.x=x*m;b.y=y*m;b.z=z*m;b.u=u*m;b.v=v*m;b.w=w*m;
}
function startFree(up){
  yolkOpen=false;fluidTime=0;
  if(kind==='agar'){
    for(let j=0;j<n;j++){
      const k=j/perRod|0,t=j%perRod/(perRod-1),row=k%8,layer=k/8|0;
      const phase=k*2.39997,L=11.2+.8*Math.cos(phase);
      const a=(t-.5)*L+.74*Math.sin(k*1.755);
      const b=(row-3.5)*.69+.81*Math.sin(t*6.8+phase*.69)+1.15*Math.sin(t*3.6+layer*1.99);
      const angle=-.46+.22*Math.sin(phase)+.23*(layer-1);
      ref.set([a*Math.cos(angle)-b*Math.sin(angle),a*Math.sin(angle)+b*Math.cos(angle),
        .34+.87*layer+.093*row+.38*Math.cos(phase+6*t)],3*j);
    }
  }else{
    // Fibonacci sampling of a shallow spherical cap and a flat spiral.
    for(let j=0;j<n;j++){
      const yolk=j<yolkSize,k=yolk?j:j-yolkSize,t=(k+.5)/(yolk?yolkSize:n-yolkSize),a=k*2.399963;
      const d=yolk?2.49*Math.sqrt(t):Math.sqrt(5.6+37*t)*(1+.048*Math.cos(3*a)+.053*Math.sin(5*a));
      const x=d*Math.cos(a),y=d*Math.sin(a);
      const z=yolk?.57+(2.46*Math.sqrt(1-t))*(.06+.94*((k*37)%97)/96):.41+.15*Math.cos(a*2.65);
      ref.set([x,y,z],3*j);
    }
  }
  pos.set(ref);for(let j=2;j<pos.length;j+=3)pos[j]+=up;
  if(kind==='egg'){
    eggRest=vAvg(Array.from({length:yolkSize},(_,j)=>nPos(ref,j)));
    freeGroups([Array.from({length:yolkSize},(_,i)=>i),Array.from({length:n-yolkSize},(_,i)=>i+yolkSize)]);
  }else freeGroups(Array.from({length:rodCount},(_,k)=>Array.from({length:perRod},(_,i)=>i+k*perRod)));
}
function centerFree(id=0){
  const b=bodies[id]||bodies[0];
  if(kind==='agar')return nPos(pos,b.ids[b.ids.length>>1]);
  let best=-Infinity,index=b.ids[0];
  for(let j of b.ids){
    const i=3*j,m=pos[i+2]-.28*((pos[i]-b.x)**2+(pos[i+1]-b.y)**2);
    if(m>best){best=m;index=j}
  }
  return nPos(pos,index);
}
function gripFree(hit,id){
  const j=nearest(...hit,id),piece=label[j],pt=nPos(pos,j);
  notice='';shake=0;grab=null;
  return grip={piece,closest:j,at:pos.slice(),point:pt,span:kind==='agar'?.55:1.24,
    x:0,z:0,dx:0,dz:0,squeeze:0,crush:0,time:0,failed:'',damage:0,broken:false};
}
function splitRod(id,j){
  const groups=bodies.map(b=>b.ids),ids=groups[id];
  if(ids.length<2)return false;
  const m=clamp(ids.indexOf(j),1,ids.length-1);
  groups.splice(id,1,ids.slice(0,m),ids.slice(m));
  freeGroups(groups);kitchen.tear(false);return true;
}
function openYolk(){
  if(yolkOpen)return;
  yolkOpen=true;kitchen.tear(true);
  const b=bodies[0];
  for(let j of b.ids){
    const i=3*j;
    vel[i]+=7.7*(pos[i]-b.x);vel[i+1]+=7.7*(pos[i+1]-b.y);
    vel[i+2]=Math.min(vel[i+2],0);
  }
  notifyBreak('黄身の膜が破れました');
}
function fingersFree(){
  const g=grip;
  if(!g)return;
  if(demo){
    demo.t+=dt;
    const t=clamp((demo.t-.28)/.68,0,1);
    g.dz=t*t*(3-2*t)*6.1;g.dx=.78*t;
    if(demo.t>2.22){endGrip();return}
  }
  g.time+=dt;g.squeeze+=(pressure*.01-g.squeeze)*.145;
  g.x+=clamp((g.dx-g.x)*.17,-.14,.14);g.z+=clamp((g.dz-g.z)*.17,-.133,.133);
  if(g.failed)return;
  const egg=kind==='egg',yolk=egg&&g.piece===0&&!yolkOpen;
  const slip=egg?(yolk?.21:.82):.143;
  const crush=egg?.414+stiffness*.003:.63+stiffness*.0035;
  if(g.squeeze>crush&&(!egg||yolk))g.crush+=dt*(5+13*(g.squeeze-crush));
  else g.crush=Math.max(0,g.crush-dt*1.6);
  if(g.crush>=1){
    if(yolk)openYolk();
    else if(splitRod(g.piece,g.closest))notifyBreak('挟んだところで切れました');
    else notifyBreak('箸から落ちました');
    g.failed='crush';return;
  }
  if(g.z>.42&&g.squeeze<slip&&g.time>.118||egg&&!yolk&&g.z>1.74){
    g.failed='slip';notifyBreak(egg&&!yolk?'液体が箸先から流れ落ちました':'滑り落ちました。挟む力を少し上げてください');return;
  }
  for(let j of bodies[g.piece].ids){
    let i=3*j,d=(g.at[i]-g.point[0])**2+(g.at[i+1]-g.point[1])**2+(g.at[i+2]-g.point[2])**2;
    let w=egg?Math.exp(-d/(yolk?4:1.4)):j===g.closest?1:Math.abs(j-g.closest)===1?.13:0;
    if(w<.008)continue;
    const f=Math.min(1,g.squeeze*5)*w*(egg?.44:.81);
    const pinch=egg?.2*g.squeeze*(g.at[i]-g.point[0]):0;
    pos[i]+=f*clamp(g.at[i]+g.x-pinch-pos[i],-1.1,1.1);
    pos[i+1]+=f*clamp(g.at[i+1]-pos[i+1],-1.1,1.1);
    pos[i+2]+=f*clamp(g.at[i+2]+g.z-pos[i+2],-1.1,1.1);
  }
}
function rodLink(i,j,length,k){
  const x=pos[j]-pos[i],y=pos[j+1]-pos[i+1],z=pos[j+2]-pos[i+2];
  const dist=Math.sqrt(x*x+y*y+z*z)+1e-7;
  const d=(dist-length)*.5*k/dist;
  pos[i]+=x*d;pos[i+1]+=y*d;pos[i+2]+=z*d;
  pos[j]-=x*d;pos[j+1]-=y*d;pos[j+2]-=z*d;
}
function rodConstraints(pass){
  const h=stiffness*.01;
  for(let b of bodies){
    const ids=b.ids,l=ids.length;
    for(let k=0;k<l-1;k++){
      const r=pass%2===0?k:l-2-k,i=ids[r]*3;
      rodLink(i,i+3,.772,.85+.145*h);
      if(r<l-2)rodLink(i,i+6,1.519,.041+.26*h);
      if(r<l-3)rodLink(i,i+9,2.22,.009+.036*h);
    }
  }
}
function freePairs(egg){
  pairCount=0;buckets.fill(-1);
  for(let j=0;j<n;j++){
    const i=j*3,x=pos[i],y=pos[i+1],z=pos[i+2];
    const cell=(Math.floor(x)+16)+32*(Math.floor(y)+16)+1024*(Math.floor(z)+4);
    for(let a=-1024;a<=1024;a+=1024)for(let b=-32;b<=32;b+=32)for(let c=-1;c<=1;c++){
      let k=buckets[(cell+a+b+c)&32767];
      while(k!==-1){
        if(egg?(yolkOpen||j>=yolkSize):label[j]!==label[k]||j-k>2){
          const l=3*k,r=(x-pos[l])**2+(y-pos[l+1])**2+(z-pos[l+2])**2;
          if(r<1){pairs[pairCount++]=i;pairs[pairCount++]=l}
        }
        k=links[k];
      }
    }
    links[j]=buckets[cell&32767];buckets[cell&32767]=j;
  }
}
function freeCollide(egg,pass){
  for(let k=0;k<pairCount;k+=2){
    const i=pairs[k],j=pairs[k+1],x=pos[i]-pos[j],y=pos[i+1]-pos[j+1],z=pos[i+2]-pos[j+2];
    const r=egg?(j<yolkSize*3?(yolkOpen?.695:.86):.756):.576;
    const d=Math.sqrt(x*x+y*y+z*z)+.000001;
    if(d>=r&&!egg)continue;
    // Gentle surface tension and pairwise viscosity keep the liquid together.
    const fl=egg&&d>=r;
    const move=fl?-.0029*(1-d)/d:((r-d)/d)*(egg?.286:.392);
    const damp=egg?.034+damping*.00081:.047;
    for(let a=0;a<3;a++){
      let u=i+a,v=j+a;
      const t=(pos[u]-pos[v])*move-damp*((pos[u]-prev[u])-(pos[v]-prev[v]));
      pos[u]+=t;pos[v]-=t;
    }
  }
}
function freeStep(){
  const egg=kind==='egg',visc=Math.exp(-dt*(egg?5.9+damping*.13:.84+damping*.067));
  fluidTime+=dt;if(notice)noticeAge+=dt;
  const jolt=shake&&[144,110,76,42].includes(shake)?(shake===144||shake===76?1:-1):0;
  if(shake)shake--;
  if(grab){grab.x+=(grab.dx-grab.x)*.19;grab.z+=(grab.dz-grab.z)*.19}
  prev.set(pos);
  const yolk=bodies[0];
  for(let j=0;j<n;j++){
    const i=j*3;
    if(jolt)vel[i]+=jolt*(egg?(j<yolkSize?47:18):48*Math.cos(.19*j));
    for(let a=0;a<3;a++){
      pos[i+a]+=dt*vel[i+a]*visc;
      if(egg&&j<yolkSize&&!yolkOpen){
        const t=a===0?yolk.x+yolk.u*dt:a===1?yolk.y+yolk.v*dt:yolk.z+yolk.w*dt;
        pos[i+a]+=(.048+.0014*stiffness)*(t+ref[i+a]-eggRest[a]-pos[i+a]);
      }
    }
    pos[i+2]-=gravity*oneG;
    if(grab&&label[j]===grab.piece){
      let w=grab.weight[j];
      if(!egg)w=w**6;
      pos[i]+=.47*w*(grab.at[i]+grab.x-pos[i]);
      pos[i+1]+=.39*w*(grab.at[i+1]-pos[i+1]);
      pos[i+2]+=.49*w*(grab.at[i+2]+grab.z-pos[i+2]);
    }
  }
  fingersFree();
  freePairs(egg);impact=0;
  for(let pass=0;pass<(egg?2:4);pass++){
    if(!egg)rodConstraints(pass);
    freeCollide(egg,pass);
    for(let j=0;j<n;j++){
      const i=3*j,r=Math.sqrt(pos[i]*pos[i]+pos[i+1]*pos[i+1]);
      if(r>10.35){pos[i]*=10.35/r;pos[i+1]*=10.35/r}
      const h=floor(pos[i],pos[i+1])+(egg?(j<yolkSize?(yolkOpen?.29:.49):.21):.286);
      if(pos[i+2]<h){
        impact=Math.max(impact,-vel[i+2]);
        const friction=egg?.088:.185;
        pos[i]+=(prev[i]-pos[i])*friction;pos[i+1]+=(prev[i+1]-pos[i+1])*friction;
        pos[i+2]=h;
      }
    }
  }
  let e=0;
  for(let i=0;i<pos.length;i++){
    vel[i]=clamp((pos[i]-prev[i])/dt,-142,142);e+=vel[i]**2;
  }
  for(let b of bodies)freeCenter(b);
  if(egg&&!yolkOpen&&impact>57+stiffness*.28&&fluidTime>.085)openYolk();
  return e/n;
}
function previewFree(s,b){
  s.b=b;s.cuts=[];s.reason='';
  const a=s.a,dx=b[0]-a[0],dy=b[1]-a[1],len=Math.hypot(dx,dy);
  if(len<.22){s.reason='切りたい方向へドラッグ';return s}
  const u=dx/len,v=dy/len;
  const d=p=>(p[0]-a[0])*v-(p[1]-a[1])*u;
  const t=p=>(p[0]-a[0])*u+(p[1]-a[1])*v;
  const point=q=>[a[0]+q*u,a[1]+q*v];
  const hits=[];
  if(kind==='egg'){
    if(yolkOpen){s.reason='黄身の膜はすでに破れています';return s}
    const c=bladeProjection([bodies[0].x,bodies[0].y,bodies[0].z]);
    const r=2.56,dist=d(c),mid=t(c);
    const chord=Math.sqrt(Math.max(0,r*r-dist*dist));
    if(chord>.1&&mid+chord>0&&mid-chord<len){
      hits.push({q:mid-chord},{q:mid+chord});
    }else s.reason='黄身を横切るように線を引いてください';
  }else{
    for(const group of bodies)for(let k=1;k<group.ids.length;k++){
      let i=group.ids[k-1],j=group.ids[k];
      const p=bladeProjection(nPos(pos,i)),z=bladeProjection(nPos(pos,j));
      let left=d(p),right=d(z);
      if((left<0)===(right<0))continue;
      const f=left/(left-right),q=t(p)*(1-f)+t(z)*f;
      if(q>=-.14&&q<=len+.14)hits.push({q,i,j});
    }
    if(!hits.length)s.reason='ところてんを横切るように線を引いてください';
  }
  if(hits.length){
    const lo=Math.min(...hits.map(x=>x.q)),hi=Math.max(...hits.map(x=>x.q));
    s.cuts.push({a:point(lo-.26),b:point(hi+.26),hits});
  }
  return s;
}
function quickFree(){
  let x=kind==='egg'?bodies[0].x:0;
  if(kind==='agar'){
    let b=bodies.reduce((a,b)=>a.ids.length>b.ids.length?a:b);
    const q=b.ids[b.ids.length>>1];
    if(b.ids.length>1)x=.5*(pos[3*q]+pos[3*(q-1)]);
  }
  return previewFree(beginBlade([x,-20]),[x,10]);
}
function cutFree(s){
  if(!s?.cuts.length)return 0;
  knifeStack.push({p:pos.slice(),v:vel.slice(),groups:bodies.map(b=>b.ids.slice()),open:yolkOpen});
  if(knifeStack.length>16)knifeStack.shift();
  if(kind==='egg'){openYolk();return 1}
  const cuts=new Set(s.cuts[0].hits.map(h=>h.j)),out=[];
  for(let b of bodies){
    let group=[];
    for(let j of b.ids){
      if(cuts.has(j)&&group.length){
        out.push(group);group=[];
        const k=3*j;
        for(let a=0;a<2;a++){
          const sep=pos[k+a]-pos[k-3+a];
          pos[k+a]+=.24*sep;pos[k-3+a]-=.24*sep;
          vel[k+a]+=24*sep;vel[k-3+a]-=24*sep;
        }
      }
      group.push(j);
    }
    out.push(group);
  }
  freeGroups(out);
  return cuts.size;
}
function undoFree(){
  const s=knifeStack.pop();if(!s)return false;
  pos.set(s.p);prev.set(s.p);vel.set(s.v);yolkOpen=s.open;
  freeGroups(s.groups);grip=grab=demo=knifeAction=stroke=null;shake=0;return true;
}
// Sample each rod with a smooth tangent and a parallel transported,
// rounded-square cross-section. Duplicate its two ends after snipping.
let rodMesh;
function strandSkin(){
  const sides=12;
  if(!rodMesh||rodMesh.revision!==revision){
    const total=(2*n+3*bodies.length)*sides,mesh={revision,V:total,tofuCount:total,ids:new Uint16Array(total)};
    for(let k of ['X','Y','Z','R','G','Bl','U','Vt','sx','sy','sz','alpha'])mesh[k]=new Float32Array(total);
    const indices=[];let start=0;
    for(let b of bodies){
      const rings=b.ids.length*2+3;
      for(let h=0;h<rings-1;h++)for(let a=0;a<sides;a++){
        const i=start+h*sides+a,j=start+h*sides+(a+1)%sides;
        indices.push(i,j+sides,j,i,i+sides,j+sides);
      }
      start+=rings*sides;
    }
    mesh.bodyEnd=indices.length;mesh.F=new Uint32Array(indices);rodMesh=mesh;
  }
  let q=0;
  const m=fragmentMesh=rodMesh;
  for(let id=0;id<bodies.length;id++){
    const b=bodies[id],a=b.ids.map(i=>nPos(pos,i)),end=a.length-1;
    let last=null;
    for(let j=-2;j<=2*end+2;j++){
      const k=clamp(Math.floor(j/2),0,end);
      let p=a[k],prev=a[Math.max(0,k-1)],nxt=a[Math.min(end,k+1)];
      let tangent=end?vUnit(vSub(nxt,prev)):[cs,sn,0],rad=1;
      if(j<0||j>2*end){
        const outer=j===-2||j===2*end+2;
        p=vAdd(p,vMul(tangent,(j<0?-1:1)*(outer?.258:.233)));rad=outer?.005:.82;
      }else if(j%2){
        let f=a[Math.min(end,k+2)];
        p=vAdd(vMul(vAdd(p,nxt),.5625),vMul(vAdd(prev,f),-.0625));
        tangent=vUnit(vSub(nxt,a[k]));
      }
      let side=vUnit(vCross(tangent,last||[0,0,1]));
      if(vDot(side,side)<.1)side=vUnit(vCross(tangent,[1,0,0]));
      const up=last=vUnit(vCross(side,tangent));
      const amber=.91+.079*rough(b.ids[0]/perRod|0);
      for(let h=0;h<sides;h++,q++){
        const angle=(h+.02)*T/sides,co=Math.cos(angle),si=Math.sin(angle);
        const len=.29*rad/Math.pow(co**4+si**4,.25);
        const x=side[0]*co+up[0]*si,y=side[1]*co+up[1]*si,z=side[2]*co+up[2]*si;
        m.X[q]=p[0]+x*len;m.Y[q]=p[1]+y*len;m.Z[q]=p[2]+z*len;m.ids[q]=id;
        const white=wetLight(x,y,z)*.83+57*Math.pow(Math.max(0,-.19*x-.67*y+.72*z),29);
        const base=amber*(.81+.16*z-.08*x-.15*Math.exp(-p[2]*.75)+.048*Math.sin(j*.91+h));
        m.R[q]=246*base+white;m.G[q]=231*base+white;m.Bl[q]=181*base+white;
        m.alpha[q]=clamp(129+white+52*(1-Math.abs(-C*y+S*z)),123,255);
        m.U[q]=h*3;m.Vt[q]=q;
      }
    }
  }
}
// Screen-space fluid surface. Compact kernels reconstruct thickness from
// moving particles. The boundary normal comes from the thickness gradient.
let liquidField,liquidDepth;
function fluidLayer(lo,hi,id){
  if(!liquidField||liquidField.length!==depth.length){
    liquidField=new Float32Array(depth.length);liquidDepth=liquidField.slice();
  }
  const D=liquidField,L=liquidDepth,white=id===1;
  D.fill(0);L.fill(0);
  const w=bw,ry=(white?.71:.775)*px,rx=1.19*px;
  let minX=w,minY=bh,maxX=0,maxY=0;
  for(let j=lo;j<hi;j++){
    const i=j*3,x=ox+px*pos[i],y=oy-px*(pos[i+1]*S+pos[i+2]*C),z=pos[i+2]*S-pos[i+1]*C;
    const left=Math.max(2,Math.floor(x-rx)),right=Math.min(w-3,Math.ceil(x+rx));
    const bottom=Math.min(bh-3,Math.ceil(y+ry)),top=Math.max(2,Math.floor(y-ry));
    minX=Math.min(minX,left);minY=Math.min(minY,top);maxX=Math.max(maxX,right);maxY=Math.max(maxY,bottom);
    for(let v=top;v<=bottom;v++){
      let t=1-((v-y)/ry)**2;
      for(let u=left,k=v*w+left;u<=right;u++,k++){
        let f=t-((u-x)/rx)**2;if(f<=0)continue;
        const a=f*f*f;
        D[k]+=a;L[k]+=a*z;
      }
    }
  }
  for(let v=minY;v<=maxY;v++)for(let u=minX,k=v*w+minX;u<=maxX;u++,k++){
    let d=D[k];if(d<.223)continue;
    const z=L[k]/d+.33;
    if(!white&&depth[k]>z+.85)continue;
    const dx=(D[k+1]-D[k-1])*px*.5,dy=(D[k+w]-D[k-w])*px*.5;
    const edge=Math.max(0,1.13-d),factor=(white?.157:.21)*(.17+.96*edge**2);
    const x=-dx*factor,y=-dy*factor;
    const light=clamp(1.25-1.28*d,0,1),glint=clamp((x*-.66-y*.7-.06)*4,0,1);
    const spec=glint**2*(126+42*light)+Math.max(0,1-Math.abs(x-.18)*10)*Math.max(0,1-Math.abs(y-.09)*9)*81;
    const line=clamp(1-Math.abs(d-.252)*16,0,1);
    const phase=22*Math.sin(u/px*.83+Math.sin(v/px*.92))+.52*dx-.22*dy;
    const p=4*k;
    if(white){
      const haze=Math.min(1.2,d*.53);
      const tone=spec-line*71-48*light+phase*.29;
      buffer[p]=214+tone+12*haze;buffer[p+1]=205+tone+16*haze;buffer[p+2]=162+tone+24*haze;
      buffer[p+3]=(64+58*haze+spec*1.55+85*light+line*52)*clamp((d-.223)*25,0,1);
    }else{
      const shade=32*light+63*line;
      buffer[p]=255+spec-shade;buffer[p+1]=138+phase*.49+spec-shade;buffer[p+2]=1+spec*.97;
      buffer[p+3]=242;
    }
    owners[k]=id;depth[k]=z;
  }
}
// Reconstruct the elastic membrane from the measured width and height of
// the yolk. The deflection of each quadrant perturbs its contour.
function membrane(){
  const b=bodies[0];let x2=0,y2=0,z2=0,xz=0,yz=0,top=-Infinity;
  for(let j=0;j<yolkSize;j++){
    let x=pos[3*j]-b.x,y=pos[3*j+1]-b.y,z=pos[3*j+2]-b.z;
    x2+=x*x;y2+=y*y;z2+=z*z;xz+=x*z;yz+=y*z;top=Math.max(top,z);
  }
  let rx=clamp(2.22*Math.sqrt(x2/yolkSize),1,3.85),ry=clamp(2.22*Math.sqrt(y2/yolkSize),1,3.85);
  let rz=clamp(.86*top+.4+.48*Math.sqrt(z2/yolkSize),1.21,3.8);
  let sy=Math.hypot(S*ry,C*rz),xy=clamp(-xz/(x2+.01),-.41,.41);
  const x0=ox+b.x*px,y0=oy-(S*b.y+C*(b.z+.11))*px;
  const left=Math.max(0,Math.floor(x0-px*rx*1.05)),right=Math.min(bw-1,Math.ceil(x0+px*rx*1.05));
  const bottom=Math.min(bh-1,Math.ceil(y0+px*(sy+1.3))),first=Math.max(0,Math.floor(y0-px*(sy+1.3)));
  for(let v=first;v<=bottom;v++)for(let u=left,k=v*bw+left;u<=right;u++,k++){
    const x=(u-x0)/(px*rx),y=((v-y0)/px-xy*x*rx)/sy;
    const f=1-x*x-y*y;if(f<=0)continue;
    let z=Math.sqrt(f),shineX=x+.34,shineY=y+.55;
    let light=clamp(.53-.19*x-.33*y+.32*z,0,1.2),shade=Math.max(0,.25-z)*3.6;
    let glint=136*Math.exp(-33*(shineX**2+1.9*shineY**2))+84*Math.exp(-97*((x-.56)**2+(y+.44)**2));
    const u1=x+.412-.19*(y+.55),v1=y+.54-.31*(x+.42);
    if(Math.abs(u1)<.18&&Math.abs(v1)<.086&&Math.abs(u1)>.012)glint+=127*clamp((.086-Math.abs(v1))*65,0,1);
    glint+=83*Math.exp(-1850*(z-.25)**2)*clamp(-x-y,0,1);
    const p=k*4;
    buffer[p]=217+58*light+glint-52*shade;
    buffer[p+1]=54+113*light+glint-43*shade;
    buffer[p+2]=3+21*light+glint+9*shade;
    buffer[p+3]=255;owners[k]=0;
    depth[k]=S*(b.z+.11)-C*b.y+z*(ry*rz/sy)+y*S*C*(ry*ry-rz*rz)/sy;
  }
}
function drawEgg(){
  fluidLayer(yolkSize,n,1);
  // Small air bubbles travel with their own patch of egg white.
  for(let j=yolkSize+2;j<n;j+=4){
    const i=3*j,u=ox+px*pos[i],v=oy-px*(S*pos[i+1]+C*pos[i+2]);
    const rad=px*(.043+.14*rough(j)**2);
    for(let y=Math.max(0,Math.floor(v-rad));y<=Math.min(bh-1,v+rad);y++)for(let x=Math.max(0,Math.floor(u-rad));x<=Math.min(bw-1,u+rad);x++){
      const k=x+y*bw;if(depth[k]<-500)continue;
      const a=(x-u)/rad,b=(y-v)/rad,r=a*a+b*b;if(r>1)continue;
      const g=buffer[4*k+1]+(r>.68?-49:12)+(a<0&&b<0&&r>.25?97:0);
      buffer[4*k]=g+8;buffer[4*k+1]=g;buffer[4*k+2]=g-21;buffer[4*k+3]=167;
    }
  }
  if(yolkOpen)fluidLayer(0,yolkSize,0);else membrane();
}
function freeShadow(ctx){
  ctx.save();
  if(kind==='egg'){
    if(!yolkOpen){
      const b=bodies[0];
      ctx.translate(b.x+.38+.24*b.z,-S*(b.y-.1*b.z-.59));ctx.scale(1,S);
      const g=ctx.createRadialGradient(0,0,1.5,0,0,3.93);
      g.addColorStop(0,'rgba(119,52,3,'+(.62/(.44+b.z*.43))+')');g.addColorStop(1,'#b85b0700');
      ctx.fillStyle=g;ctx.fillRect(-4,-4,8,8);
    }
  }else{
    ctx.lineJoin=ctx.lineCap='round';ctx.lineWidth=.86;ctx.strokeStyle='#8b591e4f';
    for(let b of bodies){
      ctx.beginPath();
      for(let j of b.ids){const i=3*j;ctx.lineTo(pos[i]+pos[i+2]*.18,-S*pos[i+1]+.12*pos[i+2])}
      ctx.stroke();
    }
  }
  ctx.restore();
}

// ── fragments.js ──
/* Build a closed skin on either side of every crack. Neighbouring masses
   of the same fragment share vertices, but torn faces are independent. */
let fragmentMesh=null;
function buildFragments(){
  const sub=bodies.length<60?3:2,dims=[nx,ny,nz],step=[1,nx,nx*ny],size=[A,B,H];
  const verts=[],tris=[];
  if(knifeCells)skinCells(verts,tris);
  else for(let id=0;id<bodies.length;id++){
    const map=new Map();
    function vertex(a,b,c,cut){
      const key=a+(b+c*64)*64;
      if(map.has(key)){
        const k=map.get(key);if(cut)verts[k].cut=1;return k;
      }
      let v=[a,b,c].map((s,m)=>{
        const i=Math.floor(s/sub),t=s/sub-i;
        const low=Math.max(0,i-.5),high=Math.min(dims[m]-1,i+.5);
        return size[m]*((low*(1-t)+high*t)/(dims[m]-1)-(m===2?0:.5));
      });
      const q=verts.length;
      map.set(key,q);
      verts.push({v,id,key,cut:cut?1:0,adj:[]});return q;
    }
    function side(a,b,c,d){
      tris.push(a,b,c,a,c,d);
      verts[a].adj.push(b,d);verts[b].adj.push(a,c);verts[c].adj.push(d,b);verts[d].adj.push(a,c);
    }
    for(let j of bodies[id].ids){
      let at=[j%nx,(j/nx|0)%ny,j/(nx*ny)|0];
      for(let m=0;m<3;m++)for(let s=0;s<=1;s++){
        const cut=s?at[m]<dims[m]-1:at[m]>0;
        if(cut&&label[j+(s?1:-1)*step[m]]===id)continue;
        let a=(m+1)%3,b=(m+2)%3,pt=at.map(k=>k*sub);
        pt[m]+=s*sub;
        function corner(u,v){
          pt[a]=at[a]*sub+u;pt[b]=at[b]*sub+v;
          return vertex(...pt,cut);
        }
        for(let u=0;u<sub;u++)for(let v=0;v<sub;v++){
          let w=corner(u,v),x=corner(u+1,v),y=corner(u+1,v+1),z=corner(u,v+1);
          if(s)side(w,x,y,z);else side(w,z,y,x);
        }
      }
    }
  }
  // Round exposed corners and leave a coarse, irregular curd on the inside.
  const tmp=new Float32Array(3*verts.length);
  for(let pass=0;pass<6;pass++){
    for(let q=0;q<verts.length;q++){
      const v=verts[q],rate=v.cut?.64:knifeCells?.185:.36;
      for(let a=0;a<3;a++){
        let sum=0;for(let j of v.adj)sum+=verts[j].v[a];
        tmp[3*q+a]=v.v[a]*(1-rate)+rate*sum/v.adj.length;
      }
    }
    for(let q=0;q<verts.length;q++)for(let a=0;a<3;a++)verts[q].v[a]=tmp[3*q+a];
  }
  const total=verts.length+V-tofuCount;
  const m={revision,V:total,tofuCount:verts.length,bodyEnd:tris.length};
  for(let name of ['X','Y','Z','R','G','Bl','U','Vt','sx','sy','sz','nx','ny','nz','crust','ao','dx','dy','dz'])m[name]=new Float32Array(total);
  if(molded){m.rest=new Float32Array(total);m.alpha=new Float32Array(total);m.alpha.fill(255)}
  m.ids=new Uint16Array(total);m.begin=new Uint32Array(total+1);
  let weights=[],nodes=[];
  function bindAt(q,id,x,y,z,ax=x,ay=y,az=z){
    m.ids[q]=id;
    const x0=cs*x-sn*y,y0=sn*x+cs*y;
    const Xc=cs*ax-sn*ay,Yc=sn*ax+cs*ay;
    let sum=0,best=-1,dist=1e8;
    const start=weights.length;
    for(let j of bodies[id].ids){
      let i=3*j,d=(ref[i]-Xc)**2+(ref[i+1]-Yc)**2+(ref[i+2]-az)**2;
      if(d<dist){dist=d;best=i}
      if(d>5.6)continue;
      let a=Math.exp(-d*.84);
      nodes.push(i);weights.push(a);sum+=a;
    }
    if(!sum){nodes.push(best);weights.push(1);sum=1}
    let dx=x0,dy=y0,dz=z;
    for(let t=start;t<weights.length;t++){
      const i=nodes[t],s=weights[t]/=sum;
      dx-=ref[i]*s;dy-=ref[i+1]*s;dz-=ref[i+2]*s;
    }
    m.dx[q]=dx;m.dy[q]=dy;m.dz[q]=dz;m.begin[q+1]=weights.length;
    m.U[q]=42*(x+.27*y+.17*z);m.Vt[q]=42*(y-.25*x-.93*z);
  }
  for(let q=0;q<verts.length;q++){
    let {id,v,key,cut}=verts[q];
    const r=cut?.106:molded?.001:.007;
    if(molded)m.rest[q]=v[2];
    let x=v[0]+r*rough(key+3),y=v[1]+r*rough(key+83),z=v[2]+r*rough(key+112);
    m.crust[q]=cut;
    bindAt(q,id,x,y,z);
    if(z>=H-.32){
      let occ=0;
      for(let [gx,gy,rad,f] of dots){
        let d=((gx-x)**2+(gy-y)**2)/(rad*rad);
        if(d<8)occ+=f*Math.exp(-1.35*d);
      }
      m.ao[q]=1-Math.exp(-occ);
    }
  }
  if(!molded)for(let i=bodyEnd;i<F.length;i++)tris.push(F[i]-tofuCount+verts.length);
  // Find the clipped cell directly under each topping. A ring straddling
  // a cut stays with the piece under its centre, never with both halves.
  const tops=new Map();
  if(knifeCells)for(const cell of knifeCells){
    if(cell.home<n-nx*ny)continue;
    if(!tops.has(cell.home))tops.set(cell.home,[]);
    tops.get(cell.home).push(cell);
  }
  const assigned=new Map();
  function toppingBody(anchor){
    if(assigned.has(anchor))return assigned.get(anchor);
    const [u,v]=anchor,j=idx(Math.round((u/A+.5)*countX),Math.round((v/B+.5)*countY),countZ)/3;
    let id=label[j];
    if(knifeCells){
      const point=[cs*u-sn*v,sn*u+cs*v,H-.0001];
      for(let cell of tops.get(j)||[]){
        if(cell.faces.every(({p})=>vDot(vSub(point,p[0]),vCross(vSub(p[1],p[0]),vSub(p[2],p[0])))<=1e-8)){
          id=label[cell.owner];break;
        }
      }
    }
    assigned.set(anchor,id);return id;
  }
  if(!molded)for(let i=tofuCount;i<V;i++){
    let q=i-tofuCount+verts.length,[x,y,h,r,g,b]=vs[i],[u,v]=anchors[i-tofuCount];
    const id=toppingBody(anchors[i-tofuCount]);
    bindAt(q,id,x,y,H+h,u,v,H);
    m.R[q]=r;m.G[q]=g;m.Bl[q]=b;
  }
  m.F=new Uint32Array(tris);m.weights=new Float32Array(weights);m.nodes=new Uint16Array(nodes);
  return m;
}
function deformFragments(){
  if(!fragmentMesh||fragmentMesh.revision!==revision)fragmentMesh=buildFragments();
  const m=fragmentMesh,{X,Y,Z,R,G,Bl,nx,ny,nz,F,crust}=m;
  nx.fill(0);ny.fill(0);nz.fill(0);
  for(let q=0,stop=garnish&&!molded?m.V:m.tofuCount;q<stop;q++){
    const r=bodies[m.ids[q]].R,a=m.dx[q],b=m.dy[q],c=m.dz[q];
    let x=r[0]*a+r[3]*b+r[6]*c,y=r[1]*a+r[4]*b+r[7]*c,z=r[2]*a+r[5]*b+r[8]*c;
    for(let l=m.begin[q];l<m.begin[q+1];l++){
      let i=m.nodes[l],w=m.weights[l];x+=pos[i]*w;y+=pos[i+1]*w;z+=pos[i+2]*w;
    }
    X[q]=x;Y[q]=y;Z[q]=Math.max(floor(x,y)-.016,z);
  }
  for(let k=0;k<m.bodyEnd;k+=3){
    let a=F[k],b=F[k+1],c=F[k+2];
    let x=X[b]-X[a],y=Y[b]-Y[a],z=Z[b]-Z[a],u=X[c]-X[a],v=Y[c]-Y[a],w=Z[c]-Z[a];
    let i=y*w-z*v,j=z*u-x*w,l=x*v-y*u;
    nx[a]+=i;nx[b]+=i;nx[c]+=i;ny[a]+=j;ny[b]+=j;ny[c]+=j;nz[a]+=l;nz[b]+=l;nz[c]+=l;
  }
  for(let q=0;q<m.tofuCount;q++){
    let x=nx[q],y=ny[q],z=nz[q],r=1/(Math.sqrt(x*x+y*y+z*z)+1e-9);
    x*=r;y*=r;z*=r;
    if(molded){shadeMold(m,q,x,y,z);continue}
    let up=Math.max(z,0),key=Math.max(0,-.59*x+.255*y+.76*z);
    let near=Math.exp(-Z[q]*1.54),occ=garnish?m.ao[q]:0;
    let lip=crust[q]*(8+8*rough(q)+22*Math.max(0,1-Z[q]/5.8));
    let light=188+34*up+24*key-22*x-13*y-25*near-76*occ-lip;
    light+=(kind==='silk'?54:15)*Math.pow(Math.max(0,-.43*x-.4*y+.809*z),46);
    R[q]=light+8.5-11*near;G[q]=light+4.5-5*near;Bl[q]=light-8+6*near-8*occ+Math.max(0,x)*9;
  }
}
// Tessellate clipped polygons, sharing the exact same subedges within
// each piece. The two sides of a slice never share vertex bindings.
function skinCells(verts,tris){
  const keys=new Map();
  for(const cell of knifeCells){
    const id=label[cell.owner];
    function vertex(p,torn){
      const key=id+'|'+vKey(p);
      let q=keys.get(key);
      if(q!==undefined){if(torn)verts[q].cut=1;return q}
      const [x,y,z]=p;
      q=verts.length;keys.set(key,q);
      verts.push({v:[cs*x+sn*y,cs*y-sn*x,z],key:q,id,cut:torn?1:0,adj:[]});
      return q;
    }
    function triangle(a,b,c){
      if(a===b||a===c||b===c)return;
      tris.push(a,b,c);
      verts[a].adj.push(b,c);verts[b].adj.push(a,c);verts[c].adj.push(a,b);
    }
    for(let {p,mate} of cell.faces){
      if(mate>=0)continue;
      const torn=mate===-2,mid=vAvg(p),center=vertex(mid,torn),ring=[],rim=[];
      for(let j=0;j<p.length;j++){
        const a=p[j],b=p[(j+1)%p.length],d=vSub(b,a);
        const steps=Math.max(1,Math.ceil(Math.sqrt(vDot(d,d))*2.1-1e-6));
        for(let k=0;k<steps;k++){
          const q=vLerp(a,b,k/steps);
          rim.push(vertex(q,torn));ring.push(vertex(vLerp(mid,q,.55),torn));
        }
      }
      for(let j=0;j<rim.length;j++){
        const k=(j+1)%rim.length;
        triangle(center,ring[j],ring[k]);
        triangle(ring[j],rim[j],rim[k]);
        triangle(ring[j],rim[k],ring[k]);
      }
    }
  }
}

// ── sticks.js ──
/* Local stick coordinates follow the same projection as the mass lattice.
   The tips share the opening and contact direction used by updateGrip. */
let tool='knife',hoverHit=null;
function stickPose(){
  const g=grip;
  let at=hoverHit||centerHit(),width=2.37,lower=.83,closed=false;
  if(g){
    const [a,b,c]=g.point;
    at=[a+g.x,b,c+g.z];
    width=g.span+.47-Math.min(g.span*.76,g.squeeze*1.48);
    lower=-.49;
    if(g.failed){lower=.85;width=g.failed==='slip'?1.72:.5}
    else closed=true;
    if(g.broken&&!g.failed){lower=-1.48;width+=.65}
  }else if(!hoverHit){
    at=[at[0]+.65,at[1]-1.48,at[2]];
    lower=1.15;
  }
  return {at,width,lower,closed};
}
function drawSticks(p,unit,cx,cy,width,height,ratio){
  p.setTransform(1,0,0,1,0,0);p.clearRect(0,0,width,height);
  if(tool!=='chop')return;
  p.setTransform(ratio*unit,0,0,ratio*unit,cx*ratio,cy*ratio);
  const s=stickPose(),[x,y,z]=s.at;
  const rods=[];
  for(let sign of [-1,1]){
    let tx=x+s.width*gapX*sign,ty=y+s.width*gapY*sign,tz=Math.max(.16,z+s.lower),u=tx,v=-ty*S-C*tz;
    let dx=19.45+(.67-s.width)*gapX*sign,dy=-6.24+(.67-s.width)*.46*sign;
    let length=Math.hypot(dx,dy),start=0;
    if(s.closed){
      // Hide the part of a submerged tip behind the surface.
      while(start<3.75){
        const ray=pick(u+dx*start/length,v+dy*start/length);
        if(!ray||ray[2]*S-ray[1]*C<tz*S-ty*C+.13*start+.055)break;
        start+=.045;
      }
    }
    if(s.closed){start=Math.max(0,start-.29);if(sign>0)start=Math.min(start,.19)}
    rods.push({u,v,start,length,angle:Math.atan2(dy,dx),tz,tx,ty});
  }
  for(let rod of rods){
    const {u,v,start,angle,tx,ty,tz}=rod;
    p.save();
    const rad=Math.max(0,tz-5);
    p.translate(u+.18+.044*rad,v+.14+.065*rad);
    p.rotate(angle);
    const grad=p.createLinearGradient(0,0,9,0);
    grad.addColorStop(0,'rgba(50,26,12,'+(s.closed?.31:.18)+')');grad.addColorStop(1,'rgba(65,36,16,0)');
    p.lineWidth=.32;p.lineCap='round';p.strokeStyle=grad;
    p.filter='blur('+clamp(unit*.11*ratio,1,8)+'px)';
    p.beginPath();p.moveTo(start,0);p.lineTo(9,0);p.stroke();p.restore();
  }
  for(let rod of rods){
    let {u,v,start,length:L,angle}=rod;
    p.save();p.translate(u,v);p.rotate(angle);
    const w=t=>.119+.201*Math.min(1,t/(L*.83)),a=w(start);
    p.beginPath();p.moveTo(start,-a);p.lineTo(L*.83,-.32);p.lineTo(L,-.32);
    p.bezierCurveTo(L+.2,-.31,L+.2,.3,L,.32);
    p.lineTo(L*.83,.32);p.lineTo(start,a);
    if(!start)p.bezierCurveTo(start-.13,a,start-.13,-a,start,-a);
    p.closePath();
    p.save();p.clip();
    const stops=[[0,'#4e210f'],[.16,'#ab6032'],[.25,'#c77c45'],[.45,'#8d4522'],[.75,'#6a2c13'],[1,'#351508']];
    function band(x1,x2,r,colors){
      let grad=p.createLinearGradient(0,-r,0,r);for(let [t,col] of colors)grad.addColorStop(t,col);
      p.fillStyle=grad;p.fillRect(x1,-.42,x2-x1,.84);
    }
    band(0,L+.24,.27,stops);band(-.2,2.3,.17,stops);
    for(let i=0;i<11;i++){
      let h=Math.sin(i*7.42)*.93;
      p.strokeStyle=i%2?'#2a0d0440':'#ffd2904a';p.lineWidth=.008+(i%3)*.004;
      p.beginPath();p.moveTo(.03,h*.11);p.lineTo(.39*L,h*.21);p.lineTo(.82*L,h*.31);p.stroke();
    }
    band(L*.54,L+.22,.32,[[0,'#2e100b'],[.16,'#682218'],[.25,'#ab4b33'],[.34,'#873326'],[.6,'#661d11'],[1,'#250b08']]);
    const brass=[[0,'#6a3718'],[.26,'#ffe9ae'],[.48,'#eeb85c'],[.85,'#a36221'],[1,'#6b3015']];
    for(let x of [L*.54-.26,L*.54,L*.54+.23,L-.32])band(x,x+.081,.304,brass);
    p.strokeStyle='#ffeedb5a';p.lineWidth=.031;p.beginPath();p.moveTo(.01,-.046);p.lineTo(L*.83,-.17);p.lineTo(L,-.17);p.stroke();
    p.restore();p.restore();
  }
}
function skinShadow(ctx){
  ctx.save();
  for(let b of bodies){
    let lo=100,hi=-10;
    for(let j of b.ids){let z=pos[j*3+2];lo=Math.min(z,lo);hi=Math.max(z,hi)}
    const pts=[];
    for(let j of b.ids){
      const i=3*j;
      if(pos[i+2]>lo+1.75)continue;
      pts.push([pos[i]+centers[i]+lo*.24,-S*(pos[i+1]+centers[i+1]-lo*.19)]);
    }
    pts.sort((a,b)=>a[0]-b[0]||a[1]-b[1]);
    const line=[];
    for(let pass=0;pass<2;pass++){
      const start=line.length;
      for(let p of pts){
        while(line.length>=start+2){
          let a=line[line.length-2],b=line[line.length-1];
          if((b[0]-a[0])*(p[1]-a[1])-(b[1]-a[1])*(p[0]-a[0])>0)break;
          line.pop();
        }
        line.push(p);
      }
      if(line.length>1)line.pop();
      pts.reverse();
    }
    ctx.fillStyle=ctx.strokeStyle='rgba(23,31,47,'+(.24/(1+lo*.68))+')';ctx.lineWidth=1.16;ctx.lineJoin='round';
    ctx.beginPath();
    if(pts.length<3){ctx.ellipse(pts[0][0],pts[0][1],.54,.34,0,0,T);ctx.fill()}
    else{for(let p of line)ctx.lineTo(p[0],p[1]);ctx.closePath();ctx.fill();ctx.stroke()}
  }
  ctx.restore();
}

// ── blade.js ──
// Tool overlay. The cutting edge follows the same projected chord as the
// clipping plane. The dashed part is the portion that will be cut.
function chefKnife(p,x,y,angle,length){
  p.save();
  const c=Math.cos(angle),s=Math.sin(angle);
  p.translate(x,y);
  p.transform(c,s,-s*.14,1,0,0);
  const L=length,h=2.43,b=L+1.04,e=L+6.8;
  function grad(x,y,u,v,...colors){
    const g=p.createLinearGradient(x,y,u,v);
    colors.forEach((color,i)=>g.addColorStop(i/(colors.length-1),color));return g;
  }
  function shape(fill,stroke,width){
    p.fillStyle=fill;p.fill();
    if(stroke){p.lineWidth=width;p.strokeStyle=stroke;p.stroke()}
  }
  // Forged blade with a gently curved tip, bright spine and ground bevel.
  p.beginPath();p.moveTo(0,-.57);
  p.bezierCurveTo(1.27,-1.88,2.35,-2.26,4.6,-2.36);
  p.lineTo(L,-h);p.lineTo(L+.68,-h+.1);p.lineTo(L+.65,-1.66);
  p.quadraticCurveTo(L,-1.68,L,-1.36);
  p.lineTo(L,-.03);p.lineTo(L-.11,.045);
  p.bezierCurveTo(.7*L,.08,.19*L,.21,0,-.57);
  p.closePath();
  shape(grad(0,0,L,.15,'#81919a','#dae1e3','#e9e8e0','#a3b0b9','#bac5cf','#f5f3ec','#bdc6ca','#838e97'),'#53626c',.036);
  p.save();p.clip();
  p.fillStyle=grad(0,-h,0,.05,'#37465645','#f9fcff77','#ffffff03','#4f5a6644','#243c5c77');
  p.fillRect(0,-h,L,h+.2);
  for(let i=0;i<67;i++){
    const v=rough(i)*1.36-1.22;
    p.fillStyle=i%2?'#e8fcff31':'#4d5a6419';
    p.fillRect(0,v,L,.012);
  }
  p.beginPath();p.moveTo(0,-.55);p.bezierCurveTo(.28*L,-.26,.65*L,-.49,L,-.51);
  p.lineTo(L,.18);p.lineTo(0,.18);p.closePath();
  shape(grad(0,-.6,0,.12,'#79858d','#f4ffff','#ecefeb','#67737e'),'#ffffff99',.027);
  p.beginPath();p.moveTo(0,-.57);p.bezierCurveTo(1.27,-1.88,2.35,-2.26,4.6,-2.36);
  p.lineTo(L,-h);p.lineWidth=.125;p.strokeStyle='#fbffff';p.stroke();
  p.restore();
  // Metal bolster, dark handle scales and three recessed pins.
  p.beginPath();p.moveTo(L+.2,-2.42);p.lineTo(e-.22,-2.53);
  p.quadraticCurveTo(e+.06,-2.54,e+.1,-2.3);p.lineTo(e+.18,-1.3);
  p.quadraticCurveTo(e+.12,-1,e-.42,-1.16);p.quadraticCurveTo(e-1.84,-1.46,b+.36,-1.31);
  p.lineTo(L+.45,-1.37);p.closePath();
  shape(grad(0,-2.6,0,-1.1,'#151613','#635047','#39271e','#2f1d15','#211814','#0e1012'),'#231914',.05);
  p.save();p.clip();
  for(let i=0;i<33;i++){
    p.fillStyle=i%2?'#e5a66a2e':'#190c0730';
    p.fillRect(b,-1.79+rough(i+23)*.77,6.2,.016);
  }
  p.fillStyle='#fafaf7ba';p.fillRect(b,-2.48,6,.045);
  p.restore();
  p.beginPath();p.moveTo(L+.04,-2.43);p.lineTo(b,-2.46);p.lineTo(b+.24,-1.28);p.lineTo(L+.51,-1.3);
  p.quadraticCurveTo(L+.08,-1.4,L+.04,-2.43);
  shape(grad(0,-2.51,0,-1.22,'#59554a','#fefdf3','#bcc5c6','#767976','#33332f','#ddddcf'),'#686861',.022);
  for(let i=0;i<3;i++){
    const rx=b+1.04+i*1.96,ry=-1.88;
    p.beginPath();p.arc(rx,ry,.127,0,T);
    shape(grad(rx,ry-.15,rx,ry+.14,'#ffffff','#dad5c0','#81745c','#e3dfce'),'#171716',.046);
  }
  p.restore();
}
let knifeRest={x:-8.35,scale:1};
function placeKnife(unit,cx,cy,brand,tools){
  // Place the entire knife between the header controls where the wood
  // above the plate is shallow. In portrait mode use the full width.
  const y=cy-8.48*unit;
  const left=y-3.05*unit<brand.bottom+6?brand.right+8:8;
  const right=y-4.06*unit<tools.bottom+6?tools.left-9:cx*2-9;
  const scale=clamp((right-left)/(16.6*unit),.1,1);
  const x=clamp(-8.29*scale,(left-cx)/unit,(right-cx)/unit-16.59*scale);
  knifeRest={x,scale};
  if(scale<.72){
    const t=clamp((y-Math.max(brand.bottom,tools.bottom)-5)/(3.86*unit),0,1);
    if(t>scale)knifeRest={x:-8.2*t,scale:t};
  }
}
function drawKnife(p,unit,cx,cy,width,height,ratio){
  p.setTransform(1,0,0,1,0,0);p.clearRect(0,0,width,height);
  p.setTransform(ratio*unit,0,0,ratio*unit,cx*ratio,cy*ratio);
  const s=stroke||knifeAction?.s;
  if(!s){
    const {x,scale}=knifeRest;
    if(scale<.48)return;
    p.save();p.translate(x,-8.48);p.scale(scale,scale);
    chefKnife(p,0,0,-.087,9.54);p.restore();
    return;
  }
  const {a,b,cuts}=s;
  if(cuts.length){
    let dx=b[0]-a[0],dy=b[1]-a[1],mag=Math.hypot(dx,dy);
    if(Math.abs(dx)<Math.abs(dy)*.5?dy>0:dx<0){dx=-dx;dy=-dy}
    dx/=mag;dy/=mag;
    const pts=cuts.flatMap(c=>[c.a,c.b]);
    pts.sort((a,b)=>(a[0]-b[0])*dx+(a[1]-b[1])*dy);
    const first=pts[0],last=pts.at(-1),L=Math.max(6.65,Math.hypot(last[0]-first[0],last[1]-first[1])+2.9);
    let lift=.88;
    if(knifeAction){
      const t=knifeAction.t;
      lift=t<.12?.88-1.75*(t/.12)**2:-.87+4.2*((t-.12)/.23);
      p.globalAlpha=clamp((.36-t)/.16,0,1);
    }
    chefKnife(p,first[0]-1.76*dx,first[1]-1.76*dy-lift,Math.atan2(dy,dx),L);
    p.globalAlpha=1;
  }
  if(knifeAction?.done)return;
  function guide(a,b,valid){
    p.save();
    p.lineCap='round';
    p.beginPath();p.moveTo(...a);p.lineTo(...b);
    p.strokeStyle='#fffcf3dc';p.lineWidth=4/unit;p.stroke();
    p.setLineDash([7/unit,5/unit]);p.lineWidth=2.4/unit;
    p.strokeStyle=valid?'#c33816':'#334760';p.stroke();p.setLineDash([]);
    for(let pt of [a,b]){
      p.beginPath();p.arc(...pt,4.3/unit,0,T);
      p.fillStyle=p.strokeStyle;p.fill();p.strokeStyle='#fff';p.lineWidth=1.35/unit;p.stroke();
      p.strokeStyle=p.fillStyle;
    }
    p.restore();
  }
  if(!cuts.length)guide(a,b,false);
  else for(let c of cuts)guide(c.a,c.b,true);
}

// ── ui.js ──
const $=id=>document.getElementById(id);
const stage=$('stage'),table=$('table'),ctx=stage.getContext('2d'),off=document.createElement('canvas'),raster=off.getContext('2d');
const bare=$('bare'),rods=$('rods'),rc=rods.getContext('2d');
const fill=bare.cloneNode();fill.id='fill';bare.before(fill);
const pen=document.createElement('canvas'),brush=pen.getContext('2d');
pen.width=420;pen.height=286;
let img,unit,cy,cx,dpr,x0,y0,topInCm;
let awake=true,paused=false,activity=0,acc=0,last=performance.now(),sim=0,lastWave=-2,waves=[],ptr=null;
const pauseIcon=$('pause').innerHTML,hint=$('hint'),hintHTML=hint.innerHTML;
const playIcon='<svg viewBox="0 0 24 24"><path d="M7 4v16l13-8Z" fill="currentColor"/></svg>';
const html='<!doctype html>\n'+document.documentElement.outerHTML.replace(fill.outerHTML,'');
const entries=[];
function loop(i,j,k){entries.push(idx(i,j,k))}
for(let i=0;i<nx-1;i++)loop(i,0,0);
for(let j=0;j<ny-1;j++)loop(nx-1,j,0);
for(let i=nx-1;i>0;i--)loop(i,ny-1,0);
for(let j=ny-1;j>0;j--)loop(0,j,0);
function shade(){
  if(kind==='pudding')caramel(ctx);
  if(bodies.length){
    ctx.save();
    ctx.filter='blur('+Math.max(1,unit*dpr*.20)+'px)';
    if(freeMode())freeShadow(ctx);else skinShadow(ctx);
    ctx.restore();
    return;
  }
  brush.setTransform(1,0,0,1,0,0);brush.clearRect(0,0,420,286);
  let z=0;
  for(let i of entries)z+=pos[i+2];
  z/=entries.length;
  const layer=(k,xshift,yshift,opacity,blur,grow)=>{
    brush.fillStyle='rgba(21,34,49,'+opacity+')';
    brush.shadowColor=brush.fillStyle;brush.fillStyle='#172840';
    brush.shadowOffsetX=500;brush.shadowBlur=blur;
    brush.beginPath();
    for(let m=0;m<entries.length;m++){
      let i=entries[m]+k*(nx*ny*3);
      let u=pos[i]*grow+pos[i+2]*xshift,v=pos[i+1]*grow+pos[i+2]*yshift;
      let x=210+u*15-500,y=143-v*15*S;
      if(!m)brush.moveTo(x,y);else brush.lineTo(x,y);
    }
    brush.closePath();brush.fill();
  };
  layer(nz-1,.48,-.26,.18,18+z*4,1.04);
  layer(3,.42,-.22,.13,10+z*4,1.06);
  layer(0,.23,-.17,.24/(1+.55*z),7+z*3,1.035);
  layer(0,.08,-.08,.41/(1+z*3),2+z*5,1.007);
  ctx.drawImage(pen,-14,-143/15,28,286/15);
  for(let wave of waves){
    let t=(sim-wave.time)/.63;
    if(t>1)continue;
    ctx.save();ctx.globalAlpha=(1-t)**2*.74*wave.force;
    for(let j=0;j<2;j++){
      let r=6.1+3*Math.sqrt(t)-j*.48;
      ctx.lineWidth=.06;ctx.strokeStyle='#7c9cac';
      ctx.beginPath();ctx.ellipse(wave.x,0,r,r*S,0,.05,PI-.12);ctx.stroke();
      ctx.strokeStyle='white';ctx.lineWidth=.105;ctx.beginPath();ctx.ellipse(wave.x,.09,r,r*S,0,.21,PI-.55);ctx.stroke();
    }
    ctx.restore();
  }
}
function grid(){
  const project=i=>[pos[i],-S*pos[i+1]-C*pos[i+2]];
  ctx.save();ctx.strokeStyle='#165d7acc';ctx.fillStyle='#164a67';ctx.lineWidth=1.18/unit;
  let at=[];
  function link(i,j){
    if(bodies.length&&label[i/3]!==label[j/3])return;
    const p=project(i),q=project(j);
    ctx.moveTo(...p);ctx.lineTo(...q);at.push(p,q);
  }
  ctx.beginPath();
  if(kind==='egg')for(let j=0;j<n;j++)at.push(project(3*j));
  else if(kind==='agar'){for(let b of bodies)for(let k=1;k<b.ids.length;k++)link(b.ids[k-1]*3,b.ids[k]*3)}
  else for(let k=0;k<nz;k++)for(let j=0;j<ny;j++)for(let i=0;i<nx;i++){
    const l=idx(i,j,k);
    if((k===nz-1||j===0)&&i<nx-1)link(l,l+3);
    if((k===nz-1||i===nx-1)&&j<ny-1)link(l,l+3*nx);
    if((i===nx-1||j===0)&&k<nz-1)link(l,l+3*nx*ny);
  }
  ctx.stroke();ctx.beginPath();
  for(let [x,y] of at){ctx.moveTo(x+1.85/unit,y);ctx.arc(x,y,1.85/unit,0,T)}
  ctx.fill();ctx.restore();
}
function thickness(){
  const a=idx(4,3,0)+2,b=idx(4,4,0)+2,m=(nz-1)*nx*ny*3;
  return (pos[a+m]+pos[b+m]-pos[a]-pos[b])*.5;
}
let renderScale=0,slowFrames=0;
function paint(){
  const target=Math.round(25*(slowFrames>4&&awake?Math.max(16,renderScale*.69):renderScale));
  if(target!==off.width){
    off.width=target;off.height=Math.ceil(target*26/25);img=raster.createImageData(off.width,off.height);
  }
  deform();
  const scl=img.width/25;
  rasterize(img.data,img.width,img.height,scl,img.width/2,topInCm*scl);
  raster.putImageData(img,0,0);
  ctx.setTransform(1,0,0,1,0,0);ctx.clearRect(0,0,stage.width,stage.height);
  ctx.setTransform(dpr*unit,0,0,dpr*unit,(cx-x0)*dpr,(cy-y0)*dpr);
  shade();ctx.drawImage(off,-12.5,-topInCm,25,img.height/scl);
  if(wire)grid();
  if(!$('panel').hidden)metric();
  drawTool();updateHint();
}
function pieceCount(){
  if(kind==='egg')return yolkOpen?'破れた':'膜あり';
  if(kind==='agar')return bodies.length+'本';
  return bodies.length>1?bodies.length+'切れ':tofu()?'1丁':'1個';
}
function metric(){
  const count=freeMode()||bodies.length>1;
  $('metric').textContent=kind==='egg'?'黄身の状態':kind==='agar'?'ところてんの本数':count?'切れ数':'中央の厚さ';
  $('thickness').textContent=count?pieceCount():thickness().toFixed(2)+' cm';
}
function drawTool(){
  const draw=tool==='knife'?drawKnife:drawSticks;
  draw(rc,unit,cx,cy,rods.width,rods.height,dpr);
}
function scheduleCut(s){
  stroke=null;notice='';
  if(!s.cuts.length){notifyBreak(s.reason);updateHint();drawTool();return}
  knifeAction={s,t:0,done:false};wake();last=performance.now();
  updateHint();drawTool();
}
function commitBlade(){
  if(!knifeAction||knifeAction.done)return;
  knifeAction.done=true;
  if(!executeBlade(knifeAction.s))notifyBreak('もう少し内側に包丁を入れてください');else kitchen.slice();
  wake();acc=0;paint();
}
function settleBlade(){
  if(!knifeAction)return;
  commitBlade();knifeAction=null;
  drawTool();updateHint();
}
function updateHint(){
  if(paused)return;
  const tip={
    pudding:'上にドラッグして、プリンをつまむ',
    slime:'つまんだまま上へ引いて伸ばす',
    konjac:'上にドラッグして、こんにゃくをつまむ',
    egg:yolkOpen?'白身や黄身をドラッグして動かす':'黄身をつまむなら、挟む力は35が目安',
    agar:'好きな一本を上にドラッグしてつまむ'
  }[kind]||'豆腐を上にドラッグして、箸でつまむ';
  let text=tool==='chop'?tip:kind==='egg'?'黄身や白身をドラッグして動かす':kind==='agar'?'一本をドラッグして引き出す':'ドラッグして伸ばし、離して戻す';
  if(tool==='chop'&&bodies.length>1&&!freeMode())text='一切れをタップ、または上にドラッグ';
  if(tool==='knife'){
    const count=pieceCount();
    if($('pieces').textContent!==count)$('pieces').textContent=count;
    $('undo').disabled=!knifeStack.length&&!knifeAction;
    $('half').disabled=kind==='egg'&&yolkOpen;
    text=kind==='egg'?(yolkOpen?'「一つ戻す」か「リセット」で元に戻す':'黄身を横切るように刃を入れて膜を破る'):
      kind==='agar'?'束を横切るようにドラッグして切る':
      bodies.length>1?'続けて切るか、「箸」で一切れをつまむ':menu[kind].name+'の上面をドラッグして切る';
    if(stroke)text=stroke.cuts.length?'離すと赤い点線に沿って切れます':stroke.reason||'切りたい方向にドラッグ';
    else if(knifeAction&&!knifeAction.done)text='包丁を入れています';
  }
  if(tool==='hand'&&ptr)text='離すと落ちます';
  if(grip){
    if(grip.failed||grip.broken)text=notice;
    else if(grip.crush>.05)text=kind==='egg'?'黄身の膜に力がかかっています':'箸先でつぶれ始めています';
    else if(grip.damage>.09)text='重みで裂け始めています';
    else if(grip.z>.43)text=demo?'箸で持ち上げています':'左右に運んで、離すと落ちます';
    else text=demo?'箸を閉じています':'つまんだまま上へドラッグ';
  }else if(notice&&noticeAge<3.6)text=notice;
  const span=hint.querySelector('span');
  if(span&&span.textContent!==text)span.textContent=text;
  hint.classList.toggle('alert',!!notice&&text===notice);
  if($('lift').dataset.state!==(demo?'1':'0')){
    $('lift').querySelector('span').textContent=demo?'箸を離す':'持ち上げる';
    $('lift').dataset.state=demo?'1':'0';
  }
}
function layout(){
  const w=innerWidth,h=innerHeight;
  const narrow=w<=540&&h>=500;
  const area=$('hint').getBoundingClientRect();
  const limit=area.top>0?area.top:document.querySelector('.dock').getBoundingClientRect().top;
  const upper=h<500?10:Math.min(102,Math.max(46,h*.103));
  unit=Math.min(w/(narrow?24.45:25.3),h/27.8,(limit-upper)/17.4);
  cx=w*.5;cy=Math.min((limit+upper)/2+1.33*unit,limit-7.33*unit);
  if(h<500)cy=Math.min(h*.535,limit-6.92*unit);
  if(narrow)cy=Math.min(h*.478,limit-7.45*unit);
  if(h>=500)cy=Math.min(limit-7.22*unit,Math.max(cy,13.85*unit+8));
  placeKnife(unit,cx,cy,document.querySelector('.brand').getBoundingClientRect(),document.querySelector('.tools').getBoundingClientRect());
  const top=cy-26*unit,left=cx-38*unit;
  table.style.cssText='width:'+76*unit+'px;height:'+52*unit+'px;left:'+left+'px;top:'+top+'px';
  bare.style.cssText=table.style.cssText;
  fill.hidden=left<0&&left+76*unit>w&&top+2*unit<0&&top+50*unit>h;
  const width=Math.ceil(unit*25.4),height=Math.ceil(unit*27);
  x0=cx-width/2;y0=cy-18.6*unit;
  dpr=Math.min(2,devicePixelRatio||1);
  rods.width=Math.round(w*dpr);rods.height=Math.round(h*dpr);
  stage.width=Math.ceil(dpr*width);stage.height=Math.ceil(dpr*height);
  stage.style.cssText='left:'+x0+'px;top:'+y0+'px;width:'+width+'px;height:'+height+'px';
  topInCm=18.6;
  const density=renderScale=Math.min(42,Math.max(21,unit*Math.max(dpr,1.53)));
  off.width=Math.round(25*density);off.height=Math.ceil(26*density);
  img=raster.createImageData(off.width,off.height);
  paint();
}
function wake(){awake=true;activity=0}
function resume(){
  if(paused)togglePause();
  wake();
}
function frame(now){
  if(!paused&&knifeAction){
    knifeAction.t+=Math.min(.06,Math.max(0,(now-last)*.001))*(slow?.25:1);
    if(knifeAction.t>=.104)commitBlade();
    if(knifeAction.t>=.36)knifeAction=null;
    drawTool();updateHint();
  }
  if(!paused&&awake&&!stroke&&(!knifeAction||knifeAction.done)){
    if(now>last)slowFrames=clamp(slowFrames+((now-last)>32?1:-.125),0,12);
    acc+=Math.min(.052,Math.max(0,(now-last)*.001))*(slow?.25:1);
    let changed=false;
    while(acc>=dt){
      let e=step();
      if(!Number.isFinite(e)){resetBody();waves=[];release();break}
      acc-=dt;sim+=dt;changed=true;kitchen.stepSound();
      if(impact>66&&sim-lastWave>.31){
        waves.push({x:pos[idx(4,3,0)]*.45,time:sim,force:Math.min(1,impact/100)});lastWave=sim;
      }
      if(e<(bodies.length?.19:.026)&&!grab&&!shake&&!grip)activity++;else activity=0;
      if(activity>60&&sim-lastWave>.68){awake=false;acc=0;break}
    }
    waves=waves.filter(w=>sim-w.time<=.65);
    if(changed)paint();
  }
  last=now;requestAnimationFrame(frame);
}
function initialize(up=0){
  hoverHit=null;
  kitchen?.reset();ptr=null;resetBody(up);waves=[];lastWave=-2;stage.style.cursor='';wake();acc=0;
}
function release(){
  if(ptr&&stage.hasPointerCapture(ptr.id))stage.releasePointerCapture(ptr.id);
  ptr=null;stroke=null;grab=null;endGrip();hoverHit=null;stage.style.cursor='';
  if(!paused){hint.innerHTML=hintHTML;updateHint();drawTool()}
}
function togglePause(){
  if(ptr)release();paused=!paused;
  const el=$('pause');
  el.innerHTML=paused?playIcon:pauseIcon;el.setAttribute('aria-label',paused?'再生':'一時停止');
  el.title=paused?'再生（スペース）':'一時停止（スペース）';
  hint.classList.toggle('is-paused',paused);
  hint.innerHTML=paused?playIcon+'一時停止中　再生する':hintHTML;
  last=performance.now();updateHint();
}
function panel(open){
  $('settings').setAttribute('aria-expanded',String(open));$('panel').hidden=!open;
  if(open){
    metric();
    $('panel').scrollTop=0;
  }
}
function sync(){
  $('hard').value=stiffness;$('damp').value=damping;$('g').value=Math.round(gravity*10);
  $('hardVal').textContent=stiffness;$('dampVal').textContent=damping;$('gVal').textContent=gravity.toFixed(1)+' G';
  for(let name of Object.keys(menu))$(name).setAttribute('aria-pressed',String(kind===name));
  $('topping').setAttribute('aria-pressed',String(garnish));$('mesh').setAttribute('aria-pressed',String(wire));
  $('slow').setAttribute('aria-pressed',String(slow));$('slow').textContent=slow?'¼×':'1×';
  $('slow').title=slow?'通常の速さに戻す':'スロー再生に切り替える';
}
function force(v){
  pressure=clamp(Math.round(v),0,100);
  $('force').value=pressure;
  $('forceVal').textContent=pressure;
  $('force').style.setProperty('--power',pressure+'%');
  if(!grip){notice='';updateHint()}
}
function selectTool(t){
  if(t===tool)return;
  settleBlade();release();tool=t;notice='';
  document.body.classList.toggle('slicing',t==='knife');
  $('knife').setAttribute('aria-pressed',String(t==='knife'));
  bare.hidden=t!=='chop';table.hidden=t==='chop';
  document.body.classList.toggle('manual',t==='hand');
  $('hand').setAttribute('aria-pressed',String(t==='hand'));
  $('chop').setAttribute('aria-pressed',String(t==='chop'));
  layout();
}
$('force').oninput=e=>force(+e.target.value);
$('knife').onclick=()=>selectTool('knife');
$('half').onclick=()=>{
  settleBlade();release();resume();scheduleCut(bisectLargest());
};
$('undo').onclick=()=>{
  settleBlade();release();resume();notice='';
  if(undoCut()){kitchen.reset();last=performance.now();acc=0;paint()}
};
$('chop').onclick=()=>selectTool('chop');
$('hand').onclick=()=>selectTool('hand');
$('lift').onclick=()=>{
  if(demo){release();resume();return}
  release();resume();liftDemo();paint();last=performance.now();
};
window.addEventListener('wheel',e=>{
  if(tool==='chop'&&!e.target.closest('#panel')&&(grip||e.target===stage||e.target===$('force'))){
    e.preventDefault();force(pressure-3*Math.sign(e.deltaY));
  }
},{passive:false});
function material(k){
  release();resume();kind=k;
  const m=menu[k];
  stiffness=m.hard;damping=m.damp;
  initialize(matchMedia('(prefers-reduced-motion: reduce)').matches?0:.94);
  document.querySelector('h1').textContent=m.name+'の物理演算';
  document.querySelector('.roman').textContent=m.en.toUpperCase()+' PHYSICS';
  stage.setAttribute('aria-label','皿の上の'+m.name+'。上にドラッグしてつまむか、包丁で線を引いて切ります。');
  $('topping').hidden=!tofu();
  $('half').querySelector('span').textContent=k==='agar'?'束を切る':k==='egg'?'膜を破る':'二等分';
  $('half').title=k==='agar'?'長い一本の中央に合わせて束を切る':k==='egg'?'黄身に刃を入れて膜を破る':'最も大きな一切れを二等分する';
  $('hardName').textContent=k==='egg'?'黄身の膜の強さ':k==='agar'?'曲げにくさ':'硬さ';
  document.body.classList.toggle('liquid',k==='egg');
  sync();layout();last=performance.now();
}
$('pause').onclick=togglePause;
hint.onclick=()=>{if(paused)togglePause()};
$('slow').onclick=()=>{slow=!slow;sync()};
$('reset').onclick=()=>{release();resume();initialize();paint()};
for(let k of Object.keys(menu))$(k).onclick=()=>material(k);
$('tap').onclick=()=>{
  settleBlade();release();resume();shake=0;notice='';
  tap(...centerHit(),1.21);
};
$('shake').onclick=()=>{settleBlade();release();resume();notice='';shake=144;kitchen.touch(.78)};
$('drop').onclick=()=>{settleBlade();release();resume();notice='';
  if(bodies.length){
    let maxZ=0;for(let i=2;i<pos.length;i+=3)maxZ=Math.max(maxZ,pos[i]);
    for(let i=2;i<pos.length;i+=3)pos[i]+=clamp(13-maxZ,0,6);
    vel.fill(0);shake=0;
    if(freeMode())for(let b of bodies)freeCenter(b);
  }else initialize(6);
  paint();last=performance.now()};
$('settings').onclick=()=>panel($('panel').hidden);
$('close').onclick=()=>{panel(false);$('settings').focus()};
$('defaults').onclick=()=>{gravity=1;force(52);garnish=true;wire=false;slow=false;material(kind)};
$('mesh').onclick=()=>{wire=!wire;sync();paint()};
$('topping').onclick=()=>{garnish=!garnish;sync();paint()};
for(let id of ['hard','damp','g'])$(id).oninput=()=>{
  stiffness=+$('hard').value;damping=+$('damp').value;gravity=+$('g').value/10;sync();wake();
};
$('save').onclick=()=>savePage('Puru-Physics.html');
window.addEventListener('keydown',e=>{
  if(tool==='chop'&&!e.target.closest('input')&&['ArrowRight','ArrowLeft'].includes(e.key)){
    e.preventDefault();force(pressure+(e.key==='ArrowRight'?3:-3));
  }
  if(e.key==='Escape'){release();panel(false)}
  if(e.code==='Space'&&!e.repeat&&!e.target.closest('button,input,summary')){e.preventDefault();togglePause()}
});
window.addEventListener('pointerdown',e=>{
  if(!$('panel').hidden&&!e.target.closest('#panel,#settings')&&(innerWidth<980||e.target===stage||e.target===document.body))panel(false);
},true);
function cursor(e){return [(e.clientX-cx)/unit,(e.clientY-cy)/unit]}
function point(e){return pick((e.clientX-cx)/unit,(e.clientY-cy)/unit)}
stage.onpointerdown=e=>{
  if(ptr||e.button!==0)return;
  if(tool==='knife'){
    e.preventDefault();settleBlade();resume();notice='';
    ptr={id:e.pointerId,blade:true};stage.setPointerCapture(e.pointerId);
    stroke=beginBlade(cursor(e));updateHint();drawTool();return;
  }
  const hit=point(e);if(!hit)return;
  e.preventDefault();resume();endGrip();hoverHit=null;stage.setPointerCapture(e.pointerId);
  ptr={id:e.pointerId,x:e.clientX,y:e.clientY,hit,drag:false};
  stage.style.cursor='grabbing';
  if(tool==='chop'){startGrip(hit,hit.part);drawTool();updateHint()}
  else{notice='';hold(hit)}
};
stage.onpointermove=e=>{
  if(tool==='knife'){
    if(stroke&&ptr?.id===e.pointerId){previewBlade(stroke,cursor(e));updateHint();drawTool()}
    return;
  }
  if(!ptr){
    const h=point(e);stage.style.cursor=h?'grab':'default';
    if(!paused&&!grip&&tool==='chop'&&(h||hoverHit)){hoverHit=h||null;drawTool()}
    return;
  }
  if(ptr.id!==e.pointerId||(!grab&&!grip))return;
  let dx=e.clientX-ptr.x,dz=ptr.y-e.clientY;
  if(!ptr.drag&&Math.hypot(dx,dz)>4){
    ptr.drag=true;
  }
  if(ptr.drag){
    if(grip){
      grip.dx=clamp(dx/unit,-8.6-grip.point[0],8.6-grip.point[0]);
      grip.dz=clamp(dz/(unit*C),Math.max(-2,-grip.point[2]),Math.max(.1,Math.min(7.6,(cy/unit-S*grip.point[1]-1.1)/C-grip.point[2])));
    }else{
      grab.dx=clamp(dx/unit,-5.5,5.5);grab.dz=clamp(dz/(unit*C),-3.6,7.8);
    }
    wake();
  }
};
stage.onpointerup=e=>{
  if(!ptr||ptr.id!==e.pointerId)return;
  if(ptr.blade&&stroke){
    ptr=null;scheduleCut(previewBlade(stroke,cursor(e)));return;
  }
  if(grip){
    if(!ptr.drag&&(knifeCells||freeMode())&&grip.time<.34&&!grip.failed&&!grip.broken){
      if(freeMode()){ptr=null;stage.style.cursor='';demo={t:0}}
      else{const id=grip.piece;release();liftDemo(id)}
      wake();drawTool();updateHint();return;
    }
    if(!ptr.drag&&grip.time<.12&&!grip.failed)tap(...ptr.hit,.48);
  }else if(!ptr.drag)tap(...ptr.hit,1.24);
  else if(grab&&Math.abs(grab.x)+Math.abs(grab.z)<.01){for(let i=0;i<5;i++)step()}
  release();wake();
};
stage.onpointerleave=()=>{if(!ptr&&!grip&&!paused&&hoverHit){hoverHit=null;drawTool()}};
stage.onpointercancel=stage.onlostpointercapture=e=>{if(ptr&&ptr.id===e.pointerId)release()};
window.addEventListener('blur',release);
window.addEventListener('resize',()=>{release();layout()});
// 辞典から開くときは実験に使う素材と道具を先に選ぶ。
const query=new URLSearchParams(location.search),requested=query.get('material');
material(Object.hasOwn(menu,requested)?requested:'silk');
selectTool(['hand','knife'].includes(query.get('tool'))?query.get('tool'):'chop');force(52);
requestAnimationFrame(frame);

// ── music.js ──
// 2作品で共通の設定を使う。音源はそれぞれのページにある48秒の録音。
function backgroundMusic(){
  const button=$('music'),level=$('volume'),out=$('volumeVal'),tag=$('track');
  const key='altchan.physics.music.1';
  let on=true,amount=38,started=false,issue=false,ctx,bus,source,loading,fallback=false;
  try{
    const prefs=JSON.parse(localStorage.getItem(key));
    if(typeof prefs?.on==='boolean')on=prefs.on;
    if(Number.isFinite(prefs?.amount))amount=Math.min(100,Math.max(1,prefs.amount));
  }catch{}
  const play=()=>on&&started&&!document.hidden&&!paused;
  const gain=()=>amount/100;
  function display(){
    const label=issue?'再試行':on?'ON':'OFF';
    button.setAttribute('aria-pressed',String(on&&!issue));
    button.querySelector('span').textContent='BGM '+label;
    const status=!started?'最初の操作で再生':!play()?'一時停止中':(fallback?!tag.paused:source&&ctx.state==='running')?'再生中':'準備中';
    button.title=issue?'音楽を読み直す':on?status+'　音楽をオフにする':'音楽をオンにする';
    button.setAttribute('aria-label','BGM '+label+'　'+button.title);
    level.value=amount;out.textContent=amount+'%';
  }
  function save(){
    try{localStorage.setItem(key,JSON.stringify({on,amount}))}catch{}
    display();
  }
  function legacy(){
    fallback=true;
    tag.volume=gain();
    if(play())tag.play().then(display).catch(()=>{if(play()){issue=true;display()}});
    else tag.pause();
    display();
  }
  function update(){
    display();
    if(fallback){legacy();return}
    if(!play()){if(ctx?.state==='running')ctx.suspend().catch(()=>{});return}
    try{
      if(!ctx){
        ctx=new (window.AudioContext||window.webkitAudioContext)();
        ctx.onstatechange=display;
        bus=ctx.createGain();bus.gain.value=gain();bus.connect(ctx.destination);
      }
      // 端末の再生制限に合わせ、操作を受け取った時点でコンテキストを開く。
      if(ctx.state!=='running')ctx.resume().then(()=>{if(!play())update()}).catch(()=>{if(!source)legacy()});
      bus.gain.setTargetAtTime(gain(),ctx.currentTime,.025);
      if(source||loading)return;
      loading=fetch(tag.src).then(r=>{
        if(!r.ok)throw Error('BGM');
        return r.arrayBuffer();
      }).then(buf=>ctx.decodeAudioData(buf)).then(decoded=>{
        if(fallback)return;
        source=ctx.createBufferSource();
        source.buffer=decoded;
        source.loop=true;
        source.connect(bus);
        source.start();display();
        if(!play())update();
      }).catch(()=>{loading=null;legacy()});
    }catch{legacy()}
  }
  function unlock(e){
    if(e.target.closest?.('#music,a,#volume,#fxToggle,#fxVolume')||e.type==='keydown'&&!['Enter',' '].includes(e.key))return;
    if(!started||issue||ctx?.state==='suspended'){
      started=true;
      if(issue){issue=false;display()}
      update();
    }
  }
  button.onclick=()=>{started=true;on=issue||!on;issue=false;save();update()};
  level.oninput=()=>{amount=+level.value;on=true;started=true;issue=false;save();update()};
  document.addEventListener('pointerdown',unlock,true);
  document.addEventListener('keydown',unlock,true);
  document.addEventListener('click',unlock,true);
  document.addEventListener('visibilitychange',update);
  new MutationObserver(update).observe($('pause'),{attributes:true,attributeFilter:['aria-label']});
  window.addEventListener('pagehide',()=>{tag.pause();ctx?.suspend().catch(()=>{})});
  window.addEventListener('pageshow',update);
  display();
}
backgroundMusic();

// ── bank.js ──
// 各音の開始秒・長さ（秒）・名前。録音の間には40ミリ秒の無音を置く。
const clips={
  tick:[0.04,0.159,"箸先"],
  clack:[0.239,0.242,"箸先"],
  slice:[0.521,0.303,"包丁"],
  board:[0.864,0.271,"包丁"],
  soft:[1.175,0.406,"柔らかい音"],
  firm:[1.621,0.355,"崩れる音"],
  thud:[2.016,0.316,"皿に着地"],
  jiggle:[2.372,0.348,"ぷるん"],
  snap:[2.76,0.73,"弾ける音"],
  strand:[3.53,0.412,"水の音"],
  stretch:[3.982,1.068,"伸びる音"],
  bubble:[5.09,0.321,"気泡"],
  slip:[5.451,0.407,"とろみ"]
};

// ── effects.js ──
// 長い曲から独立した効果音用の音量。操作前に短い音のデータだけ用意しておく。
function makeEffects(){
  const button=$('fxToggle'),level=$('fxVolume'),out=$('fxVal'),status=$('fxStatus');
  const key='altchan.physics.effects.1',active=new Set();
  let on=true,amount=72,ctx,bus,buffer,loading,loop,issue=false,queue=[],last='';
  try{
    const prefs=JSON.parse(localStorage.getItem(key));
    if(typeof prefs?.on==='boolean')on=prefs.on;
    if(Number.isFinite(prefs?.amount))amount=Math.max(1,Math.min(100,prefs.amount));
  }catch{}
  const audible=()=>on&&!paused&&!document.hidden&&!issue;
  function display(){
    button.textContent=issue?'再試行':on?'効果音 ON':'効果音 OFF';
    button.setAttribute('aria-pressed',String(on&&!issue));
    button.title=issue?'効果音を読み直す':on?'効果音を消す':'効果音を鳴らす';
    status.textContent=issue?'読み込み失敗':!on?'消音中':paused?'一時停止中':last;
    level.value=amount;out.textContent=amount+'%';
  }
  function download(){
    return fetch($('effects').src).then(r=>r.ok?r.arrayBuffer():null).catch(()=>null);
  }
  let data=on?download():null;
  function ready(){
    if(!audible()||ctx?.state!=='running'||!buffer)return;
    const jobs=queue;queue=[];
    for(const j of jobs)if(performance.now()-j.time<300)play(...j.args);
  }
  function fail(){issue=true;clear();display()}
  function unlock(){
    if(!on||issue||document.hidden)return;
    try{
      if(!ctx){
        ctx=new (window.AudioContext||window.webkitAudioContext)();
        bus=ctx.createGain();bus.gain.value=amount/100;bus.connect(ctx.destination);
        ctx.onstatechange=ready;
      }
      if(ctx.state!=='running')ctx.resume().then(ready).catch(fail);
      if(!loading&&!buffer){
        loading=(data||download()).then(bytes=>{
          data=null;
          if(!bytes)throw Error('effects');
          return ctx.decodeAudioData(bytes);
        }).then(decoded=>{buffer=decoded;ready()}).catch(fail).finally(()=>{loading=null});
      }
    }catch{fail()}
  }
  // 毎回同じバッファを参照し、再生位置と長さだけを指定する。
  function play(id,amp=1,rate=1,channel='hit',repeat=false){
    if(!audible()||!ctx)return;
    if(!buffer||ctx.state!=='running'){
      if(!repeat)queue=[...queue.slice(-3),{time:performance.now(),args:[id,amp,rate,channel]}];
      return;
    }
    const [start,duration,label]=clips[id],s=ctx.createBufferSource(),g=ctx.createGain();
    s.buffer=buffer;s.playbackRate.value=rate;g.gain.value=repeat?0:amp;
    s.connect(g);g.connect(bus);
    const note={s,g,channel};active.add(note);
    s.onended=()=>{active.delete(note);s.disconnect();g.disconnect()};
    if(repeat){
      s.loop=true;s.loopStart=start;s.loopEnd=start+duration;
      s.start(0,start);
    }else s.start(0,start,duration);
    if(last!==label){last=label;display()}
    return note;
  }
  function stop(channel){
    queue=channel?queue.filter(j=>j.args[3]!==channel):[];
    for(const note of active){
      if(channel&&note.channel!==channel)continue;
      const {s,g}=note,t=ctx.currentTime;
      g.gain.setTargetAtTime(0,t,.008);s.stop(t+.045);
      if(note===loop)loop=null;
      active.delete(note);
    }
  }
  function clear(){stop();last='';display()}
  function sustain(id,amount){
    if(!audible()||amount<.008){if(loop)stop('loop');return}
    if(!loop)loop=play(id,0,1,'loop',true);
    if(!loop||Math.abs(loop.level-amount)<.005)return;
    loop.level=amount;
    loop.g.gain.setTargetAtTime(amount,ctx.currentTime,.083);
  }
  function save(){
    try{localStorage.setItem(key,JSON.stringify({on,amount}))}catch{}
    issue=false;
    if(!on)clear();
    else{unlock();if(bus)bus.gain.setTargetAtTime(amount/100,ctx.currentTime,.02)}
    display();
  }
  button.onclick=()=>{on=issue||!on;save()};
  level.oninput=()=>{on=true;amount=+level.value;save()};
  for(const type of ['pointerdown','click','keydown'])document.addEventListener(type,e=>{
    if(!e.target.closest?.('a,#fxToggle,#fxVolume'))unlock();
  },true);
  function check(){if(!audible())clear();else display()}
  new MutationObserver(check).observe($('pause'),{attributes:true,attributeFilter:['aria-label']});
  document.addEventListener('visibilitychange',check);
  window.addEventListener('pagehide',clear);
  display();
  return {play,stop,clear,sustain};
}
const fx=makeEffects();

// ── kitchen.js ──
// つつく音・落ちる音・再生速度。素材の硬さや水分を音色で表す。
const timbre={
  silk:['soft','thud',1],cotton:['firm','firm',.86],
  pudding:['jiggle','bubble',1.13],konjac:['bubble','thud',.81],
  agar:['strand','strand',1.22],slime:['slip','jiggle',.78],egg:['slip','soft',1.07]
};
function kitchenSounds(){
  let hitAt=-1,woodAt=-1,stretchAt=-1,hand=null,shift=0;
  function reset(){
    fx.clear();hitAt=woodAt=stretchAt=-1;hand=null;shift=0;
  }
  function touch(power=1){
    const [tap,,rate]=timbre[kind];
    if(sim-hitAt<.09)return;
    fx.play(tap,.54*Math.min(1,power),rate);
    hitAt=sim;
  }
  function slice(){
    if(kind!=='egg')fx.play(timbre[kind][0],.35,timbre[kind][2]*1.12);
    fx.play(tofu()?'slice':'board',.49);
    hitAt=sim;
  }
  function tear(crush){
    const wet=kind==='egg'||kind==='slime';
    fx.play(wet?'bubble':crush?'firm':'snap',.65,crush?.93:1.18);
    if(wet||crush)fx.play(wet?'slip':'strand',.43,.93);
    hitAt=sim;
  }
  function stepSound(){
    const [,fall,rate]=timbre[kind];
    if(grip!==hand){
      hand=grip;
      if(grip&&pressure>2&&sim-woodAt>.15){
        fx.play(pressure>65?'clack':'tick',.19+.0028*pressure);
        woodAt=sim;
      }
    }
    if(kind==='slime'||kind==='agar'||kind==='egg'){
      const h=grip?.failed?null:grip||grab,d=h?Math.hypot(h.x,h.z):0;
      if(d>shift+1.12&&sim-stretchAt>.79){
        fx.play(kind==='slime'?'stretch':timbre[kind][0],.42,rate);
        stretchAt=sim;shift=d;
      }
      shift=Math.min(shift,d);
    }
    // 一度の着地で多数の質点が皿に触れる。最初の衝突だけを採用する。
    if(impact>38&&sim-hitAt>.24){
      const power=Math.min(1,(impact-38)/72);
      fx.play(fall,.25+.56*power,rate*(1.07-.14*power));
      hitAt=sim;
    }
  }
  return {reset,touch,slice,tear,stepSound};
}
// 初期配置は UI の起動時に済むため、初回は音を出さない。
var kitchen=kitchenSounds();

// ── pack.js ──
// 「HTMLを保存」ではこのページが実行しているコード、音楽・効果音と絵を一つにまとめる。
async function offlinePage(){
  if(location.protocol==='file:')return html;
  const get=async path=>{
    const r=await fetch(path);
    if(!r.ok)throw Error(path);
    return r;
  };
  const items=[...new Set(Array.from(html.matchAll(/src="([a-z]+\.(?:webp|png|mp3|wav))"/g),m=>m[1]))];
  const images=await Promise.all(items.map(async name=>{
    const blob=await (await get(name)).blob();
    return new Promise((resolve,reject)=>{
      const reader=new FileReader();
      reader.onload=()=>resolve([name,reader.result]);reader.onerror=reject;
      reader.readAsDataURL(blob);
    });
  }));
  let out=html;
  for(const [name,url] of images)out=out.replaceAll('src="'+name+'"','src="'+url+'"');
  out=out.replaceAll('href="/','href="https://tomtomyoung.github.io/');
  const code=await (await get('engine.js')).text();
  const mark='<script src="engine.js">'+'<'+ '/script>';
  return out.replace(mark,()=>'<script>\n'+code+'\n<'+ '/script>');
}
async function savePage(filename){
  const button=$('save');button.disabled=true;
  try{
    const output=await offlinePage();
    const a=document.createElement('a');
    a.download=filename;
    a.href=URL.createObjectURL(new Blob([output],{type:'text/html;charset=utf-8'}));
    document.body.append(a);a.click();a.remove();
    setTimeout(()=>URL.revokeObjectURL(a.href),30000);
  }catch(error){
    alert('保存できませんでした。通信を確認してからもう一度お試しください。');
  }finally{button.disabled=false}
}

})();
