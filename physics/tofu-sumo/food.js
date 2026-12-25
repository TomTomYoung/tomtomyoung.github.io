const foodMenu={
  silk:{name:'絹ごし豆腐',en:'Tofu',hard:28,damp:33},
  cotton:{name:'木綿豆腐',en:'Tofu',hard:81,damp:69},
  pudding:{name:'プリン',en:'Pudding',hard:22,damp:17},
  konjac:{name:'こんにゃく',en:'Konjac',hard:72,damp:11},
  agar:{name:'ところてん',en:'Tokoroten',hard:37,damp:31},
  slime:{name:'スライム',en:'Slime',hard:9,damp:81},
  egg:{name:'生卵',en:'Raw egg',hard:31,damp:49}
};
/* Adapted from 豆腐の物理演算. One independent material lattice per
   competitor. The moving centre of mass is handled in arena.js. */
function createFood(type){
"use strict";
let lean=0,press=0,broken=false;
/* SI time, centimetres, z up. Each point has the same lumped mass.
   Internal forces are a position-based approximation, not a food measurement. */
const S=Math.sin(34*Math.PI/180), C=Math.cos(34*Math.PI/180);
const nx=9,ny=8,nz=6,n=nx*ny*nz,A=10.95,B=8.7,H=5.85,dt=1/240;
const pos=new Float64Array(3*n),prev=pos.slice(),vel=pos.slice(),ref=pos.slice(),w=pos.slice();
const clamp=(x,a,b)=>Math.min(b,Math.max(a,x)), idx=(i,j,k)=>3*(i+nx*(j+ny*k));
let stiffness=28,damping=33,gravity=1,grab=null,shake=0,impact=0,slow=false;
const turn=.278,cs=Math.cos(turn),sn=Math.sin(turn);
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
    // Weaken the bonds spanning the advancing crack. Links are only
    // removed completely when we divide the connected components.
    let rate=stiff*e[t+3];
    if(damage>.24 && (ref[i]>0)!==(ref[j]>0) &&
       ref[i+2]+ref[j+2]>H*2*(1-damage))rate*=1-.86*damage;
    rate+=Math.max(0,.44-rate)*clamp((Math.abs(1-ratio)-(kind==='slime'&&ratio>1?1.72:.32))*6,0,1);
    let f=.5*rate*(1/ratio-1);
    p[i]+=x*f;p[i+1]+=y*f;p[i+2]+=z*f;
    p[j]-=x*f;p[j+1]-=y*f;p[j+2]-=z*f;
  }
}
// The ground is flat in each travelling frame. Its outer edge belongs
// exclusively to the world solver and cannot pull either fighter back.
function floor(){return 0}
function step(){
  if(freeMode())return freeStep();
  const p=pos,v=vel;
  let mx=0,my=0,mz=0,ux=0,uy=0,uz=0;
  for(let i=0;i<p.length;i+=3){
    mx+=p[i];my+=p[i+1];mz+=p[i+2];ux+=v[i];uy+=v[i+1];uz+=v[i+2];
  }
  mx/=n;my/=n;mz/=n;ux/=n;uy/=n;uz/=n;
  const [rigid,memory,bulk]=adjustSolids();
  const hard=stiffness*.01,stiff=(.04+.33*hard*hard)*rigid,match=(.008+.022*hard*hard)*memory;
  const drag=Math.exp(-(.22+damping*.16)*dt),air=Math.exp(-.41*dt);
  const az=-981*gravity;
  const splitBody=bodies.length>0;
  if(splitBody)for(let b of bodies)bodyPose(b);
  prev.set(p);
  for(let i=0;i<p.length;i+=3){
    let body;
    if(splitBody){
      body=bodies[label[i/3]];
      ux=body.u;uy=body.v;uz=body.w;
    }
    p[i]+=dt*((v[i]-ux)*drag+ux*air);
    p[i+1]+=dt*((v[i+1]-uy)*drag+uy*air);
    p[i+2]+=dt*((v[i+2]-uz)*drag+uz*air+az*dt);
    // Acceleration in the moving frame acts most on the top surface.
    const h=ref[i+2]/H;
    p[i] += (lean*(h-.26) + press*ref[i]*.11)*dt;
    p[i+2] -= press*h*.95*dt;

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

  if(bodies.length>1)contactList();
  impact=0;
  for(let pass=0;pass<2;pass++){
    distances(stiff,pass===1);
    volume((.48+.13*hard)*bulk);
    if(bodies.length>1)collide();
    for(let i=0;i<p.length;i+=3){
      let bottom=0;
      if(bodies.length){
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

function notifyBreak(message){
  notice=message;noticeAge=0;
}

function rough(j){return Math.sin(13.12*j+.456)*Math.cos(j*2.149)}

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
  const N=Math.ceil(L/.405);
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
  const steps=20,phase=random()*T;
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
  for(let i=0;i<191;i++){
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
/* Distinct reference geometries and constitutive parameters. Grips & tool
   controls use the same centimetre coordinates for all seven choices. */
const menu=foodMenu;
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

function openYolk(){
  if(yolkOpen)return;
  yolkOpen=true;
  const b=bodies[0];
  for(let j of b.ids){
    const i=3*j;
    vel[i]+=7.7*(pos[i]-b.x);vel[i+1]+=7.7*(pos[i+1]-b.y);
    vel[i+2]=Math.min(vel[i+2],0);
  }
  notifyBreak('黄身の膜が破れました');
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
      rodLink(i,i+3,.772,(.85+.145*h)*(r===8?1-.86*damage:1));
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
        pos[i+a]+=(.048+.0014*stiffness)*(1-.7*damage)*(t+ref[i+a]-eggRest[a]-pos[i+a]);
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
  // The mat of noodles and the egg white keep a weak tether to their
  // travelling frame, even when the player does many jumps in a row.
  if(!broken)for(let i=0;i<pos.length;i+=3){
    const k=egg?.0025:.0051;
    pos[i]+=(ref[i]-pos[i])*k+lean*dt*(ref[i+2]-.7)*.24;
    pos[i+1]+=(ref[i+1]-pos[i+1])*k;
    pos[i+2]-=press*dt*ref[i+2]*.18;
  }

  freePairs(egg);impact=0;
  for(let pass=0;pass<(egg?2:4);pass++){
    if(!egg)rodConstraints(pass);
    freeCollide(egg,pass);
    for(let j=0;j<n;j++){
      const i=3*j;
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
  if(egg&&broken&&!yolkOpen&&impact>57+stiffness*.28&&fluidTime>.085)openYolk();
  return e/n;
}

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
        const steps=Math.max(1,Math.ceil(Math.sqrt(vDot(d,d))*1.35-1e-6));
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

// Battle-specific material interface. All motion below is local to the
// moving fighter. Unit conversion and arena gravity live in arena.js.
kind=type;
stiffness=menu[kind].hard;
damping=menu[kind].damp;
garnish=tofu();
let damage=0,clock=0,dirty=true,age=0,lastDraw=-10;
function reset(){
  damage=0;broken=false;lean=0;press=0;clock=0;dirty=true;age=0;lastDraw=-10;
  resetBody();
  for(let k=0;k<19;k++)step();
  recenter();
}
reset();
function impulse(dx,down){
  const softness=1.16-stiffness*.006;
  for(let i=0;i<pos.length;i+=3){
    const h=clamp(ref[i+2]/H,0,1);
    const f=freeMode()?.53:.99;
    const near=clamp(.5-ref[i]*Math.sign(dx)/13,0,1);
    vel[i]+=dx*softness*f*(h-.43+near*.67);
    vel[i+2]-=down*softness*(h+.025)*f;
  }
  age=0;dirty=true;
}
function burst(side=1){
  if(broken)return;
  broken=true;
  if(kind==='egg')openYolk();
  else if(!freeMode()){
    const tags=new Int32Array(n);
    for(let j=0;j<n;j++){
      const i=j*3;
      tags[j]=(ref[i]+ref[i+1]*.21+.47*rough(j)>0?1:0)+(ref[i+1]-.42*ref[i+2]+1.2>.51*rough(j+53)?2:0);
    }
    partition(tags,0);
    for(const b of bodies)for(const j of b.ids){
      const i=3*j;
      vel[i]=b.x*7.8+side*5;vel[i+1]=b.y*8.1;vel[i+2]=18+rough(j)*5;
    }
  } else {
    const halves=[];
    for(const b of bodies){
      // The original 24 rods have 18 particles each. Remove the links
      // across the split without ever creating or discarding a particle.
      const k=9+Math.round(2*rough(b.ids[0]));
      halves.push(b.ids.slice(0,k),b.ids.slice(k));
    }
    freeGroups(halves);
    for(const b of bodies)for(const j of b.ids){
      vel[j*3]=b.x*9+side*4;vel[j*3+2]=21+rough(j)*6;
    }
  }
  age=0;dirty=true;
}
function recenter(){
  let x=0,y=0,vx=0,vy=0;
  for(let j=0;j<3*n;j+=3){
    x+=pos[j];y+=pos[j+1];vx+=vel[j];vy+=vel[j+1]
  }
  x/=n;y/=n;vx/=n;vy/=n;
  for(let j=0;j<3*n;j+=3){
    pos[j]-=x;pos[j+1]-=y;vel[j]-=vx;vel[j+1]-=vy
  }
  if(freeMode())for(const part of bodies)freeCenter(part);
}
function animate(seconds,push,squeeze){
  const p=squeeze*(3.1+stiffness*.09);
  if(Math.abs(push-lean)>.25||Math.abs(press-p)>.08)age=0;
  lean=push;press=p;
  age+=seconds;
  if(age>.74&&!broken)return;
  clock=Math.min(clock+seconds,.0334);
  while(clock>=dt){
    step();
    if(!broken)recenter();
    clock-=dt;dirty=true;
  }
}
function point(i,j,k){
  const o=idx(i,j,k);
  return [pos[o],-pos[o+1]*S-pos[o+2]*C];
}
// Five horizontal strips form a moving convex contact envelope. For
// each side keep a small patch, so a single stray noodle or droplet
// cannot carry the load. X and Z are in the local frame, before scaling.
const profile={left:new Float64Array(5),right:new Float64Array(5),height:0};
const sums=new Float64Array(10),counts=new Int32Array(10);
function skinProfile(){
  const {left,right}=profile;
  let zmax=0;
  for(let i=2;i<3*n;i+=3)zmax=Math.max(zmax,pos[i]);
  const h=profile.height=Math.max(1,zmax+(freeMode()?.32:0));
  left.fill(0);right.fill(0);sums.fill(0);counts.fill(0);
  for(let i=0;i<3*n;i+=3){
    const k=clamp(Math.floor(pos[i+2]*5/h),0,4),x=pos[i];
    left[k]=Math.max(left[k],-x);right[k]=Math.max(right[k],x);
  }
  for(let i=0;i<3*n;i+=3){
    const k=clamp(Math.floor(pos[i+2]*5/h),0,4),x=pos[i];
    if(x>=right[k]-1.25){sums[k]+=x;counts[k]++}
    if(-x>=left[k]-1.25){sums[k+5]-=x;counts[k+5]++}
  }
  for(let k=0;k<5;k++){
    right[k]=Math.max(0,sums[k]/Math.max(1,counts[k])+(freeMode()?.28:0));
    left[k]=Math.max(0,sums[k+5]/Math.max(1,counts[k+5])+(freeMode()?.28:0));
  }
  return profile;
}
// Apply inward displacement and speed at the actual contact patch. The
// centre impulse is handled separately. Return local compression divided
// by rest length as an input to fracture, not a paint-only hit effect.
function loadSurface(side,z,normal,down=0){
  const h=profile.height,band=clamp(Math.floor(5*z/h),0,4);
  const reach=(side>0?profile.right:profile.left)[band];
  const soft=(1.16-stiffness*.006)*(freeMode()?.76:1);
  let sum=0,m=0;
  for(let i=0;i<3*n;i+=3){
    const depth=Math.max(0,reach-side*pos[i]),off=pos[i+2]-z;
    const weight=1/(1+.22*depth*depth+.28*off*off);
    if(weight<.045)continue;
    const dx=-side*soft*weight*normal;
    vel[i]+=dx;
    vel[i+2]+=soft*weight*(.14*normal*(pos[i+2]/h-.27)-down);
    pos[i]+=dx*dt*.68;
    if(weight>.33){
      sum+=weight*Math.max(0,(side*(ref[i]-pos[i]))/Math.max(2,reach));
      m+=weight;
    }
  }
  recenter();age=0;dirty=true;
  return Math.min(.38,sum/Math.max(1,m));
}
function audit(){
  const seen=new Uint8Array(n);
  if(!bodies.length)seen.fill(1);
  for(let k=0;k<bodies.length;k++)for(const j of bodies[k].ids){
    if(j>=0&&j<n&&label[j]===k)seen[j]++;
  }
  let max=0,velocity=0;
  for(let i=0;i<3*n;i++){
    max=Math.max(max,Math.abs(pos[i]));
    velocity=Math.max(velocity,Math.abs(vel[i]));
  }
  return {clean:Number.isFinite(max+velocity),extent:max,velocity,
    unique:seen.every(x=>x===1),count:seen.reduce((a,b)=>a+b,0),
    parts:bodies.length,yolkOpen,largest:bodies.length?Math.max(...bodies.map(b=>b.ids.length)):n};
}
function separated(){
  if(kind==='egg')return yolkOpen;
  if(kind==='agar')return bodies.length>=rodCount*2;
  return bodies.length>1 && bodies[0].ids.length<=n/2;
}
let can,ctx,pic;
function image(res,time,interval){
  if(!can){can=document.createElement('canvas');ctx=can.getContext('2d')}
  res=Math.min(33,Math.max(9,Math.round(res)));
  if(can.width!==res*22||can.height!==res*21){
    can.width=res*22;can.height=res*21;
    pic=ctx.createImageData(can.width,can.height);
    dirty=true;lastDraw=-5;
  }
  if(dirty&&(lastDraw<0||time-lastDraw>=interval||time<lastDraw)){
    deform();
    rasterize(pic.data,can.width,can.height,res,11*res,13*res);
    ctx.putImageData(pic,0,0);
    lastDraw=time;dirty=false;
  }
  return can;
}
return {point,animate,impulse,reset,burst,image,skinProfile,loadSurface,separated,
  hard:stiffness/100,visc:damping/100,sample:audit,
  yolkPos(){const b=bodies[0];return [b.x,-S*b.y-C*(b.z+.11)]},
  weaken(x){damage=clamp(x,0,1);age=0}};
}
if(typeof module!=='undefined')module.exports=createFood;
