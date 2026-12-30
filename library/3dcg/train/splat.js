import {F,abs,clip,sig,logit,exp,log,floor,max,min,sqrt,random,ray,project,add,sub,dot,mul,training,adam,bias,BG} from './common.js';

// p = centre, log diagonal and lower entries of L, opacity logit and RGB logits.
// Σ = L Lᵀ. This parameterisation keeps the covariance positive definite.
function make(point,color,s){
  const l=log(s);
  return {p:new F([...point,l,l,l,0,0,0,logit(.54),...color.map(x=>logit(clip(x,.02,.98)))]),
    g:new F(13),m:new F(13),v:new F(13),age:0,score:0};
}
function seedPoints(train,n,num,rng){
  const points=[];
  for(let k=0;k<num;k++){
    const view=train[k%train.length],x=floor(rng()*n),y=floor(rng()*n);
    const d=ray(view.cam,(x+.5)/n,(y+.5)/n);
    const color=Array.from(view.pixels.slice(3*(x+y*n),3*(x+y*n)+3));
    let best=Infinity,point;
    for(let j=0;j<22;j++){
      const pos=add(view.cam.o,mul(d,1.58+(j+rng())*.135));
      let total=0,count=0;
      const stride=max(1,Math.ceil(train.length/9));
      for(let l=k%stride;l<train.length;l+=stride){
        const other=train[l];if(other===view)continue;
        const [u,v,z]=project(other.cam,pos);
        if(u<0||u>=1||v<0||v>=1||z<.18)continue;
        const idx=3*(floor(u*n)+n*floor(v*n));let e=0;
        for(let h=0;h<3;h++)e+=(color[h]-other.pixels[idx+h])**2;
        total+=min(e,.28);count++;
      }
      const score=(count?total/count:.35)+.026/(1+count)+.002*dot(pos,pos);
      if(score<best){best=score;point=pos}
    }
    points.push(make(point,color,clip(3/(view.cam.fx*sqrt(num))*.91,.03,.16)));
  }
  return points;
}
export function footprint(item,c,n){
  const p=item.p,q=sub([p[0],p[1],p[2]],c.o),z=dot(q,c.f);
  if(z<.15)return null;
  const u=dot(q,c.r)/z,v=dot(q,c.d)/z,x=n*(c.cx+c.fx*u),y=n*(c.cy+c.fy*v);
  const j=mul(sub(c.r,mul(c.f,u)),n*c.fx/z),k=mul(sub(c.d,mul(c.f,v)),n*c.fy/z);
  const lx=exp(p[3]),ly=exp(p[4]),lz=exp(p[5]);
  const axis=a=>[a[0]*lx+a[1]*p[6]+a[2]*p[7],a[1]*ly+a[2]*p[8],a[2]*lz];
  const A=axis(j),B=axis(k);
  const s=dot(A,A)+.27,t=dot(A,B),w=dot(B,B)+.27,det=s*w-t*t;
  const rx=3.5*sqrt(s),ry=3.5*sqrt(w);
  if(x+rx<0||y+ry<0||x-rx>=n||y-ry>=n)return null;
  return {item,x,y,z,j,k,A,B,lx,ly,lz,rx,ry,aa:w/det,ab:-t/det,bb:s/det,
    opacity:sig(p[9]),color:[sig(p[10]),sig(p[11]),sig(p[12])]};
}
function projectGrad(h,f,gx,gy,xx,xy,yy){
  const {j,k,A,B,z,lx,ly,lz,item:{p,g}}=h;
  const a=add(mul(A,xx),mul(B,xy)),b=add(mul(A,xy),mul(B,yy));
  // Gradient with respect to the two rows of J, including the depth derivative.
  const back=v=>[lx*v[0],p[6]*v[0]+ly*v[1],p[7]*v[0]+p[8]*v[1]+lz*v[2]];
  const dj=back(a),dk=back(b);
  const gz=-(dot(dj,j)+dot(dk,k))/z;
  const u=gx-dot(dj,f)/z,v=gy-dot(dk,f)/z;
  for(let i=0;i<3;i++)g[i]+=u*j[i]+v*k[i]+gz*f[i];
  g[3]+=lx*(j[0]*a[0]+k[0]*b[0]);g[4]+=ly*(j[1]*a[1]+k[1]*b[1]);
  g[5]+=lz*(j[2]*a[2]+k[2]*b[2]);
  g[6]+=j[1]*a[0]+k[1]*b[0];g[7]+=j[2]*a[0]+k[2]*b[0];g[8]+=j[2]*a[1]+k[2]*b[1];
}
// Forward and reverse-mode derivatives use the same depth order and support.
// During backprop, final − prefix is the contribution still behind this point.
export function composite(points,cam,n,target=null){
  const list=[];
  for(const p of points){
    const h=footprint(p,cam,n);if(h)list.push(h);
  }
  list.sort((a,b)=>a.z-b.z);
  const final=new F(n*n*3),T=new F(n*n);
  for(let pass=0;pass<=(target?1:0);pass++){
    const acc=pass?new F(n*n*3):final;T.fill(1);
    for(const h of list){
      const {x,y,rx,ry,aa,ab,bb,color,opacity,item}=h,g=item.g;
      let gx=0,gy=0,xx=0,xy=0,yy=0,score=0;
      const left=max(0,floor(x-rx)),right=min(n-1,floor(x+rx));
      const bot=min(n-1,floor(y+ry));
      for(let v=max(0,floor(y-ry));v<=bot;v++)for(let u=left;u<=right;u++){
        const idx=v*n+u,trans=T[idx],dx=u+.5-x,dy=v+.5-y;
        const sx=aa*dx+ab*dy,sy=ab*dx+bb*dy,d2=sx*dx+sy*dy;
        if(d2>12.25||trans<1e-5)continue;
        const a=opacity*exp(-.5*d2),m=a*trans;
        let da=0;
        for(let l=0;l<3;l++){
          const i=3*idx+l,c=color[l];
          acc[i]+=m*c;
          if(pass){
            const error=2*(final[i]-target[i])/(3*n*n);
            da+=error*(trans*c-(final[i]-acc[i])/(1-a));
            g[10+l]+=error*m*c*(1-c);
          }
        }
        T[idx]=trans*(1-a);
        if(pass){
          const f=da*a;
          g[9]+=f*(1-opacity);gx+=f*sx;gy+=f*sy;
          xx+=f*sx*sx;xy+=f*sx*sy;yy+=f*sy*sy;
          score+=abs(f);
        }
      }
      if(pass){
        projectGrad(h,cam.f,gx,gy,xx,xy,yy);
        item.score=item.score*.92+score*.08;
      }
    }
    if(!pass)for(let i=0;i<n*n;i++)for(let l=0;l<3;l++)final[i*3+l]+=T[i]*BG[l];
  }
  return final;
}
export function refine(points,limit){
  const keep=points.filter(q=>sig(q.p[9])>.045);
  if(keep.length<20)return points;
  const ranked=[...keep].sort((a,b)=>b.score-a.score);
  const count=min(floor(ranked.length*.19),limit-ranked.length);
  for(let k=0;k<count;k++){
    const q=ranked[k],p=q.p;
    const axes=[[exp(p[3]),p[6],p[7]],[0,exp(p[4]),p[8]],[0,0,exp(p[5])]];
    const axis=axes.sort((a,b)=>dot(b,b)-dot(a,a))[0];
    if(dot(axis,axis)<.00015)continue;
    const child=make([0,0,0],[.5,.5,.5],1);
    for(let i=3;i<6;i++)p[i]+=log(.79);
    for(let i=6;i<9;i++)p[i]*=.79;
    p[9]=logit(1-sqrt(1-sig(p[9])));
    child.p.set(p);
    for(let i=0;i<3;i++){p[i]-=.48*axis[i];child.p[i]+=.48*axis[i]}
    q.score=0;q.age=0;q.m.fill(0);q.v.fill(0);keep.push(child);
  }
  return keep;
}
export class Splats{
  constructor(data,seed=1974){
    this.data=data;this.train=training(data);this.step=0;
    this.rng=random(seed);
    this.points=seedPoints(this.train,data.size,min(560,6*data.size),this.rng);
    this.bag=[];
  }
  render(cam,n){return composite(this.points,cam,n)}
  update(){
    const {train,rng,bag,data:{size}}=this;
    if(!bag.length){
      for(let i=0;i<train.length;i++){
        const j=floor(rng()*(i+1));bag[i]=bag[j];bag[j]=i;
      }
    }
    const {cam,pixels}=train[bag.pop()];
    composite(this.points,cam,size,pixels);
    const scale=.32+.68/(1+this.step/160);
    for(const q of this.points){
      const {p,g,m,v}=q,cor=bias(++q.age);
      for(let i=0;i<13;i++){
        const rate=i<3?.009:i<6?.045:i<9?.004:i===9?.07:.105;
        adam(p,g,m,v,i,rate*scale,cor);
        p[i]=i<3?clip(p[i],-2.8,2.8):i<6?clip(p[i],-5,-.98):i<9?clip(p[i],-.25,.25):clip(p[i],-6,6);
      }
    }
    this.step++;
    if(this.step%26===0&&this.step<=260)this.points=refine(this.points,min(1850,size*21));
  }
  describe(){return this.points.length.toLocaleString('ja')+' 個のガウス分布'}
}
