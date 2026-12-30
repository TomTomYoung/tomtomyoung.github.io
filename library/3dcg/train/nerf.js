import {F,clip,exp,log,max,min,floor,ray,sig,random,training,adam,bias,BG} from './common.js';

// Dense multiresolution feature grids → ReLU → density + directional RGB.
// Keeping intermediate values for one ray is enough to differentiate the whole image loss.
const levels=[8,16,32],C=4,D=12,H=16,O=13,K=24,S=1.65;
const A=0,B=H*D,U=B+H,V=U+O*H,GRID=V+O;
const count=GRID+C*levels.reduce((n,r)=>n+r**3,0);
export function trilinear(x,y,z,addr,weights,k){
  let base=GRID;
  for(const res of levels){
    const s=(res-1)/(2*S),u=clip((x+S)*s,0,res-1.000001),v=clip((y+S)*s,0,res-1.000001),w=clip((z+S)*s,0,res-1.000001);
    const i=floor(u),j=floor(v),h=floor(w),a=u-i,b=v-j,c=w-h;
    for(let n=0;n<8;n++){
      addr[k]=base+C*(i+(n&1)+res*(j+((n>>1)&1)+res*(h+(n>>2))));
      weights[k++]=(n&1?a:1-a)*(n&2?b:1-b)*(n&4?c:1-c);
    }
    base+=res**3*C;
  }
}
function interval(origin,d){
  let near=.22,far=6;
  for(let i=0;i<3;i++){
    const inv=1/(d[i]||1e-12),a=(-S-origin[i])*inv,b=(S-origin[i])*inv;
    near=max(near,min(a,b));far=min(far,max(a,b));
  }
  return [near,max(0,(far-near)/K)];
}
export class Field{
  constructor(data,seed=1974){
    this.data=data;this.train=training(data);this.rng=random(seed);this.step=0;
    this.w=new F(count);this.grad=new F(count);this.m=new F(count);this.v=new F(count);
    this.addr=new Int32Array(K*24);this.weight=new F(K*24);
    this.list=new Int32Array(count/C+1);this.active=new Uint8Array(count);this.used=0;
    this.tick=new Uint32Array(count);
    this.hidden=new F(K*H);this.feat=new F(K*D);this.delta=new F(D);this.dout=new F(O);
    this.val=new F(K*6);this.out=new F(3);this.raw=new F(O);
    for(let i=0;i<count;i++){
      this.w[i]=(this.rng()*2-1)*(i<B?.65:i<U?0:i<V?.42:i<GRID?0:.08);
    }
    this.w.fill(.075,B,U);this.w[V]=-.45;
  }
  sample(j,d){
    const {feat,hidden,addr,weight,raw,w,val}=this;
    const x=j*D,h=j*H;
    feat.fill(0,x,x+D);
    for(let l=0;l<24;l++){
      const a=addr[j*24+l],f=weight[j*24+l],idx=x+(l>>3)*C;
      for(let z=0;z<C;z++)feat[idx+z]+=w[a+z]*f;
    }
    for(let a=0;a<H;a++){
      let z=w[B+a];for(let i=0;i<D;i++)z+=w[a*D+i]*feat[x+i];
      hidden[h+a]=max(0,z);
    }
    for(let k=0;k<O;k++){
      let z=w[V+k];for(let a=0;a<H;a++)z+=w[U+k*H+a]*hidden[h+a];raw[k]=z;
    }
    const r=j*6;
    val[r]=sig(raw[0]); // derivative of softplus
    for(let k=0;k<3;k++){
      const b=4+3*k;
      val[r+3+k]=sig(raw[1+k]+.22*(d[0]*raw[b]+d[1]*raw[b+1]+d[2]*raw[b+2]));
    }
    return Math.log1p(exp(min(70,raw[0])));
  }
  integrate(o,d,jitter=false){
    const [near,ds]=interval(o,d);
    this.ds=ds;this.out.fill(0);
    let T=1;
    for(let j=0;j<K;j++){
      const t=near+(j+(jitter?this.rng():.5))*ds;
      trilinear(o[0]+t*d[0],o[1]+t*d[1],o[2]+t*d[2],this.addr,this.weight,24*j);
      const density=this.sample(j,d),r=j*6,alpha=1-exp(-density*ds);
      this.val[r+1]=T;this.val[r+2]=alpha;
      for(let k=0;k<3;k++)this.out[k]+=T*alpha*this.val[r+3+k];
      T*=1-alpha;
    }
    for(let k=0;k<3;k++)this.out[k]+=T*BG[k];
    return this.out;
  }
  backward(d,target,pixel,gain){
    const {w,grad:g,val,feat,hidden,addr,weight,dout,delta}=this;
    const error=[0,1,2].map(k=>gain*(this.out[k]-target[pixel+k]));
    const tail=BG.slice();
    for(let j=K-1;j>=0;j--){
      const r=j*6,T=val[r+1],alpha=val[r+2],x=j*D,h=j*H;
      let da=0;
      for(let k=0;k<3;k++){
        const color=val[r+3+k];
        da+=error[k]*T*(color-tail[k]);
        tail[k]=alpha*color+(1-alpha)*tail[k];
        const dc=error[k]*T*alpha*color*(1-color);
        dout[k+1]=dc;
        for(let a=0;a<3;a++)dout[4+3*k+a]=.22*dc*d[a];
      }
      dout[0]=da*(1-alpha)*this.ds*val[r];
      for(let k=0;k<O;k++)g[V+k]+=dout[k];
      delta.fill(0);
      for(let a=0;a<H;a++){
        if(hidden[h+a]<=0)continue;
        let dh=0;
        for(let k=0;k<O;k++){
          const i=U+k*H+a;g[i]+=dout[k]*hidden[h+a];dh+=dout[k]*w[i];
        }
        g[B+a]+=dh;
        for(let i=0;i<D;i++){
          const m=A+a*D+i;g[m]+=dh*feat[x+i];delta[i]+=w[m]*dh;
        }
      }
      for(let k=0;k<24;k++){
        const i=addr[j*24+k],f=weight[j*24+k];
        if(!this.active[i]){this.active[i]=1;this.list[this.used++]=i}
        for(let z=0;z<C;z++)g[i+z]+=delta[(k>>3)*C+z]*f;
      }
    }
  }
  update(batch=48){
    const {rng,train,w,grad,m,v,data:{size}}=this;
    for(let k=0;k<batch;k++){
      const {cam,pixels}=train[floor(rng()*train.length)],x=floor(rng()*size),y=floor(rng()*size);
      const d=ray(cam,(x+.5)/size,(y+.5)/size);
      this.integrate(cam.o,d,true);
      this.backward(d,pixels,3*(x+size*y),2/(3*batch));
    }
    const rate=.008/Math.sqrt(1+this.step/410),cor=bias(++this.step);
    for(let i=0;i<GRID;i++)adam(w,grad,m,v,i,rate,cor);
    // Sparse Adam uses a local update counter per grid vertex.
    for(let k=0;k<this.used;k++){
      const base=this.list[k],scale=bias(++this.tick[base]);
      this.active[base]=0;
      for(let i=base;i<base+C;i++)adam(w,grad,m,v,i,rate*2.35,scale);
    }
    this.used=0;
  }
  render(cam,size){
    const out=new F(size*size*3);
    for(let y=0;y<size;y++)for(let x=0;x<size;x++){
      const d=ray(cam,(x+.5)/size,(y+.5)/size);
      out.set(this.integrate(cam.o,d),3*(x+y*size));
    }return out;
  }
  describe(){return count.toLocaleString('ja')+' パラメーター'}
}
