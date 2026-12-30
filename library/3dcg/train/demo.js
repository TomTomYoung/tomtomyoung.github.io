import {F,BG,clip,unit,add,sub,mul,dot,ray,orbit,sqrt,abs,min,max} from './common.js';

// Only used to create sample photographs. Trainers receive RGB arrays and poses, never geometry.
const red=[.93,.225,.142],white=[.99,.942,.79],ink=[.095,.19,.245],lamp=[1,.76,.29];
const terrain=[.15,.52,.51],fir=[.045,.38,.35],stone=[.20,.32,.405],foam=[.56,.9,.83];
const objects=[
  [0,0,-.86,-.746,.85,.88,stone],[0,0,-.747,-.67,.88,.83,terrain],
  [.03,0,-.67,-.57,.345,.325,ink],[.03,0,-.57,-.23,.31,.275,white],
  [.03,0,-.23,.05,.275,.242,red],[.03,0,.05,.35,.242,.21,white],
  [.03,0,.35,.405,.314,.314,ink],[.03,0,.405,.445,.303,.275,red],
  [.03,0,.445,.69,.217,.217,lamp],[.03,0,.69,.743,.29,.29,ink],
  [.03,0,.743,.94,.31,.035,red],[.03,0,.94,1.035,.035,.035,ink],
  [-.51,.035,-.68,-.185,.213,.004,fir],[-.51,.035,-.39,-.025,.15,.004,[.1,.56,.405]],
  [.58,.18,-.68,-.295,.176,.01,fir],[.52,-.27,-.68,-.165,.2,.01,[.115,.48,.38]],
  [-.31,.55,-.71,-.56,.175,.108,foam],[.37,.59,-.72,-.61,.13,.062,stone]
];
for(let i=0;i<7;i++){
  const a=2*Math.PI*i/7;
  objects.push([.03+.215*Math.cos(a),.215*Math.sin(a),.44,.69,.015,.015,ink]);
}
const sun=unit([-.55,.86,.45]);
function trace(o,d){
  let best=1e4,color=BG;
  for(const obj of objects){
    const [cx,cz,low,high,r0,r1,paint]=obj;
    const slope=(r1-r0)/(high-low),x=o[0]-cx,z=o[2]-cz,r=r0+(o[1]-low)*slope;
    const a=d[0]**2+d[2]**2-(slope*d[1])**2,b=x*d[0]+z*d[2]-r*slope*d[1],c=x*x+z*z-r*r;
    const disc=b*b-a*c;
    if(disc>=0)for(const t of [(-b-sqrt(disc))/a,(-b+sqrt(disc))/a]){
      if(t<=0||t>=best)continue;
      const y=o[1]+d[1]*t;if(y<low||y>high)continue;
      const px=x+d[0]*t,pz=z+d[2]*t,n=unit([px,-slope*(r0+(y-low)*slope),pz]);
      const shade=paint===lamp?1:.56+.51*max(0,dot(n,sun));
      const feature=paint===white&&pz>0&&((abs(px)<.076&&y<-.32)||(abs(px)<.046&&abs(y-.21)<.064));
      best=t;color=mul(feature?ink:paint,shade);
    }
    for(const y of [low,high]){
      const t=(y-o[1])/d[1];
      if(t>0&&t<best&&(x+d[0]*t)**2+(z+d[2]*t)**2<=(y===low?r0:r1)**2){
        best=t;color=paint;
      }
    }
  }
  return color;
}
export function demo(size=56){
  const cams=Array.from({length:11},(_,i)=>orbit(12*(i-5),13,44));
  const images=cams.map(c=>{
    const rgb=new F(size*size*3);
    for(let j=0;j<size;j++)for(let i=0;i<size;i++){
      const color=trace(c.o,ray(c,(i+.5)/size,(j+.5)/size));
      for(let k=0;k<3;k++)rgb[3*(j*size+i)+k]=Math.round(255*clip(color[k]))/255;
    }
    return rgb;
  });
  return {size,cams,images,hold:5,names:cams.map((_,i)=>'灯台 '+(i+1))};
}
