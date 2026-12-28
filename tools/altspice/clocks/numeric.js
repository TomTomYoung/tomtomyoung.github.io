// Elapsed time unit per model. Display samples are independent of the integration step.
function clip(x,a=0,b=1){return Math.min(b,Math.max(a,x))}
function pulse(t,a,b,c,d){return clip(Math.min((t-a)/(b-a),(d-t)/(d-c)))}
function peak(a,i){return Math.max(...a.map(f=>f.c[i]))}
function run(div,step){
 const h=config.dt/div, n=Math.round(config.duration/h), skip=Math.max(1,Math.round(n/1200)),a=[]
 for(let i=0;i<=n;i++){
  const t=h*i,f=step(t,i?h:0)
  if(i%skip===0||i===n){
   if(!f.c.every(Number.isFinite)||!config.keys.every(k=>Number.isFinite(f[k])))throw Error('計算発散 '+t)
   a.push({...f,t})
  }
 }
 return a
}
function csv(a){
 return [['elapsed_'+config.unit,...config.metrics.map(([k,u])=>k+' ('+u+')'),...config.keys,'状態'],...a.map(f=>[+f.t.toFixed(7),...f.c,...config.keys.map(k=>f[k]),f.label])].map(q=>q.join(',')).join('\n')
}

const deg=Math.PI/180
function step4(x,v,h,acc){
 const a=acc(x,v),b=acc(x+v*h/2,v+a*h/2),c=acc(x+(v+a*h/2)*h/2,v+b*h/2),d=acc(x+(v+b*h/2)*h,v+c*h)
 return [x+h*v+h*h*(a+b+c)/6,v+h*(a+2*b+2*c+d)/6]
}
