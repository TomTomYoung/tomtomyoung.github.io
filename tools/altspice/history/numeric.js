// Mechanical units: mm, ms, g, N, rad. Volumes in µL. Sample every 0.2–1 ms.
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
 return [['time_ms',...config.metrics.map(([k,u])=>k+' ('+u+')'),...config.keys,'状態'],...a.map(f=>[+f.t.toFixed(7),...f.c,...config.keys.map(k=>f[k]),f.label])].map(q=>q.join(',')).join('\n')
}
