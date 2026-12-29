'use strict';
// Each model is restricted to its own set of variables. All concentrations in the pH solver use mol/L.
const Lab = (() => {
  const fraction = (w,s)=>100*s/(w+s);
  function charge(ph,v,pKa){
    const h=10**(-ph), ka=10**(-pKa);
    const acid=0.010*20/(20+v), cation=0.010*v/(20+v);
    return h + cation - 1e-14/h - acid*ka/(ka+h);
  }
  function titrate(v,pKa){
    let lo=0, hi=14;
    for(let i=0;i<54;i++){
      const mid=(lo+hi)/2;
      if(charge(mid,v,pKa)>0) lo=mid;
      else hi=mid;
    }
    return (lo+hi)/2;
  }
  // Cache the trajectory for time scrubbing, with one point every 0.1 s.
  let previousKey='',trajectory=[];
  function consecutive(t,k1,k2){
    const key=k1+'-'+k2;
    if (key!==previousKey){
      previousKey=key;
      const h=.025, f=([a,b])=>[-k1*a,k1*a-k2*b,k2*b];
      const move=(s,d,dt)=>s.map((v,j)=>v+dt*d[j]);
      let y=[100,0,0];
      trajectory=[y];
      for(let n=1;n<=1600;n++){
        const d1=f(y),d2=f(move(y,d1,h/2)),d3=f(move(y,d2,h/2)),d4=f(move(y,d3,h));
        y=y.map((v,j)=>v+h*(d1[j]+2*d2[j]+2*d3[j]+d4[j])/6);
        if(n%4===0)trajectory.push(y);
      }
    }
    return trajectory[Math.round(t*10)];
  }
  const peakTime=(k1,k2)=> k1===k2 ? 1/k1 : Math.log(k2/k1)/(k2-k1);
  const definitions=[];
  const initial=i=>definitions[i].params.map(p=>p[5]);
  const quantize=([,,lo,hi,step,def],x)=>Number.isFinite(x)?+Math.min(hi,Math.max(lo,lo+step*Math.round((x-lo)/step))).toFixed(4):def;
  return {definitions,initial,quantize,titrate,charge,peakTime,consecutive};
})();
if(typeof module!=='undefined')module.exports=Lab;

