'use strict';
const assert=require('node:assert/strict');
const fs=require('node:fs'), path=require('node:path');
const read=name=>fs.readFileSync(path.join(__dirname,name),'utf8');
const {bars,plate,E,H,L,t,nu}=require('./solver.js');
function close(a,b,eps=1e-8){assert.ok(Math.abs(a-b)<=eps, a+' differs from '+b)}
for (const area of [2,5,10,20]) for(const P of [0,140,280]){
 const m=bars(area,P);
 close(m.u[1],P*50/(E*10));close(m.u[2],P*50/E*(1/10+1/area));
 close(m.stress[0],P/10);close(m.stress[1],P/area);close(m.reaction,-P);
 for(const row of m.K)close(row.reduce((a,b)=>a+b),0)
}
const refs=[12.0354,16.5647,18.3593,18.8849];
for(const [i,ny] of [2,4,8,16].entries()){
 const m=plate(ny,20),one=plate(ny,1);
 close(m.ry,20);close(m.rx,0);close(m.moment/(20*L),1,1e-9);close(m.error,0);
 close(m.energy,m.external);close(m.energy,400*one.energy);
 close(-1000*m.tip,refs[i],1e-4);close(m.tip,20*one.tip);
 close(m.maxVM,20*one.maxVM);assert.ok(m.elements[0].stress[0]<0 && m.elements[2*ny-1].stress[0]>0);
 close(m.elements.reduce((a,e)=>a+e.area,0),L*H);
 for(const e of m.elements)for(let j=0;j<6;j++)for(let k=0;k<6;k++)close(e.K[j][k],e.K[k][j]);
 const p=plate(ny,80,true),s=80/(t*H);
 close(p.rx,-80);close(p.ry,0);close(p.error,0);close(p.moment,0);
 for(const e of p.elements){close(e.stress[0],s);close(e.stress[1],0);close(e.stress[2],0)}
 p.pts.forEach(([x,y],j)=>{close(p.u[2*j],s*x/E);close(p.u[2*j+1],-nu*s*y/E)});
 console.log(m.elements.length,'triangles, displacement (um)',-1000*m.tip,'reaction (N)',m.ry,'residual (N)',m.error)
}
const free=plate(4,0);close(free.tip,0);close(free.maxVM,0);
const csv=read('pen-data.csv').trim().split(/\r?\n/).slice(1).map(s=>s.split(',').map((x,i)=>!i?x:x===''?null:+x));
const lab=read('lab.js'),page=read('index.html');
assert.deepEqual(csv,JSON.parse(lab.match(/^const series=(.*);$/m)[1]));
assert.equal(csv.length,14);
for(const a of csv){close(a[6]+2*a[7],3.64);assert.ok(a[6]>=0 && a[7]>=0)}
const ids=[...page.matchAll(/\sid="([^"]+)"/g)].map(x=>x[1]);
assert.equal(ids.length,new Set(ids).size);
for(const m of page.matchAll(/href="#([^"]+)"/g))assert.ok(ids.includes(m[1]),m[1]);
for(const m of lab.matchAll(/\$\('([^']+)'\)/g))assert.ok(ids.includes(m[1]),m[1]);
console.log('Passed: bars, bending, uniform axial patch, CSV and local references.');
