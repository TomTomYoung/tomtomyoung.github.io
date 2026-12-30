// Run with Node 22.12+ using node test.mjs in this directory.
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {chapters,books} from './course.js';
import * as g from './geometry.js';
import * as r from './raster.js';
import * as p from './pixels.js';
import * as l from './light.js';
import * as s from './shader.js';
const approx=(a,b)=>assert.ok(Math.abs(a-b)<1e-6,a+' ≠ '+b);
const reader=readFileSync(new URL('./reader.html',import.meta.url),'utf8');
assert.equal(chapters.length,21);
assert.equal(new Set(chapters.map(c=>c.id)).size,21);
for(const c of chapters){
  const [label,lo,hi,step,t]=c.control;
  assert.ok(label&&step>0&&t>=lo&&t<=hi);
  assert.ok(reader.includes(c.title)&&reader.includes(c.story)&&reader.includes(c.eq));
  c.refs.forEach(k=>assert.ok(books[k][1].startsWith('https://')));
  c.code.forEach(k=>assert.ok(k in {...g,...r,...p,...l,...s},k));
}
approx(g.bezier(g.profile(),.5)[0],1.16375);
approx(g.dot(g.tilt([4,3,0],.6),g.tilt([4,3,0],.6)),25);
const A=[0,0,1],B=[1,0,.25],C=[0,1,1];
approx(r.perspective(r.bary(.5,0,A,B,C),A,B,C)[1],.2);
let mesh=g.wheel();
for(let i=0;i<=4;i++){
  assert.equal(mesh.f.length,32*4**i);
  assert.equal(mesh.p.length,mesh.f.length);
  assert.ok(mesh.p.flat().every(Number.isFinite));
  if(i<4)mesh=g.subdivide(mesh);
}
for(const target of [48,96,360]){
  const q=g.simplify(g.torus(),target);
  assert.equal(q.f.length,target);
  assert.equal(q.p.length*2,target);
  assert.ok(q.f.every(tri=>new Set(tri).size===3));
}
const N=[0,0,1],V=[0,0,1];
for(const rough of [.12,.16,.52,.95])assert.ok(r.microfacet(N,N,V,rough).every(Number.isFinite));
assert.deepEqual(r.bump(N,.25,.1,0),N);
assert.deepEqual(p.over([1,0,0],p.over([0,1,0],[0,0,1],.5),.5),[.5,.25,.25]);
assert.equal(p.edge([1,1],[5,3],2.5,2.5),3);
assert.equal(p.pyramid([1,0,0,1],2).at(-1)[0],.5);
const [a,b,c]=p.covariance([0,0,0],[.05,0,0],[0,.1,0],N,640,360);
assert.ok(a*c>b*b);
assert.equal(l.hit([0,0,5],[0,0,-1]).object,0);
assert.equal(l.hit([0,0,5],[0,0,1]),null);
for(const id of ['shadow','reflect','path','volume']){
  const t=chapters.find(c=>c.id===id).control[4];
  const frame=side=>l.rayFrame(60,30,id,t,side);
  if(id==='path')assert.deepEqual(frame(false),frame(true));
  else assert.notDeepEqual(frame(false),frame(true));
}
console.log('20 chapters + intro, references, reader, and numerical checks passed.');
