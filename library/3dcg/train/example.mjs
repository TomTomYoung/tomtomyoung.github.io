import {demo} from './demo.js';
import {build,assess,budgets,ids,pack,unpack} from './models.js';
import {writeFileSync} from 'node:fs';
import assert from 'node:assert/strict';
const data=demo(56),models={},curves={};
for(const id of ids){
  const m=models[id]=build(id,data),total=budgets[56][ids.indexOf(id)];
  const curve=curves[id]=[];
  for(let i=0;i<=10;i++){
    while(m.step<total*i/10)m.update();
    curve.push(assess(m).stat);
  }
  console.log(id,curve[0],curve.at(-1));
}
const file=pack(data,models,curves),restored=unpack(file);
for(const id of ids)assert.deepEqual(assess(models[id]),assess(restored.models[id]));
writeFileSync(new URL('./lighthouse.cgtrain',import.meta.url),new Uint8Array(file));
