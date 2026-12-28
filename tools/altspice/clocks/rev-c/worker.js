'use strict'
importScripts('../alt.js','../escapement.js','geometry.js','solver.js')
onmessage=({data:{d,m,opt}})=>{
 const a=prepare(d,m)
 opt.progress=x=>postMessage({x})
 postMessage({result:simulate(a,opt)})
}
