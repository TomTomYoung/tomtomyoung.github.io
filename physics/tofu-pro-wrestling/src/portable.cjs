const fs=require('node:fs'),assert=require('node:assert/strict');
const read=k=>fs.readFileSync('./'+k,'utf8');
const media=name=>'data:'+({mp3:'audio/mpeg',wav:'audio/wav',webp:'image/webp',svg:'image/svg+xml'}[name.split('.').at(-1)])+';base64,'+fs.readFileSync('./'+name).toString('base64');
const assets=Object.fromEntries(['effects.wav',...Object.keys(require('../arena.js').roster).map(k=>k+'.webp')].map(k=>[k,media(k)]));
const html=read(process.argv[2]||'index.html')
.replace('<link rel="stylesheet" href="style.css">',()=>'<style>'+read('style.css')+'</style>')
.replace(/(href|src)="(silk.webp|title.svg|music.mp3|table.webp)"/g,(_,key,filename)=>key+'="'+media(filename)+'"')
.replace('<script src="food.js">',()=>'<script>window.tofuPack='+JSON.stringify(assets)+'</script><script src="food.js">')
.replace(/<script src="(\w+.js)"><\/script>/g,(_,name)=>'<script>'+read(name)+'</script>');
assert(!html.includes('<script src='));
assert(html.includes('data:audio/wav'));
assert(html.includes('data:audio/mpeg'));
assert(html.includes('data:image/svg+xml'));
assert(html.includes('function createFood'));
assert(html.includes('const roster='));
for(const [,src] of html.matchAll(/<script>([\s\S]*?)<\/script>/g))new Function(src);
fs.writeFileSync('./Tofu-Pro-Wrestling.html',html);
console.log('Self-contained HTML',fs.statSync('./Tofu-Pro-Wrestling.html').size,'bytes');
