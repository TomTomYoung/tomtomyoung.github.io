const fs=require('node:fs'),assert=require('node:assert/strict');
const read=k=>fs.readFileSync('./'+k,'utf8');
const media=k=>'data:'+({mp3:'audio/mpeg',wav:'audio/wav',svg:'image/svg+xml'}[k.split('.').at(-1)])+';base64,'+fs.readFileSync('./'+k).toString('base64');
const html=read('index.html').replace('<link rel="stylesheet" href="style.css">',()=>'<style>'+read('style.css')+'</style>')
.replace(/src="(title.svg|music.mp3)"/g,(_,name)=>'src="'+media(name)+'"')
.replace('<script src="audio.js">',()=>'<script>window.tofuPack='+JSON.stringify({'effects.wav':media('effects.wav')})+'</script><script src="audio.js">')
.replace(/<script src="(\w+.js)"><\/script>/g,(_,name)=>'<script>'+read(name)+'</script>');
assert(!html.includes('<script src='));
for(const type of ['audio/mpeg','audio/wav','image/svg+xml'])assert(html.includes('data:'+type+';base64,'));
for(const [,src] of html.matchAll(/<script>([\s\S]*?)<\/script>/g))new Function(src);
fs.writeFileSync('./Tofu-Chinchiro.html',html);
console.log(html.length);
