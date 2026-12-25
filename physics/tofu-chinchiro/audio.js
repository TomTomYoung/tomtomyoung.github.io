const $=id=>document.getElementById(id);
// 各音の開始秒・長さ（秒）・名前。録音の間には40ミリ秒の無音を置く。
const clips={
  tick:[0.04,0.159,"箸先"],
  clack:[0.239,0.242,"箸先"],
  slice:[0.521,0.303,"包丁"],
  board:[0.864,0.271,"包丁"],
  soft:[1.175,0.406,"豆腐"],
  firm:[1.621,0.355,"木綿豆腐"],
  thud:[2.016,0.316,"皿に着地"],
  jiggle:[2.372,0.348,"プリン"],
  snap:[2.76,0.73,"弾ける音"],
  strand:[3.53,0.412,"ところてん"],
  stretch:[3.982,1.068,"伸びる音"],
  bubble:[5.09,0.321,"気泡"],
  slip:[5.451,0.407,"白身"]
};
const portable=window.tofuPack||{};
const asset=name=>portable[name]||name;
const music=$('music');
let ac,fx,loading,sound=true;
music.volume=.29;
function prime(){
 if(!sound)return;
 if(!ac&&window.AudioContext)ac=new AudioContext();
 if(ac?.state==='suspended')ac.resume().catch(()=>{});
 if(ac&&!loading){
   loading=fetch(asset('effects.wav')).then(r=>r.arrayBuffer()).then(buf=>ac.decodeAudioData(buf)).then(x=>fx=x).catch(()=>loading=null)
 }
 if(music.paused&&!document.hidden)music.play().catch(()=>{});
}
function play(clip,vol=.66){
 if(!sound||!fx||!ac)return;
 const [offset,dur]=clips[clip],s=ac.createBufferSource(),g=ac.createGain();
 s.buffer=fx;g.gain.value=vol;s.connect(g).connect(ac.destination);s.start(0,offset,dur);
}
function soundToggle(){
 sound=!sound;
 $('sound').querySelector('use').setAttribute('href',sound?'#speaker':'#quiet');
 $('sound').setAttribute('aria-label',sound?'音を消す':'音を出す');$('sound').setAttribute('aria-pressed',sound);
 if(sound){prime();play('clack')}else{music.pause();ac?.suspend().catch(()=>{})}
}
