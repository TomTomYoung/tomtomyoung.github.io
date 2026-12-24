'use strict';
const $=id=>document.getElementById(id);
const num2=n=>String(n+1).padStart(2,'0');
const format=x=>String(Number(x.toPrecision(4)));
let at=0,variant=1,active=-1,fileUrl;
const stored=new Map();
const ref=(item,v=stored.get(item.id)??1)=>'#'+item.id+'/'+v;
for(const [name,start,end] of sections) {
  const title=document.createElement('h3'),group=document.createElement('optgroup');
  title.textContent=group.label=name;
  $('contents').append(title);
  for(let i=start;i<end;i++) {
    const item=circuits[i], a=document.createElement('a');
    a.href=ref(item);
    a.innerHTML='<span>'+num2(i)+'</span>'+lessons[item.id].short;
    a.id='to-'+item.id;
    $('contents').append(a);
    group.append(new Option(num2(i)+'  '+item.title,item.id));
  }
  $('picker').append(group);
}
$('picker').onchange=e=>{location.hash=ref(circuits.find(c=>c.id===e.target.value));};

function bars(item,unit) {
  const values=item.cases.map(c=>c.value);
  const min=Math.min(0,...values), max=Math.max(0,...values);
  const zero=-min/(max-min)*100;
  const html=item.cases.map((c,i)=>{
    const end=100*(c.value-min)/(max-min);
    return '<button type="button" class="bar-row" data-choice="'+i+'" aria-pressed="'+(i===variant)+'">'+
      '<span>'+c.label+'</span><span class="track" aria-hidden="true"><i style="left:'+Math.min(zero,end)+'%;width:'+Math.abs(end-zero)+'%"></i><b style="left:'+zero+'%"></b></span>'+
      '<span>'+format(c.value)+' '+unit+'</span></button>';
  });
  $('graph').innerHTML='<div class="bars">'+html.join('')+'</div>';
}

// The scales stay fixed across the three choices. Stored values are ngspice
// samples in log frequency or uniformly resampled time, not fitted curves.
function chart(item,s) {
  const ac=item.mode==='ac', coil=item.id==='coil', resonance=item.id==='resonance';
  const ys=item.cases.flatMap(c=>c.y.concat(c.input||[]));
  const min= Math.min(0,...ys), max=Math.max(...ys);
  const step=coil?10:ac?0.25:max>5?4:2.5;
  const low=Math.floor(min/step)*step, high=Math.ceil(max/step)*step;
  const L=34,R=330,T=12,B=121,n=s.y.length-1;
  const x=i=>L+i/n*(R-L), y=a=>B-(B-T)*(a-low)/(high-low);
  const time=i=>ac?s.lo*(s.hi/s.lo)**(i/n):s.lo+(s.hi-s.lo)*i/n;
  const axisLabel=t=>ac&&t>=1000?format(t/1000)+'k':format(t);
  const quantity=coil?'I(L1)':'V(OUT)', unit=coil?'mA':'V', tx=ac?'Hz':'ms';
  const points=series=>series.map((a,i)=>x(i).toFixed(2)+','+y(a).toFixed(2)).join(' ');
  let grids='';
  for(let j=low;j<high+step*0.01;j+=step)
    grids+='<path class="grid'+(j===0?' zero':'')+'" d="M'+L+' '+y(j)+'H'+R+'"/><text x="28" y="'+(y(j)+4)+'" text-anchor="end">'+format(j)+'</text>';
  const ticks=ac?Math.round(Math.log10(s.hi/s.lo)):item.id==='charge'?5:4;
  for(let j=0;j<=ticks;j++){
    const i=j*n/ticks;
    grids+='<path class="grid" d="M'+x(i)+' '+T+'V'+B+'"/><text x="'+x(i)+'" y="139" text-anchor="middle">'+axisLabel(time(i))+'</text>';
  }
  $('graph').innerHTML='<div class="chart-title"><b>'+quantity+' ('+unit+')</b>'+
    (s.input?'<span class="input-key">入力 (V)</span>':'')+
    '<span>'+(ac?'周波数 (Hz)':'時間 (ms)')+'</span></div>'+
    '<svg id="plot" viewBox="0 0 352 146" role="slider" tabindex="0" aria-label="曲線を押すか左右キーで測定点を移動" aria-valuemin="0" aria-valuemax="'+n+'">'+grids+
    (s.input?'<polyline class="input" points="'+points(s.input)+'"/>':'')+
    '<polyline class="trace" points="'+points(s.y)+'"/><line id="cursor" y1="'+T+'" y2="'+B+'"/><circle id="dot" r="4.2"/></svg>'+
    '<div id="readout"></div>';
  const plot=$('plot');
  let cursor;
  const full=item.id==='full';
  if(full) $('flow').querySelectorAll('button').forEach(btn=>{
    btn.onclick=()=>{active=-1;emphasize();probe(btn.dataset.half==='1'?n/8:n*3/8);};
  });
  function probe(i) {
    cursor=Math.max(0,Math.min(n,Math.round(i)));
    if (full) {
      const half=s.y[cursor]<0.001?0:Math.sign(s.input[cursor]);
      $('flow').querySelectorAll('button').forEach(btn=>btn.setAttribute('aria-pressed',String(Number(btn.dataset.half)===half)));
      $('route').textContent=half===1?'A → D1 → RL → D4 → B':half===-1?'B → D2 → RL → D3 → A':'負荷電流はほぼ 0 です';
      $('diagram').dataset.half=half;
    }
    const xx=x(cursor),yy=y(s.y[cursor]);
    $('cursor').setAttribute('x1',xx);
    $('cursor').setAttribute('x2',xx);
    $('dot').setAttribute('cx',xx);
    $('dot').setAttribute('cy',yy);
    const reading=format(time(cursor))+' '+tx+'　'+format(s.y[cursor])+' '+unit;
    $('readout').textContent=reading+'　｜　波形を押して読む';
    plot.setAttribute('aria-valuenow',cursor);
    plot.setAttribute('aria-valuetext',reading);
  }
  probe(resonance?s.y.indexOf(Math.max(...s.y)):ac?n/2:coil?n/8:item.id==='charge'?n/10:item.id==='smooth'?n*0.75:n/8);
  const move=e=>probe(((e.clientX-plot.getBoundingClientRect().left)*352/plot.getBoundingClientRect().width-L)/(R-L)*n);
  plot.onpointerdown=e=>{plot.setPointerCapture(e.pointerId);move(e);};
  plot.onpointermove=e=>{if(e.buttons===1)move(e);};
  plot.onkeydown=e=>{
    const to={ArrowLeft:cursor-1,ArrowRight:cursor+1,Home:0,End:n};
    if(Object.hasOwn(to,e.key)){e.preventDefault();probe(to[e.key]);}
  };
}
function emphasize() {
  const step=lessons[circuits[at].id].steps[active];
  const refs=step?step[0].split(' '):[];
  $('drawing').querySelectorAll('[data-ref]').forEach(el=>el.classList.toggle('focus',refs.includes(el.dataset.ref)));
  Array.from($('steps').children).forEach((btn,i)=>btn.setAttribute('aria-pressed',String(i===active)));
  $('diagram').classList.toggle('in-step',!!step);
  $('key').textContent=step?'手順 '+(active+1)+' を強調中':'値を変える部品';
  $('key').classList.toggle('focus',!!step);
  $('callout').hidden=!step;
  if(step){
    const btn=document.createElement('button');
    btn.textContent=active===2?'解除':'次へ →';
    btn.onclick=()=>{active=active===2?-1:active+1;emphasize();};
    $('callout').replaceChildren((active+1)+'　'+step[1],btn);
  }
}
// Each lesson explains the equation for its own measurement before the
// longer chapter about the numerical method. Only stored cases enter the URL.
function method(item,i) {
  const s=item.cases[i], dc=s.dc;
  const link='calculation/?lesson='+item.id+'&v='+i;
  $('manual').href=link;
  const entries={
    divider:['divider','分圧の式から連立方程式へ',()=> 'R1 と R2 に同じ電流が流れます。5 V を合計 '+(10+parseFloat(s.label))+' kΩ で割ると約 '+rounding(dc['I(R1)']*1e6)+' µA。この電流に R2 の '+s.label+' を掛けると、OUT は約 '+format(s.value)+' V になります。'],
    load:['matrix','分岐の電流を行列に足す',()=> 'OUT では R1 から入った電流が2本に分かれます。R2 に約 '+rounding(dc['I(R2)']*1000)+' mA、RL に約 '+rounding(dc['I(RL)']*1000)+' mA が流れます。2つを足すと R1 の約 '+rounding(dc['I(R1)']*1000)+' mA です。'],
    led:['diode','LED の電圧を反復計算で求める',()=> 'LED の電圧を仮に決めると抵抗の電流と LED の電流を別々に計算できます。両者が一致するまで電圧を修正すると、このモデルでは約 '+rounding(dc['V(OUT)'])+' V でつり合います。'],
    bridge:['matrix','接続点ごとに式を立てる',()=> 'A と B の間に電流が流れないので、それぞれの点で上下の抵抗に流れる電流を等しくします。A の電圧から B の電圧を引いた結果が負なら、B のほうが高いことを表します。'],
    charge:['transient','時間刻みと充電曲線を比べる',()=> 'コンデンサに入る電流は (Vin − Vout) / R1 です。電流を時間にわたって足すと、たまった電荷が分かります。これを C1 で割った分だけ、出力電圧が上がります。'],
    coil:['transient','コイルの電流を一刻みずつ求める',()=> 'コイル両端の電圧は Vin − 22 Ω × I です。この電圧を L1 で割ると電流の増加率になります。電流が増えるにつれて抵抗の電圧降下も大きくなり、増加率が下がります。'],
    lowpass:['ac','複素数で振幅と位相を求める',()=> '交流ではコンデンサの電流と電圧の位相がずれます。抵抗とコンデンサの電圧を複素数で足して入力に等しいと置き、コンデンサ側の電圧の絶対値を表示します。'],
    highpass:['ac','フィルタの出力を計算する',()=> '入力からコンデンサの両端電圧を複素数のまま引くと、抵抗の両端電圧が残ります。その絶対値が出力振幅です。振幅だけを先に引くと、位相の違いが失われます。'],
    resonance:['ac','周波数ごとに式を解く',()=> 'コイルとコンデンサのリアクタンスの合計は 2πfL − 1/(2πfC) です。これが 0 に近いほど電流が大きくなります。図の数値は計算した周波数のうち出力が最大だった点です。'],
    half:['diode','ダイオードの電流と電圧を求める',()=> '各時刻で D1 の電流と、出力電圧を 1 kΩ で割った負荷電流が一致する点を探します。逆向きのときは電流がほとんど流れず、負荷の電圧は 0 V に近づきます。'],
    full:['diode','整流回路の反復計算を読む',()=> '各時刻でダイオード4本の電流と節点の電圧を一緒に求めます。入力の山では、主に電流が通る2本の電圧降下が合計約 '+rounding(parseFloat(s.label)-s.value)+' V です。その分だけ出力の山が低くなります。'],
    smooth:['transient','前の時刻の電圧から次を求める',()=> '整流回路から流れ込む電流から負荷電流を引いた分が C1 を充放電します。80〜100 ms の出力の最大と最小の差が '+format(s.value)+' V です。グラフ用に補間する前の値を使います。独自計算はこの3条件で収束しないため、ngspice を使ってください。'],
    npn:['models','トランジスタのモデルと対応範囲',()=> 'ベースとコレクタの電流を Q1 のモデルで求め、各抵抗を流れる電流と一致させます。RC の両端の電圧を 5 V から引くとコレクタ電圧になります。Q1 は ngspice で計算します。'],
    mos:['models','MOSFET のモデルと対応範囲',()=> 'ゲート電圧とドレイン電圧から M1 の電流を求め、RD を流れる (5 V − Vout) / 1 kΩ と一致する Vout を探します。M1 は ngspice で計算します。'],
    invert:['sources','制御電圧源で負帰還を表す',()=> 'E1 の出力は 100000 × (0 V − V(FB)) です。この条件と R1、RF の電流のつり合いを同時に解きます。FB は厳密には 0 V ではなく、約 '+rounding(-s.value*10)+' µV です。'],
    noninvert:['sources','制御電圧源で負帰還を表す',()=> 'E1 の出力は 100000 × (0.2 V − V(FB)) です。出力を RF と R1 で分けて FB に戻すため、入力と FB の電圧差は約 '+rounding(s.value*10)+' µV に収まります。']
  };
  const [chapter,title,explain]=entries[item.id];
  $('method-text').textContent=explain();
  $('method-chapter').href=link+'#'+chapter;
  $('method-chapter').textContent=title+' →';
}

function paint() {
  const item=circuits[at], l=lessons[item.id], s=item.cases[variant];
  $('flow').hidden=item.id!=='full';
  $('drawing').innerHTML=schematic(item,variant,l.change,l.steps.map(r=>r[1]).join(' '));
  emphasize();
  Array.from($('options').children).forEach((btn,i)=>btn.setAttribute('aria-pressed',String(i===variant)));
  $('value').textContent=format(s.value)+' '+l.unit;
  $('work').textContent=l.work(s,variant);
  if(item.mode==='op') bars(item,l.unit); else chart(item,s);
  method(item,variant);
  $('netlist').textContent=s.netlist;
  $('open').href='/AltSpice/?lesson='+item.id+'&v='+variant;
  $('edit').href=$('open').href+'#draw';
  if (fileUrl) URL.revokeObjectURL(fileUrl);
  fileUrl=URL.createObjectURL(new Blob([s.netlist+'\n'],{type:'text/plain;charset=utf-8'}));
  $('download').href=fileUrl;
  $('download').download=item.id+'-'+(variant+1)+'.cir';
  $('to-'+item.id).href=ref(item,variant);
}
function select(i) {
  if (!Number.isInteger(i)||i<0||i>2) return;
  variant=i;
  const item=circuits[at];
  stored.set(item.id,i);
  history.replaceState(null,'',ref(item,i));
  active=-1;
  paint();
}
$('options').onclick=e=>{
  const btn=e.target.closest('button');
  if(btn)select(Number(btn.dataset.choice));
};
$('graph').onclick=e=>{
  const btn=e.target.closest('button');
  if(!btn) return;
  const i=Number(btn.dataset.choice);
  select(i);
  $('graph').querySelectorAll('button')[i].focus({preventScroll:true});
};
function show() {
  const [,name,v]=location.hash.match(/^#([a-z]+)(?:\/([012]))?$/)||[];
  at=Math.max(0,circuits.findIndex(c=>c.id===name));
  variant=Number(v??1); active=-1;
  const item=circuits[at], l=lessons[item.id];
  stored.set(item.id,variant);
  document.title=item.title+'｜定番回路図鑑｜Altchan';
  $('picker').value=item.id;
  for (const a of $('contents').querySelectorAll('a')) a.removeAttribute('aria-current');
  $('to-'+item.id).setAttribute('aria-current','page');
  $('number').textContent=num2(at)+' / 16';
  $('group').textContent=sections.find(([,start,end])=>at>=start&&at<end)[0];
  $('title').textContent=item.title;
  $('question').textContent=l.question;
  $('kind').textContent={op:'直流動作点',ac:'周波数応答',tran:'過渡応答'}[item.mode];
  $('control').textContent=item.control+' を変える';
  $('metric').textContent=l.metric;
  $('options').innerHTML=item.cases.map((c,i)=>'<button data-choice="'+i+'">'+c.label+'</button>').join('');
  $('why').textContent=l.why;
  $('formula').textContent=l.formula;
  $('try').textContent=l.experiment;
  $('probe').textContent=l.probe;
  $('steps').replaceChildren(...l.steps.map((s,i)=>{
    const btn=document.createElement('button');
    btn.innerHTML='<b>'+(i+1)+'</b><span>'+s[1]+'</span>';
    btn.onclick=()=>{
      active=active===i?-1:i;
      emphasize();
      if(active!==-1&&$('drawing').getBoundingClientRect().top<0) {
        $('drawing').closest('section').scrollIntoView({block:'start'});
      }
    };
    return btn;
  }));
  const prior=circuits[(at+15)%16], next=circuits[(at+1)%16];
  $('backlink').href=$('prev').href=ref(prior);
  $('forwardlink').href=$('next').href=ref(next);
  $('backlink').textContent=$('prev').title='← '+lessons[prior.id].short;
  $('forwardlink').textContent=$('next').title=lessons[next.id].short+' →';
  paint();
  window.scrollTo(0,0);
}
window.addEventListener('hashchange',show);
show();
