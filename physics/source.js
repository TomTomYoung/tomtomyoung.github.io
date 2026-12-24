// 同じディレクトリで実験が実際に読み込んでいるソースを表示する。
'use strict';
(()=>{
  const get=id=>document.getElementById(id);
  const code=get('listing'),topics=get('topics'),intro=get('topic'),copy=get('copy');
  const terms=JSON.parse(get('map').textContent),cache={};
  const escape=s=>s.replaceAll('&','&amp;').replaceAll('<','&lt;').replaceAll('>','&gt;');
  const paint=s=>{
    const re=/(\/\/.*|\/\*.*?\*\/|'(?:\\.|[^'\\])*'|"(?:\\.|[^"\\])*"|\b(?:for|while|do|function|const|let|else|if|return|new|class|this|true|false|async|await|of|in|continue|break|null|throw|try|finally|catch|switch|case|typeof)\b|\b\d+(?:\.\d+)?\b)/g;
    return s.split(re).map((v,i)=>{
      if(!(i%2))return escape(v);
      const type=v.startsWith('/')?'comment':/^['"]/.test(v)?'string':/^\d/.test(v)?'number':'kw';
      return '<span class="'+type+'">'+escape(v)+'</span>';
    }).join('');
  };
  // 辞典の行番号と同じ版を、ゲーム・閲覧・保存で共用する。
  const revision=document.currentScript?.dataset.revision;
  const asset=file=>revision?file+'?v='+revision:file;
  let seq=0,shown='',selected='';
  const state=async()=>{
    const job=++seq,h=location.hash.slice(1),html=h==='html'||/^H\d+$/.test(h);
    const term=terms.find(x=>x.id===h);
    const file=html?'index.html':'engine.js',prefix=html?'H':'L';
    const num=term?term.focus:/^[LH]\d+$/.test(h)?Number(h.slice(1)):1;
    const mod=Array.from(topics.options).find(o=>o.value===h&&h.startsWith('file-'));
    const group=mod?{base:Number(mod.dataset.start),module:h.slice(5)}:null;
    topics.value=term?h:group?h:html?'html':'js';
    get('js-tab').setAttribute('aria-pressed',String(!html));
    get('html-tab').setAttribute('aria-pressed',String(html));
    get('plain').href=asset(file);
    get('plain').textContent=file+' を保存';
    const line=group?group.base:num;
    try{
      if(!cache[file]){
        const res=await fetch('./'+asset(file));
        if(!res.ok)throw Error(file);
        cache[file]=await res.text();
      }
      if(job!==seq)return;
      const rows=cache[file].trimEnd().split('\n');
      if(file!==shown){
        code.innerHTML=rows.map((row,i)=>{
          const id=prefix+(i+1);
          return '<span class="row" id="'+id+'"><a href="#'+id+'" aria-label="'+(i+1)+'行目へのリンク">'+(i+1)+'</a>'+(html?escape(row):paint(row))+'</span>';
        }).join('');
        shown=file;
      }
      for(const el of code.querySelectorAll('.hl,.focus'))el.classList.remove('hl','focus');
      const from=term?term.first:Math.min(rows.length,Math.max(1,line)),to=term?term.last:from;
      if(term)for(let n=from;n<=to;n++)get(prefix+n).classList.add('hl');
      const focus=get(prefix+Math.min(rows.length,Math.max(1,line)));
      if(h)focus.classList.add('focus');
      const next=terms.filter(t=>!html&&from>=t.first&&from<=t.last);
      selected=term?rows.slice(from-1,to).join('\n'):cache[file];
      copy.textContent=term?'該当範囲をコピー':'全文をコピー';
      const details=term?[term]:next;
      intro.replaceChildren();
      const title=document.createElement('h2');
      title.textContent=term?term.name+'　'+term.first+'–'+term.last+'行':html?'画面とスタイル　index.html':group?group.module+'.js の処理':'実験本体　engine.js';
      intro.append(title);
      const p=document.createElement('p');
      p.textContent=term?term.intro:html?'画面の構造、配色、画面幅に応じた配置が読めます。':'項目を選ぶと該当範囲を色分けします。行番号を押すと、その行へ直接移動できるURLになります。';
      intro.append(p);
      for(const d of details){
        const a=document.createElement('a');a.href='/dictionary/'+d.key+'/#'+d.id;a.textContent='解説を読む　'+d.name+' ↗';intro.append(a,'　');
      }
      if(term){const a=document.createElement('a');a.href=term.play;a.textContent='この条件で試す ▶';intro.append(a)}
      code.scrollTop=Math.max(0,focus.offsetTop-code.firstElementChild.offsetTop-2*focus.offsetHeight);
      code.scrollLeft=0;
      if(h&&innerHeight<680)intro.scrollIntoView({block:'start'});
    }catch(error){
      code.textContent='読込に失敗しました。ページを再読み込みするか、原文を保存してください。';
      shown='';console.error(error);
    }
  };
  topics.onchange=()=>{location.hash=topics.value};
  get('js-tab').onclick=()=>{location.hash='js'};
  get('html-tab').onclick=()=>{location.hash='html'};
  copy.onclick=async()=>{
    try{await navigator.clipboard.writeText(selected);copy.textContent='コピー済み'}
    catch{copy.textContent='ブラウザのコピー機能をお使いください'}
  };
  window.addEventListener('hashchange',state);
  state();
})();
