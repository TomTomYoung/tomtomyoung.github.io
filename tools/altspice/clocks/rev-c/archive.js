// All chunks form one lossless archive. Verify the digest before offering a download.
(()=>{
 const script=document.currentScript
 const btn=document.querySelector('[data-archive]'),status=document.querySelector('[data-archive-status]')
 if(!btn||!status)return
 const folder=new URL('kit/',script.src)
 btn.addEventListener('click',async()=>{
  const old=btn.textContent
  btn.disabled=true
  try{
   const chunks=[]
   for(let i=0;i<7;i++){
    status.textContent='全3章のZIPを準備中　'+(i+1)+' / 7'
    const res=await fetch(new URL('clock.zip.part0'+i,folder))
    if(!res.ok)throw Error('HTTP '+res.status)
    chunks.push(await res.arrayBuffer())
   }
   const zip=new Blob(chunks,{type:'application/zip'})
   if(zip.size!==14764111)throw Error('size')
   const sum=await crypto.subtle.digest('SHA-256',await zip.arrayBuffer())
   if(Array.from(new Uint8Array(sum),v=>v.toString(16).padStart(2,'0')).join('')!=='753683cb638fe5090366446bb39c2930c6b10176d95c5a772fd785470b7c2895')throw Error('digest')
   const a=document.createElement('a')
   a.href=URL.createObjectURL(zip)
   a.download='Clock-Escapement-C.zip'
   document.body.append(a);a.click();a.remove()
   setTimeout(()=>URL.revokeObjectURL(a.href),60000)
   status.textContent='ダウンロードを開始しました。'
  }catch(err){
   status.textContent='ZIPを取得できませんでした。もう一度お試しください。'
   console.error(err)
  }finally{btn.disabled=false;btn.textContent=old}
 })
})()
