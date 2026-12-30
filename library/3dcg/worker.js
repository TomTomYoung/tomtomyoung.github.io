import {rayFrame} from './light.js';
self.onmessage=({data:{W,H,id,t}})=>{
  const send=(buf,side,n)=>self.postMessage({buf,side,n},[buf.buffer]);
  if(id==='path'){
    const sum=new Float32Array(W*H*3);
    for(let j=0;j<t;j++){
      const buf=rayFrame(W,H,id,t,true,j,sum);
      if(j===0)send(buf.slice(),0,1);
      if(j<4||j%4===3||j+1===t)send(buf,1,j+1);
    }
  }else{
    send(rayFrame(W,H,id,t,false),0,1);
    send(rayFrame(W,H,id,t,true),1,1);
  }
};
