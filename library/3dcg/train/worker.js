import {ids,build,assess,budgets,pack,unpack,preview} from './models.js';
let data,models={},curves={},queue=[],job,paused=false,loop,token=0;
const send=(type,payload={})=>postMessage({type,token,...payload});
function fail(e){
  stop();send('error',{message:e.message});
}
function stop(){
  clearTimeout(loop);job=null;queue=[];paused=false;
}
function sample(id,record=true){
  const model=models[id],{rgb,stat}=assess(model);
  if(record)curves[id].push(stat);
  send('sample',{id,curve:curves[id],rgb,description:model.describe()});
}
function next(){
  if(!queue.length){stop();send('done');return}
  const id=queue.shift(),total=budgets[data.size][ids.indexOf(id)];
  job={id,total,checkpoint:1};
  send('begin',{id,total});
  models[id]=build(id,data);curves[id]=[];sample(id);
  schedule();
}
function schedule(){clearTimeout(loop);if(!paused&&job)loop=setTimeout(tick,0)}
function tick(){
  try{
    const {id,total}=job,m=models[id],start=performance.now();
    do{
      m.update();
      if(m.step>=total*job.checkpoint/10){
        sample(id);job.checkpoint++;break;
      }
    }while(performance.now()-start<65);
    send('progress',{id,step:m.step,total});
    if(m.step>=total)next();else schedule();
  }catch(e){fail(e)}
}
self.onmessage=({data:msg})=>{
  try{
    if(msg.type==='reset'||msg.type==='load'){
      stop();token=msg.token;
      if(msg.type==='load'){
        const state=unpack(msg.buffer);
        data=state.data;models=state.models;curves=state.curves;
        send('data',{data});
        for(const id of ids)if(models[id])sample(id,false);
      }else{data=msg.data;models={};curves={}}
      send('ready');return;
    }
    if(msg.token!==token)return;
    switch(msg.type){
      case 'run':
        stop();queue=msg.queue.slice();
        for(const id of queue){delete models[id];delete curves[id]}
        next();break;
      case 'pause':paused=!paused;schedule();send('pause',{paused});break;
      case 'stop':
        if(job&&models[job.id].step!==curves[job.id].at(-1).step)sample(job.id);
        stop();send('done',{stopped:true});break;
      case 'view':
        for(const id of ids)if(models[id])send('view',{id,pos:msg.pos,rgb:preview(models[id],msg.pos)});
        break;
      case 'save':send('file',{buffer:pack(data,models,curves)});break;
    }
  }catch(e){fail(e)}
};
