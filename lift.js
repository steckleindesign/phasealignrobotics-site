'use strict'
// Lift scene: a couch, the charging station that is also a lift, and the robot bringing something up to the seat.
// Loaded after play3d.js and play3d-lift.js. The station's open front faces -y, the couch is on its -x side. mm.
const LIFTPAGE=!gl?null:(()=>{
const {view,scene,bot,app}=P3
const SEAT=440,COUCH={x0:-1960,x1:-205,y0:-480,y1:330},ROOM={x0:-2500,x1:1500,y0:-2000}
const lift=makeLift({at:[0,0],turn:0,top:SEAT,exit:-1,wood:'#c09262',pale:'#d2ab7c'})
const START=[520,-900,165],HAND=[-760,-150,-90]              // where the robot starts on the floor, and where on the seat it stops
const manual={speed:0,dir:0,turn:0}
let follow=false,remote,clock=0,busy=false,told=''

// ---- where the robot may put its feet
const onSeat=(x,y,m=0)=>x>COUCH.x0+m&&x<COUCH.x1&&y>COUCH.y0+m&&y<COUCH.y1-m
const isUp=()=>bot.z>SEAT/2
function footOK(x,y,up){
 const [lx,ly]=lift.toLocal(x,y)
 if(up)return (onSeat(x,y,14)&&!(x<-1500&&y>90))||(lift.atTop()&&lx>-lift.IN-lift.WALL-14&&lx<lift.HALF-6&&Math.abs(ly)<lift.HALF-6)
 if(lift.atBottom()&&Math.abs(lx)<lift.HALF-6&&ly>-lift.IN-2&&ly<lift.HALF-6)return true
 return y<-lift.IN&&y>ROOM.y0&&x>ROOM.x0&&x<ROOM.x1&&!(x<COUCH.x1+16&&y>COUCH.y0-16)
}
bot.ground=(x,y)=>{const g=lift.ground(x,y);return g!==null?g:onSeat(x,y,-12)?SEAT:0}

const VIEW={Room:{az:-74,el:15,dist:4500,at:[-260,-200,560]},Station:{az:-66,el:14,dist:1900,at:[-60,0,400]},'From the couch':{az:-150,el:24,dist:2700,at:[-250,-150,380]},'From above':{az:-90,el:86,dist:5600,at:[-350,-480,300]}}
// a bright modern flat: pale herringbone floor, white walls, a light sofa, oak and a little yellow. Whatever is new here stands where footOK() lets no foot go.
function build(){
 const Q=DECOR,L=DECOR_LIVING,W=640,LEFT=-2620,OAK='#c79a68'
 L.herringbone({x0:LEFT,y0:-3300,x1:2500,y1:W,color:'#cba67a',vary:.07})
 Q.wall({from:[2500,W],to:[LEFT,W],color:'#e9e6de',h:2600,crown:false});Q.wall({from:[LEFT,W],to:[LEFT,-3300],color:'#dfe3df',h:2600,crown:false});Q.wall({from:[2500,-3300],to:[2500,W],color:'#dfe3df',h:2600,crown:false,openings:[]})
 Q.door({at:[2500,-1500,0],turn:-90,color:'#f1eee6',handle:'black'});Q.picture({at:[2500,-350,1500],turn:-90,w:520,h:680,art:'lines',frame:'#2f3336',colors:['#8fa3a8','#d9ae45','#46586a','#e3b9a0']})
 Q.window({at:[-1180,W,1080],w:1500,h:1250,bars:[3,1],curtains:'#f0ece2',rod:'#2f3336',view:'street',closed:.12,seed:4})
 Q.rug({x0:-1900,y0:-1750,x1:700,y1:-560,t:4,style:'border',c:['#dcd6c9','#8fa3a8','#d9b04c','#46586a'],fringe:false})
 L.couch({x0:-2140,x1:COUCH.x1,y0:COUCH.y0,y1:575,seat:SEAT,back:860,arm:630,armL:180,armR:0,n:2,gap:105,backD:245,fabric:'#b4bcbd',walk:true,legs:'#8a623c',legR:19,legIn:74})
 L.cushionAt({at:[-1800,170,SEAT],turn:14,color:'#d9ae45',mat:'knit',s:430,lean:-24,roll:5,seed:4});L.cushionAt({at:[-1500,215,SEAT],turn:-6,color:'#eee8db',s:400,lean:-22,roll:-6,seed:8,stripe:'#6f8791'})
 lift.build()
 // on the station's lid: a small plant and a cup
 Q.plant({at:[70,60,lift.H],h:270,r:58,kind:'succulent',color:'#e9e4d8',potMat:'ceramic'});Q.mug({at:[-86,-40,lift.H],turn:200,color:'#d9ae45',r:36,h:82})
 // to the right of the station: a low sideboard, a lamp, books, a picture; behind the sofa's end a tall plant and a lamp
 Q.cabinet({at:[930,430,0],w:1180,d:400,h:600,color:OAK,front:'#f1eee6',rows:[['d','d','d'],['c','c','c']],split:[.36,.64],legs:120,knob:'black'})
 Q.tableLamp({at:[1330,440,600],h:470,on:true,color:'#e6e0d2'});Q.bookStack({at:[560,400,600],turn:8,n:4,colors:['#46586a','#e8e2d3','#d9ae45','#8fa3a8']});Q.candle({at:[790,350,600],glass:'#8fa3a8'});Q.bowl({at:[1020,410,600],color:'#46586a',r:120})
 Q.picture({at:[760,W,1390],w:560,h:740,art:'abstract',frame:'#2f3336',colors:['#d9ae45','#8fa3a8','#46586a','#e3b9a0'],seed:3});Q.picture({at:[1290,W,1390],w:330,h:440,art:'leaf',frame:'#2f3336',colors:['#8fa3a8','#d9ae45','#46586a','#c9785a']})
 Q.socket({at:[330,W,300]});Q.socket({at:[LEFT,-900,1130],turn:90,kind:'switch'})
 Q.plant({at:[1830,320,0],h:1750,kind:'fig',r:175,color:'#eae6dc',potMat:'ceramic'})
 Q.floorLamp({at:[-2380,330,0],h:1640,on:true,style:'tripod'});Q.picture({at:[LEFT,-700,1560],turn:90,w:900,h:640,art:'hills',frame:'#c79a68'})
 remote=L.remote({l:148,w:38,h:14})
 scene.lamps.push({p:[1330,420,900],color:'#ffdca8',power:.55,reach:1100},{p:[-2380,300,1430],color:'#ffdca8',power:.5,reach:1300})
 scene.centre=[-450,-350,300];scene.radius=2700;scene.sky='#e6e4dd';scene.sun=P3.norm([-.42,-.62,.98]);Q.sunbeam({u:-250,z:820,w:1500,h:1150,cols:3,rows:1,k:.55})
 scene.labels=[{text:'Charging contacts',p:()=>[0,36,lift.z],dx:40,dy:30},{text:'Lift rails',p:[118,170,SEAT+60],dx:50,dy:-30},{text:'Seat, 44 cm up',p:[-600,-420,SEAT],dx:-60,dy:-60},{text:'Platform',p:()=>[-150,-150,lift.z],dx:-150,dy:40}]
 Object.assign(view,{...VIEW.Room,at:VIEW.Room.at.slice(),min:500,max:7000})
}

// ---- routines
const say=t=>{told=t;$('#task').textContent=t}
const onLift=()=>sim.feet.every(f=>lift.onPlatform(f[0],f[1],5))
const sitting=lift.sitting,sit=lift.sit,stand=lift.stand,travel=w=>lift.ride(w,say)
/** Get onto the platform from whichever level the robot is on, calling the lift first if it is at the other one. */
function* board(){
 const up=isUp(),there=()=>up?lift.atTop():lift.atBottom()
 if(sitting()){say('Standing up');yield* stand()}
 if(!there()){say('Calling the lift');lift.send(up?'up':'down');while(!there())yield}
 if(up){say('Walking back to the lift');yield* P3.walk(lift.pose.out,70,6,3);say('Stepping sideways onto the platform');yield* P3.walk(lift.pose.on,45,4,2)}
 else{say('Walking to its station');yield* P3.walk(lift.pose.front,90,8,4);say('Walking in');yield* P3.walk(lift.pose.on,50,4,2)}
}
function* bringUp(){
 if(!isUp()||onLift()){if(!onLift())yield* board();yield* travel('up');say('Standing up');yield* stand();say('Stepping off sideways onto the seat');yield* P3.walk(lift.pose.out,45,5,3)}
 say('Carrying it along the seat');yield* P3.walk(HAND,70,6,4)
 say('The remote is within reach of whoever is sitting here. '+time(clock)+' from the start.')
}
function* takeDown(){
 if(isUp()||onLift()){if(!onLift())yield* board();yield* travel('down');say('Standing up');yield* stand()}
 say('Backing out');yield* P3.walk(lift.pose.front,60,8,4);say('Back on the floor.')
}
function* goCharge(){
 if(!onLift())yield* board()
 if(!sitting()){say('Sitting down on the charging contacts');yield* sit()}
 lift.charging=true;say('Sitting on the charging contacts.')
}
function* guarded(g){busy=true;clock=0;yield* g;busy=false}
const time=s=>Math.floor(s/60)+':'+String(Math.floor(s%60)).padStart(2,'0')
function start(what){
 manual.speed=manual.turn=0
 if(what==='stop'){P3.run(null);busy=false;sim.order=[0,0,0];lift.target=lift.z;say('Stopped.')}
 else P3.run(()=>guarded({up:bringUp,down:takeDown,charge:goCharge}[what]()))
 marks()
}
// by hand
function press(where){
 if(busy)start('stop')
 lift.send(where);const bad=(lift.checks||[]).find(k=>!k[1])
 say(bad?'The lift will not move: '+({'Nothing half on the platform':'something is half on the platform.','Rider standing still':'its rider is still moving.'})[bad[0]]:where==='up'?'Lift going up.':'Lift going down.')
}
function toggleSit(){
 if(busy)start('stop')
 if(!P3.still()){say('It has to stop walking first.');return}
 P3.run(()=>guarded(sitting()?(function*(){say('Standing up');yield* stand();say('')})():(function*(){say('Sitting down');yield* sit();if(onLift()&&(lift.atBottom()||lift.atTop())){lift.charging=true;say('Sitting on the charging contacts.')}else say('Sitting.')})()))
}
const mine=()=>{if(busy){P3.run(null);busy=false;say('')}}

app.tick=dt=>{
 if(busy)clock+=dt
 lift.step(dt,sim.feet.map(f=>[f[0],f[1]]),P3.still())
 if(app.job)return
 // steering by hand: the wanted motion is refused if it would put a foot where there is nothing to stand on
 const a=manual.dir*D;let v=[manual.speed*Math.cos(a),manual.speed*Math.sin(a),manual.turn]
 if(sitting()||lift.moving){if(v.some(x=>x)&&told.indexOf('first')<0)say(lift.moving?'It waits until the lift has stopped.':'It has to stand up first.');v=[0,0,0]}
 else if(v.some(x=>x)){
  v=P3.rein(v);const up=isUp(),ok=u=>legs.every((_,k)=>{const f=toWorld(ride(sim.pose,u,.35),home(k));return footOK(f[0],f[1],up)})
  if(!ok(v)){const turnOnly=[0,0,v[2]];v=v[2]&&ok(turnOnly)?turnOnly:[0,0,0]}
 }
 if(v.some(x=>x)&&/^It (waits|has to)/.test(told))say('')
 sim.order=v
}
let shown=0
app.frame=dt=>{
 lift.frame()
 const m=mul(P3.robotBase(),mul(move(0,0,59.6),turnZ(40)));for(const o of remote)o.model=m
 if(follow){const e=1-Math.exp(-dt/.4),b=bodyPose(),to=[b[0],b[1],bot.z+60];view.at=view.at.map((x,k)=>x+(to[k]-x)*e)}
 if(performance.now()-shown>150){
  shown=performance.now()
  P3.stats([['Platform height',(lift.z/10).toFixed(1)+' cm'],['Lift',lift.blocked?'Waiting':lift.moving?(lift.v>0?'Going up':'Going down'):'Stopped'],['Charging contacts',lift.charging?'Touching':'Not touching'],['Nanobot is on',onLift()?'the platform':isUp()?'the couch':'the floor'],['Time',time(clock)]])
  $('#checks').innerHTML=(lift.checks||[]).map(k=>'<li class="'+(k[1]?'ok':'')+'">'+k[0]+'</li>').join('')
  const s=Math.min(1,manual.speed/160),a=manual.dir*D;$('#knob').style.left=50-Math.sin(a)*s*50+'%';$('#knob').style.top=50-Math.cos(a)*s*50+'%'
 }
}
function marks(){
 $('#pause').textContent=app.paused?'Play':'Pause';$('#follow').setAttribute('aria-pressed',follow);$('#labels').setAttribute('aria-pressed',scene.showLabels)
 document.querySelectorAll('#speeds button').forEach(b=>b.setAttribute('aria-pressed',b.textContent==='×'+app.speed))
 document.querySelectorAll('#colors button').forEach((b,k)=>b.setAttribute('aria-pressed',k===P3.finish))
}
function page(){
 const V=VIEW
 P3.buttons('#views',Object.keys(V),n=>{follow=false;Object.assign(view,V[n],{at:V[n].at.slice()});marks()})
 P3.buttons('#speeds',['×1','×2','×4'],n=>{app.speed=+n.slice(1);marks()})
 P3.buttons('#colors',['Clay','Sage','Graphite'],n=>{P3.finish=['Clay','Sage','Graphite'].indexOf(n);marks()})
 $('#pause').onclick=()=>{app.paused=!app.paused;marks()}
 $('#follow').onclick=()=>{follow=!follow;if(follow)view.dist=Math.min(view.dist,1900);marks()}
 $('#labels').onclick=()=>{scene.showLabels=!scene.showLabels;marks()}
 $('#plus').onclick=()=>P3.zoom(1/1.2);$('#minus').onclick=()=>P3.zoom(1.2)
 for(const k of ['up','down','charge','stop'])$('#'+k).onclick=()=>start(k)
 $('#liftup').onclick=()=>press('up');$('#liftdown').onclick=()=>press('down');$('#sit').onclick=toggleSit
 const pad=$('#pad');let steering=false
 const steer=e=>{const r=pad.getBoundingClientRect(),x=(e.clientX-r.left)/r.width*2-1,y=(e.clientY-r.top)/r.height*2-1,m=Math.min(1,Math.hypot(x,y));mine();manual.speed=m<.12?0:Math.round(m*160/5)*5;if(m>=.12)manual.dir=Math.round(Math.atan2(-x,-y)/D/5)*5}
 pad.onpointerdown=e=>{steering=true;pad.setPointerCapture(e.pointerId);steer(e)};pad.onpointermove=e=>{if(steering)steer(e)};pad.onpointerup=pad.onpointercancel=()=>{steering=false}
 addEventListener('keydown',e=>{
  if(e.target.tagName==='INPUT'||e.metaKey||e.ctrlKey||e.altKey)return
  const k=e.key.toLowerCase(),go=d=>{manual.dir=d;if(!manual.speed)manual.speed=60}
  if(k==='w'||k==='arrowup')go(0);else if(k==='s'||k==='arrowdown')go(180);else if(k==='a'||k==='arrowleft')go(90);else if(k==='d'||k==='arrowright')go(-90)
  else if(k==='q')manual.turn=clamp(manual.turn+10,-60,60);else if(k==='e')manual.turn=clamp(manual.turn-10,-60,60);else if(k===' '){manual.speed=0;manual.turn=0}else return
  e.preventDefault();mine()
 })
}
build();page();P3.teleport(...START);app.speed=1;marks();P3.start()
return {lift,start,press,manual,footOK,get busy(){return busy},get said(){return told}}
})()
