'use strict'
// Lift scene: a couch, the charging station that is also a lift, and the robot bringing something up to the seat.
// Loaded after play3d.js and play3d-lift.js. The station's open front faces -y, the couch is on its -x side. mm.
const LIFTPAGE=!gl?null:(()=>{
const {box,roundBox,cushion,cylinder,merge,put,view,scene,bot,app}=P3
const SEAT=440,COUCH={x0:-1960,x1:-205,y0:-480,y1:330},ROOM={x0:-2500,x1:1500,y0:-2000}
const lift=makeLift({at:[0,0],turn:0,top:SEAT,exit:-1})
const START=[520,-900,165],HAND=[-760,-150,-90]              // where the robot starts on the floor, and where on the seat it stops
const manual={speed:0,dir:0,turn:0}
let follow=false,remote,dot,clock=0,busy=false,told=''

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

function build(){
 put(box([-7000,-7000,-12],[7000,7000,0]),{color:'#8d5e3c',grain:[.0014,.018,.5],cast:false,shine:.1})
 put(box([-7000,640,0],[7000,654,2700]),{color:'#d8cabb',cast:false,shine:0,hide:e=>e[1]>640})
 put(box([-7000,628,0],[7000,640,95]),{color:'#efe8dd',cast:false,hide:e=>e[1]>640})
 put(roundBox([-1900,-1750,0],[700,-560,10],5,2),{color:'#b9b1a2',grain:[.08,.08,.08],shine:0})
 const cloth={color:'#b9a996',grain:[.13,.13,.13],shine:0}
 put(merge([roundBox([-2140,-470,105],[COUCH.x1,575,300],22),roundBox([-2140,-480,105],[COUCH.x0,575,640],42),roundBox([COUCH.x0,COUCH.y1,290],[COUCH.x1,575,870],46)]),cloth)
 put(merge([roundBox([COUCH.x0,COUCH.y0,285],[-1085,COUCH.y1+20,SEAT],36),roundBox([-1080,COUCH.y0,285],[COUCH.x1,COUCH.y1+20,SEAT],36)]),{...cloth,color:'#c4b5a2'})
 put(merge([[-2100,-430],[-250,-430],[-2100,530],[-250,530]].map(([x,y])=>box([x-22,y-22,0],[x+22,y+22,105]))),{color:'#2b221c'})
 put(cushion([0,0,0],[215,215,70],.55,.9,18),{color:'#c4571f',grain:[.2,.2,.2],shine:0,model:mul(move(-1700,250,640),mul(turnX(62),turnZ(8)))})
 lift.build()
 remote=put(roundBox([-74,-19,0],[74,19,14],5,2),{color:'#25282c',shine:.25});dot=put(cylinder([52,0,14],[52,0,15.2],5,12),{color:'#d0332a'})
 scene.centre=[-450,-350,300];scene.radius=2300;scene.sky='#d8cabb';scene.sun=P3.norm([-.3,-.75,1])
 scene.labels=[{text:'Charging contacts',p:()=>[0,36,lift.z],dx:40,dy:30},{text:'Lift rails',p:[118,170,SEAT+60],dx:50,dy:-30},{text:'Seat, 44 cm up',p:[-600,-420,SEAT],dx:-60,dy:-60},{text:'Platform',p:()=>[-150,-150,lift.z],dx:-150,dy:40}]
 Object.assign(view,{az:-64,el:16,dist:3300,at:[-380,-150,400],min:500,max:7000})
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
 const m=mul(P3.robotBase(),mul(move(0,0,59.6),turnZ(40)));remote.model=m;dot.model=m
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
 const V={Room:{az:-64,el:16,dist:3300,at:[-380,-150,400]},Station:{az:-72,el:13,dist:1750,at:[-40,0,380]},'From the couch':{az:-150,el:20,dist:2300,at:[-300,-100,420]},'From above':{az:-90,el:86,dist:3600,at:[-450,-300,300]}}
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
