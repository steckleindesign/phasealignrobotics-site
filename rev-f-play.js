'use strict'
// Playground for the walking preview: toy bricks and socks on a mat, the routine that fetches one and drops it in the tray,
// and the routine that sits down and sweeps things into the drawer.
// The things are simulated (rev-f-physics.js). The robot is not: it moves as commanded and pushes whatever it touches.
// Loaded after rev-f-walk.js and uses its kinematics. Lengths in mm, angles in degrees.
const MAT=[460,360],ROOM=[MAT[0]-150,MAT[1]-150],DRAWER=robot.meshes.findIndex(m=>m[0]==='drawer')
const GRIP=65.2                                          // along the shin: where a gripped thing sits between shoe and finger
const PAD=i=>1<<2*i,SHOE=i=>2<<2*i
const LIP_END=98                                         // the drawer's lip ends this far ahead of the body's centre

// ---- the robot's parts as boxes the things collide with. Body and drawer sizes are read off the CAD model.
const solid=[],shin=[null,null,null,null]
const span=(x0,x1,y0,y1,z0,z1)=>({c:[(x0+x1)/2,(y0+y1)/2,(z0+z1)/2],e:[(x1-x0)/2,(y1-y0)/2,(z1-z0)/2]})
const part=(on,grip,bit,r)=>{const k={on,box:physics.addBox({...span(...r),grip,bit}),r};solid.push(k);return k}
function buildSolids(){
 for(const r of [[-69,1.5,-76,76,0,38.2],[1.5,67,51.1,76,0,38.2],[1.5,67,-76,-51.1,0,38.2],[1.5,67,-51.1,51.1,33.2,38.2],                       // rear bay, the two sides, the lid over the drawer
  [-59,59,-53,53,38.2,43.8],[-59,-57,-53,53,43.8,58.8],[57,59,-53,53,43.8,58.8],[-57,57,-53,-51,43.8,58.8],[-57,57,51,53,43.8,58.8],       // tray floor and its four walls
  [57,70,-12.5,12.5,38.2,64.6]])part('body',.35,0,r)                                                                                            // camera
 for(const r of DRAWER_BOXES)part('drawer',.35,0,r)
 const t=8,h=16
 for(const r of [[-MAT[0]-t,MAT[0]+t,MAT[1],MAT[1]+t,0,h],[-MAT[0]-t,MAT[0]+t,-MAT[1]-t,-MAT[1],0,h],[MAT[0],MAT[0]+t,-MAT[1],MAT[1],0,h],[-MAT[0]-t,-MAT[0],-MAT[1],MAT[1],0,h]])part('room',.5,0,r)
 for(let i=0;i<4;i++)for(const [id,,g] of legParts[i]){
  const name=robot.meshes[id][0],lo=cpu[id].mid.map((v,k)=>v-cpu[id].half[k]),hi=cpu[id].mid.map((v,k)=>v+cpu[id].half[k]),on=[i,g]
  if(name.startsWith('horn')||['micro','cap','fpad','shoe'].includes(name))continue
  if(name==='cshin'){part(on,.35,0,[lo[0],36,lo[1],hi[1],lo[2],hi[2]]);part(on,.9,SHOE(i),[36,70,-13,13,-12,3.6])}
  else if(name==='finger'){part(on,.9,PAD(i),[38,66.5,-13,13,3.6,11.5]);part(on,.35,0,hi[1]>13.5?[lo[0],38,9.8,16.2,-1,13]:[lo[0],38,-16.2,-9.8,-1,13])}
  else part(on,name==='boot'?.9:.35,0,[lo[0],hi[0],lo[1],hi[1],lo[2],hi[2]])
 }
}
// drawer: floor, lip, back wall, two sides, the bar across the top of its open front
const DRAWER_BOXES=[[1.5,61.5,-51.1,51.1,0,1.6],[61.5,92,-40,40,0,1.6],[92,98,-40,40,0,.8],[1.5,3.1,-51.1,51.1,0,35.2],[1.5,61.5,49.5,51.1,0,35.2],[1.5,61.5,-51.1,-49.5,0,35.2],[58.5,61.5,-51.1,51.1,24.3,35.2]]
const ONE=[1,0,0,0,0,1,0,0,0,0,1,0,0,0,0,1]
function placeSolids(){
 const b=bodyPose(),base=baseOf(b),out=mul(base,move(sim.drawer,0,0)),f=sim.q.map((q,i)=>frames(i,q).map(m=>mul(base,m)))
 for(let i=0;i<4;i++)shin[i]=f[i][2]
 for(const k of solid)physics.move(k.box,k.on==='body'?base:k.on==='drawer'?out:k.on==='room'?ONE:f[k.on[0]][k.on[1]])
}

// ---- the things
const things=[]
const BRICKS=[['red','#c22318'],['blue','#1f5fbf'],['yellow','#e3b21c'],['green','#2f8f4e'],['orange','#e0701c'],['white','#e4e2da']]
const SOCKS=[['blue','#3b6ea8','#e9e4d2'],['pink','#d46a8c','#f3ede0'],['grey','#8a9096','#2f6f8a'],['green','#5d9a6b','#f0e9d6']]
let seed=7
const rnd=()=>{seed=seed+0x6D2B79F5|0;let t=Math.imul(seed^seed>>>15,1|seed);t=t+Math.imul(t^t>>>7,61|t)^t;return ((t^t>>>14)>>>0)/4294967296}
function addBrick(x,y,z,yaw,n){
 const balls=[];for(let i=0;i<4;i++)for(let j=0;j<2;j++)balls.push([(i-1.5)*7.4,(j-.5)*6.2,0,4.8])
 const m=2.3,body=physics.addBody({x:[x,y,z],q:[0,0,Math.sin(yaw*D/2),Math.cos(yaw*D/2)],mass:m,inertia:[m/12*(15.8**2+9.6**2),m/12*(31.8**2+9.6**2),m/12*(31.8**2+15.8**2)],balls,grip:.35})
 const t={kind:'brick',name:'the '+BRICKS[n%6][0]+' brick',colors:[rgb(BRICKS[n%6][1])],bodies:[body],at:'floor',fails:0};things.push(t);return t
}
const RUNGS=8,ALONG=13,ACROSS=15,FAT=6
function addSock(x,y,z,yaw,n){
 const t={kind:'sock',name:'the '+SOCKS[n%4][0]+' sock',colors:[rgb(SOCKS[n%4][1]),rgb(SOCKS[n%4][2])],bodies:[],at:'floor',fails:0},c=Math.cos(yaw*D),s=Math.sin(yaw*D)
 let u=0,v=0,a=0
 for(let k=0;k<RUNGS;k++){
  if(k){if(k===5)a=55*D;u+=ALONG*Math.cos(a);v+=ALONG*Math.sin(a)}
  for(const side of [-1,1]){
   const lu=u-37-side*ACROSS/2*Math.sin(a),lv=v-10+side*ACROSS/2*Math.cos(a)
   t.bodies.push(physics.addBody({x:[x+c*lu-s*lv,y+s*lu+c*lv,z],mass:1.2,balls:[[0,0,0,FAT]],grip:.8,drag:2.5,data:{skip:t,n:k}}))
  }
 }
 const B=t.bodies,far=(p,q)=>Math.hypot(p.x[0]-q.x[0],p.x[1]-q.x[1],p.x[2]-q.x[2])
 for(let k=0;k<RUNGS;k++){
  physics.addLink(B[2*k],B[2*k+1],ACROSS,0,true)
  if(k<RUNGS-1){for(const e of [0,1])physics.addLink(B[2*k+e],B[2*k+2+e],ALONG,0,true);physics.addLink(B[2*k],B[2*k+3],far(B[2*k],B[2*k+3]),0,true);physics.addLink(B[2*k+1],B[2*k+2],far(B[2*k+1],B[2*k+2]),0,true)}
  if(k<RUNGS-2)for(const e of [0,1])physics.addLink(B[2*k+e],B[2*k+4+e],far(B[2*k+e],B[2*k+4+e]),4e-5)          // a little stiffness, so it lies flat and keeps its bend
 }
 things.push(t);return t
}
const MIDDLE=3                                           // the rung a sock is gripped at
const centre=t=>t.kind==='brick'?t.bodies[0].x:[0,1,2].map(k=>(t.bodies[2*MIDDLE].x[k]+t.bodies[2*MIDDLE+1].x[k])/2)
function scatter(pick){
 if(set.height<28){set.height=34;set.stance=0}                    // it was sitting for a sweep
 physics.clear();things.length=0;seed=pick??7+Math.floor(performance.now())%1000
 auto.job=null;auto.queue=[];auto.all=false;auto.steps=null;say('')
 const spots=[]
 const free=()=>{for(let n=0;n<200;n++){const p=[(rnd()*2-1)*(MAT[0]-150),(rnd()*2-1)*(MAT[1]-150)];if(Math.hypot(p[0],p[1])>185&&spots.every(q=>Math.hypot(p[0]-q[0],p[1]-q[1])>62)){spots.push(p);return p}}return [0,MAT[1]-60]}
 for(let n=0;n<9;n++){const p=free();addBrick(p[0],p[1],5+rnd()*20,rnd()*360,n)}
 for(let n=0;n<3;n++){const p=free();addSock(p[0],p[1],8,rnd()*360,n)}
 placeSolids();for(const k of solid)k.box.mp=k.box.m
}
function drop(kind){
 const b=bodyPose(),a=rnd()*360*D,r=170+rnd()*60,x=clamp(b[0]+r*Math.cos(a),-MAT[0]+50,MAT[0]-50),y=clamp(b[1]+r*Math.sin(a),-MAT[1]+50,MAT[1]-50)
 if(things.length>=40){say('That is enough for one mat.');return}
 if(kind==='brick')addBrick(x,y,60,rnd()*360,things.length);else addSock(x,y,60,rnd()*360,things.length)
}
// where each thing is now: on the floor, in the tray, in the drawer, or in a claw
function sortThings(){
 const b=bodyPose(),c=Math.cos(b[2]*D),s=Math.sin(b[2]*D)
 for(const t of things){
  if(t.bodies.some(k=>k.held)){t.at='claw';continue}
  let tray=0,drawer=0,lip=0
  for(const k of t.bodies){
   const dx=k.x[0]-b[0],dy=k.x[1]-b[1],x=c*dx+s*dy,y=-s*dx+c*dy,z=k.x[2]-sim.h
   if(Math.abs(x)<57&&Math.abs(y)<51&&z>43&&z<80)tray++
   else if(x>1.5+sim.drawer&&x<63+sim.drawer&&Math.abs(y)<49.5&&z>0&&z<36)drawer++
   else if(x>=63+sim.drawer&&x<LIP_END+1+sim.drawer&&Math.abs(y)<41&&z>0&&z<36)lip++
  }
  t.at=tray>t.bodies.length*.6?'tray':drawer>t.bodies.length*.6?'drawer':drawer+lip>=t.bodies.length*.75?'lip':t.bodies.some(k=>k.x[2]>22)?'robot':'floor'     // 'robot': hanging on it somewhere, e.g. over the tray's edge
 }
}
const tally=()=>[['In the tray',things.filter(t=>t.at==='tray').length+' of '+things.length],['In the drawer',things.filter(t=>t.at==='drawer').length],['On the drawer lip',things.filter(t=>t.at==='lip').length],...(things.some(t=>t.at==='robot')?[['Hanging on the robot',things.filter(t=>t.at==='robot').length]]:[])]

// ---- reaching: joint angles that put the claw's gripping spot at a point, and paths between arm poses
const pitch=q=>q[1]-q[2]                                 // of the shin: -90 points straight down
function reach(i,p,G,claw){
 let best=null
 for(const bend of [-1,1]){const q=solve(i,p,G,bend,claw);if(q&&allowed(i,q)&&pitch(q)>-118&&pitch(q)<-62&&(!best||Math.abs(pitch(q)+90)<Math.abs(pitch(best)+90)))best=q}
 return best
}
const mix=(a,b,s)=>a.map((v,k)=>v+(b[k]-v)*s)
function clear(i,a,b){const n=Math.ceil(Math.max(...a.map((v,k)=>Math.abs(b[k]-v)))/3)||1;for(let k=0;k<=n;k++)if(!allowed(i,mix(a,b,k/n)))return false;return true}
function path(i,a,b){
 if(clear(i,a,b))return [b]
 for(const v of [[a[0],60,0],[b[0],60,0],[45,60,0],[45,80,-20],[60,40,20],[a[0],30,40],[b[0],30,40]]){const via=[...v,a[3]];if(clear(i,a,via)&&clear(i,via,b))return [via,b]}
 return null
}
const drops=[]
/** Arm poses that hold a thing over the tray, with the spot it will fall on (body frame). The claws cannot reach over the drawer, so only the tray is loaded. */
function dropPoses(i){
 if(drops[i])return drops[i]
 const list=[],G=[GRIP,0,12]
 for(let h=10;h<=60;h+=5)for(let k=88;k<=116;k+=4)for(let a=-90;a<=-40;a+=5){
  const q=[h,k,a,20],f=frames(i,q)[2],p=at(f,G)
  if(Math.abs(p[0])<44&&Math.abs(p[1])<38&&p[2]>72&&f[10]<-.5&&allowed(i,q)&&allowed(i,[h,k,a,75]))list.push({q,p})
 }
 return drops[i]=list
}

// ---- standing on three feet: how far to shift the body so its centre is well inside the other three
function inside(pts,c){
 const m=[0,1].map(k=>pts.reduce((s,p)=>s+p[k],0)/pts.length),o=pts.slice().sort((p,q)=>Math.atan2(p[1]-m[1],p[0]-m[0])-Math.atan2(q[1]-m[1],q[0]-m[0]));let d=1e9
 o.forEach((p,n)=>{const q=o[(n+1)%o.length],l=Math.hypot(q[0]-p[0],q[1]-p[1]);d=Math.min(d,((q[0]-p[0])*(c[1]-p[1])-(q[1]-p[1])*(c[0]-p[0]))/l)});return d
}
function leanFor(i,feet){
 const pts=feet.filter((_,k)=>k!==i),m=[0,1].map(k=>pts.reduce((s,p)=>s+p[k],0)/3)
 for(let s=0;s<=1;s+=.05)if(inside(pts,[m[0]*s,m[1]*s])>=16)return [m[0]*s,m[1]*s]
 return m
}

// ---- fetching
const auto={job:null,queue:[],all:false,steps:null,hot:null,said:'',cache:new Map()}
const say=t=>{if(auto.said!==t){auto.said=t;const e=$('#task');if(e)e.textContent=t}}
const wrap=a=>a-360*Math.round(a/360)
const radius=()=>{let best=64,err=1e9;for(let r=46;r<=84;r+=2){const q=reach(0,[C.HX+r,C.HY,5.5-sim.h],[GRIP,0,13.5],60);if(q&&Math.abs(pitch(q)+92)<err){err=Math.abs(pitch(q)+92);best=r}}return best}
const AIM=-8                                             // hip angle the claw points at when it picks up
/** How a thing lies: the spot to grip, the level direction to squeeze along, and how wide it is that way. */
function lie(t){
 if(t.kind==='sock'){const a=t.bodies[2*MIDDLE].x,b=t.bodies[2*MIDDLE+1].x,d=[b[0]-a[0],b[1]-a[1]],l=Math.hypot(d[0],d[1])||1;return {c:centre(t),a:[d[0]/l,d[1]/l],w:l+2*FAT,open:80,any:true}}
 const b=t.bodies[0],ax=[[1,0,0],[0,1,0],[0,0,1]].map(v=>physics.turn(b.q,v)),up=ax.map(v=>Math.abs(v[2])),k=up[2]>.7?1:up[1]>.7?2:up[0]>.7?1:1,v=ax[k],l=Math.hypot(v[0],v[1])||1
 return {c:b.x,a:[v[0]/l,v[1]/l],w:[31.8,15.8,9.6][k],open:62}
}
/** Where the robot should stand to pick a thing up with claw i: [x, y, heading], or null if that is off the mat. */
function standFor(t,i,way,back){
 const l=lie(t),sign=way<2?1:-1,a=way%2?[-l.a[1],l.a[0]]:l.a,r=radius()+back,psi=SY[i]*AIM,B=[C.HX+r*Math.cos(psi*D),SY[i]*C.HY+r*Math.sin(psi*D)],L=leanFor(i,legs.map((_,k)=>home(k)))
 const th=Math.atan2(sign*a[1],sign*a[0])/D-psi,p=toWorld([0,0,th],[B[0]+L[0],B[1]+L[1]]),at=[l.c[0]-p[0],l.c[1]-p[1],th]
 return legs.every((_,k)=>{const f=toWorld(at,home(k));return Math.abs(f[0])<MAT[0]-22&&Math.abs(f[1])<MAT[1]-22})?at:null      // every foot stays on the mat
}
function choose(t,keep){
 let best=null
 for(const i of [0,1])for(const sign of t.kind==='sock'?[0,1,2,3]:[0,2]){              // a brick is squeezed across its narrow side, a sock any way round
  const at=standFor(t,i,sign,0);if(!at)continue
  const cost=Math.hypot(at[0]-sim.pose[0],at[1]-sim.pose[1])+1.3*Math.abs(wrap(at[2]-sim.pose[2]))-(keep&&keep.leg===i&&keep.sign===sign?70:0)
  if(!best||cost<best.cost)best={leg:i,sign,cost}
 }
 return best
}
function fetch(t){
 if(t.at!=='floor'){say(t.at==='claw'?'':t.at==='robot'?cap(t.name)+' is hanging on the robot, out of the claws’ reach.':cap(t.name)+' is already put away.');return false}
 const c=choose(t,null);if(!c){say(cap(t.name)+' is too close to the edge of the mat to reach.');t.fails=9;return false}
 Object.assign(set,{speed:0,turn:0,step:14,height:34,stance:0,rate:GAITS[set.gait].rate});changed()      // the routine takes over the steering and uses the stance it was worked out for
 auto.job={thing:t,leg:c.leg,sign:c.sign,phase:'near',t:0,tick:0,tries:0};return true
}
const cap=s=>s[0].toUpperCase()+s.slice(1)
function rein(v){
 const q=v.map(x=>Math.round(x/8)*8),key=[set.gait,set.rate,set.step,set.height,set.stance,...q].join()
 if(!auto.cache.has(key)){let k=1;if(q.some(x=>x))while(k>.15&&!check(1,q.map(x=>x*k)).ok)k*=.7;auto.cache.set(key,k*.95)}
 const k=auto.cache.get(key);return v.map(x=>x*k)
}
/** Walk towards a pose. True once there. */
function drive(to,top,close,angle){
 const e=toBody(sim.pose,to),d=Math.hypot(e[0],e[1]),da=wrap(to[2]-sim.pose[2])
 if(d<close&&Math.abs(da)<angle){sim.order=[0,0,0];return true}
 const v=Math.min(top,d*2.4+5)/(d||1);sim.order=rein([e[0]*v,e[1]*v,clamp(da*2.2,-34,34)]);return false
}
const still=()=>!sim.moving&&Math.hypot(sim.v[0],sim.v[1])<1&&Math.abs(sim.v[2])<1

// the arm routine is a list of steps: {q} move the arm, {wait}, {grip}, {open}, {lean}, {run}
function begin(job){
 const i=job.leg,feet=sim.feet.map(f=>toBody(sim.pose,f)),L=leanFor(i,feet)
 job.phase='arm';job.from=sim.q[i].slice();sim.arm={leg:i,q:sim.q[i].slice()}
 auto.steps=[{lean:L,say:'Shifting its weight onto three feet'},{run:()=>aim(job)}]
}
function aim(job){
 const i=job.leg,t=job.thing,l=lie(t),b=bodyPose(),G=[GRIP,0,3.6+Math.min(l.w,28)/2+2.5],z=Math.max(l.c[2],5.6)-sim.h,p=[...toBody(b,l.c),z]
 const foot=toBody(b,sim.feet[i]),up=place(i,[...foot,20-sim.h]),pre=[24,20,16,13].map(d=>reach(i,[p[0],p[1],z+d],G,l.open)).find(q=>q),down=reach(i,p,G,l.open)       // come down onto it from as high as the ankle allows
 const off=Math.atan2(p[1]-SY[i]*C.HY,p[0]-C.HX)/D+b[2]-Math.atan2(l.a[1],l.a[0])/D,askew=Math.abs(off-180*Math.round(off/180))      // the claw closes along the line from the hip; the thing's narrow side should lie along it
 const ways=up&&pre&&down&&(l.any||askew<32)&&allowed(i,up)&&clear(i,job.from,up)&&clear(i,pre,down)&&path(i,up,pre)
 if(!ways){home_(job,'retry');return}
 job.up=up;job.pre=pre;job.G=G;job.p=p
 auto.steps=[{q:up,say:'Reaching for '+t.name},...ways.map(q=>({q})),{q:down,rate:90},{grip:true,say:'Closing the claw'},{run:()=>carry(job)}]
}
function carry(job){
 const i=job.leg,q=sim.arm.q,got=job.got
 if(!got){job.tries++;auto.steps=[{open:job.pre[3]},{q:job.pre},{run:()=>job.tries<3?aim(job):home_(job,'miss')}];return}
 const hold=q[3],liftUp=reach(i,[job.p[0],job.p[1],job.p[2]+38],job.G,hold)||q,poses=dropPoses(i)
 // the free spot farthest from what is already in there
 const b=bodyPose(),inThere=things.filter(t=>t.at==='tray').map(t=>toBody(b,centre(t)))
 const ranked=poses.map(d=>({d,room:got.kind==='sock'?-Math.hypot(d.p[0],d.p[1]):Math.min(60,...inThere.map(o=>Math.hypot(o[0]-d.p[0],o[1]-d.p[1])))+rnd()})).sort((x,y)=>y.room-x.room)
 for(const {d} of ranked.slice(0,12)){
  const to=[d.q[0],d.q[1],d.q[2],hold],ways=path(i,liftUp,to),backWays=ways&&path(i,[to[0],to[1],to[2],CLAW],job.up)
  if(!ways||!backWays)continue
  auto.steps=[{q:liftUp,say:'Lifting '+got.name},...ways.map((w,n)=>({q:w,rate:120,say:n?'':'Swinging it up over the tray'})),{wait:.25},
   {open:Math.min(150,hold+60),say:'Letting go'},{wait:.7},{q:[to[0],to[1],to[2],CLAW]},...backWays.map(w=>({q:w})),{run:()=>home_(job,'done')}]
  return
 }
 auto.steps=[{open:job.pre[3]},{q:job.pre},{run:()=>home_(job,'no way')}]
}
function home_(job,how){
 const i=job.leg,steps=[]
 if(job.up&&sim.arm){const w=path(i,sim.arm.q,job.up);if(w)steps.push(...w.map(q=>({q})))}
 steps.push({q:job.from,rate:120},{run:()=>{sim.arm=null}},{lean:null},{run:()=>{
  auto.steps=null;sim.leanAim=null
  if(how==='done'){say(cap(job.got.name)+' is in the tray.');auto.job=null}
  else if(how==='retry'&&job.tries++<3){job.phase='near';job.t=0}
  else{job.thing.fails++;say(how==='stop'?'Stopped.':'Could not get hold of '+job.thing.name+'.');auto.job=null}
 }})
 auto.steps=steps
}
function let_go(){for(const t of things)for(const b of t.bodies)b.held=null}
function caught(i){for(const t of things){let h=0;for(const b of t.bodies)h|=b.hit;if(h&PAD(i)&&h&SHOE(i))return t}return null}
function hold(t,i){
 const m=shin[i],q=physics.fromMatrix(m),inv=[-q[0],-q[1],-q[2],q[3]]
 for(const b of t.bodies){
  const l=back(m,b.x);if(t.kind==='sock'&&!(l[0]>34&&l[0]<74&&Math.abs(l[1])<17&&l[2]>0&&l[2]<36))continue
  const rel=physics.qmul(inv,b.q);b.held=()=>[at(shin[i],l),physics.qmul(physics.fromMatrix(shin[i]),rel)]
 }
 t.at='claw'
}
function runSteps(dt){
 const s=auto.steps[0],job=auto.job;if(!s){return}
 if(!s.on){s.on=true;s.t=0;if(s.say)say(s.say)
  if(s.q){s.a=sim.arm.q.slice();s.T=Math.max(.12,...s.a.map((v,k)=>Math.abs(s.q[k]-v)/(k===3?260:s.rate||170)))}
  if(s.lean!==undefined){s.a=(sim.leanAim||[0,0]).slice();s.b=s.lean||[0,0];s.T=Math.max(.1,Math.hypot(s.b[0]-s.a[0],s.b[1]-s.a[1])/45)}
 }
 s.t+=dt;const u=s.T?Math.min(1,s.t/s.T):1,e=u*u*(3-2*u);let done=false
 if(s.q){sim.arm.q=mix(s.a,s.q,e);done=u>=1}
 else if(s.lean!==undefined){sim.leanAim=mix(s.a,s.b,e);done=u>=1}
 else if(s.wait)done=s.t>=s.wait
 else if(s.grip){
  const got=caught(job.leg)
  if(got){hold(got,job.leg);job.got=got;done=true}
  else{sim.arm.q=sim.arm.q.slice();sim.arm.q[3]-=110*dt;if(sim.arm.q[3]<=0){sim.arm.q[3]=0;job.got=null;done=true}}
 }
 else if(s.open!==undefined){
  sim.arm.q=sim.arm.q.slice();sim.arm.q[3]=Math.min(s.open,sim.arm.q[3]+200*dt)
  if(s.t>.04)let_go()
  done=sim.arm.q[3]>=s.open
 }
 else if(s.run){auto.steps.shift();s.run();return}
 if(done)auto.steps.shift()
}
/** One tick of the fetching routine. Sets sim.order (the walking command) while it is in charge. */
function pilot(dt){
 const job=auto.job
 if(!job){
  sim.order=null
  if(auto.queue.length)fetch(auto.queue.shift())
  else if(auto.all){
   const b=bodyPose(),left=things.filter(t=>t.at==='floor'&&t.fails<2&&choose(t,null)).sort((p,q)=>Math.hypot(centre(p)[0]-b[0],centre(p)[1]-b[1])-Math.hypot(centre(q)[0]-b[0],centre(q)[1]-b[1]))
   if(!left.length){auto.all=false;say(things.some(t=>t.at==='floor')?'Done. What is left is out of reach.':'All tidy.');marks()}
   else fetch(left[0])
  }
  return
 }
 if(job.sweep){sweeping(job,dt);return}
 if(job.phase==='arm'){sim.order=[0,0,0];runSteps(dt);return}
 job.t+=dt
 if(job.thing.at!=='floor'||job.t>45){say(job.t>45?'Could not get to '+job.thing.name+'.':'');job.thing.fails++;auto.job=null;return}
 if(job.tick--<=0){
  job.tick=30
  const c=choose(job.thing,job);if(!c){say(cap(job.thing.name)+' is too close to the edge of the mat to reach.');job.thing.fails=9;auto.job=null;return}
  job.leg=c.leg;job.sign=c.sign;job.far=standFor(job.thing,c.leg,c.sign,60);job.at=standFor(job.thing,c.leg,c.sign,0)
 }
 if(job.phase==='near'){say('Walking to '+job.thing.name);if(!job.far||drive(job.far,75,10,6))job.phase='close'}
 else if(job.phase==='close'){if(drive(job.at,32,2.5,2))job.phase='halt'}
 else if(job.phase==='halt'){
  sim.order=[0,0,0]
  if(still()){const e=toBody(sim.pose,job.at);if(Math.hypot(e[0],e[1])>9||Math.abs(wrap(job.at[2]-sim.pose[2]))>7)job.phase='close';else begin(job)}
 }
}
// ---- sweeping into the drawer. The robot walks up to the nearest thing, sits on its belly,
// and each front leg in turn wipes the floor in front of the drawer's open front.
const SIT=.3
function sweepSpot(){
 const b=bodyPose();let best=null
 for(const t of things){
  if(t.at!=='floor')continue
  const c=centre(t),d=Math.hypot(c[0]-b[0],c[1]-b[1]),a=Math.atan2(c[1]-b[1],c[0]-b[0]),to=[c[0]-112*Math.cos(a),c[1]-112*Math.sin(a),a/D]
  if(Math.abs(to[0])<MAT[0]-140&&Math.abs(to[1])<MAT[1]-140&&(!best||d<best.d))best={d,to}
 }
 return best
}
function sweep(){
 if(auto.job){say('Busy. Press Stop first.');return}
 if(!sweepSpot()){say('Nothing on the floor that it can sit in front of.');return}
 Object.assign(set,{speed:0,turn:0,step:14,height:34,stance:0,rate:GAITS[set.gait].rate});changed()
 auto.queue=[];auto.all=false;auto.job={sweep:true,phase:'go',t:0,tick:0,passes:0}
}
function wipeSteps(job){
 const steps=[]
 for(let r=0;r<2;r++)for(const i of [0,1]){
  const from=[0,0,0,0],mid=[0,30,30,24]
  steps.push({run:()=>{from.splice(0,4,...sim.q[i]);mid[0]=from[0];job.from=from;sim.arm={leg:i,q:from.slice()}},say:'Sweeping with the front '+(i?'right':'left')+' leg'},
   {q:[50,30,30,24]},{q:[50,-40,-40,24]},{q:[-60,-40,-40,24],rate:45},{q:[-60,30,30,24]},{q:mid},{q:from},{run:()=>{sim.arm=null}})
 }
 steps.push({run:()=>{auto.steps=null;job.phase='stand';job.t=0;set.height=34;set.stance=0;say('Standing up')}})
 return steps
}
function sweeping(job,dt){
 job.t+=dt
 if(job.phase==='go'){
  if(job.tick--<=0){job.tick=30;const s=sweepSpot();if(!s){auto.job=null;sim.order=null;say('Nothing left on the floor to sweep.');return}job.to=s.to}
  say('Walking up to the nearest thing')
  if(drive(job.to,60,6,4)||job.t>40)job.phase='halt'
  return
 }
 sim.order=[0,0,0]
 if(job.phase==='halt'){if(still()){job.phase='sit';job.t=0;job.sat=true;sim.leanAim=[0,0];set.height=SIT;set.stance=20;say('Sitting down')}}
 else if(job.phase==='sit'){if(job.t>2.5&&Math.abs(sim.h-SIT)<.05&&still()){job.phase='wipe';auto.steps=wipeSteps(job)}}
 else if(job.phase==='wipe')runSteps(dt)
 else if(job.t>2.5&&Math.abs(sim.h-34)<.05){
  sortThings();const n=k=>things.filter(t=>t.at===k).length;sim.leanAim=null
  if(++job.passes<4&&sweepSpot()){job.phase='go';job.t=0;job.tick=0}                        // more on the floor: go and sweep there too
  else{auto.job=null;say(n('drawer')+' in the drawer, '+n('lip')+' on its lip.')}
 }
}
function stopSweep(job){
 if(job.stopping)return
 const done=()=>{auto.steps=null;auto.job=null;sim.order=null;sim.leanAim=null;if(set.height<28){set.height=34;set.stance=0};say('Stopped.')}
 if(sim.arm){job.stopping=true;job.phase='wipe';auto.steps=[{q:[sim.arm.q[0],30,30,24]},{q:[job.from[0],30,30,24]},{q:job.from},{run:()=>{sim.arm=null;done()}}]}
 else done()
}
/** A manual steering input takes over from the routine. */
function mine(){
 auto.queue=[];auto.all=false
 const job=auto.job;if(!job)return
 if(job.sweep){stopSweep(job);marks();return}
 if(job.phase!=='arm'){auto.job=null;sim.order=null;say('')}
 else if(!job.stopping){job.stopping=true;job.tries=9;auto.steps=[{open:Math.min(150,sim.arm.q[3]+50)},{run:()=>home_(job,'stop')}]}
 marks()
}
let sorted=0
function world(dt){
 placeSolids();physics.step(dt)
 if(++sorted>=60){sorted=0;sortThings()
  for(const t of things)if(t.bodies.some(b=>b.x[2]<-50||Math.abs(b.x[0])>MAT[0]+200||Math.abs(b.x[1])>MAT[1]+200)){physics.remove(t.bodies);things.splice(things.indexOf(t),1);break}}
}

// ---- pointing at things
function under(pt){
 let best=null,d=Math.max(18,22*scale)
 for(const t of things){const s=project(centre(t)),r=Math.hypot(s[0]-pt[0],s[1]-pt[1]);if(r<d){d=r;best=t}}
 return best
}
function hover(pt){if(sim.manual)pt=null;auto.hot=pt&&under(pt);stage.style.cursor=auto.hot?'pointer':''}
function tap(pt){
 if(sim.manual)return
 const t=under(pt);if(!t)return
 if(auto.job&&auto.job.thing===t)return
 if(auto.job||auto.queue.length){if(t.at==='floor'&&!auto.queue.includes(t)){auto.queue.push(t);say('Next: '+t.name)}}
 else{t.fails=0;fetch(t)}
}

// ---- drawing the things
let brickMesh,cubeMesh
const sockMesh=new Map()
function mesh(v,f,live){
 const vao=gl.createVertexArray();gl.bindVertexArray(vao)
 const vb=gl.createBuffer();gl.bindBuffer(gl.ARRAY_BUFFER,vb);gl.bufferData(gl.ARRAY_BUFFER,v,live?gl.DYNAMIC_DRAW:gl.STATIC_DRAW)
 gl.enableVertexAttribArray(0);gl.vertexAttribPointer(0,3,v instanceof Float32Array?gl.FLOAT:gl.SHORT,false,0,0)
 gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER,gl.createBuffer());gl.bufferData(gl.ELEMENT_ARRAY_BUFFER,f,gl.STATIC_DRAW)
 return {vao,vb,count:f.length}
}
function boxShape(v,f,x0,x1,y0,y1,z0,z1){
 const n=v.length/3;for(const z of [z0,z1])for(const y of [y0,y1])for(const x of [x0,x1])v.push(x,y,z)
 for(const q of [[0,1,3,2],[4,6,7,5],[0,4,5,1],[2,3,7,6],[0,2,6,4],[1,5,7,3]])f.push(n+q[0],n+q[1],n+q[2],n+q[0],n+q[2],n+q[3])
}
function buildMeshes(){
 let v=[],f=[];boxShape(v,f,-1590,1590,-790,790,-480,480)
 for(let i=0;i<4;i++)for(const y of [-400,400]){                                 // the studs
  const x=(i-1.5)*800,n=v.length/3,N=12
  for(let k=0;k<N;k++){const a=k/N*2*Math.PI,c=Math.round(240*Math.cos(a)),s=Math.round(240*Math.sin(a));v.push(x+c,y+s,480,x+c,y+s,650)}
  v.push(x,y,650)
  for(let k=0;k<N;k++){const a=n+2*k,b=n+2*((k+1)%N);f.push(a,b,b+1,a,b+1,a+1,a+1,b+1,n+2*N)}
 }
 brickMesh=mesh(new Int16Array(v),new Uint16Array(f));v=[];f=[];boxShape(v,f,-100,100,-100,100,-100,100);cubeMesh=mesh(new Int16Array(v),new Uint16Array(f))
}
const RING=12
/** A sock's surface from its balls: a flat tube along the two rows, closed and rounded at the toe. */
function sockShape(t,out){
 const B=t.bodies,rail=e=>{const p=[];for(let k=0;k<RUNGS;k++){p.push(B[2*k+e].x);if(k<RUNGS-1){const a=B[2*Math.max(0,k-1)+e].x,b=B[2*k+e].x,c=B[2*k+2+e].x,d=B[2*Math.min(RUNGS-1,k+2)+e].x;p.push([0,1,2].map(j=>(-a[j]+9*b[j]+9*c[j]-d[j])/16))}}return p}
 const Lr=rail(0),Rr=rail(1),n=Lr.length,mid=Lr.map((p,k)=>[0,1,2].map(j=>(p[j]+Rr[k][j])/2)),norm=v=>{const l=Math.hypot(v[0],v[1],v[2])||1;return [v[0]/l,v[1]/l,v[2]/l]},X=(a,b)=>[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]]
 let o=0
 const ring=(c,a,up,hw,th)=>{for(let k=0;k<RING;k++){const ph=k/RING*2*Math.PI,cs=Math.cos(ph),sn=Math.sin(ph),u=(hw-th)*(Math.abs(cs)<1e-9?0:Math.sign(cs))+th*cs,w=th*sn;for(let j=0;j<3;j++)out[o++]=(c[j]+a[j]*u+up[j]*w)*100}}
 for(let k=0;k<n;k++){
  const tan=norm([0,1,2].map(j=>mid[Math.min(n-1,k+1)][j]-mid[Math.max(0,k-1)][j])),a0=norm([0,1,2].map(j=>Rr[k][j]-Lr[k][j])),up=norm(X(tan,a0)),a=X(up,tan),hw=Math.hypot(...[0,1,2].map(j=>Rr[k][j]-Lr[k][j]))/2+FAT
  if(k===0)ring(mid[0],a,up,FAT*.5,FAT*.4)
  ring(mid[k],a,up,hw,FAT)
  if(k===n-1)for(const [off,sc] of [[4,.82],[6.5,.5],[7.3,.05]])ring([0,1,2].map(j=>mid[k][j]+tan[j]*off),a,up,hw*sc,FAT*sc)
 }
}
const SOCK_RINGS=2*RUNGS-1+4
function sockIndex(){const f=[];for(let r=0;r<SOCK_RINGS-1;r++)for(let k=0;k<RING;k++){const a=r*RING+k,b=r*RING+(k+1)%RING;f.push(a,b,b+RING,a,b+RING,a+RING)}return new Uint16Array(f)}
function drawThings(model,color,glow,tint){
 if(!brickMesh)buildMeshes()
 const lit=t=>{const on=t===auto.hot||(auto.job&&auto.job.thing===t);gl.uniform1f(glow,on?.3:0);if(on)gl.uniform3fv(tint,[1,1,1])}
 for(const t of things){
  lit(t)
  if(t.kind==='brick'){gl.uniformMatrix4fv(model,false,physics.toMatrix(t.bodies[0].x,t.bodies[0].q));gl.uniform3fv(color,t.colors[0]);gl.bindVertexArray(brickMesh.vao);gl.drawElements(gl.TRIANGLES,brickMesh.count,gl.UNSIGNED_SHORT,0);continue}
  let m=sockMesh.get(t);if(!m){m=mesh(new Float32Array(SOCK_RINGS*RING*3),sockIndex(),true);m.data=new Float32Array(SOCK_RINGS*RING*3);sockMesh.set(t,m);if(sockMesh.size>60)for(const k of sockMesh.keys())if(!things.includes(k))sockMesh.delete(k)}
  sockShape(t,m.data);gl.bindVertexArray(m.vao);gl.bindBuffer(gl.ARRAY_BUFFER,m.vb);gl.bufferSubData(gl.ARRAY_BUFFER,0,m.data);gl.uniformMatrix4fv(model,false,ONE)
  const band=RING*6,cuff=3*band,toe=5*band
  gl.uniform3fv(color,t.colors[1]);gl.drawElements(gl.TRIANGLES,cuff,gl.UNSIGNED_SHORT,0);gl.drawElements(gl.TRIANGLES,toe,gl.UNSIGNED_SHORT,(m.count-toe)*2)
  gl.uniform3fv(color,t.colors[0]);gl.drawElements(gl.TRIANGLES,m.count-cuff-toe,gl.UNSIGNED_SHORT,cuff*2)
 }
 gl.uniform1f(glow,0);gl.bindVertexArray(cubeMesh.vao)
 gl.uniform3fv(color,rgb('#c9b28b'))
 for(const k of solid)if(k.on==='room'){const s=span(...k.r);gl.uniformMatrix4fv(model,false,[s.e[0],0,0,0,0,s.e[1],0,0,0,0,s.e[2],0,...s.c,1]);gl.drawElements(gl.TRIANGLES,cubeMesh.count,gl.UNSIGNED_SHORT,0)}
}
function shadows(bg){
 const flat=Math.sin(cam.el*D),blob=(p,r)=>{const s=project([p[0],p[1],0]);bg.globalAlpha=clamp(.2-p[2]/700,.04,.2);bg.beginPath();bg.ellipse(s[0],s[1],r*scale,r*scale*flat,0,0,7);bg.fill()}
 bg.fillStyle='#18291f'
 for(const t of things){if(t.kind==='brick')blob(t.bodies[0].x,15);else for(let k=0;k<RUNGS;k++)blob([0,1,2].map(j=>(t.bodies[2*k].x[j]+t.bodies[2*k+1].x[j])/2),13)}
 bg.globalAlpha=1
}

// ---- controls
function buildPlay(){
 const add=(id,names,click)=>names.forEach(name=>{const b=document.createElement('button');b.textContent=name;b.onclick=()=>click(name);$(id).append(b)})
 add('#chores',['Tidy everything','Stop','Add a brick','Add a sock','Scatter again'],n=>{
  if(n==='Tidy everything'){for(const t of things)t.fails=0;auto.all=true}
  else if(n==='Stop'){mine();set.speed=0;set.turn=0;changed()}
  else if(n==='Add a brick')drop('brick');else if(n==='Add a sock')drop('sock')
  else{reset();scatter();plan();note()}
  marks()
 })
 add('#chores',['Sweep into the drawer'],()=>{sweep();marks()})
 const old=marks
 marks=()=>{old();const t=document.querySelector('#chores button');if(t)t.setAttribute('aria-pressed',auto.all)}
}

// The page starts at the end of rev-f-move.js, the last file loaded.
