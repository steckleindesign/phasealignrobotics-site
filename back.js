'use strict'
// Back scratching: a person lies face down on a bed, the robot stands on the mattress beside them and scratches where it itches.
// Loaded after play3d.js, play3d-lift.js, play3d-person.js, play3d-decor.js, play3d-decor-bed.js and play3d-figure.js. mm, degrees, N, z up; the head of the bed is towards +y.
// The figure is rigid apart from its breathing. The scratcher's tips are soft, and the arm holds a set press by feel: it is told roughly
// where the back is, and corrects that from the press it feels. All arm poses are solved and kept inside the design's joint limits.
const BACK=(()=>{
const {box,roundBox,tube,cylinder,ring,moved,merge,view,scene,bot,app,TICK,mix,wrap,add,sub,mulS,dot:dotp,norm,len}=P3
if(!gl){P3.start();return null}
const put=P3.put,refresh=P3.refresh
let seed=(Date.now()&0xffffff)|1
const rnd=()=>{seed=seed+0x6D2B79F5|0;let t=Math.imul(seed^seed>>>15,1|seed);t=t+Math.imul(t^t>>>7,61|t)^t;return ((t^t>>>14)>>>0)/4294967296}
const between=(a,b)=>a+(b-a)*rnd(),sleep=P3.wait

// ---- sizes and assumptions
const BW=1600,BL=2100,BH=500                               // bed: width, length, height of the mattress top
const PRESS={light:.4,firm:.9},LIMIT=1.4                   // N: how hard it means to press, and the press at which it lets go at once. Assumed.
const SOFT=.1                                              // N per mm the soft tips bend. Assumed.
const MASS=.7                                              // kg, the robot
const SPINE=22,KEEP=44                                     // half width of the strip over the spine, and how near its middle the scratcher's own middle may come
const STROKE=90                                            // mm/s along the skin
const station=makeLift({at:[BW/2+194,-690],turn:0,top:BH,exit:-1,wood:'#a67c55',pale:'#c9a57e'})

// ---- the person: one figure, put down somewhere else, turned and scaled for each new start
const figure=makePerson({pose:'prone',joints:{toe:[205,-872,36]},shirt:'#c6d0d6',trousers:'#46566b',cell:12})
const TOES=-904,CROWN=828                                  // where the figure ends, in its own frame
const body={x:0,y:0,turn:0,s:1,rate:.25,amp:7,t:0,jolt:-1,lift:0,parts:null,err:[0,0,0],known:0}
const DEEP=(x,y)=>Math.exp(-Math.pow((y-250)/200,2))*(1-.25*Math.min(1,Math.abs(x)/160))       // how much of the breathing shows at a place on the back
const cs=()=>[Math.cos(body.turn*D),Math.sin(body.turn*D)]
/** Room to the figure's own frame and back (its frame is in units of its own size). */
const inP=w=>{const [c,s]=cs(),x=w[0]-body.x,y=w[1]-body.y;return [(c*x+s*y)/body.s,(-s*x+c*y)/body.s,(w[2]-BH)/body.s]}
const outP=l=>{const [c,s]=cs(),k=body.s;return [body.x+(c*l[0]-s*l[1])*k,body.y+(s*l[0]+c*l[1])*k,BH+l[2]*k]}
const turnP=v=>{const [c,s]=cs();return [c*v[0]-s*v[1],s*v[0]+c*v[1],v[2]]}
/** Distance from a point in the room to the body as it is now (breathing included). */
const gapTo=w=>{const l=inP(w);l[2]-=body.lift*DEEP(l[0],l[1])*clamp(l[2]/120,0,1)/body.s;return figure.dist(l)*body.s}

// ---- a grid over the back: its height and direction, what may be touched, and what has been scratched. Figure's frame.
const STEP=6,GX=29,GY0=-40,GN=82                           // cells of 6 mm, x from -GX to GX cells, y from GY0
const grid=[],cellAt=(ix,iy)=>ix<-GX||ix>GX||iy<0||iy>=GN?null:grid[iy*(2*GX+1)+ix+GX]
for(let iy=0;iy<GN;iy++)for(let ix=-GX;ix<=GX;ix++){
 const x=ix*STEP,y=GY0+iy*STEP,z=figure.top(x,y,300),n=z===null?null:figure.normal([x,y,z])
 grid.push({ix,iy,x,y,z,n,pass:0,seen:-9})
}
const LOW=20,HIGH=410                                      // from above the waistband to below the shoulders and the neck
for(const c of grid)c.kind=c.z===null||c.n[2]<.78?'off':c.y<LOW||c.y>HIGH?(c.y>HIGH&&Math.abs(c.x)<90?'no':'off'):Math.abs(c.x)<=SPINE?'no':'ok'
const okAt=(x,y)=>{const c=cellAt(Math.round(x/STEP),Math.round((y-GY0)/STEP));return !!c&&c.kind==='ok'}
/** Height of the back at a place, between the grid's points, as the robot has been told it (no breathing). */
function heightAt(x,y){
 const fx=x/STEP,fy=(y-GY0)/STEP,ix=Math.floor(fx),iy=Math.floor(fy),u=fx-ix,v=fy-iy,q=[cellAt(ix,iy),cellAt(ix+1,iy),cellAt(ix,iy+1),cellAt(ix+1,iy+1)]
 if(q.some(c=>!c||c.z===null))return null
 const w=[(1-u)*(1-v),u*(1-v),(1-u)*v,u*v];return {z:q.reduce((s,c,k)=>s+c.z*w[k],0),n:norm([0,1,2].map(j=>q.reduce((s,c,k)=>s+c.n[j]*w[k],0)))}
}
/** The furthest out from the spine the middle of the scratcher may go at a height of the back. */
const outer=(y,side)=>{let x=KEEP;while(okAt(side*(x+12),y-16)&&okAt(side*(x+12),y+16))x+=3;return x}
/** Moves a wished-for place to the nearest one the robot is allowed to scratch on that side. */
function allowedSpot(x,y,side=Math.sign(x)||1){const Y=clamp(y,LOW+30,HIGH-30);return [side*clamp(Math.abs(x),KEEP+7,Math.max(KEEP+7,outer(Y,side)-7)),Y]}

// ---- the itches. told: where the robot was told it is. real: where it really is (only the person knows).
let spots=[],active=null,count=0
const RAD=20                                               // of an itch
const itchCells=s=>{if(s.of!==s.real){s.of=s.real;s.cells=grid.filter(c=>c.kind==='ok'&&Math.hypot(c.x-s.real[0],c.y-s.real[1])<=RAD)}return s.cells}
const relief=s=>{const c=itchCells(s);return c.length?c.filter(k=>k.pass-(s.base.get(k)||0)>=2).length/c.length:1}
function addSpot(told,real,own){const s={told:told.slice(),real:real.slice(),own,state:'waiting',n:++count,base:new Map(),tries:0};for(const c of itchCells(s))s.base.set(c,c.pass);spots.push(s);return s}
const rebase=s=>{s.base=new Map();for(const c of itchCells(s))s.base.set(c,c.pass)}

// ---- the scratcher: a swan-necked rod held in the front left claw, with five soft tips side by side. Kept in a cradle on the tray.
// Shin's frame. The tips point down when the shin is tilted up about as much as the job needs (TILT).
const TILT=48*D,TIP=[205,0,-80],BRISTLE=24,HOOKDIR=[Math.sin(-TILT),0,-Math.cos(TILT)],ROW=[Math.cos(TILT),0,-Math.sin(TILT)],FINGERS=[-13,-6.5,0,6.5,13]
const neckOf=T=>{const w=k=>sub(T,mulS(HOOKDIR,k));return [[50,0,5],[95,0,6],[T[0]-45,0,9],[T[0]-4,0,8],[T[0]+22,0,-6+(T[2]+57)*.6],w(38),w(BRISTLE)]}
let NECK=neckOf(TIP)
const Q_CRADLE=[40,112,-72,15],Q_OPEN=[40,112,-72,24],Q_LIFT=[40,104,-64,15]                    // the poses that put it away, as with the hand duster of the baseboard page
const rake={held:false,parts:[],tips:null,cradle:frames(0,Q_CRADLE)[2],F:0,Fm:0,depth:-99,h:40,fold:-1,noise:0,on:false,q:null}
const BODY=[[[-69,-76.1,0],[66.5,76.1,54]],[[-59,-53,41.8],[59,53,58.8]],[[1.5,-51.1,0],[98.1,51.1,35.2]],[[54.5,-12.5,41.6],[70,12.5,70]]]
const lineOf=N=>{const out=[];for(let k=0;k<N.length-1;k++)for(const u of [0,.5])out.push(mix(N[k],N[k+1],u));return [...out.slice(1),N[N.length-1]]}      // points along the rod, for the clearance checks
let LINE=lineOf(NECK)
const SHIN=[[0,0,0,18],[24,0,3,18],[46,0,5,20],[66,13,8,17],[66,-13,8,17],[84,0,8,16]]           // the shin and claw as balls: place, radius
/** Is an arm pose clear of the robot's own body and of the person? spare: how much more room to leave round the rod. touching: the tips may touch. */
function armClear(M,q,touching=false,held=true,spare=8){
 const f=frames(0,q)[2],m=mul(M,f)
 if(held)for(const p of touching?LINE:[...LINE,TIP]){
  const b=at(f,p);for(const [lo,hi] of BODY)if(b[0]>lo[0]-6&&b[0]<hi[0]+6&&b[1]>lo[1]-6&&b[1]<hi[1]+6&&b[2]>lo[2]-4&&b[2]<hi[2]+6)return false
  const w=at(m,p);if(w[2]<BH+8)return false
  if(gapTo(w)<spare)return false
 }
 for(const [x,y,z,r] of SHIN)if(gapTo(at(m,[x,y,z]))<r+3)return false
 return true
}
/** Joint angles that put the tips at a point in the room, touching a surface that faces n. fold: which way the ankle bends. quick: reach and joint limits only. */
function ikTip(M,w,n,fold,quick){
 const q=solve(0,back(M,w),TIP,fold,15);if(!q||!allowed(0,q))return null
 if(!quick){const m=mul(M,frames(0,q)[2]);if(-dotp(rotM(m,HOOKDIR),n)<.7||Math.abs(dotp(rotM(m,ROW),n))>.5||!armClear(M,q,true))return null}
 return q
}
const rotM=(M,v)=>[0,1,2].map(r=>M[r]*v[0]+M[4+r]*v[1]+M[8+r]*v[2])
/** A place on the back as the robot believes it to be, off the surface by h: the point and the way the surface faces, in the room. */
function believed(x,y,h=0){
 const s=heightAt(x,y);if(!s)return null
 const n=turnP(s.n),e=body.err[0]+body.err[1]*x+body.err[2]*(y-250),p=outP([x,y,s.z]);p[2]+=e
 return {p:add(p,mulS(n,h)),n}
}
/** Is the straight way between two arm poses clear? Looks at the middle first, where trouble is likeliest. */
function pathClear(M,a,b,held){
 for(const u of [.5,.25,.75]){const q=mix(a,b,u);if(!allowed(0,q)||!armClear(M,q,false,held,5))return false}
 const n=Math.ceil(Math.max(...a.map((v,k)=>Math.abs(b[k]-v)))/5)||1;for(let k=1;k<n;k++){const q=mix(a,b,k/n);if(!allowed(0,q)||!armClear(M,q,false,held,5))return false}return true}
/** Arm poses to pass through from a to b with nothing touching, or null. */
function routeArm(M,a,b,held=true){
 const memo=new Map(),ok=(u,v)=>{const k=u.join()+'>'+v.join();if(!memo.has(k))memo.set(k,pathClear(M,u,v,held));return memo.get(k)},free=v=>allowed(0,v)&&armClear(M,v,false,held,5),c=b[3]
 if(ok(a,b))return [b]
 const vias=[];for(const h of [b[0],a[0],40,85,-30])for(const [k,s] of [[0,56],[30,56],[70,56],[100,-20],[80,-20],[100,-50],[100,20],[70,20],[110,0],[90,40],[60,-60],[60,0]])vias.push([h,k,s,c])
 const open=vias.filter(free)
 for(const v of open)if(ok(a,v)&&ok(v,b))return [v,b]
 const first=open.filter(v=>ok(a,v)),last=open.filter(w=>ok(w,b));let tries=80
 for(const v of first)for(const w of last)if(v!==w){if(!tries--)return null;if(ok(v,w))return [v,w,b]}
 return null
}

// ---- where to stand
const homes=legs.map((_,i)=>home(i)),LEAN=P3.leanFor(0,homes)
const outline=(()=>{const out=[];stand.forEach((q,i)=>{const f=frames(i,q);for(const [id,,g] of legParts[i]){const h=cpu[id].hull;for(let k=0;k<h.length;k+=9)out.push(at(f[g],h[k]))}});for(const x of [-69,0,67])for(const y of [-76,76])for(const z of [0,54])out.push([x,y,z]);return out})()
const baseFor=(pose,L=[0,0])=>{const b=toWorld(pose,L);return mul(move(b[0],b[1],BH+34),turnZ(pose[2]))}
/** Room between the standing robot and the person, mm. */
const roomFor=pose=>{const M=baseFor(pose);let d=1e9;for(const p of outline)d=Math.min(d,gapTo(at(M,p)));return d}
const onBed=(x,y,m=0)=>Math.abs(x)<BW/2-m&&Math.abs(y)<BL/2-m
const sideOf=x=>x<0?-1:1
/** A place beside the person: side (1: their right), how far from their middle, how far up their back, turned a little. */
const beside=(side,d,y,a=0)=>{const w=outP([side*d/body.s,y,0]);return [w[0],w[1],wrap(body.turn+(side>0?180:0)+a)]}
/** The strokes for an itch: up and down the back, in two rows side by side. They run along the spine, never across it. */
function strokesFor(told){
 const side=sideOf(told[0]),a=Math.max(LOW+8,told[1]-25),b=Math.min(HIGH-8,told[1]+25)
 return [7,-7].map(e=>{const x=side*clamp(Math.abs(told[0])+e,KEEP,Math.max(KEEP,outer(told[1],side)));return [[x,a],[x,b]]})
}
/** Can the tips touch the back here, with some reach to spare up and down for the breathing and for what the robot has wrong? */
const canTouch=(M,x,y,fold)=>{const s=believed(x,y);return !!s&&!!ikTip(M,s.p,s.n,fold)&&!!ikTip(M,add(s.p,mulS(s.n,-15)),s.n,fold,true)&&!!ikTip(M,add(s.p,mulS(s.n,12)),s.n,fold,true)}
/** The parts of an itch's strokes that the arm can do from a standing place: [from, to, fold]. */
function rowsFrom(M,told){
 let all=[]
 for(const fold of [-1,1]){
  const out=[]
  for(const [a,b] of strokesFor(told)){
   let run=[],best=[];for(let k=0;k<=5;k++){const y=a[1]+(b[1]-a[1])*k/5;if(canTouch(M,a[0],y,fold)){run.push(y);if(run.length>best.length)best=run.slice()}else run=[]}
   if(best.length>3)out.push([[a[0],best[0]],[a[0],best[best.length-1]],fold])
  }
  if(out.length===2)return out
  all=all.concat(out)
 }
 const seen=[];return all.filter(r=>!seen.includes(r[0][0])&&seen.push(r[0][0]))                 // one row with the ankle folded each way, if that is what it takes
}
/** How much of an itch's strokes can be done from a standing place (0 to 1), and whether there is room to be moved about ("up a bit"). */
function reachFrom(M,told){
 const r=rowsFrom(M,told).reduce((s,[a,b])=>s+b[1]-a[1],0)/strokesFor(told).reduce((s,[a,b])=>s+b[1]-a[1],0);if(r<.6)return [r,0]
 let m=0;for(const [dx,dy] of [[0,45],[0,-45],[24,0],[-24,0]]){const p=allowedSpot(told[0]+dx,told[1]+dy,sideOf(told[0]));if(canTouch(M,...p,-1)||canTouch(M,...p,1))m++}
 return [r,m/4]
}
/** Where on the lane it turns before stepping in to a standing place, and whether the straight step from there is clear of the person. */
const gate=(side,pose)=>{const g=beside(side,LANE,Math.min(LANETOP,inP(pose)[1]));return [g[0],g[1],pose[2]]}
const wayIn=(side,pose)=>{const g=gate(side,pose);for(const u of [0,.35,.7])if(roomFor([g[0]+(pose[0]-g[0])*u,g[1]+(pose[1]-g[1])*u,pose[2]])<18)return false;return true}
/** Finds the best place to stand for an itch. A generator: it thinks a little at a time. */
function* findStance(s,others){
 const side=sideOf(s.told[0]),found=[]
 let tried=0
 for(const a of [0,15,-15,30,-30,45,-45])for(const d of [235,250,265,280,295])for(let dy=-150;dy<=125;dy+=25){
  const pose=beside(side,Math.abs(s.told[0])*body.s+d,s.told[1]+dy/body.s,a);if(++tried%3===0)yield
  if(!homes.every(h=>onBed(...toWorld(pose,h),20))||roomFor(pose)<18||!wayIn(side,pose))continue
  const M=baseFor(pose,LEAN);if(!armClear(M,Q_OPEN,false,false)||!armClear(M,Q_LIFT))continue
  const [r,more]=reachFrom(M,s.told);if(r<.75)continue
  let extra=0;if(r>.95)for(const o of others)if(reachFrom(M,o.told)[0]>.95)extra+=.25
  if(rowsFrom(M,s.told).length<2)continue
  const score=r+more*.6+extra-Math.abs(a)*.004-Math.abs(dy)*.0004
  found.push({pose,score,r})
 }
 // the best of them that the arm can also get to, from the floor to the tray and from the tray to the back
 found.sort((p,q)=>q.score-p.score)
 for(const c of found.slice(0,25)){
  const M=baseFor(c.pose,LEAN),row=rowsFrom(M,s.told)[0],hover=believed(...row[0],28),q=hover&&ikTip(M,hover.p,hover.n,row[2],true);yield
  if(q&&routeArm(M,Q_LIFT,q)&&routeArm(M,stand[0],Q_OPEN,false))return c
 }
 return null
}

// ---- moving about on the bed
const state={busy:false,time:0,what:'Charging',step:-1,side:1,up:false,trips:0,forced:0,strongest:0,stopAt:null,stopTook:null,follow:true,press:'light',said:'',words:null,bed:false,near:1e9,out:0,joints:0,bad:0,edge:0,none:0,log:[]}
const err={n:0,s2:0,max:0}
const say=t=>{if(state.said!==t){state.said=t;$('#task').textContent=t}}
const speak=(t,s=3)=>{state.words={t,left:s}}
const LANE=440,LANETOP=190                                  // it turns round no higher up than this: the arms are in the way
const toeLine=()=>Math.min(outP([205,TOES,0])[1],outP([-205,TOES,0])[1])
/** Room between the person's toes and the end of the mattress. */
const passage=()=>toeLine()+BL/2
const NEED=262                                             // the robot with its feet down is 25 cm across
const facing=side=>wrap(body.turn+(side>0?180:0))
const laneY=()=>inP(sim.pose)[1]
/** Walk along the side of the person the robot is on, to a height of the back y (figure's frame). */
function* along(y,face){
 const side=state.side,y0=laneY(),from=beside(side,LANE,clamp(y0,-900,LANETOP));yield* P3.walk([from[0],from[1],sim.pose[2]],60,14,8)
 if(Math.abs(y-y0)*body.s>260){const a=wrap(body.turn+(y>y0?90:-90)),to=beside(side,LANE,y);yield* P3.walk([from[0],from[1],a],60,14,6);yield* P3.walk([to[0],to[1],a],95,14,6)}
 const to=beside(side,LANE,y);yield* P3.walk([to[0],to[1],face??to[2]],60,8,4)
}
/** Round the person's feet to their other side. */
function* roundFeet(){
 const side=state.side,ty=toeLine(),mid=(ty-BL/2)/2,x=outP([0,TOES,0])[0],yT=ty+230
 const go=(X,Y,a,v=60,c=8)=>P3.walk([X,Y,a],v,c,3)
 state.what='Walking round';yield* along((yT-body.y)/body.s,facing(side))
 const a=side>0?180:0
 yield* go(x+side*LANE,yT,a);yield* go(x+side*LANE,mid,a,45,4);yield* go(x-side*LANE,mid,a,80,5);yield* go(x-side*LANE,yT,a,45)
 state.side=-side
}
const onLift=()=>sim.feet.every(f=>station.onPlatform(f[0],f[1],5))
function* getUp(){
 if(state.up&&!onLift())return
 stepTo(0);state.what='Riding up'
 if(!station.atTop()||station.sitting()){yield* station.ride('up',say);say('Standing up');yield* station.stand()}
 state.up=true;state.side=1;say('Stepping off onto the bed.');yield* P3.walk(station.pose.out,45,5,3)
}
function* goHome(){
 state.what='Going home';if(state.side<0)yield* roundFeet()
 say('Walking back to the lift.');const o=station.pose.out;yield* along(inP([body.x,o[1],0])[1],90);yield* P3.walk(o,80,8,4);yield* P3.walk(station.pose.on,45,4,2)
 yield* station.ride('down',say);state.up=false
}

// ---- the arm
/** Move through arm poses. */
function* sweep(list,rate=190){for(const q of list)yield* P3.arm(q,rate)}
function* takeRake(){
 state.what='Taking the scratcher';const from=sim.arm.q.slice(),w=routeArm(P3.robotBase(),from,Q_OPEN,false);if(!w)return false
 rake.way=[...w.slice(0,-1).reverse(),from];yield* sweep(w)                                      // remembered, to put the foot back down by the same way
 yield* P3.arm(Q_CRADLE,120);rake.held=true;yield* sleep(.12);yield* P3.arm(Q_LIFT,150);return true
}
function* stowRake(){
 rake.on=false;const M=P3.robotBase()
 if(rake.held){
  let w=routeArm(M,sim.arm.q,Q_LIFT)
  if(!w){                                                  // no clear way from here: straight up first, then try again
   const f=mul(M,frames(0,sim.arm.q)[2]),p=at(f,TIP)
   for(const up of [30,50,70,90,20]){const q=ikTip(M,add(p,[0,0,up]),[0,0,1],rake.fold,true),v=q&&routeArm(M,q,Q_LIFT);if(v){w=[q,...v];break}}
  }
  if(!w){state.forced++;w=[Q_LIFT]}
  yield* sweep(w);yield* P3.arm(Q_CRADLE,120);rake.held=false;yield* P3.arm(Q_OPEN,120)
 }
}
/** Put the scratcher away, stand on four feet and step back to the lane, from wherever a routine was stopped. */
function* recover(){
 sim.order=[0,0,0]
 if(sim.arm){
  if(rake.held&&(rake.on||rake.depth>-25))yield* letGo()
  const had=rake.held;yield* stowRake();const w=had&&rake.way||routeArm(P3.robotBase(),sim.arm.q,sim.arm.from,false);if(w)yield* sweep(w,150);else state.forced++;yield* P3.plantLeg()
 }else if(sim.leanAim)yield* P3.lean(null)
 rake.held=false;rake.on=false
}
/** The arm's joints chase where they should be, a little late, as servos do. */
function chase(q){const a=sim.arm.q,k=1-Math.exp(-TICK/.03),m=420*TICK;sim.arm={...sim.arm,q:a.map((v,j)=>v+clamp((q[j]-v)*k,-m,m))}}
/** Hold the tips over a place on the back, off what the robot believes is the surface by rake.h. False where the arm cannot. */
function aimAt(M,x,y){const s=believed(x,y,rake.h),q=s&&ikTip(M,s.p,s.n,rake.fold,true);if(!q)return false;rake.q=q;chase(q);return true}
/** Off the skin at once, straight away from the surface. */
function* letGo(){
 const M=P3.robotBase(),l=rake.at||inP(at(mul(M,frames(0,sim.arm.q)[2]),TIP));rake.on=false
 const h0=rake.h;for(let t=0;t<.45;t+=TICK){rake.h=Math.min(h0+300*t,h0+45);if(!aimAt(M,l[0],l[1])){rake.h=h0;break}yield}
}
/** Feel for the back: come down slowly until something presses. */
function* touchDown(M,x,y){
 rake.h=28;rake.at=[x,y];rake.q=sim.arm.q.slice()
 for(let t=0;t<4;t+=TICK){if(!aimAt(M,x,y))return false;if(rake.Fm>.1){rake.on=true;rake.h0=rake.h+1;err.skip=.6;return true}if(t>.15)rake.h-=26*TICK;yield}
 return false
}
/** Draw the tips along the back from where they are to [x, y], keeping the press. Returns what ended it. */
function* drag(M,to,s){
 let [x,y]=rake.at;const told=s.told.join()
 while(true){
  const dx=to[0]-x,dy=to[1]-y,d=Math.hypot(dx,dy);if(d<1.5)return 'there'
  if(s.told.join()!==told)return 'moved'
  if(rake.Fm>LIMIT)return 'hard'
  const slow=Math.min(1,.35+d/22),k=Math.min(1,STROKE*slow*TICK/body.s/d);x+=dx*k;y+=dy*k;rake.at=[x,y]
  const deep=PRESS[state.press]/SOFT
  if(state.follow){rake.h-=clamp((PRESS[state.press]-rake.Fm)*75,-90,40)*TICK;rake.h0=rake.h+deep}
  else rake.h+=clamp(rake.h0-deep-rake.h,-40*TICK,40*TICK)                                   // not feeling: it stays at the depth that was right a moment ago
  if(!aimAt(M,x,y))return 'reach'
  yield
 }
}
/** What the person says after a few strokes, if it is not quite the spot. */
function hint(s){
 const dx=s.real[0]-s.told[0],dy=s.real[1]-s.told[1]
 return Math.abs(dx)>Math.abs(dy)?dx<0?['Left a bit',-1,0]:['Right a bit',1,0]:dy>0?['Up a bit',0,1]:['Down a bit',0,-1]
}
const NUDGE=20
function shift(s,dx,dy,own){
 const was=s.told
 const want=[s.told[0]+dx*NUDGE,s.told[1]+dy*NUDGE],got=allowedSpot(want[0],want[1],sideOf(s.told[0]))
 s.told=got;if(own){s.own=true;s.real=got.slice();rebase(s)}
 return Math.hypot(got[0]-was[0],got[1]-was[1])>NUDGE*.2
}
/** Scratch one itch from where the robot stands, rake in claw. 'done', 'away' (needs to stand elsewhere) or 'gave up'. */
function* scratch(s){
 const M=P3.robotBase();let hard=0
 for(let block=0;block<9;block++){
  const st=rowsFrom(M,s.told);if(st.length<2){if(rake.on)yield* letGo();return 'away'}
  state.what='Scratching';say(block?'Scratching where it was told.':'Feeling for the back, then scratching.')
  let end='there'
  for(const [a,b,fold] of st){
   if(rake.on&&fold!==rake.fold)yield* letGo()
   if(!rake.on){
    const over=believed(...a,28),q=over&&ikTip(M,over.p,over.n,fold,true),w=q&&routeArm(M,sim.arm.q,q);if(!w)return 'away'
    yield* sweep(w);rake.fold=fold;if(!(yield* touchDown(M,...a))){yield* letGo();return 'away'}
   }
   for(const p of [a,b,a,b,a]){end=yield* drag(M,p,s);if(end!=='there')break}
   if(end!=='there')break
  }
  if(end==='hard'){
   state.trips++;yield* letGo();say('Too hard: something moved. It let go at once, and waits a moment before trying again.');state.what='Let go';yield* sleep(1.6);if(++hard>3)return 'gave up';continue}
  if(end==='reach'){yield* letGo();return 'away'}
  if(end==='moved')continue
  s.tries++
  state.log.push([s.n,block,s.told.map(Math.round),s.real.map(Math.round),+relief(s).toFixed(2),st.map(q=>[Math.round(q[0][0]),Math.round(q[0][1]),Math.round(q[1][1]),q[2]]).join(';')])
  const r=relief(s),far=Math.hypot(s.real[0]-s.told[0],s.real[1]-s.told[1])
  if(r>=.8){speak('That’s the spot',2.6);{const [a,b]=st[1];for(const p of [b,a,b])if((yield* drag(M,p,s))!=='there')break};yield* letGo();return 'done'}
  if(far>5){const [t,dx,dy]=hint(s),step=far>26?1:.5;speak(t+(step<1?', just a little':''));say('It heard “'+t.toLowerCase()+'” and moves over.');if(!shift(s,dx*step,dy*step,false)){yield* letGo();return 'gave up'}}
 }
 yield* letGo();return 'gave up'
}
const STEPS=['Ride the lift up from the charger','Walk up beside the back','Stand on three feet and take the scratcher off its back','Feel for the back, scratch, listen for “left a bit”','Walk round the feet to the other side','Ride back down and charge']
function stepTo(n){state.step=n;document.querySelectorAll('#steps li').forEach((li,k)=>{li.className=k===n?'now':k<n?'done':''})}
const waiting=()=>spots.filter(s=>s.state==='waiting')
function* standUpTo(st){
 const g=gate(state.side,st.pose);yield* along(inP(g)[1],g[2]);yield* P3.walk(g,50,4,1);yield* P3.walk(st.pose,38,1.2,.5);state.gate=g
 yield* P3.freeLeg(0);yield* P3.lean(toBody(sim.pose,toWorld(st.pose,LEAN)));yield* sleep(.12)}
function* backOff(){yield* recover();yield* stepBack()}
/** Out the way it came in, before it turns. */
function* stepBack(){const g=state.gate;state.gate=null;if(g)yield* P3.walk(g,55,8,4)}
/** The whole job. It works through whatever is marked, and takes new marks as they come. */
function* job(){
 state.busy=true;state.time=0;Object.assign(err,{n:0,s2:0,max:0});state.strongest=0;state.trips=0;for(const s of spots)if(s.state!=='done')s.state='waiting'
 yield* recover();yield* stepBack();yield* getUp()
 let idle=0
 while(true){
  const list=waiting()
  if(!list.length){
   if(idle++)break
   if(spots.length){say('Anywhere else? Click the back within the next few seconds, or it goes home to charge.');state.what='Waiting';for(let t=0;t<6&&!waiting().length;t+=TICK)yield}
   continue
  }
  idle=0
  const y=laneY(),here=list.filter(s=>sideOf(s.told[0])===state.side),pick=(here.length?here:list).sort((a,b)=>Math.abs(a.told[1]-y)-Math.abs(b.told[1]-y))[0]
  if(!here.length){
   if(passage()<NEED){for(const s of list){s.state='missed';s.why='no way round'};state.none=1;say('There is only '+Math.round(passage()/10)+' cm of mattress past their feet, and the robot needs '+Math.ceil(NEED/10)+'. It will not climb over a person, so this side has to wait.');yield* sleep(4);continue}
   stepTo(4);say('The other itches are on the far side. It does not reach over the spine: it walks round their feet.');yield* roundFeet();continue
  }
  active=pick;pick.state='doing'
  stepTo(1);state.what='Walking up';say('Working out where to stand for itch '+pick.n+'.')
  const st=yield* findStance(pick,here.filter(s=>s!==pick))
  if(!st){pick.state='missed';pick.why='out of reach';active=null;say('It found nowhere to stand that reaches itch '+pick.n+'.');yield* sleep(2);continue}
  say('Walking up beside the back.');yield* standUpTo(st)
  stepTo(2);say('Standing on three feet and taking the scratcher from its cradle.');if(!(yield* takeRake())){pick.moves=(pick.moves||0)+1;pick.state=pick.moves>3?'missed':'waiting';pick.why='out of reach';active=null;yield* backOff();continue}
  stepTo(3)
  // this itch, and any other that can be done from the same place
  let s=pick
  while(s){
   active=s;s.state='doing';const end=yield* scratch(s)
   if(end==='away'){s.moves=(s.moves||0)+1;s.state=s.moves>3?'missed':'waiting';if(s.moves>3)s.why='out of reach';else say('That is out of reach from here. Moving over.');break}
   s.state=end==='done'?'done':'missed';if(end!=='done')s.why='could not find it';else speak('Ahh, thank you',2.4)
   const M=P3.robotBase();s=waiting().filter(o=>sideOf(o.told[0])===state.side&&reachFrom(M,o.told)[0]>.95).sort((a,b)=>b.told[1]-a.told[1])[0]
  }
  active=null;state.what='Putting it away';yield* backOff()
 }
 stepTo(5);yield* goHome();stepTo(6)
 const d=spots.filter(s=>s.state==='done').length;state.busy=false;state.what='Charging'
 say(!spots.length?'Nothing was marked. Click the back where it itches, then press Scratch my back.':d===spots.length?'Done: '+d+(d===1?' itch':' itches')+' in '+clock(state.time)+'. The press was off its aim by '+rms().toFixed(1)+' mm on average.':d+' of '+spots.length+' itches done in '+clock(state.time)+'. '+spots.filter(s=>s.state!=='done').map(s=>'Itch '+s.n+': '+(s.why||'not done')).join('; ')+'.')
}
/** Stop: off the skin first, then the scratcher away and four feet down. */
function* halt(){
 state.stopAt=rake.depth>0?state.now:null;state.stopTook=null;state.busy=false;state.what='Stopping';station.target=station.z;if(active){active.state='waiting';active=null}
 say('Stopped.');yield* recover();stepTo(-1);state.what='Stopped'
 say('Stopped'+(state.stopTook!==null?', and off the skin in '+state.stopTook.toFixed(2)+' s':'')+'. The scratcher is put away and all four feet are down. Press Scratch my back to go on.')
}
const rms=()=>err.n?Math.sqrt(err.s2/err.n):0
const clock=t=>Math.floor(t/60)+':'+String(Math.floor(t%60)).padStart(2,'0')
/** The strongest press before a front foot would lift off the bed: the robot's weight against the lever of the arm. */
const tipping=reach=>MASS*9.81*(113+LEAN[0])/(113+reach)

// ---- a new person lies down
function lieDown(given){
 if(given!==undefined)seed=given
 P3.run(null);sim.arm=null;rake.held=rake.on=false;rake.Fm=rake.F=0;active=null
 body.s=between(.9,1.06);body.turn=between(-5,5);body.x=between(-70,50);body.y=BL/2-between(35,75)-CROWN*body.s
 body.rate=between(12,17)/60;body.amp=between(5,9);body.t=rnd()*4;body.jolt=-1
 body.err=[between(-5,5),between(-.02,.02),between(-.01,.01)]
 wear(Math.floor(rnd()*4));rnd();rnd();rnd()
 for(const c of grid){c.pass=0;c.seen=-9}
 spots=[];count=0;const n=2+Math.floor(rnd()*3)
 for(let k=0,tries=0;k<n&&tries<60;tries++){
  const side=rnd()<.5?-1:1,real=allowedSpot(side*between(40,120),between(40,410),side);if(spots.some(s=>Math.hypot(s.real[0]-real[0],s.real[1]-real[1])<75))continue
  const a=rnd()*6.283,r=Math.sqrt(rnd())*48,told=allowedSpot(real[0]+Math.cos(a)*r,real[1]+Math.sin(a)*r,side);addSpot(told,real,false);k++
 }
 Object.assign(state,{busy:false,time:0,what:'Charging',up:false,side:1,trips:0,strongest:0,stopTook:null,words:null,none:0,gate:null});Object.assign(err,{n:0,s2:0,max:0})
 place3d();station.seat();stepTo(-1)
 say(spots.length+' itches are marked. The rings are where the robot was told; the red patches are where it really itches. Press Scratch my back, or click the back to mark more.')
}

// ---- every tick
state.now=0
function breathe(dt){
 body.t+=dt;const u=(body.t*body.rate)%1,b=u<.42?(1-Math.cos(Math.PI*u/.42))/2:(1+Math.cos(Math.PI*(u-.42)/.58))/2
 let j=0;if(body.jolt>=0){body.jolt+=dt;if(body.jolt>.55)body.jolt=-1;else j=15*Math.pow(Math.sin(Math.PI*body.jolt/.55),2)}
 body.lift=body.amp*b+j
}
let odd=0,quiet=0
app.tick=dt=>{
 state.now+=dt;if(state.busy)state.time+=dt
 breathe(dt);station.step(dt,sim.feet.map(f=>[f[0],f[1]]),P3.still())
 if(state.words&&(state.words.left-=dt)<=0)state.words=null
 // what the tips feel
 if(rake.held&&sim.arm){
  const m=mul(P3.robotBase(),frames(0,sim.arm.q)[2]),w=at(m,TIP),d=-gapTo(w),l=inP(w),below=d>-20&&heightAt(l[0],l[1])
  // five soft tips side by side: each bends by how far it would be inside the skin, so a slanted hand presses with some more than others
  const row=rotM(m,ROW),slant=below?dotp(row,turnP(below.n)):0,deep=FINGERS.map(f=>Math.max(0,d-f*slant))
  rake.depth=d;rake.F=d>-20?deep.reduce((s,v)=>s+v,0)*SOFT/5:0
  if(++quiet%6===0)rake.noise=(rnd()+rnd()+rnd()-1.5)*.06
  rake.Fm+=(Math.max(0,rake.F+(d>0?rake.noise:0))-rake.Fm)*(1-Math.exp(-dt/.03))
  if(rake.F>state.strongest)state.strongest=rake.F
  if(rake.F>.08){
   const t=turnBack(row),k=Math.hypot(t[0],t[1])||1
   FINGERS.forEach((f,i)=>{
    if(deep[i]<.8)return
    const x=l[0]+t[0]*f/body.s,y=l[1]+t[1]*f/body.s
    for(let a=-1;a<=1;a++)for(let b=-1;b<=1;b++){
     const c=cellAt(Math.round(x/STEP)+a,Math.round((y-GY0)/STEP)+b);if(!c||c.kind==='off')continue
     const ex=c.x-x,ey=c.y-y;if(Math.abs(ex*t[0]+ey*t[1])/k>4.4||Math.abs(-ex*t[1]+ey*t[0])/k>5)continue
     if(c.kind==='no'){state.bad++;if(state.log.length<400)state.log.push(['bad',c.x,c.y,Math.round(x*10)/10,Math.round(y),Math.round(l[0]*10)/10,rake.at&&rake.at.map(Math.round)]);continue}
     if(state.now-c.seen>.2)c.pass++;c.seen=state.now
    }
   })
  }
  if(rake.on){if(err.skip>0)err.skip-=dt;else{const e=(rake.F-PRESS[state.press])/SOFT;err.n++;err.s2+=e*e;err.max=Math.max(err.max,Math.abs(e))}}
  if(state.stopAt!==null&&d<=0){state.stopTook=state.now-state.stopAt;state.stopAt=null}
 }else{rake.depth=-99;rake.F=rake.Fm=0;state.stopAt=null}
 if(audit.on&&++odd%8===0)audit.run()
}
const turnBack=v=>{const [c,s]=cs();return [c*v[0]+s*v[1],-s*v[0]+c*v[1]]}
// checks for the tests: nearest any part of the robot but the tips came to the person, feet off the bed, joints out of limits
const audit={on:false,near:1e9,off:0,joints:0,rod:1e9,run(){
 const M=P3.robotBase();for(const p of legs.flatMap((_,i)=>{const f=frames(i,sim.q[i]);return legParts[i].flatMap(([id,,g])=>cpu[id].hull.filter((_,k)=>k%8===0).map(p=>at(f[g],p)))})){const g=gapTo(at(M,p));if(g<audit.near){audit.near=g;audit.where=[state.what,Math.round(state.time),...sim.pose.map(Math.round)]}}
 if(rake.held&&sim.arm){const m=mul(M,frames(0,sim.arm.q)[2]);for(const p of LINE)audit.rod=Math.min(audit.rod,gapTo(at(m,p)))}
 if(state.up)sim.feet.forEach((f,i)=>{if(!(sim.arm&&sim.arm.leg===i)&&!onBed(f[0],f[1],8)&&station.ground(f[0],f[1])===null)audit.off++})
 if(sim.q.some((q,i)=>!allowed(i,q))||sim.bad.some(b=>b))audit.joints++
}}
bot.ground=(x,y)=>{const g=station.ground(x,y);return g!==null?g:onBed(x,y,-20)?BH:0}

// ---- drawing
const KIT='#ff6a00',DARK='#2b2f33',INK={itch:'#d9604a',no:'#b9a88f',s1:'#a4d3b6',s2:'#62b88b',s3:'#2f8f63'}
let skinMap={},pillow=[]
const Q=DECOR,QB=DECOR_BED,WX=-1950,EX=2260,YW=BL/2+70,YS=-1950
function room(){
 // ---- a quiet bedroom in the morning: oak floor in a fishbone pattern, sage walls over white panelling
 Q.planks({x0:WX,y0:YS,x1:EX,y1:YW,color:'#c39a6b',w:92,l:552,pattern:'herringbone'})
 const wall={color:'#b7c3b4',panel:900,panelColor:'#efece2'},WIN=[-230,1250,1150],DOOR=-1100
 Q.wall({...wall,from:[EX,YW],to:[WX,YW]});Q.wall({...wall,from:[WX,YW],to:[WX,YS],openings:[]});Q.wall({...wall,from:[EX,YS],to:[EX,YW]})
 const west=e=>e[0]<WX+10,north=e=>e[1]>YW-10,east=e=>e[0]>EX-10
 Q.window({at:[WX+6,WIN[0],960],turn:90,w:WIN[1],h:WIN[2],curtains:'#e9dfcb',rod:'#c9a259',view:'garden',drop:-930,hide:west,seed:4})
 Q.door({at:[EX-6,DOOR,0],turn:-90,color:'#f1ede3',hide:east})
 // the bed
 QB.base({lo:[-BW/2-12,-BL/2-12,88],hi:[BW/2+12,BL/2+12,270],style:'upholstered',color:'#a99b88',legs:'#5a3f2b'})
 QB.mattress({lo:[-BW/2,-BL/2,262],hi:[BW/2,BL/2,BH],color:'#efe9dc',r:30})
 {const y=-BL/2;Q.piece({},to=>{const f=(o,v0,v1,n)=>Q.sheet(70,n,(u,v)=>{const s=v0+(v1-v0)*v,x=(u-.5)*(BW+16),w=2.2*Math.sin(x*.013+s*.01)+1.6*Math.sin(x*.031+1),d=s<95?[y+95-s,BH+11+o+w*.5]:s<125?[y-11*Math.sin((s-95)/30*Math.PI/2)-o,BH+11-13*(1-Math.cos((s-95)/30*Math.PI/2))+o]:[y-13-o-(2.5+w)*Math.min(1,(s-125)/60)-3*Math.sin(x*.022)*(s-125)/180,BH-2-(s-125)];return [x,d[0],d[1]]});to({color:'#7f9a94',mat:'knit'},f(0,0,330,22),f(-6,0,330,8));to({color:'#e9dfcb',mat:'knit'},f(1.6,232,246,1),f(1.6,256,262,1),f(1.6,272,286,1))})}
 QB.headboard({at:[0,BL/2+62,0],w:BW+110,h:1120,t:60,style:'channels',color:'#8f7f6d',mat:'velvet',n:13})
 for(const [x,a,c,t] of [[-545,4,'#dfe6e6','#7f9a94'],[548,-5,'#dfe6e6','#7f9a94']])for(const [m,g] of QB.pillowParts(225,150,62,{color:c,trim:t,seed:x>0?4:9}))put(moved(g,mul(mul(move(x,BL/2-62,BH+146),turnZ(a)),turnX(66))),m)
 pillow=QB.putParts(QB.pillowParts(270,170,40,{color:'#f6f3ea',seed:6,dent:.5,trim:'#c9b38f'}))
 // night tables with what one needs at night
 for(const s of [-1,1]){const nx=s*(BW/2+(s<0?310:300)),y=850;Q.cabinet({at:[nx,y,0],w:430,d:380,h:530,rows:[['d'],['o']],legs:130,color:'#a67c55'})
  Q.tableLamp({at:[nx+s*70,y+60,530],h:430,on:false,color:s<0?'#7f9a94':'#7f9a94'})
  if(s<0){Q.bookStack({at:[nx+10,y-80,530],n:2,turn:14,seed:7,scale:.85,colors:['#a8553f','#e8e2d3']});QB.glassOfWater({at:[nx-130,y-40,530]});Q.basket({at:[nx,y,150],r:120,h:120,handles:false,fill:'#c9b7a0'})}
  else{QB.bellClock({at:[nx-90,y-70,530],r:40,color:'#c9a259',time:[8,20]});Q.candle({at:[nx+20,y-110,530],r:30,h:62,glass:'#d8cdbb'});Q.bookStack({at:[nx,y,150],n:3,seed:3,scale:.9})}}
 Q.picture({at:[-300,YW,1640],w:430,h:560,art:'leaf',colors:['#c9785a','#e0b765','#6f8f7a','#32455a'],frame:'#8a6a48',hide:north});Q.picture({at:[300,YW,1640],w:430,h:560,art:'hills',frame:'#8a6a48',hide:north})
 for(const s of [-1,1])QB.sconce({at:[s*(BW/2+190),YW,1500],on:false,hide:north})
 // along the window wall: a radiator, a dresser with a mirror, a tree in its pot, an armchair
 Q.radiator({at:[WX,WIN[0],0],turn:90,w:950,h:560,hide:west})
 Q.cabinet({at:[WX+240,-1380,0],turn:90,w:1050,d:430,h:800,rows:[['d','d'],['d'],['d']],color:'#b98a5c',legs:110,hide:west});Q.mirror({at:[WX,-1380,1420],turn:90,w:640,round:true,hide:west})
 Q.flowers({at:[WX+200,-1110,800],h:360,color:'#d8cdbb',hide:west});Q.tray({at:[WX+270,-1420,800],turn:84,w:300,d:190,hide:west});Q.candle({at:[WX+260,-1370,809],r:28,h:70,glass:'#9fb0a4',hide:west});Q.bookStack({at:[WX+240,-1700,800],turn:80,n:3,seed:8,scale:.9,hide:west})
 Q.plant({at:[WX+290,770,0],kind:'fig',h:1650,r:165,color:'#d8cfc0',potMat:'ceramic',seed:3})
 // by the door: a chair with a cardigan over its back, a wardrobe, a basket
 QB.wardrobe({at:[EX-300,330,0],turn:-90,w:1150,d:560,h:2050,color:'#efe9dc',hide:east})
 Q.chair({at:[EX-430,-1720,0],turn:-140,color:'#a67c55',pad:'#cfc3ad',hide:east})
 Q.rug({x0:-BW/2-430,y0:-BL/2-560,x1:BW/2+560,y1:260,style:'border',c:['#e4dbc6','#7f9a94','#b77f5e','#33475c'],t:7})
 for(const [m,g] of QB.pairParts({style:'slipper',color:'#b77f5e',l:255,w:95},[0,-58,4],[16,62,-7]))put(moved(g,mul(move(-BW/2-250,-330,7),turnZ(170))),m)
 Q.socket({at:[-BW/2-520,YW,320],hide:north});Q.socket({at:[EX,-480,1080],turn:-90,kind:'switch',hide:east})
 scene.centre=[-60,-200,300];scene.radius=2350;scene.sky='#e3ded2';scene.sun=norm([-.80,-.42,.80]);scene.sunlight=[1.12,1.03,.90];Q.sunbeam({u:60,z:1010,w:1500,h:1120,far:1700,k:.42})
 station.build()
}
// ---- the people who lie there. What the robot feels for is `figure` (play3d-person.js); the back that is drawn is laid exactly on that surface.
const PEOPLE=[{man:true,hairStyle:'short',hair:'#4a3226',skin:FIGURE.TONES.sand,shirt:'#c6d0d6',trousers:'#46566b',bottom:'jogger',socks:'#efe9dc'},
 {hairStyle:'bun',hair:'#6b4326',skin:FIGURE.TONES.fair,shirt:'#d8cdbf',trousers:'#5f7468',bottom:'pyjama',piping:'#cfdad2',socks:'#d9b65a'},
 {man:true,hairStyle:'curly',hair:'#1f1815',skin:FIGURE.TONES.brown,shirt:'#c9d3c6',trousers:'#5b5148',bottom:'jogger',socks:'#7f9a94'},
 {hairStyle:'bun',hair:'#c9c5bd',skin:FIGURE.TONES.olive,shirt:'#cfc7d6',trousers:'#5a5670',bottom:'pyjama',piping:'#d9d3e4',socks:'#efe9dc',age:.7}]
const LYING=(()=>{const a=norm([0,1,0]),side=s=>({to:[s*205,712,62],pole:[s,-.35,-.25],dir:norm([-s*.80,.60,-.05]),palm:[0,0,-1]}),foot=s=>({to:[s*112,-826,57],pole:[s*.2,0,-1],dir:norm([s*.90,-.36,-.20])})
 return {at:[0,0,108],up:a,lat:[-1,0,0],upC:norm([0,1,.02]),latC:[-1,0,0],upH:norm([0,1,-.02]),latH:norm([-.50,0,-.86]),asleep:true,sh:[[10,0,0],[-10,0,0]],hands:[side(-1),side(1)],feet:[foot(-1),foot(1)]}})()
const people=[]
const ramp=(a,b,x)=>{const t=clamp((x-a)/(b-a),0,1);return t*t*(3-2*t)}
/** Shows person k (made the first time it is needed), lying still; the breathing moves their points afterwards. */
function wear(k){
 for(const w of people)if(w)w.show(false)
 if(!people[k]){
  const who=people[k]=FIGURE.make({top:'tee',smile:.7,curl:.12,...PEOPLE[k]});who.build()
  who.fit=q=>{if(q.name==='trousers'){const p=q.p;for(let v=0;v<p.length;v+=3){const P=[p[v],p[v+1],p[v+2]],w=ramp(-130,-75,P[1]);if(w<=0)continue;const d=Math.min(-11,-8-figure.dist(P))*w;if(d<0){const n=figure.normal(P);p[v]+=n[0]*d;p[v+1]+=n[1]*d;p[v+2]+=n[2]*d}}return}
   if(q.name!=='shirt')return                    // the thin T-shirt on the back: on the surface the scratcher presses on, with folds of a millimetre
   const p=q.p;let any=false;for(let v=0;v<p.length;v+=3){const x=p[v],y=p[v+1],z=p[v+2],w=ramp(250,195,Math.abs(x))*ramp(-150,-45,y)*ramp(505,440,y)*ramp(12,60,z);if(w<=0)continue
    const P=[x,y,z],n=figure.normal(P),fold=.9+.8*Math.sin(x*.028+y*.05+Math.sin(y*.02)*2)*ramp(10,60,Math.abs(x)),d=(fold-figure.dist(P))*w;any=true;p[v]+=n[0]*d;p[v+1]+=n[1]*d;p[v+2]+=n[2]*d}
   if(any)q.n.set(P3.normals(p,q.i,true))}
  who.pose(LYING);who.fit=null
  who.moving=who.parts.filter(q=>q.name==='shirt').map(q=>{const o={mesh:q.obj.mesh,rest:q.p.slice(),now:q.p.slice(),w:new Float32Array(q.count)};for(let v=0;v<q.count;v++)o.w[v]=DEEP(o.rest[3*v],o.rest[3*v+1])*clamp(o.rest[3*v+2]/120,0,1);return o})
 }
 body.who=people[k];body.who.show(true);body.moving=body.who.moving
}
function kit(){
 for(const [k,c] of Object.entries(INK))skinMap[k]=put({p:[0,0,0,0,0,0,0,0,0],n:[0,0,1,0,0,1,0,0,1],i:[0,1,2]},{color:c,cast:false,shine:.01,dynamic:true})
 // the scratcher
 const curve=[],N=NECK,cr=(a,b,c,d,u)=>a.map((_,k)=>.5*(2*b[k]+(c[k]-a[k])*u+(2*a[k]-5*b[k]+4*c[k]-d[k])*u*u+(3*b[k]-a[k]-3*c[k]+d[k])*u*u*u));for(let k=0;k<N.length-1;k++)for(let j=0;j<5;j++)curve.push(cr(N[Math.max(0,k-1)],N[k],N[k+1],N[Math.min(N.length-1,k+2)],j/5));curve.push(N[N.length-1])
 const palm=[-1,-.5,0,.5,1].map(u=>add(N[N.length-1],mulS(ROW,u*15)))
 rake.parts.push(put(merge([tube(curve,3.6,12),cylinder([64,-12,5],[64,12,5],3.8,12),tube(palm,4.6,12),ring(curve[6],4.4,1.1,sub(curve[7],curve[5]),16),ring(curve[9],4.4,1.1,sub(curve[10],curve[8]),16)]),{color:KIT,mat:'gloss',rough:.3}))
 rake.tips=put(merge(FINGERS.map(f=>{const c=[];for(let k=0;k<=5;k++){const u=k/5;c.push([f,Math.sin(u*2.4)*2.5,-u*(BRISTLE-2.6)])}return tube(c,2.5,10)})),{color:'#ffe2b8',mat:'rubber'})
 const p1=at(rake.cradle,[58,0,5]),p2=at(rake.cradle,[125,0,7.5]),post=p=>[box([p[0]-3.5,p[1]-3.5,58],[p[0]+3.5,p[1]+3.5,p[2]-3.5]),box([p[0]-3.5,p[1]-8,p[2]-6],[p[0]+3.5,p[1]-5,p[2]+3]),box([p[0]-3.5,p[1]+5,p[2]-6],[p[0]+3.5,p[1]+8,p[2]+3]),box([p[0]-3.5,p[1]-8,p[2]-7],[p[0]+3.5,p[1]+8,p[2]-3.5])]
 rake.posts=[p1,p2].map(p=>p.map(Math.round));rake.fixed=put(merge([...[p1,p2].flatMap(post),box([Math.min(p1[0],p2[0])-4,Math.min(p1[1],p2[1],44),58],[Math.max(p1[0],p2[0])+4,Math.max(p1[1],p2[1])+4,61])]),{color:DARK,mat:'plastic'})
 scene.labels=[{text:'Lift and charger',p:()=>[station.toWorld(0,-170)[0],station.toWorld(0,-170)[1],station.z],dx:10,dy:60},{text:'No-go: spine',p:()=>shown3(0,190),dx:-230,dy:-90},{text:'No-go: neck and head',p:()=>outP([0,560,185]),dx:-250,dy:-50},
  {text:'Way round the feet',p:()=>[body.x,-BL/2+passage()/2,BH],dx:-190,dy:40},{text:'Scratcher, soft tips',p:()=>at(rakeFrame(),TIP),dx:40,dy:-90},{text:'Stops at the waist',p:()=>shown3(60,LOW),dx:50,dy:70},
  {text:'Itch: ring is where it was told',p:()=>{const s=spots.find(s=>s.state!=='done');return s?shown3(...s.told):null},dx:60,dy:-130}]
}
const shown3=(x,y)=>{const s=heightAt(x,y);if(!s)return null;const p=outP([x,y,s.z]);p[2]+=body.lift*DEEP(x,y);return p}
const rakeFrame=()=>mul(P3.robotBase(),rake.held&&sim.arm?frames(0,sim.arm.q)[2]:rake.cradle)
function place3d(){
 const [c,s]=cs(),k=body.s,M=[c*k,s*k,0,0,-s*k,c*k,0,0,0,0,k,0,body.x,body.y,BH,1];body.model=M
 if(body.who)body.who.place(M)
 for(const o of Object.values(skinMap))o.model=M
 const h=outP([0,715,0]);for(const o of pillow)o.model=mul(move(h[0],h[1],BH+27),turnZ(body.turn))
}
const cellInk=c=>c.kind==='no'?'no':c.itch?(c.pass>=5?'s3':c.pass>=2?'s2':'itch'):c.pass>=5?'s3':c.pass>=2?'s2':c.pass>=1?'s1':null
function drawBack(){
 const b=body.lift/body.s;for(const o of body.moving){for(let k=0;k<o.w.length;k++)o.now[3*k+2]=o.rest[3*k+2]+o.w[k]*b;refresh(o.mesh,{p:o.now})}
 for(const c of grid)c.itch=false;for(const s of spots)if(s.state!=='done')for(const c of itchCells(s))c.itch=(c.pass-(s.base.get(c)||0))<2
 const P={},N={},I={};for(const k in INK){P[k]=[];N[k]=[];I[k]=[]}
 const h=STEP/2
 for(const c of grid){
  if(c.kind==='off')continue;const k=c.itch?'itch':cellInk(c);if(!k)continue
  if(k==='no'&&((c.ix+c.iy)&3)>1)continue
  const p=P[k],n=N[k],o=p.length/3,z=c.z+b*DEEP(c.x,c.y)+2.2,sx=-c.n[0]/c.n[2],sy=-c.n[1]/c.n[2]
  for(const [u,v] of [[-h,-h],[h,-h],[h,h],[-h,h]]){p.push(c.x+u,c.y+v,z+sx*u+sy*v);n.push(...c.n)}
  I[k].push(o,o+1,o+2,o,o+2,o+3)
 }
 for(const k in INK){const m=skinMap[k];m.visible=I[k].length>0;if(m.visible)refresh(m.mesh,{p:P[k],n:N[k],i:I[k]})}
}
function drawRake(){
 const m=rakeFrame(),flex=clamp(rake.depth,0,BRISTLE-9),k=(BRISTLE-flex)/BRISTLE,w=NECK[NECK.length-1]
 for(const o of rake.parts)o.model=m;rake.fixed.model=P3.robotBase()
 rake.tips.model=mul(m,mul([...ROW,0,0,1,0,0,...mulS(HOOKDIR,-1),0,...w,1],[1,0,0,0,0,1,0,0,0,0,k,0,0,0,0,1]))      // the bristles bend shorter as they are pressed
}
app.overlay=fg=>{
 for(const s of spots){
  if(s.state==='done')continue
  const pts=[];for(let a=0;a<24;a++){const x=s.told[0]+Math.cos(a/12*Math.PI)*25,y=s.told[1]+Math.sin(a/12*Math.PI)*25,p=shown3(x,y),q=p&&P3.project([p[0],p[1],p[2]+3]);if(q)pts.push(q)}
  if(pts.length<20)continue
  const line=(w,c)=>{fg.lineWidth=w;fg.strokeStyle=c;fg.beginPath();pts.forEach((p,k)=>k?fg.lineTo(p[0],p[1]):fg.moveTo(p[0],p[1]));fg.closePath();fg.stroke()}
  line(5,'#10261c');line(2.4,s===active?'#9ad3b4':s.state==='missed'?'#e7a08f':'#ffffff')
  const top=pts.reduce((a,p)=>p[1]<a[1]?p:a);fg.font='600 13px system-ui';fg.textAlign='center';fg.textBaseline='middle';fg.fillStyle='#10261c';fg.beginPath();fg.arc(top[0],top[1]-11,10,0,7);fg.fill();fg.fillStyle='#fff';fg.fillText(s.n,top[0],top[1]-10.5);fg.textAlign='start'
 }
 if(state.words){
  const p=P3.project(outP([0,730,190]));if(!p)return
  fg.font='600 16px system-ui';const w=fg.measureText(state.words.t).width+26,x=clamp(p[0]+20,8,stage.clientWidth-w-8),y=clamp(p[1]-74,8,stage.clientHeight-50)
  fg.fillStyle='#ffffff';fg.strokeStyle='#10261c';fg.lineWidth=1.6;if(p[1]>y+50&&p[0]>0&&p[0]<stage.clientWidth){fg.beginPath();fg.moveTo(x+20,y+30);fg.lineTo(clamp(p[0]+4,x-30,x+w+30),p[1]-14);fg.lineTo(x+38,y+30);fg.fill();fg.stroke()}fg.beginPath();fg.roundRect(x,y,w,34,14);fg.fill();fg.stroke();fg.fillRect(x+21.5,y+30,15,3.2);fg.fillStyle='#10261c';fg.textBaseline='middle';fg.fillText(state.words.t,x+13,y+18)
 }
}
// the map in the side panel: the back from above, head at the top
const chartBox={w:300,h:372},toMap=(x,y)=>[chartBox.w/2+x*.88,chartBox.h-12-(y-GY0+14)*.72]
function drawMap(){
 const cv=$('#map'),d=Math.min(devicePixelRatio||1,2);if(cv.height!==Math.round(chartBox.h*d)){cv.width=Math.round(chartBox.w*d);cv.height=Math.round(chartBox.h*d)}
 const g=cv.getContext('2d'),a=STEP*.88+.5,b=STEP*.72+.5;g.setTransform(d,0,0,d,0,0);g.clearRect(0,0,chartBox.w,chartBox.h)
 for(const c of grid){if(c.z===null)continue;const [x,y]=toMap(c.x,c.y),k=c.kind==='off'?null:c.itch?'itch':cellInk(c);g.fillStyle=k==='no'?'#5d5343':k?INK[k]:c.kind==='ok'?'#35463e':'#1f2a25';g.fillRect(x-a/2,y-b/2,a,b)}
 g.font='600 12px system-ui';g.textAlign='center';g.textBaseline='middle';g.fillStyle='#d8cfbd';g.fillText('neck: no-go',...toMap(0,HIGH+14));g.save();g.translate(...toMap(0,200));g.rotate(-Math.PI/2);g.fillText('spine: no-go',0,1);g.restore()
 for(const s of spots){if(s.state==='done')continue;const [x,y]=toMap(...s.told);g.lineWidth=2;g.strokeStyle=s===active?'#9ad3b4':'#fff';g.beginPath();g.ellipse(x,y,22,18,0,0,7);g.stroke();g.fillStyle='#fff';g.fillText(s.n,x,y-26)}
 if(rake.held&&rake.depth>-60&&sim.arm){const l=inP(at(rakeFrame(),TIP)),[x,y]=toMap(l[0],l[1]);g.fillStyle=rake.depth>0?'#ffb45e':'#8fa39b';g.beginPath();g.arc(x,y,5,0,7);g.fill();g.strokeStyle='#10261c';g.lineWidth=1.5;g.stroke()}
}

// ---- the page
const seen={follow:false,shown:0}
const VIEWS={Room:{az:-52,el:27,dist:4300,at:[60,-60,430]},'The back':{az:-62,el:36,dist:1500,at:null},'From above':{az:-90,el:88,dist:4300,at:[60,0,430]},'Low, from the side':{az:-28,el:9,dist:1500,at:null}}
function showView(n){const v=VIEWS[n],c=outP([0,210,120]);Object.assign(view,v,{at:v.at?v.at.slice():c});seen.follow=false;pressed()}
function pressed(){
 $('#pause').textContent=app.paused?'Play':'Pause';$('#follow').setAttribute('aria-pressed',seen.follow);$('#labels').setAttribute('aria-pressed',scene.showLabels)
 document.querySelectorAll('#speeds button').forEach(b=>b.setAttribute('aria-pressed',b.textContent==='×'+app.speed))
 document.querySelectorAll('#colors button').forEach((b,k)=>b.setAttribute('aria-pressed',k===P3.finish))
 $('#light').setAttribute('aria-pressed',state.press==='light');$('#firm').setAttribute('aria-pressed',state.press==='firm');$('#feel').setAttribute('aria-pressed',state.follow)
}
/** Where a line of sight first meets the body, in the figure's frame, or null. */
function hitBody(r){let t=300;for(let k=0;k<260;k++){const p=add(r.from,mulS(r.dir,t)),d=gapTo(p);if(d<1.2)return inP(p);t+=Math.max(1,d*.85);if(t>9000||p[2]<BH-200)return null}return null}
const cellFor=l=>cellAt(Math.round(l[0]/STEP),Math.round((l[1]-GY0)/STEP))
let marking=null
function markAt(l){
 const p=allowedSpot(l[0],l[1],sideOf(l[0]))
 if(!marking){if(waiting().length>=8)return;marking=addSpot(p,p,true)}else{marking.told=p.slice();marking.real=p.slice();rebase(marking)}
}
function refuse(c){say(!c||c.kind==='off'?'That is outside the part of the back it may scratch.':c.y>HIGH?'Not there: it keeps off the neck and the head.':'Not there: it keeps off the spine. Mark a place to the left or right of it.')}
app.onGrab=(r,e)=>{if(e.button||e.shiftKey)return false;const l=hitBody(r),c=l&&cellFor(l);if(!c||c.kind!=='ok')return false;marking=null;markAt(l);return true}
app.onDrag=r=>{const l=hitBody(r);if(marking&&l&&sideOf(l[0])===sideOf(marking.told[0]))markAt(l)}
app.onDrop=()=>{if(marking&&!state.busy)say('Marked. Press Scratch my back, or mark more places.');marking=null}
function nudge(dx,dy){
 const s=active||waiting().slice(-1)[0];if(!s){say('Nothing to move: click the back to mark an itch first.');return}
 const all=shift(s,dx,dy,true),t=dx<0?'Left a bit':dx>0?'Right a bit':dy>0?'Up a bit':'Down a bit';speak(t,1.8);say(all?t+': itch '+s.n+' moved over.':'That is as far as it goes: next is the spine, the neck, the waist or the side.')
}
function begin(){if(state.busy)return;if(app.paused)app.paused=false;if(!seen.follow&&!state.up){seen.follow=true;view.dist=Math.min(view.dist,1900)}pressed();P3.run(job)}
function page(){
 P3.buttons('#views',Object.keys(VIEWS),showView)
 P3.buttons('#speeds',['×1','×2','×4'],n=>{app.speed=+n.slice(1);pressed()});P3.buttons('#colors',['Clay','Sage','Graphite'],n=>{P3.finish=['Clay','Sage','Graphite'].indexOf(n);pressed()})
 $('#steps').innerHTML=STEPS.map(s=>'<li>'+s+'</li>').join('')
 $('#pause').onclick=()=>{app.paused=!app.paused;pressed()};$('#follow').onclick=()=>{seen.follow=!seen.follow;if(seen.follow)view.dist=Math.min(view.dist,1500);pressed()}
 $('#labels').onclick=()=>{scene.showLabels=!scene.showLabels;pressed()};$('#plus').onclick=()=>P3.zoom(1/1.2);$('#minus').onclick=()=>P3.zoom(1.2)
 $('#go').onclick=begin;$('#stop').onclick=()=>{if(state.what!=='Charging')P3.run(halt)};$('#again').onclick=()=>{lieDown();pressed()}
 $('#up').onclick=()=>nudge(0,1);$('#down').onclick=()=>nudge(0,-1);$('#left').onclick=()=>nudge(-1,0);$('#right').onclick=()=>nudge(1,0)
 for(const k of ['light','firm'])$('#'+k).onclick=()=>{state.press=k;pressed()}
 $('#feel').onclick=()=>{state.follow=!state.follow;say(state.follow?'It holds the press by feel again.':'It no longer feels the press: it only goes by what it was told about the back, so breathing changes how hard it scratches.');pressed()}
 $('#jolt').onclick=()=>{if(body.jolt<0)body.jolt=0}
 $('#map').onclick=e=>{const b=$('#map').getBoundingClientRect(),mx=(e.clientX-b.left)/b.width*chartBox.w,my=(e.clientY-b.top)/b.height*chartBox.h,l=[(mx-chartBox.w/2)/.88,(chartBox.h-12-my)/.72+GY0-14],c=cellFor(l);if(!c||c.kind!=='ok'){refuse(c);return}marking=null;markAt(l);app.onDrop()}
 // a click, not a drag, on a no-go place says why nothing happened
 let down=null;stage.addEventListener('pointerdown',e=>{down=[e.clientX,e.clientY]});stage.addEventListener('pointerup',e=>{if(!down||Math.hypot(e.clientX-down[0],e.clientY-down[1])>5)return;const b=stage.getBoundingClientRect(),l=hitBody(P3.ray(e.clientX-b.left,e.clientY-b.top)),c=l&&cellFor(l);if(l&&(!c||c.kind!=='ok')&&l[1]>-60&&l[2]>90)refuse(c&&c.kind==='no'?c:l[1]>HIGH&&Math.abs(l[0])<100?{kind:'no',y:l[1]}:null)})
}
app.frame=dt=>{
 station.frame();drawBack();drawRake()
 if(seen.follow){const e=1-Math.exp(-dt/.4),b=bodyPose(),to=[b[0],b[1],bot.z+90],up=state.up&&!onLift(),a=up?(state.side>0?-48:-132):-82;if(!up)view.el+=(17-view.el)*e;else if(view.el<27)view.el+=(27-view.el)*(1-Math.exp(-dt/1.6));view.at=view.at.map((v,k)=>v+(to[k]-v)*e);view.az+=wrap(a-view.az)*(1-Math.exp(-dt/1.6))}
 if(performance.now()-seen.shown>150){
  seen.shown=performance.now();drawMap()
  const d=rake.depth,done=spots.filter(s=>s.state==='done').length
  P3.stats([['Itches done',done+' of '+spots.length],['Press now',rake.on?rake.F.toFixed(1)+' N, aim '+PRESS[state.press]+' N':'none'],['Tips',d>0?'bent '+d.toFixed(1)+' mm':d>-60?(-d).toFixed(0)+' mm off':'put away'],['Off its aim, average',err.n?rms().toFixed(1)+' mm':'–'],['Hardest press',state.strongest?state.strongest.toFixed(1)+' N':'–'],['Back has risen',body.lift.toFixed(1)+' mm'],['Time',clock(state.time)],['Now',state.what]])
 }
}
room();kit();page();app.speed=2;lieDown();showView('Room');view.min=350;view.max=8000;P3.start()
return {body,state,audit,err,rake,grid,job,halt,begin,lieDown,nudge,addSpot,allowedSpot,passage,rms,tipping,figure,outP,inP,gapTo,roomFor,beside,baseFor,reachFrom,ikTip,believed,routeArm,findStance,strokesFor,rowsFrom,canTouch,LEAN,TIP,armClear,tool:(x,z)=>{TIP[0]=x;TIP[2]=z;NECK=neckOf(TIP);LINE=lineOf(NECK)},Q_LIFT,Q_OPEN,station,look:showView,hitBody,
 get spots(){return spots},get active(){return active},markAt,
 report:()=>({busy:state.busy,what:state.what,t:Math.round(state.time),spots:spots.map(s=>s.state+(s.why?':'+s.why:'')+'/'+s.tries).join(' '),rms:+rms().toFixed(2),worst:+err.max.toFixed(1),top:+state.strongest.toFixed(2),trips:state.trips,forced:state.forced,bad:state.bad,near:+audit.near.toFixed(1),where:audit.where,rod:+audit.rod.toFixed(1),off:audit.off,joints:audit.joints,pass:Math.round(passage()),s:+body.s.toFixed(2),said:state.said.slice(0,90)})}
})()
