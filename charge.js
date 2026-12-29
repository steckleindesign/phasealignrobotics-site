'use strict'
// "Keeps your things charged": a living room, four devices lying about, a charging station on the floor, a power bank, and a clock
// that runs fast while nothing moves. Loaded after play3d.js and play3d-person.js. mm, degrees, z up; the back wall is at +y.
// Worked out here, not drawn by hand: batteries, which thing to fetch first, where the robot can sit to reach it, the way there,
// the joints of every paw stroke, and whether the thing follows the paw or stays put (friction against friction).
const CHARGE=!gl?(P3.start(),null):(()=>{
const {box,roundBox,cushion,cylinder,ring,tube,merge,put,refresh,view,scene,bot,app,TICK,mix,wrap,add,sub,mulS,norm}=P3
let seed=1
const rnd=()=>{seed=seed+0x6D2B79F5|0;let t=Math.imul(seed^seed>>>15,1|seed);t=t+Math.imul(t^t>>>7,61|t)^t;return ((t^t>>>14)>>>0)/4294967296}
const between=(a,b)=>a+(b-a)*rnd(),chance=p=>rnd()<p

// ================= the room =================
const X0=-1750,X1=1850,Y0=-1550,Y1=880                     // where the robot may go
const COUCH={x0:-1350,x1:350,y0:80,y1:880,seat:440},RUG={x0:-1300,x1:300,y0:-1300,y1:-230,h:8},TABLE={x0:-900,x1:-150,y0:-980,y1:-580,z:400}
const legsOf=[[TABLE.x0+40,TABLE.y0+40],[TABLE.x1-40,TABLE.y0+40],[TABLE.x0+40,TABLE.y1-40],[TABLE.x1-40,TABLE.y1-40]]
const PLATE={x0:790,x1:1500,y0:640,y1:850,h:2},SEATED=540  // the station's floor plate, and where the robot's middle is when it sits in front of it
const BAYS={charge:{x:910,name:'charging place'},rest:{x:1145,name:'waiting place'},dock:{x:1380,name:'power bank’s place'}}
const HOME=[648,470,90],BASKET=[1690,740,120]
const solids=[[COUCH.x0-130,COUCH.y0,COUCH.x1+130,COUCH.y1],...legsOf.map(([x,y])=>[x-20,y-20,x+20,y+20]),[PLATE.x0,PLATE.y0,PLATE.x1,900],[-1700,560,-1530,900]]      // couch, table legs, station, lamp
const onRug=(x,y)=>x>RUG.x0&&x<RUG.x1&&y>RUG.y0&&y<RUG.y1
bot.ground=(x,y)=>onRug(x,y)?RUG.h:0

// ================= the things =================
// L x W x H: length, width, height (mm). kg. rate: % an hour while charging. drain: % an hour in use. coil: charges by lying on the plate. tells: reports its own level.
const kinds=[
 {id:'phone',name:'Phone',the:'the phone',L:150,W:72,H:9,kg:.2,rate:45,drain:[5,9],coil:true,tells:true,c:46},
 {id:'buds',name:'Earbud case',the:'the earbud case',L:62,W:48,H:22,kg:.05,rate:80,drain:[2,5],coil:true,tells:true,c:21},
 {id:'reader',name:'E-reader',the:'the e-reader',L:168,W:118,H:8,kg:.19,rate:35,drain:[.3,.8],coil:false,tells:true,c:58},
 {id:'pad',name:'Game controller',the:'the game controller',L:150,W:102,H:52,kg:.26,rate:30,drain:[4,8],coil:false,tells:false,c:50},
 {id:'bank',name:'Power bank',the:'the power bank',L:105,W:68,H:13,kg:.15,rate:22,drain:[0,0],coil:true,tells:true,c:36},
]
const things=kinds.map(k=>({...k,level:50,x:0,y:0,a:0,z:0,tilt:0,where:'floor',use:0,seen:null,skip:0,fails:0,rel:[0,0,0],mu:.3,fly:null})),by=Object.fromEntries(things.map(t=>[t.id,t]))
const FIT={w:78,h:23}                                      // what goes through the front of the drawer: its lip is 80 mm wide, the bar over its opening 24 mm up
const PAW={mu:.8,press:2.5,most:4},DRAWER_MU=.25,COIL=8    // rubber on the paw, how hard it presses first and at most (N), the drawer's floor, how far off the coil still charges (mm). All assumed.
const low=t=>t.id==='pad'?15:t.id==='reader'?18:50
const st={T:17.5,day:0,busy:false,what:'Resting',said:'',stage:-1,cargo:null,back:true,bank:false,skip:true,trips:0,strokes:0,slips:0,nudges:0,given:0,asks:0,forced:0,fails:[],idle:false,ended:'',time:0,person:true,client:null}
const hour=()=>((st.T%24)+24)%24,asleep=()=>hour()>=23||hour()<7,clock=()=>{const h=hour(),m=Math.floor(h*60+1e-6);return String(Math.floor(m/60)).padStart(2,'0')+':'+String(m%60).padStart(2,'0')}
/** What the robot has been told, or has seen, of a thing's battery. Null: it does not know. */
const known=t=>t.tells?t.level:t.seen
const levelAt=t=>t.where==='floor'?bot.ground(t.x,t.y):0

// ================= the person =================
const SEAT=[-420,470,COUCH.seat],who=makePerson({pose:'sitting',at:SEAT,turn:0,seat:COUCH.seat,shirt:'#b8654a',trousers:'#46566b',hair:'#241a15',cell:13})
const FEET=[SEAT[0],SEAT[1]-520]

// ================= paws: a front leg used to push or pull a thing along the floor =================
// The robot sits on its belly, its open drawer facing the thing. The end of a front claw presses on the thing's top and drags it.
const TOE=[68,0,-6],IN=95,AHEAD=179                              // which point of the claw presses; where the middle of a thing lies (ahead of the robot's middle) when it sits on the station; how far in its middle must be, at least, to rest on the lip (which ends at 98)
const toe=(i,x,y,z,bend)=>{const q=solve(i,[x,y,z],TOE,bend,10);return q&&allowed(i,q)&&P3.pitch(q)<-12?q:null}
function lineOK(i,s,d,z,bend){for(const w of [0,16])for(let k=0;k<=4;k++)if(!toe(i,s[0]+d[0]*k/4,s[1]+d[1]*k/4,z+w,bend))return false;return true}
/** The best stroke to move a thing (at r in the robot's frame) by d: which paw, where on its top, how far. */
function planStroke(t,r,d,z){
 const D0=Math.hypot(d[0],d[1])||1,c=Math.cos(r[2]*D),s=Math.sin(r[2]*D),Lx=t.L/2-9,Wy=Math.min(t.W/2-10,16);let best=null
 for(let u=-Lx;u<=Lx+.1;u+=Lx/5)for(const v of [0,-Wy/2,Wy/2,-Wy,Wy]){
  const p=[r[0]+c*u-s*v,r[1]+s*u+c*v];if(p[0]<99)continue
  for(const i of [0,1])for(const bend of [-1,1])for(const k of [1,.8,.6,.45,.3,.15]){
   if(best&&k*D0<best.gain-4)break
   const e=[d[0]*k,d[1]*k];if(p[0]+e[0]<99||!lineOK(i,p,e,z,bend))continue
   const side=Math.abs((p[0]-r[0])*d[1]-(p[1]-r[1])*d[0])/D0,score=k*D0-side*.5;if(!best||score>best.score)best={i,p,e,bend,score,gain:k*D0};break
  }
 }
 return best
}
/** How a thing lying on the floor follows a paw pressed on it at p that moves by v: pulled off its middle it also turns (friction as an ellipse of force and twist). */
function follow_(t,r,p,v){const x=p[0]-r[0],y=p[1]-r[1],c2=t.c*t.c,n=c2+x*x+y*y,vx=((c2+x*x)*v[0]+x*y*v[1])/n,vy=(x*y*v[0]+(c2+y*y)*v[1])/n;return [r[0]+vx,r[1]+vy,r[2]+(x*vy-y*vx)/c2/D]}
/** Keep a thing between the drawer's sides, its back wall, and the rails of the station's places. */
function walls(t,r,station){
 const off=wrap(r[2]*1)%180,lean=off>90?off-180:off<-90?off+180:off;let [x,y,a]=r
 for(let n=0;n<3;n++){
  const c=Math.cos(a*D),s=Math.sin(a*D),P=[[1,1],[1,-1],[-1,1],[-1,-1]].map(([u,v])=>[x+c*u*t.L/2-s*v*t.W/2,y+s*u*t.L/2+c*v*t.W/2]);let hit=0
  for(const p of P){const lim=p[0]<61?49:station&&p[0]>112?42:1e9,o=Math.abs(p[1])-lim;if(o>0){hit=Math.max(hit,o);y-=Math.sign(p[1])*o*.6;a-=lean*Math.min(.5,o*.05)}}
  const back=Math.min(...P.map(p=>p[0]));if(back<3.5)x+=3.5-back;if(!hit)break
 }
 return [x,y,a]
}
/** One stroke with a paw. Returns how far the thing really moved. */
function* stroke(t,S,z,press,station){
 const i=S.i,from=sim.arm.q,up=toe(i,S.p[0],S.p[1],z+16,S.bend),down=toe(i,S.p[0],S.p[1],z-.5,S.bend)||toe(i,S.p[0],S.p[1],z,S.bend),r0=t.rel.slice()
 yield* P3.armVia(up,230);yield* P3.arm(down,120);st.strokes++
 const len=Math.hypot(...S.e),n=Math.max(2,Math.ceil(len/1.5)),creep=1-between(.01,.12);let p=S.p.slice(),slipped=0
 for(let k=1;k<=n;k++){
  const q=toe(i,S.p[0]+S.e[0]*k/n,S.p[1]+S.e[1]*k/n,z-.5,S.bend);if(q)yield* P3.arm(q,400);else st.forced++
  const w=t.kg*9.81,share=clamp((98-(t.rel[0]-t.L/2))/t.L,0,1),mu=DRAWER_MU*share+t.mu*(1-share)             // part of it already lies on the drawer's lip
  if(PAW.mu*press<mu*(press+w)){slipped+=len/n;continue}                          // the floor holds it harder than the paw does
  const v=[S.e[0]/n*creep,S.e[1]/n*creep];p=[p[0]+v[0],p[1]+v[1]];t.rel=walls(t,follow_(t,t.rel,p,v),station)
 }
 const end=toe(i,S.p[0]+S.e[0],S.p[1]+S.e[1],z+16,S.bend);if(end)yield* P3.arm(end,200)
 st.slid=slipped>len*.5;if(st.slid)st.slips++;return Math.hypot(t.rel[0]-r0[0],t.rel[1]-r0[1])
}
function* pawDown(){if(sim.arm){yield* P3.armVia(sim.arm.from,190);sim.arm=null}}
/** Stroke after stroke until the thing's middle is at goal (robot's frame), or no stroke helps any more. */
function* shove(t,goal,tol,station,near){
 let press=PAW.press,leg=-1,bad=0
 for(let n=0;n<9;n++){
  const d=[goal[0]-t.rel[0],near?0:clamp(goal[1]-t.rel[1],-14,14)];if(Math.hypot(...d)<tol)return true
  const z=t.H+(station?PLATE.h:0)-.3,S=planStroke(t,t.rel,d,z);if(!S||S.gain<(near&&t.rel[0]<near?6:2.5))return !!near&&t.rel[0]<near
  if(leg!==S.i){yield* pawDown();sim.arm={leg:S.i,q:sim.q[S.i].slice(),from:sim.q[S.i].slice()};leg=S.i}
  const went=yield* stroke(t,S,z,press,station)
  if(went<S.gain*.3){if(press>=PAW.most&&++bad>1)return !!near&&t.rel[0]<near;press=PAW.most;if(st.slid)say('The paw slips on '+t.the+'. Pressing harder.')}
 }
 return Math.hypot(goal[0]-t.rel[0],near?0:goal[1]-t.rel[1])<tol||!!near&&t.rel[0]<near
}

// ================= getting about =================
const G=45,NX=Math.floor((X1-X0)/G)+1,NY=Math.floor((Y1-Y0)/G)+1,NA=16,M_={g:22,nx:0,ny:0};M_.nx=Math.ceil((X1-X0)/M_.g)+1;M_.ny=Math.ceil((Y1-Y0)/M_.g)+1;M_.free=new Float32Array(M_.nx*M_.ny)
const boxGap=(b,x,y)=>{const u=Math.max(b[0]-x,x-b[2]),v=Math.max(b[1]-y,y-b[3]);return u>0&&v>0?Math.hypot(u,v):Math.max(u,v)}
const thingGap=(t,x,y)=>{const c=Math.cos(t.a*D),s=Math.sin(t.a*D),dx=x-t.x,dy=y-t.y;return boxGap([-t.L/2,-t.W/2,t.L/2,t.W/2],c*dx+s*dy,-s*dx+c*dy)}
const lying=t=>t.where==='floor'
/** For every spot on the floor: how much room there is round it. without: a thing to leave out (the one it is going for). */
const fixed=new Float32Array(M_.nx*M_.ny)
for(let j=0;j<M_.ny;j++)for(let i=0;i<M_.nx;i++){const x=X0+i*M_.g,y=Y0+j*M_.g;let d=Math.min(x-X0,X1-x,y-Y0,Y1-y);for(const b of solids)d=Math.min(d,boxGap(b,x,y)-20);d=Math.min(d,Math.hypot(x-BASKET[0],y-BASKET[1])-BASKET[2]-12);fixed[j*M_.nx+i]=d}
const legsMap=new Float32Array(M_.nx*M_.ny).fill(1e3)
for(let j=0;j<M_.ny;j++)for(let i=0;i<M_.nx;i++){const x=X0+i*M_.g,y=Y0+j*M_.g;if(Math.hypot(x-FEET[0],y-FEET[1]-60)<520){let d=1e3;for(const z of [20,60,110])d=Math.min(d,who.dist([x,y,z])-45);legsMap[j*M_.nx+i]=d}}
function survey(without){
 const list=things.filter(t=>lying(t)&&t!==without),F=M_.free
 for(let j=0;j<M_.ny;j++)for(let i=0;i<M_.nx;i++){const k=j*M_.nx+i;let d=fixed[k];if(st.person)d=Math.min(d,legsMap[k]);if(d>0)for(const t of list)d=Math.min(d,thingGap(t,X0+i*M_.g,Y0+j*M_.g)-14);F[k]=d}
}
const room_=(x,y)=>{const u=(x-X0)/M_.g,v=(y-Y0)/M_.g;if(u<0||v<0||u>=M_.nx-1||v>=M_.ny-1)return -99;const i=Math.floor(u),j=Math.floor(v),a=u-i,b=v-j,F=M_.free,k=j*M_.nx+i;return (F[k]*(1-a)+F[k+1]*a)*(1-b)+(F[k+M_.nx]*(1-a)+F[k+M_.nx+1]*a)*b}
const HULL=(()=>{                                          // the robot's outline from above: legs stepping and sitting, body, drawer
 const pts=[[98,-40],[98,40],[-69,-76],[-69,76]];for(const h of [34,.3])legs.forEach((_,i)=>{for(const dx of h>1?[-12,0,12]:[0]){const n=home(i),q=place(i,[n[0]+dx,n[1],-h]);if(q)for(const b of boxes(i,q))for(const s of [-1,1])for(const t of [-1,1])for(const r of [-1,1])pts.push([0,1].map(k=>b.c[k]+s*b.e[0]*b.u[0][k]+t*b.e[1]*b.u[1][k]+r*b.e[2]*b.u[2][k]))}})
 pts.sort((a,b)=>a[0]-b[0]||a[1]-b[1]);const half=l=>{const o=[];for(const p of l){while(o.length>1&&(o[o.length-1][0]-o[o.length-2][0])*(p[1]-o[o.length-2][1])-(o[o.length-1][1]-o[o.length-2][1])*(p[0]-o[o.length-2][0])<=0)o.pop();o.push(p)}o.pop();return o}
 const h=[...half(pts),...half(pts.slice().reverse())],out=[[60,0],[-60,0]];h.forEach((p,n)=>{const q=h[(n+1)%h.length],m=Math.ceil(Math.hypot(q[0]-p[0],q[1]-p[1])/30);for(let k=0;k<m;k++)out.push([p[0]+(q[0]-p[0])*k/m,p[1]+(q[1]-p[1])*k/m])});return out
})()
function fits(p,extra=0){if(room_(p[0],p[1])<118+extra)return false;const c=Math.cos(p[2]*D),s=Math.sin(p[2]*D);for(const [x,y] of HULL)if(room_(p[0]+c*x-s*y,p[1]+s*x+c*y)<extra)return false;return true}
const nodeOf=(i,j,a)=>(j*NX+i)*NA+a,poseOf=n=>{const a=n%NA,k=(n-a)/NA;return [X0+k%NX*G,Y0+Math.floor(k/NX)*G,wrap(a*360/NA)]}
function* flood(from){
 const N=NX*NY*NA,cost=new Float32Array(N).fill(1e9),prev=new Int32Array(N).fill(-1),ok=new Int8Array(N),fit=n=>{if(!ok[n])ok[n]=fits(poseOf(n))?1:-1;return ok[n]>0}
 const i0=Math.round((from[0]-X0)/G),j0=Math.round((from[1]-Y0)/G),a0=Math.round(from[2]*NA/360);let s=-1,best=1e9
 for(let di=-4;di<=4;di++)for(let dj=-4;dj<=4;dj++)for(let da=-1;da<=1;da++){const i=i0+di,j=j0+dj;if(i<0||j<0||i>=NX||j>=NY)continue;const n=nodeOf(i,j,((a0+da)%NA+NA)%NA),q=poseOf(n),d=Math.hypot(q[0]-from[0],q[1]-from[1])+Math.abs(wrap(q[2]-from[2]));if(d<best&&fit(n)){best=d;s=n}}
 if(s<0)return {cost,prev}
 const line=[[s]];cost[s]=0;let count=0
 for(let c=0;c<line.length;c++)if(line[c])for(const n of line[c]){
  if(cost[n]!==c)continue;if(++count%2500===0)yield
  const a=n%NA,k=(n-a)/NA,i=k%NX,j=(k-i)/NX,go=(m,w)=>{const t=c+Math.round(w);if(t<cost[m]&&fit(m)){cost[m]=t;prev[m]=n;(line[t]||(line[t]=[])).push(m)}}
  go(nodeOf(i,j,(a+1)%NA),24);go(nodeOf(i,j,(a+NA-1)%NA),24)
  for(let di=-1;di<=1;di++)for(let dj=-1;dj<=1;dj++){if(!di&&!dj||i+di<0||j+dj<0||i+di>=NX||j+dj>=NY)continue;const off=Math.abs(wrap(Math.atan2(dj,di)/D-a*360/NA));go(nodeOf(i+di,j+dj,a),G*Math.hypot(di,dj)*(1+.6*off/180))}
 }
 return {cost,prev}
}
/** The reachable node nearest to a pose, close enough to step from it straight into the pose. */
function nodeBy(F,p){
 const i0=Math.round((p[0]-X0)/G),j0=Math.round((p[1]-Y0)/G),a0=Math.round(p[2]*NA/360);let best=null
 for(let di=-1;di<=1;di++)for(let dj=-1;dj<=1;dj++)for(let da=-1;da<=1;da++){const i=i0+di,j=j0+dj;if(i<0||j<0||i>=NX||j>=NY)continue;const n=nodeOf(i,j,((a0+da)%NA+NA)%NA);if(F.cost[n]>1e8)continue;const q=poseOf(n),c=F.cost[n]+2*Math.hypot(q[0]-p[0],q[1]-p[1])+2*Math.abs(wrap(q[2]-p[2]));if(!best||c<best.c)best={n,c}}
 return best
}
function wayTo(F,n,last){
 const all=[];for(let k=n;k>=0;k=F.prev[k])all.unshift(poseOf(k));if(last)all.push(last)
 const ok=(a,b)=>{const da=wrap(b[2]-a[2]);if(Math.abs(da)>50)return false;const m=Math.ceil(Math.hypot(b[0]-a[0],b[1]-a[1])/16)+3;for(let k=0;k<=m;k++)for(const t of [k/m,Math.min(1,k/m*2),Math.max(0,k/m*2-1),1,0])if(!fits([a[0]+(b[0]-a[0])*k/m,a[1]+(b[1]-a[1])*k/m,a[2]+da*t],8))return false;return true}
 const out=[];let k=0;while(k<all.length-1){let j=Math.min(all.length-1,k+45);while(j>k+1&&!ok(all[k],all[j]))j--;out.push(all[j]);k=j}return out
}
/** Walk to a pose. False if there is no way. */
function* goTo(p,without){
 for(let n=0;n<6;n++){
  st.moved=false;survey(without);const F=yield* flood(sim.pose),e=nodeBy(F,p);if(!e)return false
  if(yield* along(wayTo(F,e.n,p)))return true
 }
 return false
}
function* along(way){
 yield* stand_()
 for(let k=0;k<way.length;k++){const last=k===way.length-1;let n=0;while(!P3.drive(way[k],last?70:85,last?4:12,last?1.5:7)){if(st.moved){sim.order=[0,0,0];while(!P3.still())yield;return false}if(++n>240*45)break;yield}}
 while(!P3.still())yield;return true
}
/** A short walk into a pose. What counts as there grows slowly, so that it never dithers for the last millimetre. */
function* stepTo(p,top,close,angle){for(let n=0;!P3.drive(p,top,close*(1+n/1200),angle*(1+n/1200));n++)yield;while(!P3.still())yield}
function* sit(){set.height=.3;set.stance=20;sim.order=[0,0,0];while(Math.abs(sim.h-.3)>.05||!P3.still())yield;yield* P3.wait(.15)}
function* stand_(){if(set.height>5&&Math.abs(sim.h-34)<.1)return;set.height=34;set.stance=0;while(Math.abs(sim.h-34)>.05)yield;yield* P3.wait(.15)}
const sitting=()=>set.height<5

// ---- a thing's place in the robot's frame and in the room
const toRel=t=>{const b=bodyPose(),p=toBody(b,[t.x,t.y]);return [p[0],p[1],wrap(t.a-b[2])]}
function fromRel(t){const b=bodyPose(),p=toWorld(b,[t.rel[0],t.rel[1]]);t.x=p[0];t.y=p[1];t.a=wrap(b[2]+t.rel[2])}
/** Where the robot could sit so that the thing lies right in front of its drawer, end on. Each: {p (seat), pre (a step back)}. */
function seatsFor(t){
 const out=[];if(t.W>FIT.w||t.H>FIT.h)return out
 for(const s of t.L<=FIT.w?[0,90,180,270]:[0,180])for(const gap of [106,114]){
  const th=wrap(t.a+s),Lx=s%180?t.W:t.L,r=gap+Lx/2,at_=k=>[t.x-Math.cos(th*D)*k,t.y-Math.sin(th*D)*k,th],p=at_(r),pre=at_(r+110)
  const lev=onRug(t.x,t.y),c=Math.cos(th*D),n=Math.sin(th*D);if([[r+Lx/2,0],[100,45],[100,-45],[-75,75],[-75,-75],[125,115],[125,-115],[-115,125],[-115,-125]].some(([x,y])=>onRug(p[0]+c*x-n*y,p[1]+n*x+c*y)!==lev))continue     // all of it on the rug, or all of it off: the lip has to lie flat
  if(fits(p)&&fits(pre))out.push({p,pre,s})
 }
 return out
}

// ================= jobs =================
const times=n=>n===0?'zero times':n===1?'once':n===2?'twice':n+' times'
const say=t=>{st.said=t;$('#task').textContent=t},Cap=s=>s[0].toUpperCase()+s.slice(1)
const STEPS=['Ask every device how full it is','Fetch the one that will run out first','Set it down on the charging plate','Wait. The hours pass quickly here','Bring it back when it is full, unless you are asleep','Bring the power bank to what it cannot carry']
const phase=n=>{st.stage=n;document.querySelectorAll('#steps li').forEach((li,k)=>{li.className=k===n?'now':''})}
/** How far in to pull a thing: deep, but with enough of it left out in front for a paw to push it out again. */
const deep=t=>t.L<100?90:t.L/2+6
/** Pick a thing up off the floor into the drawer. Returns '' or why not. */
function* load(t){
 st.what='Going to '+t.the;survey(t);const F=yield* flood(sim.pose),list=seatsFor(t).map(s=>({...s,e:nodeBy(F,s.pre)})).filter(s=>s.e).sort((a,b)=>a.e.c-b.e.c)
 if(!list.length)return t.W>FIT.w||t.H>FIT.h?'big':'tight'
 const s=list[0];st.moved=false;if(!(yield* along(wayTo(F,s.e.n,s.pre))))return 'moved'
 yield* stepTo(s.p,45,2,1);if(t.where!=='floor')return 'moved'
 st.what='Sitting down';yield* sit();st.what='Pulling it in';say('Pulling '+t.the+' into the drawer with its paws.')
 t.rel=toRel(t);t.where='paws';const swap=t.L<=FIT.w,goal=deep(t)
 const ok=yield* shove(t,[goal,0],3,false,IN);yield* pawDown();fromRel(t)
 if(!ok){t.where='floor';yield* stand_();yield* stepTo(s.pre,45,8,4);return 'grip'}
 t.where='drawer';st.cargo=t;st.what='Standing up';yield* stand_();return ''
}
/** Set what is in the drawer down in one of the station's places. */
function* unload(name){
 const t=st.cargo,b=BAYS[name],p=[b.x,SEATED,90];st.what='Carrying '+t.the
 if(!(yield* goTo([b.x,SEATED-130,90]))){say('It cannot get to the station. Something is in the way.');yield* P3.wait(3);return false}
 yield* stepTo(p,45,1.5,.7);yield* sit();t.where='paws';st.what='Setting it down';say('Pushing '+t.the+' out of the drawer onto the plate.')
 for(let n=0;n<4;n++){
  yield* shove(t,[AHEAD,0],n?2.5:4,true);yield* pawDown();fromRel(t)
  if(t.rel[0]<IN||name==='rest'||aligned(t,b))break
  st.nudges++;say('No charge: it is '+Math.round(offBy(t,b))+' mm off the coil. Nudging it.')
 }
 if(t.rel[0]<IN){t.where='drawer';t.stuck=true;t.hold=0;st.fails.push(t.the+': stuck in the drawer');say(Cap(t.the)+' is stuck in the drawer: no paw reaches it there.');yield* stand_();yield* stepTo([b.x,SEATED-130,90],50,8,4);return false}
 t.where=name;st.cargo=null;st.trips++;const ok=name==='rest'||aligned(t,b);yield* stand_();yield* stepTo([b.x,SEATED-130,90],50,8,4)
 if(!ok){t.hold=st.T+.5;say(Cap(t.the)+' did not end up on the coil. It is not charging.');st.fails.push(t.the+' off the coil')}
 return ok
}
const offBy=(t,b)=>Math.hypot(t.x-b.x,t.y-SEATED-AHEAD),aligned=(t,b)=>offBy(t,b)<=COIL
/** Take a thing off the station again. */
function* collect(t){
 const b=BAYS[t.where],from=t.where;st.what='Fetching '+t.the;if(!(yield* goTo([b.x,SEATED-130,90])))return false
 yield* stepTo([b.x,SEATED,90],45,1.5,.7);yield* sit();t.rel=toRel(t);t.where='paws';say('Pulling '+t.the+' off the plate.');st.what='Pulling it in'
 const mu=t.mu;t.mu=.28;const ok=yield* shove(t,[deep(t),0],3,true,IN);t.mu=mu;yield* pawDown();fromRel(t)
 if(!ok){t.where=from;t.hold=t.skip=st.T+1;st.fails.push(t.the+': stuck on the station');say('It could not pull '+t.the+' off the plate. It will try again in an hour.');yield* stand_();yield* stepTo([b.x,SEATED-130,90],50,8,4);return false}
 t.where='drawer';st.cargo=t;yield* stand_();yield* stepTo([b.x,SEATED-130,90],50,8,4);return true
}
/** The best free place to stand beside the person's feet, facing the couch: {p, e} or null. */
function* beside(){
 survey();const F=yield* flood(sim.pose);let best=null
 for(let x=345;x<=560;x+=30)for(const s of [1,-1])for(const y of [-175,-200,-230,-270,-320]){const p=[SEAT[0]+s*x,COUCH.y0+y,90],e=fits(p,1)&&nodeBy(F,p),c=e&&e.c+x*2-y*3;if(e&&(!best||c<best.c))best={p,e,c}}
 return best&&{p:best.p,way:wayTo(F,best.e.n,best.p)}
}
/** Carry what is in the drawer to the person, who takes it. */
function* deliver(){
 const t=st.cargo;st.what='Bringing '+t.the
 const best=yield* beside();if(!best)return false
 st.moved=false;if(!(yield* along(best.way)))return yield* deliver()
 st.what='Waiting for you to take it';say('Here is '+t.the+(t.id==='bank'?', '+Math.round(t.level)+' % full.':', full.'));yield* P3.wait(1.2)
 const side=Math.sign(best.p[0]-SEAT[0]),spot=[SEAT[0]+side*330,300+side*20,COUCH.seat+2,between(60,120)];if(t.id!=='bank')yield* carryBy(t,spot,'person');st.cargo=null;st.given++;t.use=t.drain0
 if(t.id==='bank'){
  const c=st.client=things.filter(o=>o!==t&&!['charge','drawer','paws','rest'].includes(o.where)&&o.level<90).sort((a,b)=>(a.coil&&a.where==='floor'?1:0)-(b.coil&&b.where==='floor'?1:0)||a.level-b.level)[0]||null
  const w=c?66+c.L:66,y=-662;let x=0,most=-1e9;for(let k=TABLE.x0+70;k+w<TABLE.x1-14;k+=15){let g=Math.min(400,Math.abs(k+w/2-SEAT[0])*-.05+300);for(const o of things)if(o!==t&&o!==c&&Math.abs(o.z-TABLE.z)<3&&['table','person'].includes(o.where))g=Math.min(g,Math.max(Math.abs(o.x-k-w/2)-w/2-Math.hypot(o.L,o.W)/2,Math.abs(o.y-y)-60-Math.hypot(o.L,o.W)/2));if(g>most){most=g;x=k}}
  yield* carryBy(t,[x,y,TABLE.z,0],'person');if(c){say('You put both on the table, a hard surface where heat can get away, and plug '+c.the+' into the power bank’s own short lead. No cable crosses the floor.');yield* carryBy(c,[x+64+c.L/2,y,TABLE.z,0],'person')}
 }
 return true
}
/** The person moves a thing by hand. The figure itself does not move: the thing is shown going from one place to the other. */
function* carryBy(t,[x,y,z,a],where){fromRelIf(t);const p=[t.x,t.y,heightOf(t),t.a,t.tilt];t.where='hand';for(let u=0;u<1;u+=TICK/1.1){const e=u*u*(3-2*u);t.x=p[0]+(x-p[0])*e;t.y=p[1]+(y-p[1])*e;t.z=p[2]+(z-p[2])*e+90*Math.sin(Math.PI*e);t.a=p[3]+wrap(a-p[3])*e;t.tilt=p[4]*(1-e);yield}Object.assign(t,{x,y,z,a,tilt:0,where});if(where==='floor')t.mu=friction(t)}
const fromRelIf=t=>{if(t.where==='drawer')fromRel(t)}
const heightOf=t=>t.where==='drawer'||t.where==='paws'?bot.z+sim.h+1.6:['charge','rest','dock'].includes(t.where)?PLATE.h:t.where==='floor'?bot.ground(t.x,t.y):t.z
const friction=t=>onRug(t.x,t.y)?between(.36,.66):between(.2,.38)
/** Ask the person for help with a thing. They do not always answer. */
function* ask(t,why){
 st.asks++;st.what='Asking';say(why);yield* P3.wait(3)
 if(asleep()||!st.person)return false
 if(chance(.75)){
  for(let n=0;n<60;n++){const x=SEAT[0]+(chance(.5)?1:-1)*between(260,620),y=between(-190,-40),a=between(0,360);const o={...t,x,y,a};survey(t);if(room_(x,y)<Math.hypot(t.L,t.W)/2+6||!seatsFor(o).length)continue;yield* carryBy(t,[x,y,0,a],'floor');t.fails=0;say('Thank you. You put '+t.the+' down where it can reach it.');return true}
 }
 // ask again before the thing runs out and before you go to sleep, but not more than every 45 minutes
 const bed=23-hour(),wait=Math.max(.75,Math.min(3,left(t)*.5,bed>1?bed-.5:3));t.skip=st.T+wait;say('No answer about '+t.the+'. It will ask again '+(wait<1.5?'in an hour or so.':'later.'));return false
}
const why_={big:t=>Cap(t.the)+' does not go through the front of the drawer.',tight:t=>'There is no room to sit in front of '+t.the+' where it lies.',grip:t=>Cap(t.the)+(onRug(t.x,t.y)?' clings to the rug more than the paw can pull.':' does not follow the paw.')}
const left=t=>t.level/Math.max(.2,t.use)                   // hours until it is empty
/** What should happen next, given what the robot knows. */
function decide(){
 const night=asleep(),plate=things.find(t=>t.where==='charge'),full=t=>t.level>=(t.id==='bank'?95:98),ready=t=>st.T>=t.skip
 if(st.cargo)return st.T<st.cargo.hold?null:{do:'finish'}
 if(plate&&!aligned(plate,BAYS.charge)&&!(st.T<plate.hold))return {do:'again',t:plate}
 if(st.bank&&by.bank.where==='dock'&&!night&&!(st.T<by.bank.hold))return {do:'bank'}
 const next=things.filter(t=>t.coil&&t.id!=='bank'&&known(t)!==null&&known(t)<low(t)&&!['charge','drawer','paws','hand'].includes(t.where)&&ready(t)&&!(night&&t.where!=='floor'&&t.where!=='rest')).sort((a,b)=>left(a)-left(b))[0]
 if(plate&&full(plate)){if(!night&&st.back&&!(st.T<plate.hold))return {do:'return',t:plate};if(next)return {do:'park',t:plate}}
 const waiting=things.find(t=>t.where==='rest'&&!(st.T<t.hold));if(waiting&&!night&&st.back&&full_(waiting))return {do:'return',t:waiting}
 if(next&&!plate)return {do:'fetch',t:next}
 if(by.bank.where==='floor'&&ready(by.bank))return {do:'dock',t:by.bank}
 if(by.bank.where==='person'&&!night&&(!st.client||st.client.level>=95||by.bank.level<8)&&ready(by.bank))return {do:'askbank',t:by.bank}
 const other=things.filter(t=>!t.coil&&known(t)!==null&&known(t)<low(t)&&ready(t))[0];if(other&&!night&&by.bank.where==='dock'&&by.bank.level>=30&&!(st.T<by.bank.hold))return {do:'bank',t:other}
 return null
}
const full_=t=>t.level>=90
function* act(j){
 const t=j.t
 if(j.do==='again'){phase(2);say(Cap(t.the)+' is not charging. Taking it off and trying again.');if(yield* collect(t))yield* unload('charge');return}
 if(j.do==='finish'&&st.cargo.stuck){const c=st.cargo;if(!asleep()){yield* near_();if(yield* ask(c,Cap(c.the)+' is stuck in the drawer. Could you take it out and put it on the floor?')){c.stuck=false;c.skip=0;st.cargo=null;return}}c.hold=st.T+1;return}
 if(j.do==='finish'){const c=st.cargo;if(c.id==='bank'?c.level>60&&st.bank&&!asleep():c.level>=90&&!asleep()&&st.back&&!(st.T<c.hold)){phase(4);if(yield* deliver())return}
  phase(2);const name=c.id==='bank'?'dock':things.some(o=>o.where==='charge')||c.level>=98?'rest':'charge';yield* unload(name);return}
 if(j.do==='fetch'){
  if(t.where==='rest'){phase(2);if(yield* collect(t))yield* unload('charge');return}
  phase(1);const hrs=left(t);say(Cap(t.the)+' is at '+Math.round(t.level)+' % and has about '+(hrs<1.5?'an hour':Math.round(hrs)+' hours')+' left, less than anything else it can charge. Fetching it.')
  if(t.where!=='floor'){yield* near_();yield* ask(t,Cap(t.the)+' is at '+Math.round(t.level)+' %, but '+(t.where==='person'?'you have it':'it is up on the '+t.where)+', out of its reach. Could you put it on the floor?');return}
  const bad=yield* load(t)
  if(bad==='moved')return
  if(bad){st.fails.push(t.the+': '+bad);if(++t.fails>1||bad!=='grip'){if(asleep()){t.skip=7+24*(st.day+1);say(why_[bad](t)+' You are asleep, so it leaves it until the morning.')}else yield* ask(t,why_[bad](t)+' Could you move it?')}return}
  phase(2);if(yield* unload('charge'))say(Cap(t.the)+' is charging on the station’s hard plate.');return
 }
 if(j.do==='park'){phase(2);say(Cap(t.the)+' is full. '+(asleep()?'You are asleep, so it waits here':'It waits here')+' and makes room for the next.');if(yield* collect(t))yield* unload('rest');return}
 if(j.do==='return'){phase(4);if(!(yield* beside())){t.hold=st.T+2;say(Cap(t.the)+' is full, but there is no room to stand beside your feet. It stays on the station for now.');yield* P3.wait(2);return}say(Cap(t.the)+' is full. Bringing it back to you.');if((yield* collect(t))&&!(yield* deliver())){say('There is no room to stand beside your feet, so '+t.the+' stays on the station for now.');yield* unload('rest');t.hold=st.T+2}return}
 if(j.do==='bank'){phase(5);const o=j.t;say(o?Cap(o.the)+' is low'+(o.tells?' ('+Math.round(o.level)+' %)':': its warning light is on')+'. It does not go in the drawer or on the plate, so here comes the power bank.':'Bringing you a charger: the power bank, with its own short lead.');st.bank=true;if((yield* collect(by.bank))&&(yield* deliver()))st.bank=false;if(o)o.skip=st.T+4;return}
 if(j.do==='askbank'){phase(5);yield* near_();yield* ask(t,(t.level<8?'The power bank is empty.':'The power bank has done its job.')+' Could you put it on the floor?');return}
 if(j.do==='dock'){phase(5);say('Taking the power bank back to its place.');const bad=yield* load(t);if(bad==='moved')return;if(bad){if(asleep())t.skip=7+24*(st.day+1);else yield* ask(t,why_[bad](t)+' Could you move it?');return}yield* unload('dock')}
}
function* near_(){st.what='Walking to you';const b=yield* beside();if(b){st.moved=false;yield* along(b.way)}}
function* tidyUp(){sim.order=[0,0,0];if(sim.arm)yield* pawDown();const t=things.find(o=>o.where==='paws');if(t){fromRel(t);const at_=Object.entries(BAYS).find(([,b])=>offBy(t,b)<60);if(t.rel[0]<IN){t.where='drawer';st.cargo=t}else if(at_)t.where=at_[0];else t.where='floor'}if(sitting())yield* stand_()}
function* tend(){
 st.busy=true;st.ended='';st.strokes+=0;yield* tidyUp();phase(0);st.what='Asking the devices';say('Asking the devices how full they are. The controller cannot say; it only has a warning light.');yield* P3.wait(1.5)
 const end=st.T+(24-hour())%24+(hour()<9?-24:0)+9          // the job is done at nine the next morning
 while(st.T<end){
  const j=decide();if(j){st.idle=false;yield* stand_();yield* act(j);continue}
  if(!st.idle&&Math.hypot(sim.pose[0]-HOME[0],sim.pose[1]-HOME[1])>40){st.what='Going to rest';yield* goTo(HOME)}
  if(!sitting()){yield* sit()}
  if(!st.idle){st.idle=true;phase(3)}
  const c=things.find(t=>t.where==='charge'&&aligned(t,BAYS.charge));st.what=c&&c.level<98?'Waiting for '+c.the:'Resting';const n=asleep()?'Night. It rests and leaves you alone.'+(c&&c.level<98?' '+Cap(c.the)+' is charging.':''):c&&c.level<98?Cap(c.the)+' is charging. The clock runs fast while nothing moves.':'Nothing needs charging. It keeps an eye on the levels.';if(st.said!==n)say(n)
  yield
 }
 st.idle=false;phase(-1);st.busy=false;st.what='Done';st.ended='done';say('Nine in the morning. Things set down on the station: '+st.trips+'; brought to you: '+st.given+'. It had to ask you '+times(st.asks)+(st.fails.length?', and '+times(st.fails.length)+' something was out of reach or did not work':'')+'. Press New day for another.')
}
function* halt(){st.idle=false;yield* tidyUp();st.busy=false;st.what='Stopped';phase(-1);say('Stopped.'+(st.cargo?' '+Cap(st.cargo.the)+' is still in its drawer.':'')+' Press Look after my things to go on.')}

// ================= batteries and the clock =================
function pass_(h){                                         // h hours go by
 if(!h)return;const was=asleep();st.T+=h;if(was&&!asleep())st.day++
 for(const t of things){
  if(t.where==='charge'||t.where==='dock'){if(aligned(t,BAYS[t.where])){const k=t.level>80?.45:1;t.level=Math.min(100,t.level+t.rate*k*h)}}       // slower near the top, as real ones are
  else if(t.id!=='bank')t.level=Math.max(0,t.level-(asleep()?.15:t.where==='person'?1:.35)*t.use*h)
 }
 const c=st.client,b=by.bank;if(c&&b.where==='person'&&c.where==='person'&&b.level>5&&c.level<98){const u=Math.min(40*h,98-c.level);c.level+=u;b.level=Math.max(0,b.level-u*.35)}
 st.person=!asleep()
}
function look_(){                                          // a warning light can only be seen from in front of the robot's low camera, near by, and not up on a table or the couch
 const t=by.pad;if(t.level>=15){if(t.seen!==null)t.seen=null;return}
 if(t.seen!==null){t.seen=t.level;return}if(t.where!=='floor')return
 const p=toBody(sim.pose,[t.x,t.y]),d=Math.hypot(p[0],p[1]);if(p[0]>0&&d<1100&&Math.abs(Math.atan2(p[1],p[0]))<35*D)t.seen=t.level
}

// ================= a new day =================
function deal(n){
 seed=n??Math.floor(Math.random()*1e9);st.seed=seed;P3.run(null)
 Object.assign(st,{T:between(16.5,19.5),day:0,busy:false,what:'Resting',cargo:null,bank:false,trips:0,strokes:0,slips:0,nudges:0,given:0,asks:0,forced:0,fails:[],idle:false,ended:'',person:true,client:null,moved:false,time:0});sim.arm=null
 set.height=.3;set.stance=20;P3.teleport(...HOME)
 const levels={phone:between(4,70),buds:between(3,60),reader:between(5,80),pad:between(4,70),bank:between(55,100)}
 for(const t of things){t.level=levels[t.id];t.use=t.drain0=between(...t.drain);t.rate=t.rate0*between(.8,1.2);t.seen=null;t.skip=t.hold=0;t.stuck=false;t.fails=0;t.tilt=0;t.where='none'}
 Object.assign(by.bank,{where:'dock',x:BAYS.dock.x,y:SEATED+AHEAD,a:90})
 for(const t of things)if(t.id!=='bank'){
  const u=rnd(),place_=t.id==='phone'?(u<.7?'floor':u<.85?'couch':'table'):t.id==='buds'?(u<.85?'floor':'table'):t.id==='reader'?(u<.4?'lean':u<.7?'couch':'table'):(u<.65?'floor':u<.85?'couch':'table')
  t.a=between(0,360)
  if(place_==='couch')Object.assign(t,{x:SEAT[0]+(chance(.5)?1:-1)*between(340,620),y:between(180,480),z:COUCH.seat+2,where:'couch'})
  else if(place_==='table')Object.assign(t,{x:between(TABLE.x0+110,TABLE.x1-110),y:between(TABLE.y0+100,TABLE.y1-100),z:TABLE.z,where:'table'})
  else if(place_==='lean')Object.assign(t,{x:between(-1200,-800)+(chance(.5)?900:0),y:COUCH.y0-26,a:0,tilt:76,z:0,where:'floor'})
  else{t.where='floor';for(let k=0;k<200;k++){t.x=between(X0+200,X1-250);t.y=between(Y0+250,PLATE.y0-320);if(boxGap([COUCH.x0-140,COUCH.y0,COUCH.x1+140,COUCH.y1],t.x,t.y)<90||legsOf.some(l=>Math.hypot(l[0]-t.x,l[1]-t.y)<t.L/2+26)||who.dist([t.x,t.y,20])<t.L/2+20||Math.hypot(t.x-HOME[0],t.y-HOME[1])<300||things.some(o=>o!==t&&o.where!=='none'&&Math.hypot(o.x-t.x,o.y-t.y)<190)||edgeOfRug(t))continue;break}}
  if(['couch','table'].includes(t.where))for(let k=0;k<200&&(things.some(o=>o!==t&&o.where===t.where&&Math.hypot(o.x-t.x,o.y-t.y)<190)||t.where==='table'&&(boxGap([-425,-935,-225,-795],t.x,t.y)<t.L/2+5||Math.hypot(t.x+800,t.y+880)<t.L/2+45)||t.where==='couch'&&Math.abs(t.x-SEAT[0])<300);k++){if(t.where==='table'){t.x=between(TABLE.x0+100,TABLE.x1-100);t.y=between(TABLE.y0+95,TABLE.y1-95)}else{t.x=SEAT[0]+(chance(.5)?1:-1)*between(320,650);t.y=between(180,480)}}
  t.mu=friction(t)
 }
 phase(-1);say('Press Look after my things. Or set the levels below, and drag the things about.')
}
const edgeOfRug=t=>{const r=Math.hypot(t.L,t.W)/2;return [[r,0],[-r,0],[0,r],[0,-r]].some(([x,y])=>onRug(t.x+x,t.y+y)!==onRug(t.x,t.y))}
kinds.forEach((k,n)=>{things[n].rate0=k.rate})

// ================= drawing =================
const parts={},lamps={}
function lathe(x,y,prof,N=30){const P=[],I=[];for(const [r,z] of prof)for(let j=0;j<=N;j++){const t=j/N*2*Math.PI;P.push(x+Math.cos(t)*r,y+Math.sin(t)*r,z)}for(let k=0;k<prof.length-1;k++)for(let j=0;j<N;j++){const a=k*(N+1)+j,b=a+N+1;I.push(a,a+1,b,a+1,b+1,b)}const g={p:P,i:I};g.n=P3.normals(P,I,true);return g}
function room(){
 const wall=e=>e[1]>880
 put(box([-7000,-7000,-12],[7000,7000,0]),{color:'#a87a4f',grain:[.0014,.018,.5],cast:false,shine:.1})
 put(box([-7000,900,0],[7000,914,2700]),{color:'#cdd3c8',cast:false,shine:0,hide:wall});put(box([-7000,888,0],[7000,900,95]),{color:'#f1ede4',cast:false,hide:wall})
 put(roundBox([RUG.x0,RUG.y0,0],[RUG.x1,RUG.y1,RUG.h],4,2),{color:'#5f7f86',grain:[.1,.1,.1],shine:0});put(roundBox([RUG.x0+70,RUG.y0+70,3],[RUG.x1-70,RUG.y1-70,RUG.h+.6],2,1),{color:'#7b989c',grain:[.1,.1,.1],shine:0})
 const cloth={color:'#c9b68f',grain:[.13,.13,.13],shine:0},C_=COUCH
 put(merge([roundBox([C_.x0-130,C_.y0+20,95],[C_.x1+130,C_.y1,300],22),roundBox([C_.x0-130,C_.y0,95],[C_.x0,C_.y1,620],42),roundBox([C_.x1,C_.y0,95],[C_.x1+130,C_.y1,620],42),roundBox([C_.x0,650,290],[C_.x1,C_.y1,850],46)]),cloth)
 const mid=(C_.x0+C_.x1)/2;put(merge([roundBox([C_.x0,C_.y0,285],[mid-3,660,C_.seat],30),roundBox([mid+3,C_.y0,285],[C_.x1,660,C_.seat],30)]),{...cloth,color:'#d6c6a3'})
 put(merge([[C_.x0-90,C_.y0+60],[C_.x1+90,C_.y0+60],[C_.x0-90,C_.y1-60],[C_.x1+90,C_.y1-60]].map(([x,y])=>box([x-22,y-22,0],[x+22,y+22,95]))),{color:'#2b221c'})
 put(cushion([0,0,0],[205,205,70],.55,.9,18),{color:'#2f6f6a',grain:[.2,.2,.2],shine:0,model:mul(move(C_.x0+170,560,610),mul(turnX(66),turnZ(6)))})
 put(merge([roundBox([TABLE.x0,TABLE.y0,TABLE.z-24],[TABLE.x1,TABLE.y1,TABLE.z],6,2),...legsOf.map(([x,y])=>cylinder([x,y,RUG.h],[x,y,TABLE.z-20],17,14))]),{color:'#8a5a34',grain:[.003,.03,.03],shine:.15})
 put(merge([roundBox([-420,-930,TABLE.z],[-230,-800,TABLE.z+18],2,1),roundBox([-410,-920,TABLE.z+18],[-235,-805,TABLE.z+34],2,1)]),{color:'#b5493a'});put(lathe(-800,-880,[[0,TABLE.z],[34,TABLE.z],[38,TABLE.z+86],[34,TABLE.z+86],[31,TABLE.z+8],[0,TABLE.z+8]]),{color:'#eee7d8',shine:.3})
 // lamp, window, clock
 put(merge([cylinder([-1615,740,0],[-1615,740,16],110,30),cylinder([-1615,740,16],[-1615,740,1330],10,12)]),{color:'#2b2f33',shine:.3});lamps.shade=put(lathe(-1615,740,[[150,1310],[95,1560]]),{color:'#ffe2ad',emit:.3,shine:0})
 put(merge([box([-1020,884,1150],[60,900,1180]),box([-1020,884,2020],[60,900,2050]),box([-1020,884,1150],[-990,900,2050]),box([30,884,1150],[60,900,2050]),box([-495,884,1150],[-465,900,2050])]),{color:'#f4f0e8',cast:false,hide:wall});lamps.sky=put(box([-990,893,1180],[30,899,2020]),{color:'#a9cfe6',cast:false,shine:0,emit:.4,hide:wall});lamps.moon=put(cylinder([-230,890,1840],[-230,892,1840],42,28),{color:'#f3ecd0',cast:false,shine:0,emit:.7,hide:wall})
 put(merge([cylinder([1145,882,1500],[1145,900,1500],170,44)]),{color:'#2f2a26',cast:false,hide:wall});put(cylinder([1145,879,1500],[1145,883,1500],154,44),{color:'#f6f2e9',cast:false,shine:0,hide:wall});put(merge(Array.from({length:12},(_,k)=>{const a=k*30*D;return box([1145+Math.sin(a)*136-4,877,1500+Math.cos(a)*136-4],[1145+Math.sin(a)*136+4,879,1500+Math.cos(a)*136+4])})),{color:'#2f2a26',cast:false,hide:wall})
 lamps.h=put(box([-6,-3,-12],[6,0,88]),{color:'#2f2a26',cast:false,hide:wall});lamps.m=put(box([-3.5,-5,-14],[3.5,-3,126]),{color:'#c4571f',cast:false,hide:wall})
 // the station: a thin hard plate, low rails that guide things in, a back board with a lamp for each place
 put(roundBox([PLATE.x0,PLATE.y0,0],[PLATE.x1,888,PLATE.h],1,1),{color:'#3a4146',shine:.35});put(roundBox([PLATE.x0,846,0],[PLATE.x1,888,150],8,3),{color:'#b9773f',grain:[.0028,.045,.045]})
 const rails=[];for(const b of Object.values(BAYS))for(const s of [-1,1])rails.push(box([b.x+s*43-(s<0?5:0),PLATE.y0+18,2],[b.x+s*43+(s>0?5:0),846,9]));put(merge(rails),{color:'#c98c52'})
 for(const [k,b] of Object.entries(BAYS)){const y=SEATED+AHEAD;if(k!=='rest')put(merge([ring([b.x,y,2.2],24,1.1),ring([b.x,y,2.2],17,1.1),ring([b.x,y,2.2],10,1.1)]),{color:'#e0a93b',cast:false,shine:.4});lamps[k]=put(roundBox([b.x-24,841,96],[b.x+24,848,106],3,2),{color:'#5b6a63',cast:false})}
 // a basket of leads
 put(lathe(BASKET[0],BASKET[1],[[0,4],[95,4],[118,170],[110,170],[88,12],[0,12]]),{color:'#c19a5b',grain:[.09,.09,.12],shine:0});const coil=(x,y,z,r,c)=>put(merge([0,1,2].map(k=>ring([x+k*4,y-k*3,z+k*7],r-k*5,3.4))),{color:c});coil(BASKET[0]-25,BASKET[1]+10,120,58,'#24272b');coil(BASKET[0]+30,BASKET[1]-20,140,52,'#eee9df')
 who.parts=Object.values(who.build());const face=(g,color,shine=0)=>who.parts.push(put(g,{color,shine,cast:false,model:move(SEAT[0],SEAT[1],SEAT[2])}))
 face(merge([-1,1].map(s=>cushion([s*29,-5,712],[8,6,7],1,1,8))),'#1d1714',.5);face(cushion([0,-12,690],[10,14,13],1,1,8),'#c08560');face(merge([-1,1].map(s=>tube([[s*18,-8,728],[s*29,-7,731],[s*40,-1,728]],2.6,6))),'#241a15');face(tube([[-15,-5,664],[0,-9,661],[15,-5,664]],2.2,6),'#8d4d3e')
}
function models(){
 const mk=(id,list)=>{parts[id]=list.map(([g,o])=>put(g,o))}
 mk('phone',[[roundBox([-75,-36,0],[75,36,9],4,3),{color:'#1f4f74',shine:.3}],[roundBox([-71,-33,8.6],[71,33,9.3],.4,1),{color:'#0e1216',shine:.6}]])
 mk('buds',[[roundBox([-31,-24,0],[31,24,22],10,4),{color:'#f1eee6',shine:.35}],[box([-31.2,-24.2,13.4],[31.2,24.2,14]),{color:'#a9a598'}]])
 mk('reader',[[roundBox([-84,-59,0],[84,59,8],4,3),{color:'#33383d',shine:.15}],[box([-66,-51,7.9],[74,51,8.5]),{color:'#dfddd2',shine:0}],[merge(Array.from({length:11},(_,k)=>box([-52+k*11,-42,8.4],[-48+k*11,42-(k%4===3?34:k%3*5),8.8]))),{color:'#6d6d68',shine:0}]])
 mk('pad',[[merge([cushion([0,8,30],[60,38,19],.7,.9,14),cushion([-54,-14,27],[24,40,21],.9,.9,14),cushion([54,-14,27],[24,40,21],.9,.9,14)]),{color:'#6a5aa8',shine:.2}],[merge([cylinder([-24,2,44],[-24,2,56],10,16),cylinder([24,2,44],[24,2,56],10,16)]),{color:'#22252a'}],[merge([[-46,14],[-46,26],[-52,20],[-40,20],[46,14],[46,26],[52,20],[40,20]].map(([x,y])=>cylinder([x,y,42],[x,y,49],4,10))),{color:'#e9e4d8'}],[box([-5,24,47],[5,29,50]),{color:'#d0332a',shine:0}]])
 mk('bank',[[roundBox([-52,-34,0],[52,34,13],5,3),{color:'#e07a2f',shine:.15}],[merge([0,1,2,3].map(k=>cylinder([-40+k*8,24,12.8],[-40+k*8,24,13.5],2,8))),{color:'#fff4d0',emit:.6}],[merge([tube([[50,-20,7],[62,-20,8],[66,0,9],[60,18,8],[50,20,7]],2.4,8)]),{color:'#22252a'}]])
}
const cam={follow:false,shown:0,auto:false}
function showThings(){
 for(const t of things){
  const z=heightOf(t);if(t.where==='drawer')fromRel(t);if(t.where==='paws')fromRel(t)
  let m=mul(move(t.x,t.y,z),turnZ(t.a));if(t.tilt)m=mul(m,mul(move(0,-t.W*.14,0),mul(turnX(t.tilt),move(0,t.W/2,0))))
  for(const o of parts[t.id])o.model=m
 }
 parts.pad[3].emit=by.pad.level<15&&(performance.now()%1000<500)?1.6:0
 const h=hour(),n=h>=21||h<5.5?1:h>=18?(h-18)/3:h<8?(8-h)/2.5:0,sky=blend('#a9cfe6','#111c33',clamp(n,0,1));if(sky!==lamps.sky.color)lamps.sky.paint(sky);lamps.moon.visible=n>.75;scene.sky=blend('#cdd3c8','#59636b',clamp(n,0,1)*.8);lamps.shade.emit=st.person&&n>.2?1.1:.05
 lamps.h.model=mul(move(1145,877,1500),lift(-h*30));lamps.m.model=mul(move(1145,877,1500),lift(-(h%1)*360))
 for(const k of ['charge','rest','dock']){const t=things.find(o=>o.where===k),c=!t?'#5b6a63':k==='rest'?'#8fa39b':!aligned(t,BAYS[k])?'#d0332a':t.level>=98?'#4fd68a':'#ffb347';if(lamps[k].color!==c)lamps[k].paint(c);lamps[k].emit=t?.9:0}
 for(const o of who.parts)o.visible=st.person
}
const blend=(a,b,t)=>'#'+[1,3,5].map(k=>Math.round(parseInt(a.slice(k,k+2),16)*(1-t)+parseInt(b.slice(k,k+2),16)*t).toString(16).padStart(2,'0')).join('')
const VIEWS={Room:{az:-78,el:27,dist:5200,at:[60,-180,260]},Station:{az:-112,el:30,dist:1500,at:[1080,640,60]},'By your feet':{az:-52,el:24,dist:1700,at:[-420,-60,150]},'From above':{az:-90,el:86,dist:5600,at:[0,-250,0]}}
function marks(){
 const s=(q,v)=>$(q).setAttribute('aria-pressed',v);$('#pause').textContent=app.paused?'Play':'Pause';s('#follow',cam.follow);s('#labels',scene.showLabels);s('#back',st.back);s('#skip',st.skip)
 document.querySelectorAll('#speeds button').forEach(b=>b.setAttribute('aria-pressed',b.textContent==='×'+app.speed));document.querySelectorAll('#colors button').forEach((b,k)=>b.setAttribute('aria-pressed',k===P3.finish))
}
const state_=t=>({floor:known(t)===null?'on the floor, level not known':'on the floor',table:'on the table, too high',couch:'on the couch, too high',person:'with you',drawer:'in the drawer',paws:'being moved',hand:'in your hand',charge:!aligned(t,BAYS.charge)?'on the station, not charging':t.level>=98?'full, on the station':'charging',rest:'waiting on the station',dock:'in its place'})[t.where]||''
function start(what){
 if(app.paused&&what!=='stop'){app.paused=false;marks()}
 if(what==='stop'){if(st.busy){st.idle=false;st.what='Stopping';P3.run(halt)}return}
 if(what==='bank'){if(asleep()){say('It is night. It will bring the power bank in the morning.')}if(by.bank.where==='person'){say('You already have the power bank.');return}st.bank=true}
 if(!st.busy)P3.run(tend)
}
function page(){
 P3.buttons('#views',Object.keys(VIEWS),n=>{Object.assign(view,VIEWS[n],{at:VIEWS[n].at.slice()});cam.follow=false;marks()});P3.buttons('#speeds',['×1','×2','×4'],n=>{app.speed=+n.slice(1);marks()});P3.buttons('#colors',['Clay','Sage','Graphite'],n=>{P3.finish=['Clay','Sage','Graphite'].indexOf(n);marks()})
 $('#steps').innerHTML=STEPS.map(s=>'<li>'+s+'</li>').join('')
 $('#pause').onclick=()=>{app.paused=!app.paused;marks()};$('#follow').onclick=()=>{cam.follow=!cam.follow;if(cam.follow)view.dist=Math.min(view.dist,1700);marks()};$('#labels').onclick=()=>{scene.showLabels=!scene.showLabels;marks()};$('#plus').onclick=()=>P3.zoom(1/1.2);$('#minus').onclick=()=>P3.zoom(1.2)
 $('#go').onclick=()=>start('go');$('#stop').onclick=()=>start('stop');$('#bank').onclick=()=>start('bank');$('#new').onclick=()=>{deal();marks()};$('#back').onclick=()=>{st.back=!st.back;marks()};$('#skip').onclick=()=>{st.skip=!st.skip;marks()}
 for(const t of things){const d=document.createElement('div');d.innerHTML='<label for="l-'+t.id+'" style="display:flex;justify-content:space-between;font-size:14px;margin-top:9px"><span>'+t.name+'</span><b></b></label><input id="l-'+t.id+'" type="range" min="1" max="100" style="width:100%;accent-color:#94edbd;margin:2px 0"><small></small>';$('#levels').append(d);t.ui={b:d.querySelector('b'),i:d.querySelector('input'),s:d.querySelector('small')};t.ui.i.oninput=()=>{t.level=+t.ui.i.value;t.skip=0}}
 let grab=null;const floorAt=r=>{const t=(8-r.from[2])/r.dir[2];return t>0?[r.from[0]+r.dir[0]*t,r.from[1]+r.dir[1]*t]:null}
 app.onGrab=r=>{const p=floorAt(r);if(!p)return false;const t=things.filter(lying).sort((a,b)=>thingGap(a,...p)-thingGap(b,...p))[0];if(!t||thingGap(t,...p)>18)return false;grab={t,d:[t.x-p[0],t.y-p[1]]};t.tilt=0;return true}
 app.onDrag=r=>{const p=floorAt(r);if(!p||!grab||grab.t.where!=='floor')return;const t=grab.t,x=clamp(p[0]+grab.d[0],X0+90,X1-90),y=clamp(p[1]+grab.d[1],Y0+90,Y1-90),m=Math.min(t.L,t.W)/2,b=toBody(sim.pose,[x,y]);if(solids.some(s=>boxGap(s,x,y)<m)||Math.hypot(b[0],b[1])<150+m)return;t.x=x;t.y=y}
 app.onDrop=()=>{if(grab){const t=grab.t;if(t.where==='floor'){t.mu=friction(t);t.fails=0;t.skip=0;st.moved=true}}grab=null}
 scene.labels=[{text:'Charging place',p:[BAYS.charge.x,SEATED+AHEAD,4],dx:-150,dy:50},{text:'Waiting place',p:[BAYS.rest.x,SEATED+AHEAD,4],dx:-30,dy:80},{text:'Power bank’s place',p:[BAYS.dock.x,SEATED+AHEAD,4],dx:50,dy:50},{text:'Drawer, open at the front',p:()=>at(P3.robotBase(),[92,0,4]),dx:-60,dy:60},{text:'Leads',p:[BASKET[0],BASKET[1],170],dx:20,dy:-50}]
}
app.tick=dt=>{
 if(st.busy)st.time+=dt;const fast=st.idle&&st.skip;pass_(dt/3600*(fast?1500:1));if(audit.n++%60===0)look_();if(audit.on)audit_()
}
app.frame=dt=>{
 showThings();if(cam.follow){const e=1-Math.exp(-dt/.4),b=bodyPose(),to=[b[0],b[1],60];view.at=view.at.map((x,k)=>x+(to[k]-x)*e)}
 if(performance.now()-cam.shown>150){
  cam.shown=performance.now();const c=things.find(t=>t.where==='charge'&&aligned(t,BAYS.charge))
  P3.stats([['Clock',clock()],...things.map(t=>[t.name,Math.round(t.level)+' %']),['On charge',c?c.name:'Nothing'],['Set on the station',st.trips],['Now',st.what]])
  for(const t of things){t.ui.b.textContent=Math.round(t.level)+' %';if(document.activeElement!==t.ui.i)t.ui.i.value=t.level;t.ui.s.textContent=state_(t)}
 }
}
app.overlay=fg=>{                                          // a small battery over each thing
 fg.font='600 12px system-ui';fg.textBaseline='middle'
 for(const t of things){const p=P3.project([t.x,t.y,heightOf(t)+t.H+(t.where==='drawer'||t.where==='paws'?95:45)]);if(!p||p[2]>9000)continue;const w=30,x=p[0]-w/2,y=p[1]-8,c=t.level<20?'#e0523f':t.level<55?'#e9a23b':'#3fae74';fg.fillStyle='#ffffffe0';fg.beginPath();fg.roundRect(x-2,y-2,w+38,20,6);fg.fill();fg.strokeStyle='#10261c';fg.lineWidth=1.5;fg.strokeRect(x+2,y+2,w-6,12);fg.fillStyle='#10261c';fg.fillRect(x+w-3,y+5,2.5,6);fg.fillStyle=c;fg.fillRect(x+3.5,y+3.5,(w-9)*t.level/100,9);fg.fillStyle='#10261c';fg.fillText(Math.round(t.level)+'%',x+w+3,y+8.5)}
}
// ---- checks for the tests
const audit={on:false,n:0,joints:0,wall:1e9,gap:1e9}
function audit_(){
 if(audit.n%16)return;if(sim.q.some((q,i)=>!allowed(i,q))||sim.bad.some(b=>b))audit.joints++
 const b=bodyPose(),c=Math.cos(b[2]*D),s=Math.sin(b[2]*D);for(const [x,y] of HULL){const p=[b[0]+c*x-s*y,b[1]+s*x+c*y];for(const q of solids)if(q[1]!==PLATE.y0){const g=boxGap(q,...p);if(g<audit.wall){audit.wall=g;audit.at=[st.what,...sim.pose.map(Math.round)].join()}};if(st.person)audit.gap=Math.min(audit.gap,who.dist([p[0],p[1],40]))}
}
room();models();scene.centre=[50,-200,300];scene.radius=2500;scene.sun=norm([-.35,-.7,1]);Object.assign(view,VIEWS.Room,{at:VIEWS.Room.at.slice(),min:350,max:9000})
page();app.speed=2;deal();marks();P3.start()
return {st,things,by,audit,deal,start,clock,decide,planStroke,seatsFor,survey,
 report:()=>({clock:clock(),t:Math.round(st.time),what:st.what,ended:st.ended,trips:st.trips,given:st.given,asks:st.asks,strokes:st.strokes,slips:st.slips,nudges:st.nudges,forced:st.forced,fails:st.fails,levels:things.map(t=>t.id+' '+Math.round(t.level)+' '+t.where).join(', '),joints:audit.joints,wall:Math.round(audit.wall),gap:Math.round(audit.gap),at:audit.wall<4?audit.at:''})}
})()
