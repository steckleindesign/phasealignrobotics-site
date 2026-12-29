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
const SEAT=[-420,470,COUCH.seat],who=makePerson({pose:'sitting',at:SEAT,turn:0,seat:COUCH.seat,shirt:'#e2d6bd',trousers:'#3f4d60',hair:'#241a15',cell:13})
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
 if(!(yield* goTo([b.x,SEATED-130,90]))){say('It cannot get to the station. Something is in the way.');t.hold=st.T+.5;yield* P3.wait(3);return false}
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
 const b=BAYS[t.where],from=t.where;st.what='Fetching '+t.the;if(!(yield* goTo([b.x,SEATED-130,90]))){say('Something is in the way of the station. It will try '+t.the+' again in an hour.');t.hold=t.skip=st.T+1;yield* P3.wait(3);return false}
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
 if(plate&&full(plate)){if(!night&&st.back&&!(st.T<plate.hold))return {do:'return',t:plate};if(next&&!(st.T<plate.hold))return {do:'park',t:plate}}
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
 if(j.do==='bank'){phase(5);const o=j.t;say(o?Cap(o.the)+' is low'+(o.tells?' ('+Math.round(o.level)+' %)':': its warning light is on')+'. It does not go in the drawer or on the plate, so here comes the power bank.':'Bringing you a charger: the power bank, with its own short lead.');st.bank=true;if(yield* collect(by.bank)){if(yield* deliver())st.bank=false;else{by.bank.hold=st.T+1;say('There is no room to stand beside your feet. It will try again in an hour.');yield* P3.wait(2)}}if(o)o.skip=st.T+4;return}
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
/** An evening room: smoky green walls, a honey-coloured sofa, three lamps. What is new stands outside X0..X1 or hangs on the wall. */
function room(){
 const Q=DECOR,L=DECOR_LIVING,W=900,LEFT=-2700,RIGHT=2850,C_=COUCH,OAK='#96693f',cx=(TABLE.x0+TABLE.x1)/2,cy=(TABLE.y0+TABLE.y1)/2,wall='#7f8f86'
 Q.planks({x0:LEFT,y0:-3200,x1:RIGHT,y1:W,w:142,l:1700,color:'#b08558',vary:.10,seed:12})
 Q.wall({from:[RIGHT,W],to:[LEFT,W],color:wall,panel:860,panelColor:'#e9e3d3',h:2600});Q.wall({from:[LEFT,W],to:[LEFT,-3200],color:'#77877e',panel:860,panelColor:'#e4decd',h:2600});Q.wall({from:[RIGHT,-3200],to:[RIGHT,W],color:'#77877e',panel:860,panelColor:'#e4decd',h:2600})
 // two windows in one place: the garden by day, lit houses by night. showThings() darkens the first and changes over to the second.
 const w_={at:[-480,W,1130],w:1200,h:1120,curtains:'#b5654a',rod:'#c9a259',closed:.12,seed:5};lamps.day=Q.window(w_);lamps.night=Q.window({...w_,view:'night'});for(const o of lamps.day)o.lit=o.emit;for(const o of lamps.night)o.visible=false
 Q.rug({...RUG,z:0,t:RUG.h,style:'border',c:['#dccfb4','#8f4a3a','#33475c','#c79a4e'],seed:4})
 L.couch({x0:C_.x0-130,x1:C_.x1+130,y0:C_.y0,y1:C_.y1,seat:C_.seat,back:860,arm:620,armL:130,armR:130,n:2,gap:95,backD:225,style:'roll',fabric:'#c09a62',mat:'velvet',walk:true,legs:'#4a3020',legIn:70,brassFeet:true})
 L.cushionAt({at:[C_.x0+190,470,C_.seat],turn:20,color:'#2f5f5c',mat:'velvet',s:420,lean:-24,seed:5});L.cushionAt({at:[C_.x1-190,490,C_.seat],turn:-18,color:'#b5654a',mat:'linen',s:390,lean:-22,seed:9})
 Q.throwOver({at:[C_.x1+65,470,0],turn:90,x0:-170,x1:170,path:[[-76,300],[-74,540],[-60,596],[-30,622],[0,626],[30,622],[60,596],[74,540],[76,380]],color:'#e6dcc4',stripes:'#c08a62',seed:2})
 Q.table({at:[cx,cy,0],w:TABLE.x1-TABLE.x0,d:TABLE.y1-TABLE.y0,h:TABLE.z,inset:40,lr:18,splay:0,color:OAK,mat:'walnut'})
 Q.bookStack({at:[-325,-865,TABLE.z],n:2,scale:.8,seed:4,colors:['#8f4a3a','#33475c']});Q.mug({at:[-800,-880,TABLE.z],r:36,h:84,color:'#e9e2d2',drink:'#5a3520',turn:200})
 // the lamps
 lamps.shade=L.slimLamp({at:[-1615,740,0],h:1580,r:80,rs:185}).shade
 Q.cabinet({at:[-2330,680,0],w:620,d:380,h:720,color:OAK,mat:'walnut',rows:[['d'],['c','c']],split:[.3,.7],legs:120});lamps.table=Q.tableLamp({at:[-2400,690,720],h:440,on:true,color:'#2f5f5c'});L.photo({at:[-2170,640,720],turn:-14,w:120,h:155,people:3,seed:4})
 L.couch({at:[-2280,-640,0],turn:64,x0:-410,x1:410,y0:-400,y1:400,seat:430,back:880,arm:600,armL:125,armR:125,n:1,gap:100,fabric:'#4c6a68',mat:'velvet',buttons:true,legs:'#4a3020',brassFeet:true});L.cushionAt({at:[-2170,-590,430],turn:64,color:'#c79a4e',s:360,lean:-20,seed:6})
 // over the station a shelf, the clock, and on the right a tall bookcase and a chest with the third lamp
 Q.piece({at:[1145,W,1120]},to=>{to(Q.wood(OAK,Q.X,'walnut'),roundBox([-430,-190,0],[430,0,26],4,2));to(Q.M.brass,...[-300,300].map(x=>tube([[x,-6,-110],[x,-10,-6],[x,-150,-4]],5,8)));Q.books(to,-390,-165,26,330,{seed:6,h:190,d:130})});Q.plant({at:[1480,805,1146],h:230,r:56,kind:'trailing',color:'#c79a4e',potMat:'ceramic'});Q.candle({at:[1170,800,1146],on:true,glass:'#b5654a'});Q.candle({at:[1260,790,1146],on:true,h:60,glass:'#e9e2d2'})
 L.clockFace({at:[1145,W,1620],r:150,color:'brass'});lamps.h=P3.put(L.hourHand(),{color:'#2f2a26',mat:'metal',cast:false,hide:e=>e[1]>880});lamps.m=P3.put(L.minuteHand(),{color:'#2f2a26',mat:'metal',cast:false,hide:e=>e[1]>880})
 Q.bookshelf({at:[2330,735,0],w:820,d:300,h:1960,n:5,color:OAK,mat:'walnut',seed:6});Q.plant({at:[2330,300,0],h:820,r:135,kind:'snake',color:'#b5654a',seed:3})
 Q.picture({at:[C_.x0-520,W,1640],w:430,h:540,art:'hills',frame:'brass'});Q.picture({at:[560,W,1560],w:360,h:460,art:'abstract',frame:'brass',colors:['#b5654a','#c79a4e','#2f5f5c','#33475c'],seed:8});Q.socket({at:[700,W,300]});Q.picture({at:[LEFT,-700,1560],turn:90,w:700,h:520,art:'fruit',frame:'brass'})
 station();basket()
 who.body=L.sitter({at:SEAT,feetX:122,feetY:-450,man:true,top:'shirt',shirt:'#e2d6bd',trousers:'#3f4d60',hair:'#241a15',hairStyle:'short',beard:'short',skin:'#c08560',socks:'#b5654a',age:.35})
}
/** The charging station: a slim dark plate, low oak rails that guide things in, an oak back board with a brass line and a lamp for each place. */
function station(){
 const Q=DECOR,P=PLATE,WOOD='#b98552',pl=(g,o)=>P3.put(g,o)
 pl(roundBox([P.x0,P.y0,0],[P.x1,888,P.h],1,2),{color:'#33393d',mat:'plastic',rough:.5});pl(merge([box([P.x0+5,P.y0+4,P.h-.4],[P.x1-5,P.y0+7,P.h+.15]),box([P.x0+5,P.y0+4,P.h-.4],[P.x0+8,840,P.h+.15]),box([P.x1-8,P.y0+4,P.h-.4],[P.x1-5,840,P.h+.15])]),{color:'#c9a259',mat:'brass',cast:false})
 pl(roundBox([P.x0,848,0],[P.x1,888,150],9,4),{color:WOOD,mat:'oak',grain:Q.X});pl(merge([box([P.x0+16,846.8,128],[P.x1-16,849,130.4])]),{color:'#c9a259',mat:'brass',cast:false})
 const rails=[];for(const b of Object.values(BAYS))for(const s of [-1,1])rails.push(roundBox([b.x+s*43-(s<0?5:0),P.y0+18,1],[b.x+s*43+(s>0?5:0),848,9],2.2,2));pl(merge(rails),{color:'#cf9f68',mat:'oak',grain:Q.Y})
 for(const [k,b] of Object.entries(BAYS)){const y=SEATED+AHEAD;if(k!=='rest'){pl(P3.cylinder([b.x,y,1.4],[b.x,y,2.3],30,40),{color:'#272c2f',mat:'rubber',cast:false});pl(merge([ring([b.x,y,2.3],25,1.1,[0,0,1],40),ring([b.x,y,2.3],17.5,1.1,[0,0,1],34),ring([b.x,y,2.3],10,1.1,[0,0,1],26)]),{color:'#e0a93b',mat:'brass',cast:false})}else pl(merge([-1,0,1].map(e=>roundBox([b.x-26,y+e*22-3,1.6],[b.x+26,y+e*22+3,2.6],.5,1))),{color:'#5d666a',mat:'rubber',cast:false})
  pl(roundBox([b.x-27,843.5,93],[b.x+27,849,109],4,2),{color:'#c9a259',mat:'brass',cast:false});lamps[k]=pl(roundBox([b.x-23,842,97],[b.x+23,846,105],3,2),{color:'#5b6a63',mat:'gloss',cast:false})}
 pl(tube([[P.x0+3,872,20],[P.x0-26,874,8],[P.x0-60,880,40],[P.x0-88,889,180],[P.x0-90,890,276]],3.2,7),{color:'#2b2f32',mat:'rubber'});pl(roundBox([P.x0-108,868,262],[P.x0-72,889,296],5,2),{color:'#2b2f32',mat:'plastic',cast:false})
}
/** A small woven basket of charging leads. */
function basket(){
 const Q=DECOR,[x,y]=BASKET,coil=(a,b,z,r,c,t=0)=>Q.piece({at:[a,b,z],tip:t},to=>{const P=[];for(let k=0;k<=96;k++){const u=k/96*4*2*Math.PI,q=r-6*Math.sin(u*.27+r)-k*.05;P.push([Math.cos(u)*q,Math.sin(u)*q*.86,k*.24+3*Math.sin(u*1.3)])}to({color:c,mat:'rubber'},tube(P,3,6),tube([P[96],[P[96][0]-16,P[96][1]+18,34],[P[96][0]-22,P[96][1]+30,48]],3,6));const e=P[96];to({color:'#d9dcdc',mat:'metal'},roundBox([e[0]-28,e[1]+27,46],[e[0]-17,e[1]+34,66],1.4,1));to({color:'#8f4a3a',mat:'cloth'},ring([r*.9,0,8],8,3,[0,1,0],14))})
 Q.basket({at:[x,y,0],r:108,h:160,color:'#c39a63',handles:false});coil(x-26,y+8,136,62,'#2b2f33',8);coil(x+30,y-16,152,54,'#efe9dc',-10);coil(x-4,y+34,158,46,'#b5654a',12)
}
function models(){
 const Q=DECOR,L=DECOR_LIVING
 parts.phone=L.phone({l:150,w:72,h:9,color:'#2b5f86'})
 parts.buds=Q.piece({},to=>{const c={color:'#f3f0e8',mat:'gloss',rough:.22};to(c,roundBox([-31,-24,0],[31,24,13.3],10,5),roundBox([-31,-24,13.9],[31,24,22],8,5));to({color:'#8f8b80',mat:'plastic'},roundBox([-30,-23,12.8],[30,23,14.4],9,4));to(Q.M.chrome,roundBox([-9,22.6,9],[9,24.3,18],.8,1));to({color:'#5fd08d',mat:'flat',emit:.7},cylinder([0,-24.4,7],[0,-23.6,7],1.5,10))})
 parts.reader=Q.piece({},to=>{to({color:'#33383d',mat:'rubber'},roundBox([-84,-59,0],[84,59,7.6],4,3));to({color:'#262a2e',mat:'plastic'},roundBox([-82,-57,6.6],[82,57,8],1.4,2));to({color:'#e2dfd2',mat:'paper'},box([-66,-51,7.4],[74,51,8.25]));to({color:'#57564f',mat:'print'},box([-58,-20,8.2],[-54,22,8.5]),...Array.from({length:14},(_,k)=>box([-46+k*8.3,-43,8.2],[-43.6+k*8.3,43-(k%5===4?38:k%3*4),8.42])));to({color:'#7d8387',mat:'plastic'},roundBox([-78,-9,7.6],[-72,9,8.6],.6,1))})
 parts.pad=Q.piece({},to=>{const c={color:'#7466ae',mat:'plastic'};to(c,cushion([0,8,30],[60,38,18],.62,.9,22),cushion([-54,-14,27],[23,40,20],.9,.95,18),cushion([54,-14,27],[23,40,20],.9,.95,18));to({color:'#4d4380',mat:'rubber'},cushion([-58,-24,26],[20.6,29,18.6],.9,.95,16),cushion([58,-24,26],[20.6,29,18.6],.9,.95,16));to({color:'#22252a',mat:'rubber'},...[-24,24].flatMap(x=>[Q.lathe(x,2,[[0,42],[13,42],[13,46],[5,47],[5,52],[10,53],[10.6,56],[8,57],[0,55.4]],24)]),...[-1,1].map(e=>roundBox([e*46-19,42,28],[e*46+19,51,38],4,2)));to({color:'#e9e4d8',mat:'plastic'},roundBox([-58,16,44],[-34,23,49.5],1.6,1),roundBox([-49.5,8,44],[-42.5,31,49.5],1.6,1));to({color:'#c9a259',mat:'metal'},ring([-24,2,46.4],13.4,.9,[0,0,1],24),ring([24,2,46.4],13.4,.9,[0,0,1],24));[['#d9574a',46,28],['#e9b64a',54,20],['#5fae7a',46,12],['#5a8fc4',38,20]].forEach(([k,x,y])=>to({color:k,mat:'gloss'},cushion([x,y,46.5],[4.4,4.4,3.6],1,.7,10)));to({color:'#3a3358',mat:'rubber'},...[-9,9].map(x=>roundBox([x-3.4,18,46],[x+3.4,21,49],1.2,1)))})
 parts.pad.push(parts.pad.led=put(roundBox([-5,24,47],[5,28,49.4],1,1),{color:'#d0332a',mat:'gloss',cast:false}))
 parts.bank=Q.piece({},to=>{to({color:'#e07a2f',mat:'rubber'},roundBox([-52,-34,0],[52,34,13],5.5,4));to({color:'#c4621d',mat:'rubber'},roundBox([-46,-28,12.3],[46,14,13.3],1,1));to({color:'#22262a',mat:'metal'},...[-16,4].map(y=>roundBox([50.8,y-6,4],[52.4,y+6,9],1,1)));to({color:'#22252a',mat:'rubber'},tube([[50,-20,7],[59,-21,7.5],[65,-12,8],[66,0,8.5],[65,12,8.5],[59,19,8],[50,20,7]],2.4,8));to({color:'#fff4d0',mat:'flat',emit:.8},...[0,1,2,3].map(k=>cylinder([-40+k*8,24,12.8],[-40+k*8,24,13.5],2,12)))})
}
const cam={follow:false,shown:0,auto:false}
function showThings(){
 for(const t of things){
  const z=heightOf(t);if(t.where==='drawer')fromRel(t);if(t.where==='paws')fromRel(t)
  let m=mul(move(t.x,t.y,z),turnZ(t.a));if(t.tilt)m=mul(m,mul(move(0,-t.W*.14,0),mul(turnX(t.tilt),move(0,t.W/2,0))))
  for(const o of parts[t.id])o.model=m
 }
 parts.pad.led.emit=by.pad.level<15&&(performance.now()%1000<500)?1.6:0
 const h=hour(),n=clamp(h>=21||h<5.5?1:h>=16.5?(h-16.5)/4.5:h<8?(8-h)/2.5:0,0,1),dark=Math.round(n*24)/24,on=st.person?1:.45
 if(dark!==lamps.dark){lamps.dark=dark;const S=scene,k=1-dark,night=dark>.8;S.sunlight=[.40+.74*k,.30+.72*k-.10*dark*k,.21+.66*k-.24*dark*k];S.skylight=[.31+.12*k,.275+.19*k,.25+.26*k];S.floorlight=[.21+.075*k,.165+.085*k,.125+.09*k];S.sky=blend('#cfd2c8','#5d594c',dark)
  for(const o of lamps.day){o.visible=!night;if(o.lit>.05)o.emit=o.lit*(1-.75*dark)}for(const o of lamps.night)o.visible=night;S.panes=dark<.25?lamps.beam:null}
 const p=clamp(.25+n*1.1,0,1);lamps.shade.emit=on*(.25+.55*p);lamps.table.forEach(o=>{if(o.emit>.3)o.emit=.35+.4*p});scene.lamps=[{p:[-1615,690,1400],color:'#ffcf8f',power:2.1*p*on,reach:3000},{p:[-2400,640,1010],color:'#ffcf8f',power:1.3*p,reach:1900},{p:[1215,760,1260],color:'#ffb56a',power:.8*p,reach:1100},{p:[-420,300,2050],color:'#ffd9a6',power:1.5*p*on,reach:3800}]
 lamps.h.model=mul(move(1145,882,1620),lift(-h*30));lamps.m.model=mul(move(1145,882,1620),lift(-(h%1)*360))
 for(const k of ['charge','rest','dock']){const t=things.find(o=>o.where===k),c=!t?'#5b6a63':k==='rest'?'#8fa39b':!aligned(t,BAYS[k])?'#d0332a':t.level>=98?'#4fd68a':'#ffb347';if(lamps[k].color!==c)lamps[k].paint(c);lamps[k].emit=t?.9:0}
 if(who.body.on!==st.person)who.body.show(st.person)
}
const blend=(a,b,t)=>'#'+[1,3,5].map(k=>Math.round(parseInt(a.slice(k,k+2),16)*(1-t)+parseInt(b.slice(k,k+2),16)*t).toString(16).padStart(2,'0')).join('')
const VIEWS={Room:{az:-80,el:19,dist:4900,at:[40,-60,470]},Station:{az:-108,el:27,dist:1700,at:[1080,620,110]},'By your feet':{az:-58,el:20,dist:2300,at:[-420,-60,260]},'From above':{az:-90,el:86,dist:5600,at:[0,-250,0]}}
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
 for(const t of things){const d=document.createElement('div');d.innerHTML='<label for="l-'+t.id+'" style="display:flex;justify-content:space-between;font-size:14px;margin-top:9px"><span>'+t.name+'</span><b></b></label><input id="l-'+t.id+'" type="range" min="1" max="100" style="width:100%;accent-color:#9ad3b4;margin:2px 0"><small></small>';$('#levels').append(d);t.ui={b:d.querySelector('b'),i:d.querySelector('input'),s:d.querySelector('small')};t.ui.i.oninput=()=>{t.level=+t.ui.i.value;t.skip=0}}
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
const first_=scene.objects.length;room();models();DECOR_LIVING.join(first_,parts,lamps,who.body.objects(),who.body.parts.map(q=>q.obj));scene.centre=[50,-200,300];scene.radius=2850;scene.sun=norm([-.42,-.66,.9]);DECOR.sunbeam({u:-300,z:900,w:1400,h:1200,k:.45});lamps.beam=scene.panes;Object.assign(view,VIEWS.Room,{at:VIEWS.Room.at.slice(),min:350,max:9000})
page();app.speed=2;deal();marks();P3.start()
return {st,things,by,audit,deal,start,clock,decide,planStroke,seatsFor,survey,
 report:()=>({clock:clock(),t:Math.round(st.time),what:st.what,ended:st.ended,trips:st.trips,given:st.given,asks:st.asks,strokes:st.strokes,slips:st.slips,nudges:st.nudges,forced:st.forced,fails:st.fails,levels:things.map(t=>t.id+' '+Math.round(t.level)+' '+t.where).join(', '),joints:audit.joints,wall:Math.round(audit.wall),gap:Math.round(audit.gap),at:audit.wall<4?audit.at:''})}
})()
