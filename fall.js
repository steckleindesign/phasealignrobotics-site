'use strict'
// "Your phone, when you have fallen": a living room, a person lying on the floor who cannot get up, a phone somewhere. Loaded after
// play3d.js. mm, degrees, newtons, z up; the back wall is at +y. Different every time.
// Worked out here, not drawn by hand: how the person lies and what the free hand can reach, the way through whatever is lying about,
// the paw strokes that move the phone (friction against friction), the felt strip that is pulled off the table and the phone's fall,
// and where the robot can sit so that the phone ends up by the hand while it keeps its distance from the person.
const FALL=(()=>{
const {box,roundBox,cushion,cylinder,ring,tube,merge,moved,refresh,view,scene,bot,app,TICK,mix,wrap}=P3
const live=!!gl,put=live?P3.put:(g,o={})=>({model:P3.ONE,visible:true,...o,paint(c){this.color=c}})
let seed=(Math.random()*2**31)|0
const rnd=()=>{seed=seed+0x6D2B79F5|0;let t=Math.imul(seed^seed>>>15,1|seed);t=t+Math.imul(t^t>>>7,61|t)^t;return ((t^t>>>14)>>>0)/4294967296}
const between=(a,b)=>a+(b-a)*rnd(),chance=p=>rnd()<p,pick=a=>a[Math.floor(rnd()*a.length)]
// ---- a person who can be posed: one smooth skin over a set of bones, bent by the bones every time the pose changes.
// A stand-in for scale and distance, not a model of a person. mm. In its own rest pose it stands, faces -y, side 1 is at +x.
// Pose: {at:[x,y,z] pelvis, up, lat (pelvis: towards the chest, towards side 1), upC, latC (chest), upH, latH (head),
//        hands:[{to,pole,dir,palm}×2], feet:[{to,pole,dir}×2], sh:[[x,y,z]×2] shift of the shoulders}; index 0 is side 1.
const FIG=FIGURE                                           // the person: play3d-figure.js
// ---- lying on the floor, head towards +y. free: which hand can take the phone.
const LIE={
 side:{name:'on your side',p:{at:[0,0,176],up:[0,1,0],lat:[.05,0,-1],upC:[0,.999,.03],latC:[.3,0,-.95],upH:[.12,.85,-.55],latH:[.15,0,-1],sh:[[-45,-30,10],[-20,0,0]],
  hands:[{to:[430,640,34],pole:[.2,.5,-1],dir:[.8,.6,-.04],palm:[0,0,-1]},{to:[290,330,42],pole:[.2,-.5,1],dir:[.9,.3,-.1],palm:[0,0,-1]}],feet:[{to:[150,-570,46],pole:[1,0,0],dir:[.85,-.5,0]},{to:[330,-430,62],pole:[1,.1,-.2],dir:[.85,-.5,-.1]}]}},
 side2:{name:'on your side',p:{at:[0,0,176],up:[0,1,0],lat:[.05,0,-1],upC:[0,.999,.03],latC:[.3,0,-.95],upH:[.12,.85,-.55],latH:[.15,0,-1],sh:[[-45,-30,10],[-20,0,0]],
  hands:[{to:[215,650,36],pole:[1,-.6,-.3],dir:[-.25,1,.05],palm:[0,0,-1]},{to:[320,380,42],pole:[.2,-.5,1],dir:[.9,.3,-.1],palm:[0,0,-1]}],feet:[{to:[60,-690,46],pole:[1,0,0],dir:[.85,-.5,0]},{to:[210,-560,62],pole:[1,.1,-.2],dir:[.85,-.5,-.1]}]}},
 front:{name:'face down',p:{at:[0,0,106],up:[0,1,0],lat:[-1,0,0],upC:[0,1,.0],latC:[-1,0,0],upH:[.02,1,-.02],latH:[-.4,0,-.92],sh:[[0,0,0],[0,0,0]],
  hands:[{to:[-290,20,38],pole:[-1,0,.3],dir:[-.1,-1,-.05],palm:[0,0,1]},{to:[380,640,36],pole:[1,-.3,0],dir:[-.1,1,-.04],palm:[0,0,-1]}],feet:[{to:[-125,-815,56],pole:[-.2,0,-1],dir:[-.1,-1,-.12]},{to:[250,-640,54],pole:[1,.2,0],dir:[.3,-1,-.12]}]}},
 back:{name:'on your back',p:{at:[0,0,106],up:[0,1,0],lat:[1,0,0],upC:[0,1,.03],latC:[1,0,0],upH:[0,1,-.03],latH:[.95,0,-.3],sh:[[0,0,0],[0,0,0]],
  hands:[{to:[540,380,36],pole:[.4,-1,0],dir:[.9,-.25,-.04],palm:[0,0,-1]},{to:[-60,150,222],pole:[-1,0,-.3],dir:[.95,.2,-.12],palm:[0,0,-1]}],feet:[{to:[140,-480,56],pole:[.1,0,1],dir:[.1,-1,-.1]},{to:[-115,-815,58],pole:[0,0,1],dir:[-.2,-.35,.93]}]}},
}
// ---- getting about: a map of how much room there is round every spot, and a search over place and heading with the robot's outline
const boxGap=(b,x,y)=>{const u=Math.max(b[0]-x,x-b[2]),v=Math.max(b[1]-y,y-b[3]);return u>0&&v>0?Math.hypot(u,v):Math.max(u,v)}
const HULL=(()=>{                                          // the robot's outline from above: legs stepping and sitting, body, drawer
 const pts=[[98,-40],[98,40],[-69,-76],[-69,76]];for(const h of [34,.3])legs.forEach((_,i)=>{for(const dx of h>1?[-12,0,12]:[0]){const n=home(i),q=place(i,[n[0]+dx,n[1],-h]);if(q)for(const b of boxes(i,q))for(const s of [-1,1])for(const t of [-1,1])for(const r of [-1,1])pts.push([0,1].map(k=>b.c[k]+s*b.e[0]*b.u[0][k]+t*b.e[1]*b.u[1][k]+r*b.e[2]*b.u[2][k]))}})
 pts.sort((a,b)=>a[0]-b[0]||a[1]-b[1]);const half=l=>{const o=[];for(const p of l){while(o.length>1&&(o[o.length-1][0]-o[o.length-2][0])*(p[1]-o[o.length-2][1])-(o[o.length-1][1]-o[o.length-2][1])*(p[0]-o[o.length-2][0])<=0)o.pop();o.push(p)}o.pop();return o}
 const h=[...half(pts),...half(pts.slice().reverse())],out=[[60,0],[-60,0]];h.forEach((p,n)=>{const q=h[(n+1)%h.length],m=Math.ceil(Math.hypot(q[0]-p[0],q[1]-p[1])/30);for(let k=0;k<m;k++)out.push([p[0]+(q[0]-p[0])*k/m,p[1]+(q[1]-p[1])*k/m])});return out
})()
/** area: [x0,y0,x1,y1]. still(): list of boxes [x0,y0,x1,y1] and circles [x,y,r] that do not move. people(): figures. extra(x,y): room to things that do. */
function makeNav({area:[X0,Y0,X1,Y1],still,people,keep=60,extra=()=>1e9,carried=()=>null}){
 const G=45,NX=Math.floor((X1-X0)/G)+1,NY=Math.floor((Y1-Y0)/G)+1,NA=16,g=22,nx=Math.ceil((X1-X0)/g)+1,ny=Math.ceil((Y1-Y0)/g)+1,fixed=new Float32Array(nx*ny),free=new Float32Array(nx*ny),N={moved:false}
 /** Call when furniture or people have moved. */
 N.build=()=>{
  const S=still(),B=S.filter(s=>s.length===4),C=S.filter(s=>s.length===3)
  for(let j=0;j<ny;j++)for(let i=0;i<nx;i++){const x=X0+i*g,y=Y0+j*g;let d=Math.min(x-X0,X1-x,y-Y0,Y1-y);for(const b of B)d=Math.min(d,boxGap(b,x,y)-14);for(const c of C)d=Math.min(d,Math.hypot(x-c[0],y-c[1])-c[2]-14);fixed[j*nx+i]=d}
  for(const P of people())for(const [a,b,ra,rb] of P.caps){   // only spots near a part of the body; heights up to where the robot's back is
   const R=Math.max(ra,rb),m=R+keep+150,i0=Math.max(0,Math.floor((Math.min(a[0],b[0])-m-X0)/g)),i1=Math.min(nx-1,Math.ceil((Math.max(a[0],b[0])+m-X0)/g)),j0=Math.max(0,Math.floor((Math.min(a[1],b[1])-m-Y0)/g)),j1=Math.min(ny-1,Math.ceil((Math.max(a[1],b[1])+m-Y0)/g)),dx=b[0]-a[0],dy=b[1]-a[1],dz=b[2]-a[2],ll=dx*dx+dy*dy+dz*dz||1
   for(let j=j0;j<=j1;j++)for(let i=i0;i<=i1;i++){const x=X0+i*g-a[0],y=Y0+j*g-a[1];let d=1e9;for(let z=15;z<=130;z+=38){const e=z-a[2];let t=(x*dx+y*dy+e*dz)/ll;t=t<0?0:t>1?1:t;d=Math.min(d,Math.hypot(x-dx*t,y-dy*t,e-dz*t)-ra-(rb-ra)*t)}const k=j*nx+i;if(d-keep<fixed[k])fixed[k]=d-keep}
  }
  N.survey()
 }
 N.survey=()=>{for(let j=0;j<ny;j++)for(let i=0;i<nx;i++){const k=j*nx+i;let d=fixed[k];if(d>0)d=Math.min(d,extra(X0+i*g,Y0+j*g));free[k]=d}}
 const room=N.room=(x,y)=>{const u=(x-X0)/g,v=(y-Y0)/g;if(u<0||v<0||u>=nx-1||v>=ny-1)return -99;const i=Math.floor(u),j=Math.floor(v),a=u-i,b=v-j,F=free,k=j*nx+i;return (F[k]*(1-a)+F[k+1]*a)*(1-b)+(F[k+nx]*(1-a)+F[k+nx+1]*a)*b}
 const fits=N.fits=(p,more=0)=>{if(room(p[0],p[1])<100+more)return false;const c=Math.cos(p[2]*D),s=Math.sin(p[2]*D),e=carried();for(const [x,y] of HULL)if(room(p[0]+c*x-s*y,p[1]+s*x+c*y)<more)return false;if(e)for(const [x,y] of e)if(room(p[0]+c*x-s*y,p[1]+s*x+c*y)<more-30)return false;return true}
 const nodeOf=(i,j,a)=>(j*NX+i)*NA+a,poseOf=n=>{const a=n%NA,k=(n-a)/NA;return [X0+k%NX*G,Y0+Math.floor(k/NX)*G,P3.wrap(a*360/NA)]}
 N.flood=function*(from){
  const M=NX*NY*NA,cost=new Float32Array(M).fill(1e9),prev=new Int32Array(M).fill(-1),ok=new Int8Array(M),fit=n=>{if(!ok[n])ok[n]=fits(poseOf(n))?1:-1;return ok[n]>0}
  const i0=Math.round((from[0]-X0)/G),j0=Math.round((from[1]-Y0)/G),a0=Math.round(from[2]*NA/360);let s=-1,best=1e9
  for(let di=-4;di<=4;di++)for(let dj=-4;dj<=4;dj++)for(let da=-1;da<=1;da++){const i=i0+di,j=j0+dj;if(i<0||j<0||i>=NX||j>=NY)continue;const n=nodeOf(i,j,((a0+da)%NA+NA)%NA),q=poseOf(n),d=Math.hypot(q[0]-from[0],q[1]-from[1])+Math.abs(P3.wrap(q[2]-from[2]));if(d<best&&fit(n)){best=d;s=n}}
  if(s<0)return {cost,prev}
  const line=[[s]];cost[s]=0;let count=0
  for(let c=0;c<line.length;c++)if(line[c])for(const n of line[c]){
   if(cost[n]!==c)continue;if(++count%2500===0)yield
   const a=n%NA,k=(n-a)/NA,i=k%NX,j=(k-i)/NX,go=(m,w)=>{const t=c+Math.round(w);if(t<cost[m]&&fit(m)){cost[m]=t;prev[m]=n;(line[t]||(line[t]=[])).push(m)}}
   go(nodeOf(i,j,(a+1)%NA),24);go(nodeOf(i,j,(a+NA-1)%NA),24)
   for(let di=-1;di<=1;di++)for(let dj=-1;dj<=1;dj++){if(!di&&!dj||i+di<0||j+dj<0||i+di>=NX||j+dj>=NY)continue;const off=Math.abs(P3.wrap(Math.atan2(dj,di)/D-a*360/NA));go(nodeOf(i+di,j+dj,a),G*Math.hypot(di,dj)*(1+.6*off/180))}
  }
  return {cost,prev}
 }
 /** The reachable node nearest to a pose, close enough to step from it straight into the pose. */
 N.nodeBy=(F,p)=>{
  const i0=Math.round((p[0]-X0)/G),j0=Math.round((p[1]-Y0)/G),a0=Math.round(p[2]*NA/360);let best=null
  for(let di=-1;di<=1;di++)for(let dj=-1;dj<=1;dj++)for(let da=-1;da<=1;da++){const i=i0+di,j=j0+dj;if(i<0||j<0||i>=NX||j>=NY)continue;const n=nodeOf(i,j,((a0+da)%NA+NA)%NA);if(F.cost[n]>1e8)continue;const q=poseOf(n),c=F.cost[n]+2*Math.hypot(q[0]-p[0],q[1]-p[1])+2*Math.abs(P3.wrap(q[2]-p[2]));if(!best||c<best.c)best={n,c}}
  return best
 }
 N.wayTo=(F,n,last)=>{
  const all=[];for(let k=n;k>=0;k=F.prev[k])all.unshift(poseOf(k));if(last)all.push(last)
  const ok=(a,b)=>{const da=P3.wrap(b[2]-a[2]);if(Math.abs(da)>50)return false;const m=Math.ceil(Math.hypot(b[0]-a[0],b[1]-a[1])/16)+3;for(let k=0;k<=m;k++)for(const t of [k/m,Math.min(1,k/m*2)])if(!fits([a[0]+(b[0]-a[0])*k/m,a[1]+(b[1]-a[1])*k/m,a[2]+da*t],2))return false;return true}
  const out=[];let k=0;while(k<all.length-1){let j=Math.min(all.length-1,k+45);while(j>k+1&&!ok(all[k],all[j]))j--;out.push(all[j]);k=j}return out
 }
 N.along=function*(way,top=85){
  yield* standUp()
  for(let k=0;k<way.length;k++){const last=k===way.length-1;let n=0;while(!P3.drive(way[k],last?Math.min(70,top):top,last?4:12,last?1.5:7)){if(N.moved){sim.order=[0,0,0];while(!P3.still())yield;return false}if(++n>240*45)break;yield}}
  while(!P3.still())yield;return true
 }
 /** Walk to a pose. False if there is no way. */
 N.goTo=function*(p,top){for(let n=0;n<6;n++){N.moved=false;N.survey();const F=yield* N.flood(sim.pose),e=N.nodeBy(F,p);if(!e)return false;if(yield* N.along(N.wayTo(F,e.n,p),top))return true}return false}
 return N
}
/** A short walk into a pose. What counts as there grows slowly, so that it never dithers for the last millimetre. */
function* stepTo(p,top,close,angle){for(let n=0;!P3.drive(p,top,close*(1+n/1200),angle*(1+n/1200));n++)yield;while(!P3.still())yield}
function* sitDown(){set.height=.3;set.stance=20;sim.order=[0,0,0];while(Math.abs(sim.h-.3)>.05||!P3.still())yield;yield* P3.wait(.15)}
function* standUp(){if(set.height>5&&Math.abs(sim.h-34)<.1)return;set.height=34;set.stance=0;while(Math.abs(sim.h-34)>.05)yield;yield* P3.wait(.15)}
const sitting=()=>set.height<5
// ================= the room =================
const AREA=[-1900,-1500,1900,960],RUG={x0:-1150,x1:650,y0:-1150,y1:150,h:8}
const TABLE={x0:930,x1:1610,y0:300,y1:740,z:400},CHAIR=[-1780,170,-960,960],BOARD=[-420,690,760,960],LAMP=[-700,830,115],POT=[1745,830,120]
const tableLegs=[[TABLE.x0+35,TABLE.y0+35],[TABLE.x1-35,TABLE.y0+35],[TABLE.x0+35,TABLE.y1-35],[TABLE.x1-35,TABLE.y1-35]]
const PLATE={x:560,y:575,h:2},HOME=[120,555,-90]
const solids=[CHAIR,BOARD,...tableLegs.map(([x,y])=>[x-20,y-20,x+20,y+20])],rounds=[LAMP,POT]
const onRug=(x,y)=>x>RUG.x0&&x<RUG.x1&&y>RUG.y0&&y<RUG.y1
const plateAt=(x,y)=>Math.abs(x-PLATE.x)<62&&Math.abs(y-PLATE.y)<100
bot.ground=(x,y)=>onRug(x,y)?RUG.h:0

// ================= what lies about =================
// each thing is a set of bars [a, b, radius] in its own frame, put somewhere; those near the floor are in the robot's way
const clutter=[]
const WALKER=(()=>{const w=270,l=[],T=(...p)=>{for(let k=0;k<p.length-1;k++)l.push([p[k],p[k+1],13])};for(const s of [-1,1])T([s*w,-230,13],[s*w*.93,-120,800],[s*w*.93,60,835],[s*w,210,13]),T([s*w*.97,-190,300],[s*w*.97,160,300]);T([-w*.94,-125,760],[w*.94,-125,760]);T([-w*.97,-172,420],[w*.97,-172,420]);return l})()
const tipped=(bars,m)=>bars.map(([a,b,r])=>[at(m,a),at(m,b),r])
function lowPoints(bars){const o=[];for(const [a,b,r] of bars){const n=Math.ceil(P3.len(P3.sub(b,a))/40);for(let k=0;k<=n;k++){const p=mix(a,b,k/n);if(p[2]-r<118)o.push([p[0],p[1],r+3])}}return o}
const mats=(x,y,a)=>mul(move(x,y,0),turnZ(a))

// ================= the phone =================
// L x W x H (mm), kg; c: how far from its middle friction acts when it is turned on the spot
const phone={L:150,W:74,H:10,kg:.2,c:46,the:'the phone',x:0,y:0,z:0,a:0,th:0,where:'floor',rel:[0,0,0],mu:.3,lit:0}
const PAW={mu:.8,press:2.5,most:4},DRAWER_MU=.25           // rubber on the paw; how hard it presses first and at most (N); the drawer's floor. All assumed.
const strip={on:false,x:0,H:0,ph:0,held:-1,free:0,pull:0,X:null,V:null}      // the felt strip under the phone on the table: see below
const st={busy:false,time:0,what:'Resting',said:'',stage:-1,strokes:0,slips:0,forced:0,ended:'',tries:0,log:[],call:null,mode:'voice',hand:0,pose:'',gap:1e9,why:'',taken:false,strokesNow:0}
const LIMIT=300                                            // seconds after which it calls by itself if the phone is not in the hand
const friction=()=>onRug(phone.x,phone.y)?between(.32,.6):between(.2,.36)
const phoneZ=()=>phone.where==='drawer'||phone.where==='paws'?bot.z+sim.h+1.6:phone.where==='floor'?bot.ground(phone.x,phone.y)+(plateAt(phone.x,phone.y)?PLATE.h:0):phone.z
const phoneGap=(x,y)=>{const c=Math.cos(phone.a*D),s=Math.sin(phone.a*D),dx=x-phone.x,dy=y-phone.y;return boxGap([-phone.L/2,-phone.W/2,phone.L/2,phone.W/2],c*dx+s*dy,-s*dx+c*dy)}
const say=t=>{st.said=t;const e=$('#task');if(e)e.textContent=t}

// ================= the person =================
const who=FIG.make({top:'cardigan',hairStyle:'bun',glasses:true,shirt:'#8a6f92',trousers:'#5c6470',socks:'#d9c7a8',age:.8})
let body=null,rest=null                                    // the pose now, and the pose the free arm goes back to
/** A lying pose put somewhere in the room, perhaps mirrored. */
function layDown(kind,flip,x,y,turn,z){
 const P=JSON.parse(JSON.stringify(LIE[kind].p)),c=Math.cos(turn*D),s=Math.sin(turn*D),d=v=>{const u=flip?-v[0]:v[0];return [c*u-s*v[1],s*u+c*v[1],v[2]]},p=v=>{const q=d(v);return [q[0]+x,q[1]+y,q[2]+z]}
 P.at=p(P.at);for(const k of ['up','upC','upH'])P[k]=d(P[k]);for(const k of ['lat','latC','latH']){P[k]=d(P[k]);if(flip)P[k]=P[k].map(v=>-v)}
 for(const h of P.hands){h.to=p(h.to);h.pole=d(h.pole);h.dir=d(h.dir);h.palm=d(h.palm)}for(const f of P.feet){f.to=p(f.to);f.pole=d(f.pole);f.dir=d(f.dir)}
 if(flip){P.hands.reverse();P.feet.reverse();P.sh=[P.sh[1],P.sh[0]].map(v=>[-v[0],v[1],v[2]])}
 P.floor=z;return P
}
const handAt=()=>who.J['hand'+st.hand],shoulder=()=>who.J['shoulder'+st.hand],armOf=k=>['ua'+k,'fa'+k,'hand'+k]
const REACH=230                                             // how far from where it lies the free hand can comfortably be moved: assumed
/** Could the free hand close on a phone lying here, without the person having to roll over? */
function inReach(x,y){
 const H=rest.J['hand'+st.hand],S=rest.J['shoulder'+st.hand],d=Math.hypot(x-S[0],y-S[1]);if(Math.hypot(x-H[0],y-H[1])>REACH||d<200||Math.hypot(d,S[2]-40)>FIG.UA+FIG.FA+55)return false
 return who.dist([x,y,20],armOf(st.hand))>75
}

// ================= the felt strip =================
// The phone's place on the table is a strip of felt whose narrow tail hangs over the edge, with a ring at its end. The strip cannot stretch: when the claw
// takes the tail further than it is long, the part on the table slides, and the phone on it rides along until its middle is past the edge.
const NS=46,DS=12,TAIL=325,EDGE=TABLE.y0                   // points along the strip, their spacing; how much of it is tail; the table's edge
const RINGZ=()=>TABLE.z-strip.H
function layStrip(x,hang){Object.assign(strip,{on:true,x,H:hang,held:-1,pull:0});strip.X=[];strip.V=[];strip.quiet=0;for(let k=0;k<NS;k++){const s=k*DS;strip.X.push(s<=hang?[x,EDGE-3,TABLE.z-(hang-s)]:[x,EDGE+s-hang,TABLE.z+1.5]);strip.V.push([0,0,0])}strip.was=strip.X.map(p=>p.slice())}
function stripStep(h,claw){
 const S=strip;if(!S.on)return
 if(S.held<0){if(S.quiet>.4){S.pull=0;return}}else S.quiet=0
 if(S.held>=0){const A=[S.x,EDGE-2,TABLE.z],need=P3.len(P3.sub(claw,A)),have=S.H-S.held*DS;if(need>have){const more=Math.min(need-have,NS*DS-60-S.H);S.H+=more;if(phone.where==='strip'){phone.y-=more;S.v=more/h;S.pull=.35*(phone.kg+.03)*9.81*1.6}else S.pull=.2}else S.pull=Math.max(0,S.pull-h*3)}else S.pull=0
 const X=S.X
 for(let k=0;k<NS;k++){const s=k*DS,p=X[k];if(s>S.H){p[0]+=(S.x-p[0])*.2;p[1]=EDGE+s-S.H;p[2]=TABLE.z+1.5;S.V[k]=[0,0,0];continue}
  if(k===S.held){X[k]=claw.slice();S.V[k]=[0,0,0];continue}const v=S.V[k];v[2]-=9810*h;const f=1-7*h;for(let c=0;c<3;c++){v[c]*=f;p[c]+=v[c]*h}}
 const old=X.map(p=>p.slice())
 for(let it=0;it<14;it++){
  for(let i=0;i<NS-1;i++){const k=it%2?i:NS-2-i,a=X[k],b=X[k+1],fa=k===S.held||k*DS>S.H?0:1,top=(k+1)*DS>S.H,fb=k+1===S.held||top?0:1;if(!fa&&!fb)continue
   const B=top?[S.x,EDGE-2,TABLE.z]:b,L=top?Math.max(.5,S.H-k*DS):DS,d=P3.sub(B,a),l=P3.len(d)||1,g=(l-L)/l/(fa+fb);for(let c=0;c<3;c++){if(fa)a[c]+=d[c]*g;if(fb)b[c]-=d[c]*g}}
  for(let k=1;k<NS-1;k++){if((k+1)*DS>S.H||k===S.held)continue;const a=X[k-1],b=X[k],c=X[k+1];for(let q=0;q<3;q++)b[q]+=((a[q]+c[q])/2-b[q])*.12}
  for(let k=0;k<NS;k++)if(k*DS<=S.H&&k!==S.held){const p=X[k],g=bot.ground(p[0],p[1])+2;if(p[2]<g)p[2]=g;if(p[1]>EDGE-2&&p[2]<TABLE.z)p[1]=EDGE-2}
 }
 let most=0;for(let k=0;k<NS;k++)for(let c=0;c<3;c++)most=Math.max(most,Math.abs(X[k][c]-S.was[k][c])/h);S.quiet=most<6?S.quiet+h:0;S.was=X.map(p=>p.slice())
 for(let k=0;k<NS;k++)for(let c=0;c<3;c++)S.V[k][c]=clamp(S.V[k][c]+(X[k][c]-old[k][c])/h,-3000,3000)
}
// the phone once its middle is over the edge: a thin stiff plate in the upright plane through the fall. u: out from the edge, z up.
const fall={on:false,u:0,z:0,a:0,vu:0,vz:0,w:0,t:0,yaw:0,still:0}
function tip(){Object.assign(fall,{on:true,u:EDGE-phone.y,z:TABLE.z+phone.H/2+1,a:0,vu:Math.min(200,strip.v||60),vz:0,w:between(-1.5,1.5),t:0,still:0,yaw:between(-35,35)});phone.where='air'}
function fallStep(dt){
 const F=fall,n=4,h=dt/n,m=phone.kg,I=m*(phone.L**2+phone.H**2)/12,g=bot.ground(strip.x,EDGE-60);F.t+=dt
 for(let q=0;q<n;q++){
  F.vz-=9810*h;const c=Math.cos(F.a),s=Math.sin(F.a),hits=[]
  for(let k=-5;k<=5;k++)for(const e of [-1,1]){const lx=k*phone.L/10,lz=e*phone.H/2,ru=c*lx-s*lz,rz=s*lx+c*lz,pu=F.u+ru,pz=F.z+rz;if(pz<g)hits.push([ru,rz,0,1,g-pz,.5]);else if(pu<0&&pz<TABLE.z&&pz>TABLE.z-14)hits.push([ru,rz,0,1,TABLE.z-pz,.3])}
  {const eu=-F.u,ez=TABLE.z-F.z,lx=c*eu+s*ez,lz=-s*eu+c*ez;if(Math.abs(lx)<phone.L/2&&Math.abs(lz)<phone.H/2){const up=lz<0?1:-1;hits.push([eu,ez,-s*up,c*up,phone.H/2-Math.abs(lz),.3])}}
  for(let it=0;it<4;it++)for(const [ru,rz,nu,nz,dep,mu] of hits){
   const vu=F.vu-F.w*rz,vz=F.vz+F.w*ru,vn=vu*nu+vz*nz,rn=ru*nz-rz*nu,want=Math.min(300,dep*40)-(vn<-300?.18*vn:0),j=Math.max(0,(want-vn)/(1/m+rn*rn/I));if(!j)continue
   F.vu+=j*nu/m;F.vz+=j*nz/m;F.w+=j*rn/I;const tu=nz,tz=-nu,vt=(F.vu-F.w*rz)*tu+(F.vz+F.w*ru)*tz,rt=ru*tz-rz*tu,f=clamp(-vt/(1/m+rt*rt/I),-mu*j,mu*j);F.vu+=f*tu/m;F.vz+=f*tz/m;F.w+=f*rt/I
  }
  F.u+=F.vu*h;F.z+=F.vz*h;F.a+=F.w*h;if(F.z<330)phone.a+=F.yaw*h*(F.still?0:1)
 }
 phone.x=strip.x;phone.y=EDGE-F.u;phone.z=F.z;phone.th=F.a/D
 const flat=Math.abs(Math.sin(F.a))<.06
 if(Math.abs(F.vz)<60&&Math.abs(F.vu)<25&&Math.abs(F.w)<.6&&flat&&F.z<g+12)F.still+=dt;else F.still=0
 if(F.still>.15||F.t>3){F.on=false;phone.where='floor';if(Math.cos(F.a)<0)phone.down=!phone.down;phone.th=0;phone.mu=friction();nav.moved=true;st.landed=[Math.round(F.u),phone.down?'face down':'face up']}
}

// ================= paws: a front leg used to push or pull the phone along the floor =================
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
 if(slipped>len*.5)st.slips++;return Math.hypot(t.rel[0]-r0[0],t.rel[1]-r0[1])
}
function* pawDown(){if(sim.arm){yield* P3.armVia(sim.arm.from,190);sim.arm=null}}
/** Stroke after stroke until the thing's middle is at goal (robot's frame), or no stroke helps any more. */
function* shove(t,goal,tol,station,near){
 let press=PAW.press,leg=-1,bad=0
 for(let n=0;n<9;n++){
  const d=[goal[0]-t.rel[0],near?0:clamp(goal[1]-t.rel[1],-14,14)];if(Math.hypot(...d)<tol)return true
  const z=t.H+(station?2:0)-.3,S=planStroke(t,t.rel,d,z);if(!S||S.gain<2.5)return near&&t.rel[0]<near
  if(leg!==S.i){yield* pawDown();sim.arm={leg:S.i,q:sim.q[S.i].slice(),from:sim.q[S.i].slice()};leg=S.i}
  const went=yield* stroke(t,S,z,press,station)
  if(went<S.gain*.3){if(near&&t.rel[0]<near)return true;if(press>=PAW.most&&++bad>1)return false;press=PAW.most;say('The paw slips on '+t.the+'. Pressing harder.')}
 }
 return Math.hypot(goal[0]-t.rel[0],near?0:goal[1]-t.rel[1])<tol||!!near&&t.rel[0]<near
}


/** Where the robot could sit so that the phone lies right in front of its drawer, end on. Each: {p (seat), pre (a step back)}. */
const level=(p,far)=>{const c=Math.cos(p[2]*D),s=Math.sin(p[2]*D),l=onRug(...toWorld(p,[far,0]));return ![[far,30],[far,-30],[100,45],[100,-45],[-75,75],[-75,-75],[125,115],[125,-115],[-115,125],[-115,-125]].some(([x,y])=>onRug(p[0]+c*x-s*y,p[1]+s*x+c*y)!==l)}      // all of it on the rug, or all of it off: the drawer's lip has to lie flat
function seatsFor(t){
 const out=[]
 for(const s of [0,180])for(const gap of [106,116,126])for(const da of [0,-8,8,-16,16])for(const step of [110,70]){
  const th=wrap(t.a+s+da),r=gap+t.L/2,at_=k=>[t.x-Math.cos(th*D)*k,t.y-Math.sin(th*D)*k,th],p=at_(r),pre=at_(r+step)
  if(level(p,r+t.L/2)&&nav.fits(p)&&nav.fits(pre))out.push({p,pre,s,da})
 }
 return out
}
const toRel=()=>{const b=bodyPose(),p=toBody(b,[phone.x,phone.y]);return [p[0],p[1],wrap(phone.a-b[2])]}
function fromRel(){const b=bodyPose(),p=toWorld(b,[phone.rel[0],phone.rel[1]]);phone.x=p[0];phone.y=p[1];phone.a=wrap(b[2]+phone.rel[2])}
const nav=makeNav({area:AREA,people:()=>[who],still:()=>[...solids,...rounds,...clutter.flatMap(c=>c.low)],extra:(x,y)=>Math.min(phone.where==='floor'&&!nav.skip?phoneGap(x,y)-14:1e9,strip.on&&!nav.pull?Math.hypot(x-strip.x,y-EDGE+3)-16:1e9),keep:85,carried:()=>phone.where==='drawer'&&!nav.seat?[[156,-34],[156,0],[156,34]]:null})

// ================= talking, and the call =================
const talk=[]
const speak=(by,text,s=4)=>{for(const t of talk)if(t.by===by)t.until=0;talk.push({by,text,until:st.clock+s})}
st.clock=0
const NAMES=['your first contact','your second contact']
/** The robot rings the people chosen beforehand, one after the other. It runs beside whatever else it is doing. */
function ring_(why){if(st.call)return;st.call={n:0,t:0,state:'ringing',by:'robot',why};speak('bot','Calling '+NAMES[0]+'.',4)}
function callStep(dt){
 const c=st.call;if(!c||c.state==='coming')return;c.t+=dt
 if(c.state==='ringing'&&c.t>5){if(chance(.7)||c.n===1){c.state='coming';speak('bot',c.by==='robot'?'Someone is on the way.':'',5);speak('contact','“I am on my way. Stay where you are.”',6)}else{c.n++;c.t=0;speak('bot','No answer. Calling '+NAMES[1]+'.',4)}}
}

// ================= the job =================
const STEPS=['Hears you call, or notices you did not answer','Asks what you want. No answer: it calls someone first','Goes to where the phone is','Gets the phone into its drawer','Sets it down by the hand you can use, and backs off','Stays with you. Calls by itself if the phone cannot be had']
const phase=n=>{st.stage=n;document.querySelectorAll('#steps li').forEach((li,k)=>{li.className=k===n?'now':n>k?'done':''})}
/** Walks to a place from where it can be seen and heard: near the head, not nearer than it has to be. */
function* near_(dist=430){
 st.what='Coming to you';const F=(nav.survey(),yield* nav.flood(sim.pose)),H=who.J.head;let best=null
 for(let a=0;a<360;a+=15)for(const r of [dist,dist+90,dist+200]){const p=[H[0]+Math.cos(a*D)*r,H[1]+Math.sin(a*D)*r,wrap(a+180)];if(!nav.fits(p,8))continue;const e=nav.nodeBy(F,p);if(!e)continue
  const c=e.c*.4+r*1.5;if(!best||c<best.c)best={p,c,e}}
 if(!best)return false
 return yield* nav.along(nav.wayTo(F,best.e.n,best.p))
}
const GRIPP=[65.2,0,12],LEAN=P3.leanFor(0,legs.map((_,i)=>home(i)))
const clawAt=()=>at(P3.legFrames()[0][2],GRIPP)
const reachTo=(p,claw)=>P3.reach(0,back(P3.robotBase(),p),GRIPP,claw,-90,-150,-8)
function* handLine(p,claw,speed=90){                       // arm in a straight line to a point; stops where it cannot reach further
 const a=clawAt(),T=Math.max(.1,P3.len(P3.sub(p,a))/speed),c0=sim.arm.q[3];let ok=true
 for(let t=0;t<T;t+=TICK){const u=Math.min(1,(t+TICK)/T),q=reachTo(mix(a,p,u),c0+(claw-c0)*u);if(q&&Math.max(...q.slice(0,3).map((v,k)=>Math.abs(v-sim.arm.q[k])))<9)sim.arm={...sim.arm,q};else ok=false;yield}
 return ok
}
/** Puts the arm's foot down a little further in than usual, clear of what may lie beside it. */
function* plantIn(){if(!sim.arm)return;const w=toWorld(sim.pose,[122,66]),b=toBody(bodyPose(),w),q=place(0,[b[0],b[1],-sim.h]);if(allowed(0,q)){sim.feet[0]=[...w,0];sim.arm={...sim.arm,from:q}}yield* P3.plantLeg()}
/** Pulls the strip off the table by its tail, standing beside the line of the fall. Returns '' or why not. */
const STAND={x:128,y:138,via:[122,122],to:[128,14]}                      // seen from the robot's middle: where the tail hangs, and where the claw takes it to
function* pullDown(){
 st.what='Going to the table';let p=[strip.x+STAND.y,EDGE-2-STAND.x,90];nav.pull=true;nav.survey()
 const there=nav.fits(p)&&(yield* nav.goTo(p));nav.pull=false;if(!there)return 'There is no room to stand under the ring.'
 yield* stepTo(p,45,2,.8);phase(3)
 say('The phone is on its felt strip, 40 cm up. That is out of reach, but the ring on the strip’s tail hangs low enough. It stands to one side, so that the phone does not land on it.');st.what='Pulling the strip'
 for(let n=0;n<5&&phone.where==='strip';n++){
  if(n){                                                   // the tail now hangs askew: stand where it is
   yield* plantIn();const t=strip.X.find((q,k)=>k*DS<strip.H&&q[2]>62)||strip.X[0];p=[t[0]+STAND.y,t[1]-STAND.x,90];yield* stepTo(p,35,2,.8)
  }
  yield* P3.freeLeg(0);yield* P3.lean(toBody(sim.pose,toWorld(p,LEAN)));let j=-1
  for(const z of [84,78,90,70,60,50,40,30]){let b=0;for(let k=0;k<NS;k++)if(k*DS<strip.H&&Math.abs(strip.X[k][2]-z)<Math.abs(strip.X[b][2]-z))b=k;if(Math.abs(strip.X[b][2]-z)<9&&strip.X[b][2]-bot.z>20&&reachTo(strip.X[b],10)){j=b;break}}
  if(j<0){yield* plantIn();return 'The ring hangs too high.'}
  const g=strip.X[j].slice(),pre=[[0,-26,0],[14,-24,0],[0,-20,14],[0,-14,0]].map(o=>P3.add(g,o)).find(q=>reachTo(q,45));if(pre)yield* P3.armVia(reachTo(pre,45),170)
  if(!(yield* handLine(strip.X[j],45,80))){yield* plantIn();return 'The claw does not get to the tail.'}
  yield* P3.arm([...sim.arm.q.slice(0,3),8],200);strip.held=j;yield* P3.wait(.15)
  const goal=toWorld(p,STAND.to),via=toWorld(p,STAND.via),z0=bot.z
  yield* handLine([...via,z0+24],8,70);if(phone.where==='strip')yield* handLine([goal[0],goal[1],z0+13],8,70);if(phone.where!=='strip')break
  yield* handLine([...via,z0+30],8,110)
  strip.held=-1;yield* P3.arm([...sim.arm.q.slice(0,3),45],220);yield* handLine([via[0]+26,via[1]-14,z0+45],45,110);for(let t=0;t<6&&strip.quiet<.25;t+=TICK)yield
 }
 yield* P3.wait(.5);strip.held=-1;if(sim.arm)yield* P3.arm([...sim.arm.q.slice(0,3),45],220);while(fall.on)yield
 yield* plantIn();if(phone.where!=='floor')return 'The strip did not bring the phone down.'
 say('Down. It landed '+(phone.down?'face down':'face up')+'.');yield* P3.walk([p[0]+30,p[1]-150,90],55,8,4);return ''
}
/** Gets the phone off the floor into the drawer. Returns '' or why not. */
function* load(){
 st.what='Going to the phone';nav.skip=true;nav.survey();const F=yield* nav.flood(sim.pose),list=seatsFor(phone).map(s=>({...s,e:nav.nodeBy(F,s.pre)})).filter(s=>s.e).sort((a,b)=>a.e.c+Math.abs(a.da)*6-b.e.c-Math.abs(b.da)*6);nav.skip=false
 if(!list.length)return 'There is no room to sit in front of the phone where it lies.'
 const s=list[0];nav.moved=false;nav.survey();if(!(yield* nav.goTo(s.pre))){nav.skip=true;nav.survey();const ok=yield* nav.along(nav.wayTo(F,s.e.n,s.pre));nav.skip=false;if(!ok)return 'moved'}
 yield* stepTo(s.p,45,2,1);if(phone.where!=='floor')return 'moved'
 phase(3);st.what='Sitting down';yield* sitDown();st.what='Pulling it in';say('200 g is too much for a claw to lift. It sits, so that the lip of its open drawer lies on the floor, and draws the phone in with its paws.')
 phone.rel=toRel();phone.where='paws';const ok=yield* shove(phone,[phone.L/2+6,0],3,false,IN);yield* pawDown();fromRel()
 if(!ok){phone.where='floor';yield* standUp();yield* stepTo(s.pre,45,8,4);return onRug(phone.x,phone.y)?'The phone clings to the rug more than the paw can pull.':'The phone does not follow the paw.'}
 phone.where='drawer';phone.down=phone.down||false;st.what='Standing up';yield* standUp();return ''
}
/** Places to sit from which the phone, pushed out of the drawer, ends up where the free hand can take it. */
function givingPlaces(){
 const H=rest.J['hand'+st.hand],out=[];nav.seat=true
 for(let dx=-210;dx<=210;dx+=30)for(let dy=-210;dy<=210;dy+=30){
  const x=H[0]+dx,y=H[1]+dy;if(!inReach(x,y))continue
  for(let a=0;a<360;a+=15){const p=[x-Math.cos(a*D)*AHEAD,y-Math.sin(a*D)*AHEAD,wrap(a)],q=k=>[x-Math.cos(a*D)*(AHEAD+k),y-Math.sin(a*D)*(AHEAD+k),wrap(a)]
   if(level(p,AHEAD+75)&&nav.fits(p))for(const k of [130,180,240])if(nav.fits(q(k)))out.push({p,pre:q(k),x,y,d:Math.hypot(dx,dy)})}
 }
 nav.seat=false
 return out
}
function* give(){
 phase(4);st.what='Looking for a place by the hand';yield* standUp();nav.survey();const F=yield* nav.flood(sim.pose);let best=null
 for(const s of givingPlaces()){const e=nav.nodeBy(F,s.pre);if(!e)continue;const c=e.c+s.d*3;if(!best||c<best.c)best={...s,e,c}}
 if(!best)return 'It finds no place to sit by the free hand without coming too close to you.'
 st.what='Bringing it';say('It keeps at least 6 cm away from you all the way, and goes to the hand you can move.');nav.moved=false
 if(!(yield* nav.along(nav.wayTo(F,best.e.n,best.pre))))return 'moved'
 yield* stepTo(best.p,40,2,1);yield* sitDown();phone.rel=toRel();phone.where='paws';phone.mu=friction();st.what='Setting it down';say('It pushes the phone out of its drawer, on to the floor, where the hand can reach it.')
 const ok=yield* shove(phone,[AHEAD,0],5,false);yield* pawDown();fromRel();yield* standUp()
 if(phone.rel[0]<150){phone.where='drawer';yield* stepTo(best.pre,45,8,4);return 'The phone sticks half way out of the drawer.'}
 phone.where='floor';yield* stepTo(best.pre,45,8,4)
 if(!inReach(phone.x,phone.y))return 'far'
 return ''
}
/** The free hand goes to the phone, draws it a little nearer and stays by it. This is the person, not the robot. */
function* take(){
 const k=st.hand,h=body.hands[k],z=bot.ground(phone.x,phone.y),from=JSON.parse(JSON.stringify(h)),S=shoulder(),d=P3.norm([phone.x-S[0],phone.y-S[1],0]),over=(x,y,up)=>({...from,to:[x-d[0]*82,y-d[1]*82,z+up],dir:[d[0],d[1],-.16],palm:[0,0,-1]})
 const go=function*(a,b,T,carry){for(let t=0;t<T;t+=TICK){const u=t/T,e=u*u*(3-2*u);body.hands[k]=FIG.lerp(a,b,e);st.dirty=true;if(carry)carry(e);yield}body.hands[k]=b;st.dirty=true}
 say('It steps back. You take the phone yourself.');st.what='Waiting for you';st.taking=true
 const a=over(phone.x,phone.y,105),b=over(phone.x,phone.y,50),x0=phone.x,y0=phone.y,a0=phone.a,H=rest.J['hand'+k],n=[(H[0]-x0)*.35,(H[1]-y0)*.35]
 yield* go(from,a,1.6);yield* go(a,b,.7);yield* P3.wait(.3);if(phone.down){phone.where='hand';phone.z=z;yield* go(b,{...b,to:P3.add(b.to,[0,0,45])},.6,e=>{phone.z=z+45*e;phone.th=180*e});phone.down=false;phone.th=0;yield* go(body.hands[k],b,.5,e=>{phone.z=z+45*(1-e)})}
 phone.where='hand';phone.z=z;const c=over(x0+n[0],y0+n[1],50);yield* go(b,c,1.1,e=>{phone.x=x0+n[0]*e;phone.y=y0+n[1]*e})
 phone.lit=1;st.taken=true;st.taking=false;const g=body.hands[k],side=[-d[1]*52,d[0]*52,0];yield* go(g,{...g,to:P3.add(g.to,[side[0]*.8,side[1]*.8,-8]),dir:[d[0]*.95,d[1]*.95,-.08]},1)
}
function* giveUp(why){
 st.why=why;phase(5);say(why+(st.call?' Someone has already been called.':' So it does not lose time: it calls for you.'));speak('bot','I cannot get your phone. I am calling for you.',5);ring_(why);yield* P3.wait(2);yield* near_();yield* stay()
}
function* stay(){
 phase(5);st.what='Staying with you';while(st.call&&st.call.state!=='coming')yield
 say((st.taken?'You have your phone'+(st.call&&st.call.by==='robot'?', and '+NAMES[st.call.n]+' is coming':' and are talking to '+NAMES[0])+'.':st.why+' '+cap(NAMES[st.call.n])+' is coming.')+' The robot stays where you can see it until someone is there.')
 yield* P3.wait(1);st.ended=st.taken?'phone':'called';st.busy=false;st.what='Staying with you'
}
const cap=s=>s[0].toUpperCase()+s.slice(1)
function* tidyUp(){sim.order=[0,0,0];if(st.taking){st.taking=false;if(phone.where==='hand'){phone.where='floor';phone.th=0}const a=body.hands[st.hand],b=JSON.parse(JSON.stringify(st.restHand));for(let t=0;t<1;t+=TICK){body.hands[st.hand]=FIG.lerp(a,b,t);st.dirty=true;yield}body.hands[st.hand]=b;st.dirty=true}strip.held=-1;if(sim.arm){if(set.height<5)yield* pawDown();else yield* plantIn()}if(phone.where==='paws'){fromRel();phone.where=phone.rel[0]<92?'drawer':'floor';if(phone.where==='floor')phone.mu=friction()}if(sitting())yield* standUp()}
function* job(){
 st.busy=true;st.ended='';st.why='';yield* tidyUp();while(fall.on)yield
 if(st.time===0){
  phase(0);const voice=st.mode==='voice',answers=st.answer
  if(voice){speak('you','“Nanobot! I have fallen.”',4);say('You call out. It hears you.');yield* P3.wait(2.2)}
  else{say('It is ten past nine. You usually say good morning by nine, and have not. It goes to look.');yield* near_();}
  phase(1);speak('bot','Are you all right? Shall I bring your phone?',4);say('It asks once, clearly, and waits.');st.what='Asking';yield* P3.wait(3.5)
  if(answers){speak('you',pick(['“Yes, please. My phone.”','“I cannot get up. Bring me my phone.”','“My phone, please.”']),4);say('It goes for the phone. If the phone is not in your hand five minutes from now, it calls someone itself.');yield* P3.wait(1.5)}
  else{say('No answer. It does not wait: it calls the people you have chosen, and brings the phone all the same.');yield* P3.wait(2);ring_('No answer.')}
 }
 if(phone.where==='hand'){yield* stay();return}
 phase(2)
 for(let n=0;n<7;n++){
  st.tries=n
  if(phone.where==='high'){st.what='Going to look';yield* giveUp('The phone is on the table, 40 cm up, and nothing hangs down to pull. The robot cannot get it.');return}
  let why='';if(phone.where==='strip'){why=yield* pullDown();if(why){yield* giveUp(why);return}continue}
  if(phone.where==='floor'){phase(2);why=yield* load();if(why==='moved')continue;if(why){if(n<1&&/cling|follow/.test(why)){say(why+' It tries once more from the other end.');st.log.push(why);continue}yield* giveUp(why);return}}
  if(phone.where==='drawer'){why=yield* give();if(why==='moved')continue;if(why==='far'){st.log.push('set down too far');say('That is too far from your hand. It picks the phone up again.');continue}if(why){if(/sticks/.test(why)&&n<4){st.log.push(why);continue}yield* giveUp(why);return}
   yield* take();if(!st.call){st.call={n:0,t:2,state:'ringing',by:'you'}}yield* near_(470);yield* stay();return}
 }
 yield* giveUp('It has tried several times without getting the phone to you.')
}
function* halt(){yield* tidyUp();st.busy=false;st.what='Stopped';phase(-1);say('Stopped.'+(phone.where==='drawer'?' The phone is in its drawer.':'')+(st.call?' The call has been made and stays made.':'')+' Press Bring my phone to go on.')}

// ================= a new start =================
let want='any'                                             // where the visitor wants the phone to be
const clearOf=(x,y,r)=>{for(const s of solids)if(boxGap(s,x,y)<r)return false;for(const s of rounds)if(Math.hypot(x-s[0],y-s[1])<s[2]+r)return false;return x>AREA[0]+r&&x<AREA[2]-r&&y>AREA[1]+r&&y<AREA[3]-r}
/** A new random start. Most starts that turn out to have no way through are dealt again; one start in five is kept whatever it is, because real rooms are like that. */
function deal(n){
 if(n!==undefined)seed=n;st.seed=seed
 const any=chance(.2);for(let k=0;k<14;k++){
  lay();if(any)break
  const G=givingPlaces();let ok=G.length>0,S=[];if(ok&&phone.where==='floor'){nav.skip=true;nav.survey();S=seatsFor(phone);ok=S.length>0;nav.skip=false;nav.survey()}
  if(ok&&phone.where==='strip'){nav.pull=true;nav.survey();ok=nav.fits([strip.x+STAND.y,EDGE-2-STAND.x,90]);if(ok){const w=[phone.y,phone.a];phone.y=EDGE-147;S=seatsFor(phone);ok=S.length>0;[phone.y,phone.a]=w}nav.pull=false;nav.survey()}
  if(ok){const f=nav.flood(HOME);let F;while(!(F=f.next()).done);F=F.value;ok=G.some(s=>nav.nodeBy(F,s.pre))&&(!S.length||S.some(s=>nav.nodeBy(F,s.pre)))}
  if(ok)break
 }
}
function lay(){
 P3.run(null);set.height=34;set.stance=0;P3.teleport(...HOME);Object.assign(st,{busy:false,time:0,what:'Resting',strokes:0,slips:0,forced:0,ended:'',tries:0,log:[],call:null,gap:1e9,why:'',taken:false,taking:false,answer:chance(.8),landed:null,closest:''});talk.length=0;fall.on=false;nav.moved=false;nav.skip=nav.pull=false
 // the person: somewhere on the open floor, any way round
 for(let k=0;k<4000;k++){
  st.pose=pick(['side','side2','front','back']);const flip=chance(.5),x=between(-800,850),y=between(-850,150),turn=between(0,360),P=layDown(st.pose,flip,x,y,turn,onRug(x,y)?RUG.h:0);who.pose_(P)
  if(who.caps.some(([a,b,ra,rb])=>[0,.5,1].some(u=>{const p=mix(a,b,u);return !clearOf(p[0],p[1],(p[2]<390?ra+(rb-ra)*u:0)+15)||p[1]>TABLE.y0-60&&p[0]>TABLE.x0-80}))||who.dist([HOME[0],HOME[1]-40,60])<330)continue
  body=P;const free=st.pose==='side'||st.pose==='back'?0:1;st.hand=flip?1-free:free;break
 }
 rest={J:JSON.parse(JSON.stringify(who.J))};st.restHand=JSON.parse(JSON.stringify(body.hands[st.hand]));st.dirty=true
 // what lies about
 clutter.length=0
 const tryPut=(make,tries=300,gap=45)=>{for(let k=0;k<tries;k++){const c=make();c.low=lowPoints(c.bars);if(c.bars.some(([a,b,r])=>{const m=Math.ceil(P3.len(P3.sub(b,a))/60);for(let j=0;j<=m;j++){const p=mix(a,b,j/m);if(who.dist(p)<r+12||!clearOf(p[0],p[1],r+5)&&p[2]<800||p[1]>TABLE.y0-20&&p[0]>TABLE.x0-20&&p[2]>370)return true}return false}))continue
   if(c.low.some(p=>who.dist([p[0],p[1],20])<gap||Math.hypot(p[0]-HOME[0],p[1]-HOME[1])<300||clutter.some(o=>o.low.some(q=>Math.hypot(p[0]-q[0],p[1]-q[1])<p[2]+q[2]+10))||plateAt(p[0],p[1]+90)))continue
   clutter.push(c);return true}return false}
 const by=(r0,r1)=>{const a=between(0,2*Math.PI),r=between(r0,r1),H=who.J[pick(['chest','pelvis','knee0','hand'+st.hand])];return [H[0]+Math.cos(a)*r,H[1]+Math.sin(a)*r]}
 if(chance(.85))tryPut(()=>{const [x,y]=by(350,950),a=between(0,360),down=chance(.6),side=chance(.5)?90:-90;return {id:'walker',down,m:down?mul(mats(x,y,a),mul(move(0,0,side>0?245:225),turnX(side))):mats(x,y,a),get bars(){return tipped(WALKER,this.m)}}})
 if(chance(.5))tryPut(()=>{const [x,y]=by(300,900),a=between(0,360),m=mats(x,y,a);return {id:'cane',m,bars:tipped([[[-400,0,12],[380,0,12],11],[[380,0,12],[400,-60,12],13],[[400,-60,12],[385,-100,12],13]],m)}})
 for(const s of [1,-1])if(chance(.55))tryPut(()=>{const [x,y]=by(260,700),a=between(0,360),m=mats(x,y,a);return {id:'slipper',s,m,bars:tipped([[[-85,0,30],[85,0,30],42]],m)}},300,25)
 if(chance(.35))tryPut(()=>{const e=pick([0,1,2,3]),v=e<2,x=v?(e?RUG.x1:RUG.x0):between(-900,400),y=v?between(-900,-50):(e===3?RUG.y1:RUG.y0),a=(v?90:0)+between(-12,12),m=mats(x,y,a);return {id:'ruck',m,bars:tipped([[[-150,0,2],[150,0,2],26]],m)}},200,15)
 // the phone
 phone.th=0;phone.lit=0;phone.down=chance(.4);strip.on=false;strip.X=null
 const u=rnd(),w=want==='any'?(u<.55?'floor':u<.67?'plate':u<.87?'strip':'high'):want
 const sx=between(TABLE.x0+130,TABLE.x1-280),hang=between(313,TAIL);layStrip(sx,w==='high'?between(100,250):hang)
 if(w==='strip'||w==='high'&&chance(.5))Object.assign(phone,{where:w==='strip'?'strip':'high',x:sx,y:EDGE+TAIL-strip.H+2+phone.L/2,a:-90,z:TABLE.z+3,down:false})
 else if(w==='high')Object.assign(phone,{where:'high',x:sx+between(190,240),y:between(EDGE+130,TABLE.y1-110),a:between(0,360),z:TABLE.z})
 else if(w==='plate')Object.assign(phone,{where:'floor',x:PLATE.x+between(-5,5),y:PLATE.y+between(-8,8),a:90+between(-4,4),down:false})
 else for(let k=0;k<3000;k++){const x=between(AREA[0]+90,AREA[2]-90),y=between(AREA[1]+90,AREA[3]-90),a=between(0,360);Object.assign(phone,{x,y,a,where:'floor'});const e=[[75,37],[75,-37],[-75,37],[-75,-37],[0,0]].map(q=>toWorld([x,y,a],q)),r=onRug(x,y)
  if(e.some(q=>!clearOf(q[0],q[1],6)||onRug(...q)!==r||who.dist([q[0],q[1],15])<45||plateAt(...q)||clutter.some(c=>c.low.some(o=>Math.hypot(o[0]-q[0],o[1]-q[1])<o[2]+12)))||Math.hypot(x-HOME[0],y-HOME[1])<330||inReach(x,y)||Math.hypot(x-rest.J['hand'+st.hand][0],y-rest.J['hand'+st.hand][1])<380)continue;break}
 phone.mu=friction();nav.build();phase(-1)
 say('This time you lie '+LIE[st.pose].name+', and can move your '+(st.hand?'right':'left')+' hand. The phone is '+({floor:plateAt(phone.x,phone.y)?'on its charging plate':'on the floor',strip:'on its strip on the table',high:'on the table, with nothing to pull'})[phone.where]+'. Press Bring my phone.')
}
who.pose_=P=>{const {T,J}=FIG.solvePose(P);who.T=T;who.J=J;who.P=P;who.caps=FIG.CAPS(J);return who}
// ================= drawing =================
const look={},hideWall=e=>e[1]>970
/** An older person's room: striped paper over a panelled wall, a wing chair, a long-case clock, photographs, a wireless. New things stand outside AREA or on the wall. */
function room(){
 const Q=DECOR,L=DECOR_LIVING,W=970,LEFT=-2650,RIGHT=2750,WOOD='#8f5f38',T=TABLE,cx=(T.x0+T.x1)/2,cy=(T.y0+T.y1)/2
 Q.planks({x0:LEFT,y0:-3200,x1:RIGHT,y1:W,w:92,l:1100,color:'#c49a68',vary:.10,seed:21})
 Q.wall({from:[RIGHT,W],to:[LEFT,W],color:'#e6dbc1',paper:'stripe',panel:830,panelColor:'#d5dccb'});Q.wall({from:[LEFT,W],to:[LEFT,-3200],color:'#dfd4ba',paper:'stripe',panel:830,panelColor:'#ced6c4'});Q.wall({from:[RIGHT,-3200],to:[RIGHT,W],color:'#dfd4ba',paper:'stripe',panel:830,panelColor:'#ced6c4'})
 Q.window({at:[1220,W,1010],w:680,h:1040,curtains:'#c98f7c',rod:'#8f5f38',closed:.1,drop:-280,seed:7})
 Q.rug({...RUG,z:0,t:RUG.h-.6,style:'persian',c:['#e2d3b2','#9a4a40','#3b4f66','#cfa35a'],seed:6})
 // the wing chair, a crocheted cloth over its head, a blanket on its arm
 {const [x0,y0,x1,y1]=CHAIR,mx=(x0+x1)/2;L.couch({x0,x1,y0,y1,seat:460,back:1010,arm:610,armL:160,armR:160,n:1,gap:95,backD:250,style:'roll',wings:true,buttons:true,fabric:'#5f7c68',mat:'velvet',legs:'#5a3822',legIn:78});L.cushionAt({at:[mx-20,y1-330,460],color:'#d3a24c',mat:'knit',s:380,lean:-20,roll:5,seed:4})
  Q.throwOver({at:[x1-80,y0+330,0],turn:90,x0:-170,x1:170,path:[[-92,300],[-90,520],[-72,578],[-36,608],[0,614],[36,608],[72,578],[90,520],[92,360]],color:'#d9a192',stripes:'#f1e6d2',seed:5})}
 // the sideboard and the family's things on it
 const [bx0,by0,bx1,by1]=BOARD,Z=700;Q.cabinet({at:[(bx0+bx1)/2,by1-128,0],w:bx1-bx0-20,d:256,h:Z,color:WOOD,mat:'walnut',rows:[['d','d','d'],['c','c','c']],split:[.27,.73],legs:112})
 Q.piece({at:[(bx0+bx1)/2,by1-118,Z]},to=>{const c={color:'#f3ead6',mat:'cotton'};to(c,roundBox([-470,-86,0],[470,86,1.8],.8,1));const g=[];for(let k=0;k<=46;k++)for(const e of [-1,1])g.push(cushion([-470+k*940/46,e*88,1],[9,9,1.2],1,1,6));to(c,g);to({color:'#c98f7c',mat:'cotton'},...[-1,1].map(e=>box([-450,e*70-2,1.6],[450,e*70+2,2.3])))})
 L.photo({at:[bx0+150,by1-100,Z+2],turn:12,w:135,h:180,people:2,seed:3});L.photo({at:[bx0+305,by1-120,Z+2],turn:-4,w:105,h:135,people:1,frame:'#7a4a2a',back:'#d8c9ae',seed:5});L.photo({at:[bx0+450,by1-96,Z+2],turn:-14,w:165,h:125,people:3,seed:9,back:'#a9c0ae'});wireless(bx1-330,by1-120,Z+2)
 Q.flowers({at:[bx1-95,by1-120,Z+2],h:390,color:'#5e88a0',c:['#f6f1e2','#f0c6b4','#e8a08c'],n:13,seed:4})
 // the small table: a mug, a book with the spectacles on it
 Q.table({at:[cx,cy,0],w:T.x1-T.x0,d:T.y1-T.y0,h:T.z,inset:35,lr:18,splay:0,top:24,color:WOOD,mat:'walnut'})
 Q.piece({at:[T.x1-90,T.y1-110,T.z]},to=>{to({color:'#f1e8d6',mat:'porcelain'},Q.lathe(0,0,[[0,0],[22,0],[24,4],[58,10],[60,13],[24,8],[0,8]],36),Q.lathe(0,0,[[0,9],[18,9],[20,14],[34,38],[38,66],[36,66],[31,40],[16,16],[0,14]],32),tube([[35,0,56],[52,0,56],[55,0,42],[48,0,30],[32,0,30]],3,7));to({color:'#8a4d25',mat:'glass'},Q.disc(0,0,58,35));to({color:'#c98f7c',mat:'gloss'},ring([0,0,62],37.6,1,[0,0,1],32),ring([0,0,12],56,1,[0,0,1],36));to(Q.M.steel,tube([[-30,-34,14],[10,-46,14.5],[34,-48,15]],2,6),cushion([-38,-31,14],[11,8,2.4],1,1,8))})
 Q.bookStack({at:[T.x0+122,T.y1-122,T.z],n:1,scale:.78,seed:9,colors:['#41627c']});L.glasses({at:[T.x0+122,T.y1-160,T.z+22],turn:10,scale:.9})
 // lamp, plant, the wall
 L.slimLamp({at:[LAMP[0],LAMP[1],0],h:1590,r:104,rs:172});Q.plant({at:[POT[0],POT[1],0],h:1020,kind:'monstera',r:108,color:'#c46f4c',seed:6})
 Q.clock({at:[170,W,1640],r:138,color:'#7a4f2e',time:[3,25]});Q.picture({at:[-1370,W,1560],w:460,h:350,art:'hills',frame:'brass'});Q.picture({at:[-240,W,1690],w:210,h:260,art:'leaf',frame:'brass'});Q.picture({at:[-240,W,1370],w:210,h:260,art:'fruit',frame:'brass'});Q.picture({at:[560,W,1560],w:250,h:330,art:'photo',frame:'brass'})
 longcase(-2230,800);Q.bookshelf({at:[2310,800,0],w:760,d:300,h:1880,n:5,color:WOOD,mat:'walnut',seed:11});L.sideTable({at:[-2330,-520,0],h:560,r:210,color:WOOD,base:'metal'});Q.tableLamp({at:[-2360,-490,560],h:430,on:true,color:'#d8b9a4'});L.openBook({at:[-2270,-620,560],turn:70,w:220,d:160,color:'#3b4f66'})
 Q.basket({at:[-2250,-60,0],r:150,h:200,color:'#c39a63'});yarn(-2250,-60,190);Q.socket({at:[870,W,300]})
 scene.lamps.push({p:[LAMP[0],LAMP[1]-40,1420],color:'#ffd8a0',power:.8,reach:1900},{p:[-2360,-490,860],color:'#ffd8a0',power:.6,reach:1200})
 // the robot's own corner, and the charging plate for the phone
 const pl=(g,o)=>P3.put(g,o);pl(roundBox([HOME[0]-95,HOME[1]-100,0],[HOME[0]+95,688,2.6],1.3,2),{color:'#3f4e49',mat:'rubber',cast:false});pl(merge([box([HOME[0]-86,HOME[1]-91,2.2],[HOME[0]+86,HOME[1]-88,2.9]),box([HOME[0]-86,HOME[1]-91,2.2],[HOME[0]-83,650,2.9]),box([HOME[0]+83,HOME[1]-91,2.2],[HOME[0]+86,650,2.9])]),{color:'#8fae9e',mat:'rubber',cast:false})
 pl(roundBox([HOME[0]-62,662,0],[HOME[0]+62,692,72],10,4),{color:'#eceae0',mat:'plastic'});pl(merge([-16,0,16].map(x=>roundBox([HOME[0]+x-4,660,16],[HOME[0]+x+4,663,30],1.4,1))),{color:'#e0a93b',mat:'brass',cast:false});pl(ring([HOME[0],661.4,50],9,1.4,[0,1,0],24),{color:'#c3c8c4',mat:'chrome',cast:false});look.dock=pl(cylinder([HOME[0],660,50],[HOME[0],663,50],7,20),{color:'#4fd68a',mat:'gloss',emit:1})
 pl(roundBox([PLATE.x-55,PLATE.y-92,0],[PLATE.x+55,688,PLATE.h],1,2),{color:'#33393d',mat:'plastic',cast:false});pl(merge([ring([PLATE.x,PLATE.y,2.1],27,1.1,[0,0,1],40),ring([PLATE.x,PLATE.y,2.1],19,1.1,[0,0,1],34),ring([PLATE.x,PLATE.y,2.1],11,1.1,[0,0,1],26)]),{color:'#e0a93b',mat:'brass',cast:false});pl(tube([[PLATE.x+30,686,3],[PLATE.x+60,700,3],[PLATE.x+190,760,3],[PLATE.x+296,900,4],[PLATE.x+306,958,120],[PLATE.x+310,962,270]],2.8,6),{color:'#e6e0d2',mat:'rubber',cast:false})
}
/** A wooden wireless with a cloth front. */
function wireless(x,y,z){const Q=DECOR;Q.piece({at:[x,y,z],turn:-6},to=>{to(Q.wood('#7d4c2a',Q.X,'walnut'),roundBox([-125,-56,8],[125,56,158],26,5));to(Q.M.black,...[-100,100].map(a=>roundBox([a-12,-44,0],[a+12,44,10],3,1)));to({color:'#d8c39a',mat:'linen'},roundBox([-108,-58.4,24],[22,-54,140],12,3));to(Q.wood('#7d4c2a',Q.Z,'walnut'),...[-82,-56,-30,-4].map(a=>roundBox([a-3.5,-61,24],[a+3.5,-55,140],2,1)));to({color:'#f1e2b8',mat:'glass',emit:.35},roundBox([38,-58.6,92],[112,-54,138],6,2));to({color:'#7a3b2a',mat:'print'},box([62,-59.6,96],[63.6,-58,134]),...[0,1,2,3,4,5,6].map(k=>box([44+k*10,-59.2,k%2?122:118],[45.2+k*10,-58.2,130])));to(Q.M.brass,...[54,96].map(a=>moved(Q.lathe(0,0,[[0,0],[17,0],[17,3],[13,5],[12,15],[10,17],[0,17.6]],26),mul(move(a,-56,54),turnX(90)))))})}
/** A long-case clock, 2 m tall. */
function longcase(x,y){const Q=DECOR,W=Q.wood('#7d4c2a',Q.Z,'walnut'),H=Q.wood('#7d4c2a',Q.X,'walnut');Q.piece({at:[x,y,0],turn:8},to=>{to(W,roundBox([-225,-130,60],[225,130,470],6,2),roundBox([-165,-100,480],[165,120,1450],5,2),roundBox([-215,-125,1490],[215,130,1900],6,2));to(H,roundBox([-240,-145,0],[240,140,64],8,2),roundBox([-235,-140,455],[235,135,484],9,3),roundBox([-225,-135,1450],[225,135,1492],10,3),roundBox([-245,-150,1890],[245,140,1926],11,3));to({color:'#5d3820',mat:'walnut',grain:Q.X},...[-1,1].map(s=>moved(Q.lathe(0,0,[[0,-134],[26,-134],[34,-126],[34,-60],[0,-60]],24),mul(move(s*190,0,1950),turnX(90)))));to(Q.M.brass,cushion([0,-60,1972],[20,20,26],1,1,12),cushion([0,-60,2004],[7,7,14],1,1,8));to(H,Q.sheet(20,2,(u,v)=>[-230+460*u,-140+v*90,1926+44*Math.sin(u*Math.PI)**2]))
  to({color:'#2a1a10',mat:'gloss'},box([-122,-101.5,540],[122,-99,1390]));to(Q.M.brass,...[[[-126,-104,534],[126,-99,541]],[[-126,-104,1389],[126,-99,1396]],[[-126,-104,534],[-119,-99,1396]],[[119,-104,534],[126,-99,1396]]].map(b=>box(...b)),cylinder([0,-104,800],[0,-104,1380],3.4,8),moved(Q.lathe(0,0,[[0,0],[56,0],[62,4],[40,10],[0,13]],34),mul(move(0,-102,770),turnX(90))),...[-62,62].map((a,k)=>cylinder([a,-104,980-k*90],[a,-104,1130-k*90],15,16)))
  const R=mul(move(0,-126,1700),turnX(90));to(Q.M.brass,moved(ring([0,0,2],158,8,[0,0,1],48),R));to({color:'#f4ecd6',mat:'paper'},moved(Q.disc(0,0,3,154,48),R));to(Q.M.black,...Array.from({length:12},(_,k)=>moved(box([-(k%3?3:5),112,3],[k%3?3:5,144,4.6]),mul(R,turnZ(-30*k)))),moved(roundBox([-4.5,-14,5],[4.5,82,7],1,1),mul(R,turnZ(-102))),moved(roundBox([-3,-18,8],[3,122,10],1,1),mul(R,turnZ(-150))));to(Q.M.brass,moved(cylinder([0,0,3],[0,0,13],9,16),R),...[[-1,-1],[1,-1],[1,1],[-1,1]].map(([a,b])=>cushion([a*182,-128,1700+b*172],[16,4,16],1,1,10)))})}
/** Balls of wool with two needles, in a basket. */
function yarn(x,y,z){const Q=DECOR,ball=(a,b,c,r,q)=>Q.piece({at:[x+a,y+b,z+c]},to=>{to({color:q,mat:'knit'},cushion([0,0,0],[r,r,r],1,1,16));const g=[];for(let k=0;k<13;k++){const t=k*1.9,n=[Math.sin(t)*Math.cos(k),Math.sin(t)*Math.sin(k),Math.cos(t)];g.push(ring([0,0,0],r+.4,2.2,n,30))}to({color:q,mat:'cotton'},g)});ball(-48,-30,10,56,'#d9a192');ball(52,-18,6,54,'#5f7c68');ball(4,56,8,55,'#efe4cc');ball(6,-4,62,48,'#d3a24c');Q.piece({at:[x,y,z]},to=>{to(Q.M.steel,...[[-1,1],[1,1]].map(([s])=>cylinder([s*90,-40,130],[-s*40,20,40],2.6,8)));to({color:'#9a4a40',mat:'plastic'},...[-1,1].map(s=>cushion([s*92,-41,132],[7,7,7],1,1,8)))})}
function movables(){
 const Q=DECOR,L=DECOR_LIVING
 // the walking frame: bent tube along the same bars the plan of the room uses, grips, cross bars, rubber feet
 const bend=(pts,R=42)=>{const o=[pts[0]];for(let k=1;k<pts.length-1;k++){const a=P3.norm(P3.sub(pts[k-1],pts[k])),b=P3.norm(P3.sub(pts[k+1],pts[k])),p=P3.add(pts[k],P3.mulS(a,R)),q=P3.add(pts[k],P3.mulS(b,R));for(let j=0;j<=6;j++){const u=j/6;o.push([0,1,2].map(c=>(1-u)*(1-u)*p[c]+2*u*(1-u)*pts[k][c]+u*u*q[c]))}}o.push(pts.at(-1));return o},w=270
 look.walker=Q.piece({},to=>{const al={color:'#c3c9cc',mat:'steel'},rb={color:'#33383c',mat:'rubber'};for(const s of [-1,1]){to(al,tube(bend([[s*w,-230,13],[s*w*.93,-120,800],[s*w*.93,60,835],[s*w,210,13]]),12.6,14),tube([[s*w*.97,-190,300],[s*w*.97,160,300]],9,10));to(rb,cylinder([s*w*.93,-84,807],[s*w*.93,36,830.5],18.5,18),...[-66,-42,-18,6].map(y=>ring([s*w*.93,y,807+(y+84)*.196],18.6,1.8,[0,1,.196],18)))
   for(const y of [-230,210]){to(rb,moved(Q.lathe(0,0,[[0,0],[19,0],[20,4],[17,30],[15,40],[0,40]],20),move(s*w,y,0)));to({color:'#7d868a',mat:'metal'},...[70,95,120].map(z=>cylinder([s*w*.99-s*14,y+(y<0?1:-1)*z*.14,z],[s*w*.99+s*14,y+(y<0?1:-1)*z*.14,z],3,8)))}}
  to(al,tube([[-w*.94,-125,760],[w*.94,-125,760]],11,12),tube([[-w*.97,-172,420],[w*.97,-172,420]],11,12));to({color:'#5d7f9a',mat:'plastic'},...[-1,1].map(s=>roundBox([s*w*.9-26,-146,742],[s*w*.9+26,-104,780],9,3)),roundBox([-46,-140,744],[46,-108,778],9,3))})
 look.cane=Q.piece({},to=>{to(Q.wood('#7c4f2c',Q.X,'walnut'),tube([[-400,0,12],[0,0,12],[360,0,12],[392,-6,12],[412,-26,12],[418,-52,12],[406,-80,12],[384,-98,12]],10.5,14));to(Q.M.brass,cylinder([300,0,12],[318,0,12],11.8,16));to({color:'#2c2c2c',mat:'rubber'},moved(Q.lathe(0,0,[[0,0],[14,0],[14.5,4],[12,26],[0,28]],18),mul(move(-425,0,12),turnY_(90))))})
 look.slipper1=L.slipper({s:1,l:250,color:'#7b8fa6',lining:'#f1ece0'});look['slipper-1']=L.slipper({s:-1,l:250,color:'#7b8fa6',lining:'#f1ece0'})
 look.ruck=Q.piece({cast:true},to=>{const f=(u,v)=>{const x=-190+380*u,e=Math.sin(u*Math.PI)**.6,y=(v-.5)*96;return [x,y+4*Math.sin(u*7)*e,3+27*e*Math.exp(-((y/22)**2))]};to({color:'#9a4a40',mat:'carpet'},Q.sheet(30,18,f));to({color:'#cfa35a',mat:'carpet'},...[.30,.68].map(c=>Q.sheet(30,3,(u,v)=>{const q=f(u,c+v*.05);return [q[0],q[1],q[2]+.8]})));to({color:'#e2d3b2',mat:'carpet'},...[.2,.35,.5,.65,.8].map(u0=>Q.sheet(4,6,(u,v)=>{const q=f(u0+(u-.5)*.05*(1-Math.abs(v*2-1)),.40+v*.2);return [q[0],q[1],q[2]+1]})))})
 look.phone=L.phone({l:150,w:74,h:10,color:'#2d5d8a',screen:false});look.screen=P3.put(roundBox([-72,-34,9],[72,34,10.3],.5,1),{color:'#11161a',mat:'glass',rough:.08});look.phone.push(look.screen)
 look.call=[P3.put(merge([cylinder([14,0,10.3],[14,0,10.7],17,30)]),{color:'#ffffff',mat:'flat',emit:.6,cast:false}),P3.put(merge([roundBox([-44,-22,10.3],[-38,22,10.8],.2,1),roundBox([-32,-13,10.3],[-28,13,10.8],.2,1)]),{color:'#eafff2',mat:'flat',emit:.6,cast:false}),P3.put(merge([cushion([14,0,10.8],[4,9,.8],1,1,8),cushion([18,-8,10.8],[4.6,3.4,.9],1,1,8),cushion([18,8,10.8],[4.6,3.4,.9],1,1,8)]),{color:'#2f9e63',mat:'flat',emit:.4,cast:false})]
 {const g=ribbon();look.strip=P3.put(g,{color:'#d8752f',mat:'cloth',dynamic:true})}look.ring=P3.put(ring([0,0,0],14,3,[0,1,0],30),{color:'#c9ced2',mat:'chrome'})
}
const turnY_=a=>DECOR.turnY(a)
/** The strip as a flat ribbon: narrow where it is tail, wide where the phone lies. */
function ribbon(){
 const X=strip.X,P=[],N=[],I=[],w=k=>k*DS<TAIL-18?12:k*DS<TAIL?12+31*(k*DS-TAIL+18)/18:43
 for(let k=0;k<NS;k++){const a=X[Math.max(0,k-1)],b=X[Math.min(NS-1,k+1)],t=P3.norm(P3.sub(b,a)),n=P3.norm(P3.cross([1,0,0],t)),u=P3.norm(P3.cross(t,n));for(const s of [-1,1]){const e=P3.add(X[k],P3.mulS(u,s*w(k)));P.push(...e);N.push(...n)}}
 for(let k=0;k<NS-1;k++){const a=2*k;I.push(a,a+1,a+2,a+1,a+3,a+2)}return {p:P,n:N,i:I}
}
const bareMat=(x,y,z,a,th)=>mul(mul(move(x,y,z),turnZ(a)),lift(th))
function show(){
 if(st.dirty){who.pose(body);st.dirty=false}
 for(const id of ['walker','cane','slipper1','slipper-1','ruck']){const c=clutter.find(o=>(o.id==='slipper'?o.id+o.s:o.id)===id);for(const o of look[id]){o.visible=!!c;if(c)o.model=c.m}}
 const flat=!['air','hand'].includes(phone.where),z=phone.where==='air'?phone.z:phoneZ()+phone.H/2,m=mul(bareMat(phone.x,phone.y,z,phone.a,phone.th),mul(phone.down?turnX(180):P3.ONE,move(0,0,-5)));for(const o of [...look.phone,...look.call])o.model=m
 const lit=phone.lit>0,c=lit?'#2f9e63':'#11161a';if(look.screen.color!==c)look.screen.paint(c);look.screen.emit=lit?.7:0;for(const o of look.call)o.visible=lit
 look.strip.visible=look.ring.visible=strip.on;if(strip.on&&live){P3.refresh(look.strip.mesh,ribbon());const r=strip.X[0];look.ring.model=move(r[0],r[1],Math.max(r[2]-12,bot.ground(r[0],r[1])+3))}
 look.dock.emit=st.call?(performance.now()%700<350?1.4:.2):1;const dc=st.call?'#ff7a45':'#4fd68a';if(look.dock.color!==dc)look.dock.paint(dc)
}
const VIEWS={Room:()=>({az:-82,el:22,dist:4900,at:[-60,-120,400]}),'By the hand':()=>{const H=rest.J['hand'+st.hand],w=clutter.find(o=>o.id==='walker'),room=a=>{if(!w)return 1e9;const c=Math.cos(a*D),q=Math.sin(a*D),x=w.m[12]-H[0],y=w.m[13]-H[1],t=clamp(x*c+y*q,0,1300);return Math.hypot(x-t*c,y-t*q)},L=[-62,-100,-135,-30];return {az:L.find(a=>room(a)>480)??L.sort((a,b)=>room(b)-room(a))[0],el:34,dist:1600,at:[H[0],H[1],50]}},'At the table':()=>({az:-128,el:16,dist:1900,at:[strip.x+20,220,230]}),'From above':()=>({az:-90,el:86,dist:5200,at:[0,-260,0]})}
const cam={follow:false,shown:0},clock=t=>Math.floor(t/60)+':'+String(Math.floor(t%60)).padStart(2,'0')
function setView(n){Object.assign(view,VIEWS[n]());cam.follow=false;if(stage.clientWidth<560)view.dist*=1.15;marks()}
function marks(){
 const s=(q,v)=>$(q).setAttribute('aria-pressed',v);$('#pause').textContent=app.paused?'Play':'Pause';s('#follow',cam.follow);s('#labels',scene.showLabels)
 document.querySelectorAll('#speeds button').forEach(b=>b.setAttribute('aria-pressed',b.textContent==='×'+app.speed));document.querySelectorAll('#colors button').forEach((b,k)=>b.setAttribute('aria-pressed',k===P3.finish));document.querySelectorAll('#where button').forEach(b=>b.setAttribute('aria-pressed',WHERE[b.textContent]===want))
}
const WHERE={Anywhere:'any','On the floor':'floor','On its strip':'strip','Out of reach':'high'}
function start(mode){if(st.busy)return;if(app.paused){app.paused=false;marks()}if(st.time===0||st.ended){if(st.ended){say('That one is done. Press New random start for another.');return}st.mode=mode}P3.run(job)}
const stop=()=>{if(st.busy){st.what='Stopping';P3.run(halt)}}
function page(){
 P3.buttons('#views',Object.keys(VIEWS),setView);P3.buttons('#speeds',['×1','×2','×4'],n=>{app.speed=+n.slice(1);marks()});P3.buttons('#colors',['Clay','Sage','Graphite'],n=>{P3.finish=['Clay','Sage','Graphite'].indexOf(n);marks()})
 P3.buttons('#where',Object.keys(WHERE),n=>{want=WHERE[n];deal();marks()});$('#steps').innerHTML=STEPS.map(s=>'<li>'+s+'</li>').join('')
 $('#pause').onclick=()=>{app.paused=!app.paused;marks()};$('#follow').onclick=()=>{cam.follow=!cam.follow;if(cam.follow)view.dist=Math.min(view.dist,1700);marks()};$('#labels').onclick=()=>{scene.showLabels=!scene.showLabels;marks()};$('#plus').onclick=()=>P3.zoom(1/1.2);$('#minus').onclick=()=>P3.zoom(1.2)
 $('#go').onclick=()=>start('voice');$('#missed').onclick=()=>start('missed');$('#stop').onclick=stop;$('#new').onclick=()=>{deal();marks()}
 // the phone can be dragged about on the floor
 let grab=null;const floorAt=r=>{const t=(8-r.from[2])/r.dir[2];return t>0?[r.from[0]+r.dir[0]*t,r.from[1]+r.dir[1]*t]:null}
 app.onGrab=r=>{const p=floorAt(r);if(!p||phone.where!=='floor'||st.taken||phoneGap(...p)>22)return false;grab=[phone.x-p[0],phone.y-p[1]];return true}
 app.onDrag=r=>{const p=floorAt(r);if(!p||!grab||phone.where!=='floor')return;const x=p[0]+grab[0],y=p[1]+grab[1],b=toBody(sim.pose,[x,y]);if(!clearOf(x,y,45)||who.dist([x,y,15])<55||Math.hypot(b[0],b[1])<200)return;phone.x=x;phone.y=y}
 app.onDrop=()=>{if(grab){phone.mu=friction();nav.moved=true}grab=null}
 scene.labels=[{text:'The phone',p:()=>[phone.x,phone.y,phoneZ()+10],dx:30,dy:-60},{text:'The hand you can move',p:()=>handAt(),dx:-90,dy:-70},{text:'Ring on the felt strip',p:()=>strip.on?strip.X[0]:null,dx:40,dy:50},{text:'Charging plate',p:[PLATE.x,PLATE.y,4],dx:30,dy:55},{text:'The robot’s own place',p:[HOME[0],650,60],dx:-150,dy:-40},{text:'Walking frame',p:()=>{const c=clutter.find(o=>o.id==='walker');return c?at(c.m,[250,0,835]):null},dx:40,dy:-40},{text:'Rug rucked up',p:()=>{const c=clutter.find(o=>o.id==='ruck');return c?at(c.m,[0,0,25]):null},dx:40,dy:-40}]
}
const needs=()=>phone.mu*phone.kg*9.81
app.tick=dt=>{
 st.clock+=dt;if(st.busy)st.time+=dt;stripStep(dt,strip.held>=0?clawAt():null)
 if(phone.where==='strip'&&phone.y<EDGE-1)tip();if(fall.on)fallStep(dt);if(phone.where==='drawer'||phone.where==='paws')fromRel()
 callStep(dt);if(st.busy&&!st.call&&!st.taken&&st.time>LIMIT)ring_('Five minutes have passed.')
 if(++st.n%16===0){                                         // how near does any part of it come to the person; are all joints inside their limits
  if(sim.q.some((q,i)=>!allowed(i,q))||sim.bad.some(b=>b))st.joints++
  const b=robotBase_(),c=who.J.pelvis;if(Math.hypot(b[12]-c[0],b[13]-c[1])<1600){const f=P3.legFrames();let g=1e9;for(const p of [[98,40,20],[98,-40,20],[-69,76,30],[-69,-76,30],[60,76,30],[60,-76,30],[0,0,60]])g=Math.min(g,who.dist(at(b,p)));f.forEach((m,i)=>{g=Math.min(g,who.dist(at(m[2],i<2?[80,0,0]:foot[i].p)),who.dist(at(m[1],[C.FEM,0,0]))-8)});st.now=g;if(g<st.gap&&!st.taking){st.gap=g;st.closest=st.what}}else st.now=1e9
 }
}
st.n=0;st.joints=0;st.now=1e9;const robotBase_=P3.robotBase
app.frame=dt=>{
 show();if(cam.follow){const e=1-Math.exp(-dt/.4),b=bodyPose(),to=[b[0],b[1],60];view.at=view.at.map((x,k)=>x+(to[k]-x)*e)}
 if(performance.now()-cam.shown>150){
  cam.shown=performance.now();const h=handAt(),left=LIMIT-st.time
  P3.stats([['Time',clock(st.time)],['Phone to hand',(Math.hypot(phone.x-h[0],phone.y-h[1])/1000).toFixed(2)+' m'],['It calls by itself',st.call&&st.call.by==='robot'?'has called':st.taken?'not needed':'in '+clock(Math.max(0,left))],['Phone to drag',needs().toFixed(1)+' N of 4 N'],['Nearest to you',st.gap>900?'over 90 cm':(st.gap/10).toFixed(0)+' cm'],['Now',st.what]])
 }
}
app.overlay=fg=>{                                          // what is said, as bubbles
 fg.font='600 14px system-ui';fg.textBaseline='middle';const W=stage.clientWidth,H=stage.clientHeight
 for(const t of talk){
  if(t.until<st.clock||!t.text)continue;const b=bodyPose(),p=P3.project(t.by==='you'?P3.add(who.J.head,[0,0,95]):[b[0],b[1],150]);if(!p)continue
  const words=t.text.split(' '),lines=[''],max=Math.min(230,W-40);for(const w of words){const l=lines[lines.length-1];if(l&&fg.measureText(l+' '+w).width>max)lines.push(w);else lines[lines.length-1]=l?l+' '+w:w}
  const w=Math.max(...lines.map(l=>fg.measureText(l).width))+22,h=lines.length*19+13,x=clamp(p[0]-w/2+(t.by==='contact'?90:0),6,W-w-6),y=clamp(p[1]-h-20-(t.by==='contact'?h+8:0),6,H-h-20),you=t.by==='you'
  fg.fillStyle=you?'#ffffff':t.by==='contact'?'#ffe9d6':'#9ad3b4';fg.strokeStyle='#10261c';fg.lineWidth=1.5;fg.beginPath();fg.roundRect(x,y,w,h,10);fg.fill();fg.stroke();fg.beginPath();fg.moveTo(clamp(p[0]-7,x+10,x+w-24),y+h-.8);fg.lineTo(p[0],y+h+14);fg.lineTo(clamp(p[0]+7,x+24,x+w-10),y+h-.8);fg.fill();fg.stroke();fg.fillStyle='#10261c';lines.forEach((l,k)=>fg.fillText(l,x+11,y+16+k*19))
 }
}
const wants=typeof location!=='undefined'&&new URLSearchParams(location.search).get('seed')
deal(wants?+wants:undefined)
if(live){who.build();const first_=scene.objects.length;room();movables();DECOR_LIVING.join(first_,look);scene.centre=[0,-250,300];scene.radius=2850;scene.sky='#e2d8c2';scene.sun=P3.norm([-.45,-.62,.95]);DECOR.sunbeam({u:-150,z:880,w:1350,h:1250,k:.5});Object.assign(view,{min:350,max:9000});page();app.speed=2;setView('Room');marks();P3.start()}
return {st,phone,strip,who,clutter,deal,start,stop,halt,job,nav,fall,givingPlaces,seatsFor,inReach,setView,want:w=>{want=w},get rest(){return rest},
 report:()=>({seed:st.seed,t:Math.round(st.time),what:st.what,ended:st.ended,closest:st.closest,why:st.why,pose:st.pose,phone:phone.where,clutter:clutter.map(c=>c.id+(c.down?' down':'')).join(),strokes:st.strokes,slips:st.slips,forced:st.forced,gap:Math.round(st.gap),joints:st.joints,call:st.call&&st.call.by,landed:st.landed,log:st.log})}
})()
if(typeof module!=='undefined')module.exports=FALL
