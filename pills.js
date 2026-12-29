'use strict'
// "The pill round": a small flat, a person, a weekly pill box and a bottle of water in a light caddy on the robot's tray, and one week
// that runs in time-lapse. Loaded after play3d.js. mm, degrees, z up; the back wall is at +y. Every week is dealt at random.
// Worked out here, not drawn by hand: the way to wherever the person is, where to stand so that the caddy's handle is within the person's reach and
// the robot keeps clear of their legs, how the box is picked off the floor with a claw and swung over the tray, and what the log can honestly say.
const PILLS=(()=>{
const {box,roundBox,cushion,cylinder,ring,tube,merge,view,scene,bot,app,TICK,mix,wrap}=P3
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
// ================= the flat =================
const AREA=[-1900,-1400,2200,900],RUG={x0:-780,x1:380,y0:-760,y1:130,h:3}
const TABLE={x0:-1800,x1:-1010,y0:190,y1:770,z:720},CHAIR=[-745,520],ARM=[-310,250,350,900],WALL=[[470,-60,550,900],[470,-1400,550,-960]],BED={x0:1230,x1:2200,y0:-1000,y1:900,z:450}
const legsAt=(x0,y0,x1,y1,r)=>[[x0,y0],[x1,y0],[x0,y1],[x1,y1]].map(([x,y])=>[x-r,y-r,x+r,y+r])
const solids=[...legsAt(TABLE.x0+40,TABLE.y0+40,TABLE.x1-40,TABLE.y1-40,24),...legsAt(CHAIR[0]-180,CHAIR[1]-180,CHAIR[0]+180,CHAIR[1]+180,18),ARM,...WALL,[BED.x0,BED.y0,BED.x1,BED.y1]],rounds=[[720,740,130]]
const HOME=[345,-1185,180],onRug=(x,y)=>x>RUG.x0&&x<RUG.x1&&y>RUG.y0&&y<RUG.y1
bot.ground=(x,y)=>onRug(x,y)?RUG.h:0
// where the person can be: where they sit (their own frame faces -y), which way they are turned, and what a hand could put the box down on there
const SPOTS={
 kitchen:{name:'in the kitchen',at:[CHAIR[0],CHAIR[1]+20,445],turn:0,high:[-1130,300,TABLE.z,20],on:'on the kitchen table',back:.02},
 chair:{name:'in the armchair',at:[20,590,440],turn:0,high:[308,420,602,90],on:'on the arm of the chair',back:.16},
 bed:{name:'on the edge of the bed',at:[BED.x0+95,-330,BED.z],turn:-90,high:[1420,150,BED.z+12,35],on:'on the bed',back:.02},
}
const DAYS=['Monday','Tuesday','Wednesday','Thursday','Friday','Saturday','Sunday']

// ================= what the robot carries =================
// The caddy stands in the tray (robot's body frame): box on the left, bottle on the right, a tall handle over both so that nobody has to bend to the floor.
const KG={box:.045,pills:.003,caddy:.035,bottle:.02,water:.15}
const BOX={L:100,W:34,H:20},LOOP=18,CADDY_Z=46,GRIP=330,INBOX=[5,28,14],INBOTTLE=[4,-24,56]          // places in the caddy's own frame, whose origin is the middle of its floor
const caddy={where:'tray',m:P3.ONE},pbox={where:'caddy',m:P3.ONE,x:0,y:0,a:0,z:0},bottle={where:'caddy',m:P3.ONE,full:1},lids=[]
for(let k=0;k<7;k++)lids.push({a:0,want:0,pills:3,opened:false})
const lidX=k=>-BOX.L/2+(k+.5)*BOX.L/7
const load_=()=>Math.round(1000*((caddy.where==='tray'?KG.caddy:0)+(pbox.where==='caddy'&&caddy.where==='tray'?KG.box+KG.pills*lids.reduce((s,l)=>s+l.pills/3,0):0)+(bottle.where==='caddy'&&caddy.where==='tray'?KG.bottle+KG.water*bottle.full:0)))
const trayFrame=()=>mul(P3.robotBase(),move(0,0,CADDY_Z))
const st={busy:false,clock:0,day:0,T:8,what:'Resting',said:'',stage:-1,time:0,place:'chair',asleep:false,out:false,visits:0,log:[],gap:1e9,now:1e9,fails:[],trays:0,picks:0,ended:'',fade:0,card:'',mood:'takes',done:false,joints:0,n:0}
const say=t=>{st.said=t;const e=$('#task');if(e)e.textContent=t},cap=s=>s[0].toUpperCase()+s.slice(1)
const talk=[],speak=(by,text,s=4)=>{for(const t of talk)if(t.by===by)t.until=0;talk.push({by,text,until:st.clock+s})}

// ================= the person =================
const who=FIG.make({man:true,top:'sweater',hairStyle:'side',hair:'#c9c5bd',glasses:true,shirt:'#5d7f8c',trousers:'#7a6a58',socks:'#8c4a43',collar:'#e9e2d2',age:.75})
who.pose_=P=>{const {T,J}=FIG.solvePose(P);who.T=T;who.J=J;who.P=P;who.caps=FIG.CAPS(J);return who}
const lap=(s,o={})=>({to:[s*92,-235,205],pole:[s*.8,.5,-.4],dir:[-s*.4,-.9,-.16],palm:[0,0,-1],...o})
/** Sitting, in the person's own frame (z=0 is the seat). u: how far bent forward, 0 to 1, towards side k. */
function sit(place,u=0,k=0,hands,nod=0){
 const S=SPOTS[place],s=k?-1:1,b=S.back,z=S.at[2]
 return {at:[0,0,98],up:P3.norm([s*.08*u,b*.6-.62*u,1-.3*u]),lat:[1,0,0],upC:P3.norm([s*.22*u,b-1.05*u,1-.62*u]),latC:P3.norm([1,0,-s*.25*u]),upH:P3.norm([s*.1*u,-.1-.7*u-nod,1-.3*u]),latH:[1,0,0],sh:[[0,0,0],[0,0,0]],
  hands:hands||[lap(1),lap(-1)],feet:[1,-1].map(q=>({to:[q*108,-438,78-z],pole:[q*.12,-1,.7],dir:[q*.12,-1,-.06]}))}
}
function toRoom(P,[x,y,z],turn){
 const c=Math.cos(turn*D),s=Math.sin(turn*D),d=v=>[c*v[0]-s*v[1],s*v[0]+c*v[1],v[2]],p=v=>{const q=d(v);return [q[0]+x,q[1]+y,q[2]+z]},o={...P,at:p(P.at)}
 for(const k of ['up','upC','upH','lat','latC','latH'])o[k]=d(P[k]);o.hands=P.hands.map(h=>({to:p(h.to),pole:d(h.pole),dir:d(h.dir),palm:d(h.palm)}));o.feet=P.feet.map(f=>({to:p(f.to),pole:d(f.pole),dir:d(f.dir)}));return o
}
const spot=()=>SPOTS[st.place],inRoom=p=>{const S=spot(),c=Math.cos(S.turn*D),s=Math.sin(S.turn*D);return [S.at[0]+c*p[0]-s*p[1],S.at[1]+s*p[0]+c*p[1],S.at[2]+p[2]]},inSeat=w=>{const S=spot(),c=Math.cos(S.turn*D),s=Math.sin(S.turn*D),x=w[0]-S.at[0],y=w[1]-S.at[1];return [c*x+s*y,-s*x+c*y,w[2]-S.at[2]]}
let pose=null                                              // the pose now, in the person's own frame
const setPose=P=>{pose=P;who.pose_(toRoom(P,spot().at,spot().turn));st.dirty=true}
const SLEEP=()=>{const P=JSON.parse(JSON.stringify(LIE.back.p));P.upC=[0,.99,.12];P.upH=[0,.98,.2];P.latH=[1,0,-.25];P.hands=[{to:[250,60,40],pole:[1,0,.2],dir:[-.1,-1,0],palm:[0,0,-1]},{to:[-60,150,222],pole:[-1,0,-.3],dir:[.95,.2,-.12],palm:[0,0,-1]}];P.feet=[1,-1].map(s=>({to:[s*110,-815,60],pole:[s*.2,0,1],dir:[s*.3,-.95,.12]}));P.floor=0;P.asleep=true;return toRoom(P,[1720,-40,BED.z-14],0)}
function seat(place,asleep){st.place=place;st.asleep=!!asleep;if(asleep){who.pose_(SLEEP());st.dirty=true}else setPose(sit(place));nav.build()}

const nav=makeNav({area:AREA,keep:75,people:()=>st.out||st.asleep?[]:[who],still:()=>[...solids,...rounds],extra:(x,y)=>pbox.where==='floor'&&!nav.skip?boxGap([-52,-19,52,19],...toBody([pbox.x,pbox.y,pbox.a],[x,y]))-16:1e9})

// ================= picking the box off the floor =================
// The box has a loop of cord on top. The claw takes the loop, the box hangs level below it, and the leg folds back over the body until the box is over its place in the caddy.
const GRIPP=[65.2,0,12],LEAN=P3.leanFor(0,legs.map((_,i)=>home(i))),FEET=legs.map((_,i)=>home(i)),HOLD=9
const clawAt=()=>at(P3.legFrames()[0][2],GRIPP),reachTo=(p,claw)=>P3.reach(0,back(P3.robotBase(),p),GRIPP,claw,-90,-150,-8)
/** The leg pose that holds the loop over the box's place: searched once among all the poses the joints allow. */
const OVER=(()=>{const T=[INBOX[0],INBOX[1],CADDY_Z+INBOX[2]+BOX.H/2+LOOP+6];let best=null;const look_=(h0,h1,k0,k1,a0,a1,s)=>{for(let h=h0;h<=h1;h+=s)for(let k=k0;k<=k1;k+=s)for(let a=a0;a<=a1;a+=s){const q=[h,k,a,HOLD],p=at(frames(0,q)[2],GRIPP),e=Math.hypot(p[0]-T[0],p[1]-T[1])+Math.max(0,T[2]-p[2])*2+Math.max(0,p[2]-T[2]-14)*.6;if((!best||e<best.e)&&allowed(0,q))best={q,e,p}}};look_(0,60,80,118,-100,-20,4);const [h,k,a]=best.q;look_(h-4,h+4,k-4,Math.min(118,k+4),a-4,a+4,1);return best})()
const AIMS=[];for(let x=110;x<=170;x+=10)for(let y=-10;y<=110;y+=10)AIMS.push([x,y])
const canReach=(b,z)=>P3.reach(0,[b[0]-LEAN[0],b[1]-LEAN[1],z-set.height],GRIPP,HOLD,-90,-150,-8)
const GOOD=AIMS.filter(b=>canReach(b,BOX.H+LOOP-4)&&canReach(b,BOX.H+LOOP+34))
/** Where to stand so that the claw takes the loop and the box, once over the tray, lies along it. */
function pickPlaces(){
 const p=[pbox.x,pbox.y],out=[]
 for(const b of GOOD)for(const s of [0,180])for(const da of [0,-10,10,-20,20]){
  const yaw=Math.atan2(b[1]-LEAN[1]-C.HY,b[0]-LEAN[0]-C.HX)/D,rel=yaw-OVER.q[0]+da,a=wrap(pbox.a+s-rel),w=toWorld([0,0,a],b),pose_=[p[0]-w[0],p[1]-w[1],a]
  const near=(q,r)=>boxGap([-BOX.L/2,-BOX.W/2,BOX.L/2,BOX.W/2],...toBody([b[0],b[1],rel],q))<r
  if(FEET.some(f=>near(f,15))||near([98,40],8)||near([98,-40],8)||near([98,0],8)||near([72,60],8))continue
  if(!nav.fits(pose_))continue;const q=toWorld(pose_,[-120,0]),pre=[q[0],q[1],a];if(nav.fits(pre))out.push({p:pose_,pre,c:Math.abs(da)*2})
 }
 return out
}
function* handLine(p,claw,speed=90){
 const a=clawAt(),T=Math.max(.1,P3.len(P3.sub(p,a))/speed),c0=sim.arm.q[3];let ok=true
 for(let t=0;t<T;t+=TICK){const u=Math.min(1,(t+TICK)/T),q=reachTo(mix(a,p,u),c0+(claw-c0)*u);if(q&&Math.max(...q.slice(0,3).map((v,k)=>Math.abs(v-sim.arm.q[k])))<9)sim.arm={...sim.arm,q};else ok=false;yield}
 return ok
}
function* fetchBox(){
 st.what='Fetching the box';say('You left the pill box on the floor. It weighs about 65 g, so a claw can lift it by its cord loop.');nav.skip=true;nav.survey();const F=yield* nav.flood(sim.pose);let best=null
 for(const s of pickPlaces()){const e=nav.nodeBy(F,s.pre);if(e&&(!best||e.c+s.c<best.k))best={...s,e,k:e.c+s.c}}
 nav.skip=false;if(!best)return false
 nav.skip=true;yield* nav.along(nav.wayTo(F,best.e.n,best.pre));nav.skip=false;yield* stepTo(best.p,45,2,.8);yield* P3.freeLeg(0);yield* P3.lean(toBody(sim.pose,toWorld(best.p,LEAN)))
 const top=[pbox.x,pbox.y,bot.ground(pbox.x,pbox.y)+BOX.H+LOOP-4],up=P3.add(top,[0,0,36]),q=reachTo(up,45);if(!q){yield* P3.plantLeg();return false}
 yield* P3.armVia(q,170);if(!(yield* handLine(top,45,80))){yield* P3.plantLeg();return false}
 yield* P3.arm([...sim.arm.q.slice(0,3),HOLD],200);const h=at(P3.legFrames()[0][2],[65.2,0,0]),b0=bodyPose()[2]+sim.arm.q[0];pbox.turn=wrap(pbox.a-b0);pbox.where='claw';st.picks++;yield* P3.wait(.15)
 st.what='Lifting it into the caddy';yield* handLine(up,HOLD,80);yield* P3.armVia(OVER.q,120);yield* P3.wait(.3)
 pbox.where='caddy';pbox.drop=1;yield* P3.arm([...OVER.q.slice(0,3),40],200);yield* P3.plantLeg();return true
}

// ================= standing where a hand can reach the handle =================
const tops=FIG.UA+FIG.FA
/** How far the person must bend (0 to 1) for hand k to close on the handle at p (their own frame), or null. */
function bend(p,k){for(let u=0;u<=1.001;u+=.1){const J=FIG.solvePose(sit(st.place,u,k)).J['shoulder'+k],w=[p[0],p[1]+62,p[2]+30];if(P3.len(P3.sub(w,J))<tops*.97)return u}return null}
function offers(){
 const out=[];for(const k of [0,1])for(const x of [345,375,405,440])for(const y of [-330,-390,-450,-510,-570]){
  const s=k?-1:1,p=inRoom([s*x,y,0]),u=bend([s*x,y,GRIP+CADDY_Z+34-spot().at[2]],k);if(u===null)continue
  for(let a=0;a<360;a+=30){const q=[p[0],p[1],wrap(a)];if(nav.fits(q,3))out.push({q,k,u,x,y})}}
 return out
}
function* comeTo(){
 st.what='Coming to you';nav.survey();const F=yield* nav.flood(sim.pose);let best=null
 for(const o of offers()){const e=nav.nodeBy(F,o.q);if(!e)continue;const c=e.c+o.u*900;if(!best||c<best.c)best={...o,e,c}}
 if(!best)return null
 yield* nav.along(nav.wayTo(F,best.e.n,best.q));st.offer=best;return best
}
/** Stands off where it can be seen without waking anyone. */
function* standOff(p,r){st.what='Going to look';nav.survey();const F=yield* nav.flood(sim.pose);let best=null;for(let a=0;a<360;a+=20)for(const d of [r,r+150]){const q=[p[0]+Math.cos(a*D)*d,p[1]+Math.sin(a*D)*d,wrap(a+180)],e=nav.fits(q,6)&&nav.nodeBy(F,q);if(e&&(!best||e.c<best.c))best={q,e,c:e.c}}
 if(!best)return false;yield* nav.along(nav.wayTo(F,best.e.n,best.q));return true}

// ================= what the person does with it (this is the person, not the robot) =================
const V=P3
function* go(P,T){const a=pose;for(let t=0;t<T;t+=TICK){const u=t/T;setPose(FIG.lerp(a,P,u*u*(3-2*u)));yield}setPose(P)}
const gripHand=(p,s)=>{const d=V.norm([-s*.35,-1,0]);return {to:[p[0]-d[0]*66,p[1]-d[1]*66,p[2]+26],dir:[d[0],d[1],-.05],palm:[0,0,-1],pole:[s*.7,.8,-.2]}}      // closed over the handle from above
const LAPC=[0,-262,176]                                    // where the caddy stands on the lap
const handleOnLap=[LAPC[0],LAPC[1],LAPC[2]+GRIP]
const heldBox=s=>[s*38,-318,372]
const palmUp=(p,s)=>{const d=V.norm([-s*.55,-.8,.06]);return {to:[p[0]-d[0]*70,p[1]-d[1]*70,p[2]-34],dir:d,palm:[0,0,1],pole:[s*.9,.2,-.5]}}
const pointAt=(p,s)=>{const d=V.norm([-s*.55,-.55,-.62]);return {to:[p[0]-d[0]*104,p[1]-d[1]*104,p[2]-d[2]*104],dir:d,palm:V.norm([-s*.5,.2,-.8]),pole:[s*.9,.3,-.3]}}
const mouth=()=>[0,-118+spot().back*300,738]
const toMouth=s=>{const m=mouth(),d=V.norm([-s*.55,.62,.56]);return {to:[m[0]-d[0]*100,m[1]-24-d[1]*100,m[2]-d[2]*100],dir:d,palm:V.norm([-s*.2,.8,-.6]),pole:[s,-.2,-.6]}}
const round_=(p,s)=>({to:[p[0]+s*40,p[1]+58,p[2]],dir:[0,-1,0],palm:[-s,0,0],pole:[s*.9,.4,-.5]})                    // the hand round an upright bottle
const drink=s=>{const m=mouth(),t=V.norm([0,1,-.22]),c=[m[0],m[1]-20-t[1]*58,m[2]-t[2]*58],d=[0,.22,.97];return {to:[c[0]+s*40-d[0]*55,c[1]-d[1]*55,c[2]-d[2]*55],dir:d,palm:[-s,0,0],pole:[s,-.3,-.5]}}
const handFrame=k=>{const t=who.T[HB+k*HB1];return [...t.R.slice(0,3),0,...t.R.slice(3,6),0,...t.R.slice(6,9),0,...t.o,1]}
const HB=FIG.BI.hand0,HB1=FIG.BI.hand1-FIG.BI.hand0
const lidAt=k=>V.add(back_(pbox.m,[lidX(k),0,BOX.H/2+4]),[0,0,0]),back_=(m,p)=>inSeat(at(m,p))
/** Takes the caddy on to the lap. */
function* takeCaddy(){
 const o=st.offer,k=o.k,s=k?-1:1,g=inSeat(at(trayFrame(),[0,0,GRIP]));st.what='Waiting while you take it'
 const H=pose.hands.map(h=>({...h})),reach=[...H];reach[k]=gripHand(V.add(g,[0,0,45]),s);yield* go(sit(st.place,o.u,k,reach),1.5);const on=[...H];on[k]=gripHand(g,s);yield* go(sit(st.place,o.u,k,on),.5)
 caddy.where='hand';caddy.k=k;caddy.from=[g,trayFrame()];const up=[...H];up[k]=gripHand([g[0],g[1]*.85,handleOnLap[2]+45],s);yield* go(sit(st.place,o.u*.35,k,up),1.3);const lapH=[...H];lapH[k]=gripHand(V.add(handleOnLap,[0,0,25]),s);yield* go(sit(st.place,.12,k,lapH),1.1);lapH[k]=gripHand(handleOnLap,s);yield* go(sit(st.place,.12,k,lapH),.4);caddy.where='lap';yield* P3.wait(.2)
}
function* giveBack(){
 const o=st.offer,k=o.k,s=k?-1:1,g=inSeat(at(trayFrame(),[0,0,GRIP])),a=[lap(1),lap(-1)];a[k]=gripHand(handleOnLap,s);yield* go(sit(st.place,.05,k,a),.9)
 caddy.where='hand';caddy.k=k;const up=[lap(1),lap(-1)];up[k]=gripHand(V.add(handleOnLap,[0,0,45]),s);yield* go(sit(st.place,.05,k,up),.5);up[k]=gripHand([g[0],g[1]*.85,handleOnLap[2]+45],s);yield* go(sit(st.place,o.u*.35,k,up),1.1);const b=[lap(1),lap(-1)];b[k]=gripHand(g,s);yield* go(sit(st.place,o.u,k,b),2);caddy.where='tray';yield* P3.wait(.15);yield* go(sit(st.place),1.4)
}
/** Holds the box in one hand and opens a lid with the other. */
function* openLid(d){
 const k=st.offer.k,s=k?-1:1,j=1-k,q=-s,h=[null,null];h[k]=pose.hands[k];h[j]=palmUp(V.add(LAPC,[INBOX[0],INBOX[1],INBOX[2]]),q);h[k]=lap(s)
 if(pbox.where==='caddy'){h[j]=palmUp([LAPC[0]+INBOX[1]*0,LAPC[1]-6,LAPC[2]+70],q);yield* go(sit(st.place,.08,k,h),.9);pbox.where='palm';pbox.k=j;pbox.t=0}
 const h2=[...h];h2[j]=palmUp(heldBox(q),q);yield* go(sit(st.place,.04,k,h2,.3),1);const h3=[...h2];h3[k]=pointAt(lidAt(d),s);yield* go(sit(st.place,.04,k,h3,.35),.9);lids[d].want=112;lids[d].opened=true;yield* P3.wait(.6)
}
function* closeLid(d){const k=st.offer.k,s=k?-1:1,h=[...pose.hands];h[k]=pointAt(V.add(lidAt(d),[0,0,18]),s);yield* go(sit(st.place,.04,k,h,.35),.6);lids[d].want=0;yield* P3.wait(.5)}
function* swallow(d){
 const k=st.offer.k,s=k?-1:1,H=()=>[...pose.hands];let h=H();h[k]=pointAt(V.add(lidAt(d),[0,0,-6]),s);yield* go(sit(st.place,.04,k,h,.35),.5);lids[d].pills=0
 h=H();h[k]=toMouth(s);yield* go(sit(st.place,0,k,h,-.1),1.1);yield* P3.wait(.35)
 const b=V.add(LAPC,INBOTTLE);h=H();h[k]=round_(V.add(b,[0,0,12]),s);yield* go(sit(st.place,.1,k,h,.3),1.2);bottle.where='hand';bottle.k=k;yield* P3.wait(.15)
 h=H();h[k]=drink(s);yield* go(sit(st.place,0,k,h,-.32),1.3);for(let t=0;t<1.5;t+=TICK){bottle.full=Math.max(.15,bottle.full-TICK*.5);yield}
 h=H();h[k]=round_(V.add(b,[0,0,12]),s);yield* go(sit(st.place,.1,k,h,.3),1.2);bottle.where='caddy';h=H();h[k]=lap(s);yield* go(sit(st.place,.04,k,h,.2),.6)
}
/** Puts the box back in the caddy, or down somewhere else. */
function* putBox(where){
 const k=st.offer.k,j=1-k,q=k?1:-1,h=[...pose.hands]
 if(where==='caddy'){h[j]=palmUp([LAPC[0],LAPC[1]-6,LAPC[2]+70],q);yield* go(sit(st.place,.08,k,h),1);pbox.where='caddy';pbox.drop=1;h[j]=lap(q);yield* go(sit(st.place,.04,k,h),.7);return}
 const S=spot(),g=where==='floor'?st.drop:inSeat(S.high.slice(0,3)),s2=Math.sign(g[0])||1,u=where==='floor'?1:.45,to=[...h],m=g.slice();to[j]=palmUp([q*clamp(Math.abs(g[0]),0,470),clamp(g[1],-420,-120),where==='floor'?60:g[2]+60],q);yield* go(sit(st.place,u*.6,j,to),1.6)
 const w=at(pbox.m,[0,0,0]),e=inRoom(g),a0=Math.atan2(pbox.m[1],pbox.m[0])/D,a1=where==='floor'?st.dropA:S.high[3],z1=(where==='floor'?bot.ground(e[0],e[1]):S.high[2])+BOX.H/2;pbox.where='moving'
 for(let t=0;t<.7;t+=TICK){const v=t/.7,f=v*v*(3-2*v);pbox.m=mul(move(...mix(w,[e[0],e[1],z1],f)),turnZ(a0+wrap(a1-a0)*f));yield}
 Object.assign(pbox,{where,x:e[0],y:e[1],a:a1,z:z1});h[j]=lap(q);yield* go(sit(st.place,.04,k,h),1.1)
}
/** Somewhere beside the chair where a dropped arm would leave the box, with floor round it. */
function dropSpot(){for(let n=0;n<60;n++){const j=1-st.offer.k,q=j?-1:1,g=[q*between(330,520),between(-620,-360),0],w=inRoom(g);if(nav.room(w[0],w[1])<75||Math.hypot(w[0]-sim.pose[0],w[1]-sim.pose[1])<260)continue;const old={...pbox};Object.assign(pbox,{x:w[0],y:w[1],a:between(-180,180)});nav.skip=true;const ok=pickPlaces().length>0;nav.skip=false;const a=pbox.a;Object.assign(pbox,old);if(ok){st.drop=g;st.dropA=a;return true}}return false}

// ================= the week =================
const STEPS=['Sets out at eight with the closed box and the water','Finds you. If you are asleep, it does not wake you','Asks once, and waits while you take the caddy','Notes which lid was opened','Comes back every half hour if the lid stays shut','At ten: tells the person you have chosen that it is still shut']
const phase=n=>{st.stage=n;document.querySelectorAll('#steps li').forEach((li,k)=>{li.className=k===n?'now':''})}
const hhmm=T=>String(Math.floor(T+1e-6)).padStart(2,'0')+':'+String(Math.floor((T+1e-6)%1*60)).padStart(2,'0')
/** Time passes: the picture dims, things change, the picture comes back. */
function* cut(card,change){st.card=card;sim.order=[0,0,0];for(let t=0;t<.45;t+=TICK){st.fade=t/.45;yield}st.fade=1;change();yield* P3.wait(.7);for(let t=0;t<.45;t+=TICK){st.fade=1-t/.45;yield}st.fade=0;st.card=''}
const LOOKS={kitchen:'kitchen',chair:'armchair',bed:'bed'}
function deal(n){                                          // a new week
 if(n!==undefined)seed=n;st.seed=seed;P3.run(null);set.height=34;set.stance=0;P3.teleport(...HOME);talk.length=0
 st.week=DAYS.map(()=>({start:pick(['kitchen','kitchen','chair','chair','chair','bed','asleep','asleep','out']),mood:pick(['takes','takes','takes','takes','later','later','quiet','wrong']),leave:pick(['caddy','caddy','caddy','floor','floor','high'])}))
 Object.assign(st,{busy:false,day:0,visit:0,T:7.95,what:'Resting',time:0,visits:0,log:DAYS.map(()=>null),gap:1e9,fails:[],picks:0,ended:'',fade:0,card:'',done:false,begun:false,joints:0,out:false})
 caddy.where='tray';pbox.where='caddy';pbox.drop=0;bottle.where='caddy';bottle.full=1;for(const l of lids)Object.assign(l,{a:0,want:0,pills:3,opened:false})
 morning();phase(-1);say('The box is filled and closed. A person did that, not the robot. Press Start the week.');logShow()
}
function morning(){const w=st.week[st.day];st.T=7.95;st.visit=0;st.out=w.start==='out';st.mood=w.mood;bottle.full=1;seat(st.out?'chair':w.start==='asleep'?'bed':w.start,w.start==='asleep');if(st.out)nav.build()}
/** Half an hour later: some people have woken up, come home or changed their mind. */
function halfHour(){
 st.T=8+st.visit*.5
 if(st.asleep){if(chance(.55)){seat(chance(.6)?'bed':'kitchen');clearRobot();st.woke=true}}
 else if(st.out){if(chance(.45)){st.out=false;seat(pick(['kitchen','chair']));clearRobot()}}
 else if(chance(.25)){const p=pick(['kitchen','chair','bed'].filter(p=>p!==st.place));seat(p);clearRobot()}
 if(st.mood==='later'&&chance(.7))st.mood='takes';if(st.mood==='quiet'&&chance(.3))st.mood='takes'
}
/** If the person now sits where the robot was waiting, it has stepped aside meanwhile. */
function clearRobot(){nav.survey();if(!nav.fits(sim.pose,-20)){for(let r=60;r<900;r+=60)for(let a=0;a<360;a+=30){const q=[sim.pose[0]+Math.cos(a*D)*r,sim.pose[1]+Math.sin(a*D)*r,sim.pose[2]];if(nav.fits(q,8)){P3.teleport(...q);return}}}}
function note(kind,text){st.log[st.day]={kind,text,at:hhmm(st.T)};logShow()}
function logShow(){const e=$('#log');if(!e||!live)return;e.innerHTML=DAYS.map((d,k)=>{const l=st.log[k],c=!l?'#33443c':l.kind==='ok'?'#9ad3b4':l.kind==='late'?'#e9c46a':'#ff9a6b';return '<div style="display:grid;grid-template-columns:14px 40px 50px 1fr;gap:8px;align-items:baseline;font-size:14px;margin:5px 0;color:#b4c6bf"><i style="width:11px;height:11px;border-radius:50%;background:'+c+'"></i><span style="color:#eef5f2">'+d.slice(0,3)+'</span><span style="font-variant-numeric:tabular-nums">'+(l?l.at:'')+'</span><span>'+(l?l.text:'')+'</span></div>'}).join('')}
/** The person fetches the box from where the claw cannot reach. */
function* youFetch(){say('The box is '+pbox.on+', where the robot cannot get at it. It says so, and you fetch it yourself.');speak('bot','Your pill box is '+pbox.on+'. I cannot reach it.',4);yield* P3.wait(3);yield* cut('You fetch the box',()=>{pbox.where='caddy';pbox.drop=0})}
/** One visit. True when the day is settled. */
function* visit(){
 const d=st.day,day=DAYS[d],w=st.week[d];st.visits++
 if(pbox.where==='floor'){phase(0);if(!(yield* fetchBox())){st.fails.push('box on the floor: no room to take it');say('It cannot get at the box on the floor. It will ask you for it.');pbox.on='on the floor in a tight place';pbox.where='high'}}
 phase(1)
 if(st.out){say('Nobody is at home. It waits by the armchair and looks again in half an hour.');yield* standOff([20,300],620);return false}
 if(st.asleep){say('You are asleep. It does not wake you. It waits outside the bedroom and looks again in half an hour.');yield* standOff([1000,-560],160);yield* P3.wait(1.2);return false}
 say(cap(day)+', '+hhmm(st.T)+'. You are '+spot().name+'. It brings the caddy to you.');if(!(yield* comeTo())){st.fails.push('no place to stand '+spot().name);say('It finds no place to stand by you.');return false}
 st.trays++;phase(2);speak('bot','Good morning. It is '+day+'. Here is your pill box, and water.',4);st.what='Asking';yield* P3.wait(2.4)
 if(st.mood==='later'){speak('you','“Later.”',3);say('You say later. It does not argue. It comes back in half an hour.');yield* P3.wait(2.6);return false}
 if(st.mood==='quiet'){say('You do not take it. It waits a while, and does not ask again and again.');yield* P3.wait(4);return false}
 if(pbox.where==='high')yield* youFetch()
 say('You lift the caddy off by its handle, at about the height of the seat.');yield* takeCaddy();phase(3)
 if(st.mood==='wrong'){
  const x=d<6?d+1:d-1;yield* openLid(x);speak('bot','That is '+DAYS[x]+'’s lid. Today is '+day+'.',4);say('The switch under '+DAYS[x]+'’s lid has opened, and today is '+day+'. It says so. It does not say what to take.');yield* P3.wait(2.4);yield* closeLid(x)
  if(chance(.3)){speak('you','“I am not sure any more.”',3);yield* P3.wait(2);note('bad','Wrong lid opened, then none. Your contact was told.');say('You are not sure, and put the box back. The robot tells the person you have chosen that '+DAYS[x]+'’s lid was opened and '+day+'’s was not. Sorting that out is for people.');speak('contact','To your contact: “'+DAYS[x]+'’s lid was opened today, '+day+'’s was not.”',6);yield* putBox('caddy');yield* giveBack();return true}
 }
 yield* openLid(d);say(cap(day)+'’s lid is open. That is all the robot knows: it cannot see whether you swallow anything.');yield* swallow(d);yield* closeLid(d)
 let to=w.leave;if(to==='floor'&&!dropSpot())to='caddy';yield* putBox(to);if(to==='high')pbox.on=spot().on;yield* giveBack()
 note(st.visit?'late':'ok','Lid opened'+(st.mood==='wrong'?', after a wrong one':'')+(st.visit?', visit '+(st.visit+1):''));say(to==='caddy'?'Noted. The box is back in the caddy.':'Noted. You put the box down '+(to==='floor'?'on the floor':spot().on)+' and the robot leaves it for tomorrow.');yield* P3.wait(1.5);return true
}
function* week(){
 st.busy=true;yield* settle()
 while(st.day<7){
  if(!st.log[st.day]&&lids[st.day].opened&&!lids[st.day].pills)note(st.visit?'late':'ok','Lid opened'+(st.visit?', visit '+(st.visit+1):''))      // it was opened just before a stop
  if(!st.log[st.day]){
   if(!st.begun){st.begun=true;yield* cut(DAYS[st.day],()=>{st.T=8})}
   if(!(yield* visit())){
    if(st.visit>=4){phase(5);note('bad',(st.out?'Nobody at home':'Lid not opened')+' by ten. Your contact was told.');say('It is ten, and '+DAYS[st.day]+'’s lid is still shut. The robot tells the person you have chosen: that one fact and nothing else. It does not tell you to take it later, or to take two tomorrow.');speak('contact','To your contact: “'+DAYS[st.day]+'’s lid has not been opened by ten.”',6);yield* P3.wait(4)}
    else{phase(4);st.visit++;yield* P3.wait(.6);yield* cut('Half an hour later',halfHour);continue}
   }
  }
  st.what='Going back to its place';if(Math.hypot(sim.pose[0]-HOME[0],sim.pose[1]-HOME[1])>30)yield* nav.goTo(HOME)
  if(st.day===6)break
  st.day++;yield* cut(DAYS[st.day],()=>{morning();st.T=8;clearRobot()})
 }
 st.busy=false;st.done=true;st.ended='week';st.what='Resting';phase(-1);const n=st.log.filter(l=>l.kind!=='bad').length;say('The week is over. The right lid was opened on '+n+' of 7 days'+(n<7?', and '+(n===6?'one day was':(7-n)+' days were')+' reported to the person you have chosen':'')+'. Press New week for another.')
}
/** Puts everything back where it belongs after a stop, and lets go. */
function* settle(){
 sim.order=[0,0,0];st.fade=0;st.card='';if(pbox.where==='claw'){pbox.where='caddy';pbox.drop=0}if(sim.arm)yield* P3.plantLeg()
 for(const l of lids)l.want=0;if(bottle.where!=='caddy')bottle.where='caddy';if(pbox.where==='palm'||pbox.where==='moving')pbox.where='caddy'
 if(!st.asleep&&!st.out&&JSON.stringify(pose)!==JSON.stringify(sit(st.place))){if(caddy.where!=='tray')yield* giveBack();else yield* go(sit(st.place),1)}else caddy.where='tray'
}
function* halt(){yield* settle();st.busy=false;st.what='Stopped';phase(-1);say('Stopped on '+DAYS[st.day]+'. Press Go on with the week when you are ready.')}
/** Where the caddy, the box and the bottle are now. */
function carry(){
 if(caddy.where==='tray')caddy.m=trayFrame()
 else{const S=spot(),t=S.turn,h=caddy.where==='lap'?inRoom(LAPC):null;if(h)caddy.m=mul(move(...h),turnZ(t+90));else{const g=who.J['hand'+caddy.k],b=trayFrame(),a0=Math.atan2(b[1],b[0])/D,home_=Math.hypot(g[0]-b[12],g[1]-b[13])<150?Math.hypot(g[0]-b[12],g[1]-b[13])/150:1,q=t+90;caddy.m=mul(move(g[0],g[1],g[2]-26-GRIP+4),turnZ(a0+wrap(q-a0)*home_))}}
 if(pbox.where==='caddy'){pbox.drop=Math.max(0,(pbox.drop||0)-TICK*5);pbox.m=mul(caddy.m,move(INBOX[0],INBOX[1],INBOX[2]+pbox.drop*14))}
 else if(pbox.where==='claw'){const c=clawAt();pbox.m=mul(move(c[0],c[1],c[2]-LOOP-BOX.H/2+4),turnZ(bodyPose()[2]+sim.arm.q[0]+pbox.turn))}
 else if(pbox.where==='palm'){const h=who.J['hand'+pbox.k];pbox.m=mul(move(h[0],h[1],h[2]+34),turnZ(spot().turn))}
 else if(pbox.where==='floor')pbox.m=mul(move(pbox.x,pbox.y,bot.ground(pbox.x,pbox.y)+BOX.H/2),turnZ(pbox.a))
 if(bottle.where==='caddy')bottle.m=mul(caddy.m,move(...INBOTTLE));else{const s=bottle.k?-1:1;bottle.m=mul(handFrame(bottle.k),mul(move(56,0,-40),turnX(s*90)))}
 for(const l of lids)l.a+=clamp(l.want-l.a,-TICK*320,TICK*320)
}
// ================= drawing =================
const look={},hideBack=e=>e[1]>905
/** A calm small flat: pale birch, linen, soft blue-green; kitchen corner and armchair on the left, the bedroom on the right of the low cut wall. New things stand outside AREA, on the wall or on furniture. */
function room(){
 const Q=DECOR,L=DECOR_LIVING,W=905,LEFT=-2560,RIGHT=2900,OAK='#c9a06c',T=TABLE,pl=(g,o)=>P3.put(g,o)
 Q.planks({x0:LEFT,y0:-3000,x1:RIGHT,y1:W,w:150,l:1800,color:'#cda87a',vary:.06,seed:31})
 Q.wall({from:[510,W],to:[LEFT,W],color:'#d2dcd6'});Q.wall({from:[RIGHT,W],to:[510,W],color:'#e4d6ca'});Q.wall({from:[LEFT,W],to:[LEFT,-3000],color:'#c9d4ce'});Q.wall({from:[RIGHT,-3000],to:[RIGHT,W],color:'#ddcfc2'})
 // the wall between the rooms, cut low so that one can see over it
 pl(merge(WALL.map(([x0,y0,x1,y1])=>box([x0,y0,0],[x1,y1===900?W:y1,1048]))),{color:'#ece7dc',mat:'paint'});pl(merge(WALL.map(([x0,y0,x1,y1])=>roundBox([x0-7,y0-7,1046],[x1+7,y1===900?W:y1+7,1068],5,2))),{color:OAK,mat:'oak',grain:Q.Y});pl(merge(WALL.flatMap(([x0,y0,x1,y1])=>{const e=y1===900?W:y1;return [Q.mould([[0,0],[9,0],[9,66],[6,74],[0,78]],[x0,y0,0],[x0,e,0]),Q.mould([[0,0],[9,0],[9,66],[6,74],[0,78]],[x1,e,0],[x1,y0,0]),box([x0-9,y0-9,0],[x1+9,y0,76]),...(e===W?[]:[box([x0-9,e,0],[x1+9,e+9,76])])]})),{color:'#f3efe6',mat:'gloss',cast:false})
 Q.plant({at:[510,620,1068],h:300,r:42,potH:74,kind:'trailing',color:'#f1ece0',potMat:'ceramic'});Q.candle({at:[510,250,1068],r:28,h:70,glass:'#8fb0ab'})
 Q.rug({...RUG,z:0,t:RUG.h-.5,style:'stripes',c:['#e8e0d0','#8fb0ab','#d9b9a0','#5d7f8c'],seed:4})
 // the kitchen corner: table, chair, wall cupboards, and along the far wall a run of units with a sink
 Q.table({at:[(T.x0+T.x1)/2,(T.y0+T.y1)/2,0],w:T.x1-T.x0,d:T.y1-T.y0,h:T.z,legs:'square',inset:40,lr:22,color:OAK})
 Q.piece({at:[-1450,470,T.z]},to=>{const c={color:'#8fb0ab',mat:'linen'},g=[];to(c,roundBox([-200,-140,0],[200,140,2.4],1,1));for(let k=0;k<44;k++)for(const e of [-1,1])g.push(tube([[e*199,-138+k*6.4,1.6],[e*212,-138+k*6.4,.9]],.9,4));to({color:'#e8efe9',mat:'cotton'},g);to({color:'#f6f2e8',mat:'porcelain'},Q.lathe(0,0,[[0,3],[60,3],[63,6],[110,20],[112,23],[106,22],[66,10],[0,9]],44));to({color:'#8fb0ab',mat:'gloss'},ring([0,0,22.6],109,1.1,[0,0,1],44));to(Q.M.steel,roundBox([128,-84,2.4],[138,2,5],1.5,1),roundBox([127,2,2.4],[143,84,4.4],2,1),roundBox([-141,-84,2.4],[-131,16,5],1.5,1),cushion([-136,42,4],[14,24,2.6],1,1,10))})
 Q.mug({at:[-1255,650,T.z],color:'#d9a88c',turn:120,r:37,h:88});Q.bowl({at:[-1645,672,T.z],r:118,h:66,color:'#8fb0ab'})
 Q.chair({at:[CHAIR[0],CHAIR[1],0],seat:478,h:940,scale:.93,color:OAK,pad:'#d9b9a0'})
 {const F='#a9bfb7',cup=(x,w,z,h,k)=>Q.piece({at:[x,W-172,z],cast:false},to=>{const f={color:F,mat:'gloss',rough:.45},d={color:Q.shade(F,-.06),mat:'gloss',rough:.45};to({color:Q.shade(F,-.12),mat:'gloss'},box([-w/2,-150,0],[w/2,170,h]));to(f,roundBox([-w/2+3,-170,3],[-w/2+58,-150,h-3],3,1),roundBox([w/2-58,-170,3],[w/2-3,-150,h-3],3,1),roundBox([-w/2+58,-170,3],[w/2-58,-150,58],3,1),roundBox([-w/2+58,-170,h-58],[w/2-58,-150,h-3],3,1));to(d,box([-w/2+56,-160,56],[w/2-56,-150,h-56]));to(Q.M.brass,moved_(Q.lathe(0,0,[[0,0],[7,0],[6,13],[13,17],[13,23],[8,27],[0,28]],16),mul(move((k?-1:1)*(w/2-30),-170,46),turnX(90))))});cup(-1700,376,1370,620,0);cup(-1320,376,1370,620,1)
  Q.piece({at:[-1510,W-172,1370],cast:false},to=>{to(Q.wood(OAK,Q.X),roundBox([-392,-178,622],[392,172,644],4,2),roundBox([-386,-168,-16],[386,170,0],3,1));to(Q.M.brass,tube([[-370,-130,-44],[370,-130,-44]],5,8),...[-340,340].map(x=>tube([[x,-130,-44],[x,-130,-14]],4,6)))});[[-1760,'#f1ece0'],[-1660,'#d9a88c'],[-1560,'#8fb0ab'],[-1460,'#f1ece0']].forEach(([x,c],k)=>Q.piece({at:[x,W-302,1326],turn:k*20-20,cast:false},to=>{to(Q.M.brass,tube([[0,0,2],[7,0,-6],[4,0,-14],[-4,0,-13]],1.8,6));to({color:c,mat:'ceramic'},Q.lathe(0,0,[[0,-98],[29,-98],[34,-92],[35,-30],[32,-30],[31,-90],[0,-92]],28),tube([[33,0,-44],[50,0,-46],[54,0,-62],[46,0,-80],[33,0,-84]],4.4,7))}))
  Q.cabinet({at:[-2270,-240,0],turn:90,w:1900,d:540,h:880,color:OAK,front:F,rows:[['d','d','d','d'],['c','c','c','c']],split:[.24,.76],legs:20});Q.piece({at:[-2270,-240,880],turn:90},to=>{to({color:'#eae6dc',mat:'marble'},roundBox([-965,-300,-4],[965,276,30],6,2));to(Q.M.steel,roundBox([-240,-200,26],[240,170,33],5,2));to({color:'#6d7477',mat:'steel'},roundBox([-214,-176,31],[214,120,34.5],3,1));to(Q.M.brass,cylinder([0,196,30],[0,196,60],17,18),tube([[0,196,50],[0,196,250],[0,176,300],[0,120,318],[0,66,300],[0,56,262]],9,12),tube([[24,196,66],[62,190,76]],5,8));to({color:'#8fb0ab',mat:'ceramic'},Q.lathe(-620,60,[[0,30],[74,30],[92,60],[96,130],[82,186],[40,206],[0,210]],34),tube([[-540,60,170],[-490,60,186],[-470,60,176]],8,8),tube([[-690,60,196],[-690,60,276],[-620,60,300],[-556,60,270],[-552,60,190]],6,8));to({color:'#c9a06c',mat:'oak',grain:Q.X},roundBox([420,-120,30],[800,130,52],8,2));to({color:'#c98f4e',mat:'rawwood'},cushion([590,0,100],[120,64,52],.9,.9,18));to({color:'#f1ece0',mat:'cotton'},Q.puff([-420,-290,-150],[-330,-281,33],3,1,3,.5,6))})}
 // the armchair
 {const [x0,y0,x1,y1]=ARM;L.couch({x0,x1,y0,y1,seat:440,back:960,arm:598,armL:122,armR:122,n:1,gap:92,backD:215,fabric:'#d0a089',legs:'#a8774a',legIn:66,legR:18});Q.throwOver({at:[x0+62,y0+330,0],turn:90,x0:-130,x1:130,path:[[-70,330],[-68,520],[-52,580],[-26,602],[0,606],[26,602],[52,580],[68,520],[70,380]],color:'#eee6d6',stripes:'#8fb0ab',seed:3})}
 // the bedroom: oak bed, two pillows, a small table with a lamp
 const B=BED,mx=(B.x0+B.x1)/2,mw=B.x1-B.x0;Q.piece({},to=>{const w=Q.wood('#b98a58',Q.Y),v=Q.wood('#b98a58',Q.Z),x=Q.wood('#b98a58',Q.X);to(w,roundBox([B.x0+10,B.y0+12,150],[B.x0+42,B.y1-30,262],8,2),roundBox([B.x1-42,B.y0+12,150],[B.x1-10,B.y1-30,262],8,2));to(x,roundBox([B.x0+10,B.y0+10,150],[B.x1-10,B.y0+40,262],8,2));to(v,taper_(B.x0+62,B.y0+62),taper_(B.x1-62,B.y0+62),roundBox([B.x0-8,B.y1-48,0],[B.x0+52,B.y1+2,1000],10,3),roundBox([B.x1-52,B.y1-48,0],[B.x1+8,B.y1+2,1000],10,3));to(x,roundBox([B.x0+44,B.y1-42,900],[B.x1-44,B.y1-4,985],9,3),roundBox([B.x0+44,B.y1-38,420],[B.x1-44,B.y1-8,480],6,2));const n=9;for(let k=0;k<n;k++){const c=B.x0+90+k*(mw-180)/(n-1);to(v,roundBox([c-24,B.y1-32,470],[c+24,B.y1-14,906],5,2))}
  to({color:'#f7f3ea',mat:'cotton'},Q.puff([B.x0+6,B.y0+8,248],[B.x1-8,B.y1-50,B.z-2],36,3,4,.8,12));to({color:'#e3dccd',mat:'cotton'},Q.piping(B.x0+12,B.y0+14,B.x1-14,B.y1-56,B.z-26,36,3))})
 Q.piece({at:[mx,700,B.z+36]},to=>to({color:'#fbf8f0',mat:'cotton'},Q.pillow(600,350,118,{flat:true,seed:6,dent:.25})));Q.piece({at:[mx+30,802,B.z+150],tip:-16},to=>to({color:'#dfe7e2',mat:'linen'},Q.pillow(640,340,110,{seed:9})))
 // the cover: the same cloth lies flat, or over somebody asleep
 const cover=(y0,y1,off,hump,o,nv=52)=>pl(Q.sheet(56,nv,(u,v)=>{const w=mw+18,D_=off>12?150:off>0?140:165,s=-D_+u*(w+2*D_-120),y=y0+(y1-y0)*v,ex=Math.max(0,-s,s-w),ey=Math.max(0,(B.y0-6)-y),e=Math.max(ex,ey),X_=clamp(s,0,w)+B.x0-12+(s<0?-1:s>w?1:0)*(Math.min(e,14)*.8+(e?off*.5:0)),Y_=Math.max(y,B.y0-6)-(ey?Math.min(ey,14)*.8:0)
   const px=(X_-mx)/305,b=hump?Math.exp(-(px**4))*Math.sin(clamp((y+1004)/70,0,1)*Math.PI/2)*(196+34*Math.exp(-(((y+430)/170)**2))+14*clamp((y+100)/200,0,1)+34*Math.exp(-(((Math.abs(X_-mx)-118)/84)**2)-(((y+940)/60)**2))):0,q=5*Math.abs(Math.sin((X_+Y_)*.021)*Math.sin((X_-Y_)*.021)),fo=hump?7*Math.sin(X_*.03+y*.012)*Math.exp(-((px*px-1)**2)):3*Math.sin(X_*.012+y*.009),wave=e?6*Math.sin((ex?y:X_)*.03)*Math.min(1,e/90):0
   return [X_+(ex?(s<0?-1:1)*wave:0),Y_-(ey?wave:0),B.z+10+off+(e?0:q+fo)+b-Math.max(0,e-8)]}),o),C1={color:'#8fb0ab',mat:'linen'},C2={color:'#f1ece0',mat:'cotton'}
 look.flat=cover(B.y0-150,380,0,false,C1);look.fold=cover(300,432,13,false,C2,8);look.duvet=cover(B.y0-150,350,0,true,C1,84);look.duvetTop=cover(272,404,13,true,C2,8)
 look.throw=[cover(-800,-430,9,false,{color:'#d9b9a0',mat:'knit'},20),cover(-770,-748,11,false,{color:'#f1ece0',mat:'knit'},2),cover(-482,-460,11,false,{color:'#f1ece0',mat:'knit'},2)]
 Q.cabinet({at:[2480,690,0],w:460,d:380,h:520,color:OAK,rows:[['d'],['o']],split:[.42,.58],legs:110});Q.tableLamp({at:[2540,720,520],h:400,on:true,color:'#d9a88c'});Q.bookStack({at:[2390,640,520],n:2,scale:.75,colors:['#5d7f8c','#e8e2d3'],seed:3});Q.piece({at:[2560,560,520]},to=>to({color:'#dfeaec',mat:'glass',rough:.08},Q.lathe(0,0,[[0,0],[28,0],[33,96],[31,96],[27,6],[0,6]],28)))
 Q.cabinet({at:[2640,-1000,0],turn:-90,w:1100,d:440,h:840,color:OAK,front:'#efeae0',rows:[['d','d'],['d','d'],['d','d']],legs:110});Q.mirror({at:[RIGHT,-1000,1480],turn:-90,w:640,round:true});Q.flowers({at:[2640,-760,840],h:330,color:'#8fb0ab',c:['#f6f1e2','#e9c3b0','#d9a88c'],seed:6})
 // windows, pictures, a clock that keeps the time of the story
 Q.window({at:[-690,W,1050],w:640,h:930,blind:'#f3efe4',lowered:.28,view:'garden',seed:8});Q.window({at:[1720,W,1050],w:680,h:930,curtains:'#e3c3b2',rod:'#a8774a',sill:false,drop:-40,closed:.05,view:'garden',seed:11})
 L.clockFace({at:[20,W,1600],r:134,color:'#5d7f8c'});look.h=pl(L.hourHand(134),{color:'#2f3a40',mat:'metal',cast:false,hide:hideBack});look.min=pl(L.minuteHand(134),{color:'#c4571f',mat:'metal',cast:false,hide:hideBack})
 Q.picture({at:[930,W,1480],w:370,h:460,art:'hills',frame:'#a8774a'});Q.picture({at:[330,W,1330],w:230,h:300,art:'leaf',frame:'#a8774a'});Q.picture({at:[LEFT,-240,1640],turn:90,w:560,h:420,art:'fruit',frame:'#a8774a'});Q.picture({at:[2420,W,1500],w:300,h:380,art:'lines',frame:'#a8774a',colors:['#8fb0ab','#d9b9a0','#5d7f8c','#e8c98a']});Q.socket({at:[-920,W,300]})
 Q.plant({at:[720,740,0],h:1280,kind:'olive',r:116,color:'#f1ece0',potMat:'ceramic',seed:3})
 // the robot's own place
 pl(roundBox([HOME[0]-110,HOME[1]-100,0],[461,HOME[1]+100,2.6],1.3,2),{color:'#3f4e49',mat:'rubber',cast:false});pl(merge([-88,88].map(y=>box([HOME[0]-100,HOME[1]+y-1.5,2.2],[436,HOME[1]+y+1.5,2.9]))),{color:'#8fae9e',mat:'rubber',cast:false})
 pl(roundBox([438,HOME[1]-62,0],[468,HOME[1]+62,72],10,4),{color:'#f1ede3',mat:'plastic'});pl(merge([-16,0,16].map(y=>roundBox([436,HOME[1]+y-4,16],[439,HOME[1]+y+4,30],1.4,1))),{color:'#e0a93b',mat:'brass',cast:false});pl(ring([437.4,HOME[1],50],9,1.4,[1,0,0],24),{color:'#c3c8c4',mat:'chrome',cast:false});pl(cylinder([436.4,HOME[1],50],[439,HOME[1],50],7,20),{color:'#4fd68a',mat:'gloss',emit:1})
 scene.lamps.push({p:[2540,680,800],color:'#ffdcae',power:.6,reach:1300})
}
const moved_=(g,m)=>P3.moved(g,m),taper_=(x,y)=>DECOR.taper(x,y,0,156,20,30)
const LIDS=['#e4574d','#ee8d3d','#e9c23f','#5fae5a','#4aa3b5','#4d73c0','#8a5fb0']
// the first letters of the days, as strokes on a small 4 by 6 field
const STROKES={M:[[0,0,0,6],[0,6,2,3],[2,3,4,6],[4,6,4,0]],T:[[0,6,4,6],[2,6,2,0]],W:[[0,6,1,0],[1,0,2,3.6],[2,3.6,3,0],[3,0,4,6]],F:[[0,0,0,6],[0,6,4,6],[0,3.2,3,3.2]],S:[[4,5.2,2.6,6],[2.6,6,.8,5.6],[.8,5.6,.6,4],[.6,4,3.4,2.4],[3.4,2.4,3.4,.7],[3.4,.7,1.8,0],[1.8,0,0,.8]]}
function movables(){
 const Q=DECOR
 look.caddy=[P3.put(merge([tube([[-52,-46,0],[-52,-46,250],[-50,-46,276],[-40,-45,300],[-22,-40,318],[0,-38,GRIP]],2.8,10),tube([[0,38,GRIP],[-22,40,318],[-40,45,300],[-50,46,276],[-52,46,250],[-52,46,0]],2.8,10),ring([4,-24,40],25,2,[0,0,1],32),tube([[-52,-46,13],[50,-46,13],[54,-42,13],[54,42,13],[50,46,13],[-52,46,13]],2,8),...[[-52,-46],[0,-46],[50,-46],[54,0],[50,46],[0,46]].map(([x,y])=>cylinder([x,y,0],[x,y,13],1.8,8)),tube([[-21,-24,40],[-40,-34,40],[-52,-44,40]],2,8)]),{color:'#d3d8da',mat:'chrome'}),P3.put(roundBox([-55,-50,-2],[57,50,1],1.4,2),{color:'#eceae2',mat:'plastic'}),P3.put(merge([cylinder([0,-40,GRIP],[0,40,GRIP],8.6,22),...Array.from({length:9},(_,k)=>ring([0,-32+k*8,GRIP],8.7,1.5,[0,1,0],22)),...[-1,1].map(e=>cushion([0,e*40,GRIP],[9.4,4,9.4],1,1,10))]),{color:'#ef7d32',mat:'rubber'})]
 const L=BOX.L/2,W=BOX.W/2,H=BOX.H/2,w=BOX.L/7;look.box=[P3.put(merge([roundBox([-L,-W,-H],[L,W,-H+4],2.4,2),roundBox([-L,-W,-H],[L,-W+2.4,H-3],1.2,1),roundBox([-L,W-2.4,-H],[L,W,H-3],1.2,1),...Array.from({length:8},(_,k)=>{const x=-L+k*w;return roundBox([Math.max(-L,x-1.2),-W,-H],[Math.min(L,x+1.2),W,H-3],.6,1)}),cylinder([-L+1,W-.4,H-1.6],[L-1,W-.4,H-1.6],1.5,8)]),{color:'#f6f4ee',mat:'plastic'}),P3.put(merge([tube([[-30,0,H-1],[-29,0,H+6],[-24,0,H+12],[-12,0,H+LOOP-1.5],[0,0,H+LOOP],[12,0,H+LOOP-1.5],[24,0,H+12],[29,0,H+6],[30,0,H-1]],1.7,8),...[-30,30].map(x=>cushion([x,0,H+1.6],[3.2,3.2,2.4],1,1,8))]),{color:'#39434a',mat:'cloth'}),P3.put(box([-L+2,-W+2,-H+4],[L-2,W-2,-H+4.6]),{color:'#d9d5ca',mat:'plastic',cast:false})]
 look.lids=lids.map((_,k)=>P3.put(merge([roundBox([-w/2+.5,-BOX.W+1.5,-1.5],[w/2-.5,0,1.5],1,2),roundBox([-w/2+3.4,-BOX.W-1.5,-1.2],[w/2-3.4,-BOX.W+3,1.2],.8,2),...STROKES[DAYS[k][0]].map(([a,b,c,d])=>tube([[(a-2)*1.35,-24+b*1.7,1.7],[(c-2)*1.35,-24+d*1.7,1.7]],.62,5))]),{color:LIDS[k],mat:'plastic',rough:.3}))
 look.pills=lids.map((_,k)=>[0,1,2].map(n=>P3.put(n===1?tube([[lidX(k)-1.8,-1.4,H-2.8],[lidX(k)+1.8,1.4,H-2.8]],2.4,8):cushion([lidX(k)+(n%2?2.6:-2),-8+n*8,H-2.8],[3.4,n?2.4:3.4,1.9],1,.8,9),{color:['#fdf6e6','#f2c14e','#e98b8b'][n],mat:'gloss'})))
 look.bottle=[P3.put(Q.lathe(0,0,[[0,-51],[20,-52],[22.4,-49],[23,-44],[23,-28],[22,-26],[22,4],[23,6],[23,18],[20.5,26],[13,36],[11,40],[11,47],[0,47]],36),{color:'#bcdcea',mat:'glass',rough:.08}),P3.put(merge([Q.lathe(0,0,[[0,38],[12,38],[12.6,40],[12.6,51],[11,53],[0,53]],28),...Array.from({length:16},(_,k)=>{const a=k*22.5*D;return cylinder([Math.cos(a)*12.4,Math.sin(a)*12.4,40],[Math.cos(a)*12.4,Math.sin(a)*12.4,50.5],.7,5)})]),{color:'#3f7fb5',mat:'plastic'}),P3.put(Q.lathe(0,0,[[22.6,-25],[22.6,3]],36),{color:'#f6f6f2',mat:'paper'}),P3.put(merge([Q.lathe(0,0,[[22.8,-17],[22.8,-14]],36),Q.lathe(0,0,[[22.8,-9],[22.8,-7.6]],36)]),{color:'#4aa3b5',mat:'paper',cast:false})]
}
function show(){
 if(st.dirty){who.pose(who.P);st.dirty=false}
 if(st.shown!==!st.out){st.shown=!st.out;who.show(!st.out)}
 for(const q of who.parts)if(q.name==='feet')q.obj.visible=!st.out&&!st.asleep   // in bed they are under the cover
 for(const o of look.caddy)o.model=caddy.m;for(const o of look.box)o.model=pbox.m;for(const o of look.bottle)o.model=bottle.m
 look.lids.forEach((o,k)=>{o.model=mul(pbox.m,mul(move(lidX(k),BOX.W/2,BOX.H/2-1.4),turnX(-lids[k].a)))});look.pills.forEach((g,k)=>g.forEach((o,n)=>{o.model=pbox.m;o.visible=lids[k].pills>n}))
 look.duvet.visible=look.duvetTop.visible=st.asleep;look.fold.visible=look.flat.visible=!st.asleep;for(const o of look.throw)o.visible=!st.asleep
 const h=st.T%12;look.h.model=mul(move(20,890,1600),lift(-h*30));look.min.model=mul(move(20,890,1600),lift(-(h%1)*360))
}
const VIEWS={Flat:()=>({az:-101,el:27,dist:5400,at:[190,-160,360]}),'Where you are':()=>{const p=st.asleep?[1720,0,450]:st.out?[0,0,300]:inRoom([0,-260,60]),a=st.asleep?-96:st.place==='bed'?-98:-124;return {az:a,el:17,dist:2900,at:[p[0],p[1],st.asleep?480:580]}},'The box':()=>{const m=pbox.m;return {az:pbox.where==='caddy'&&caddy.where==='tray'&&m[12]>150&&m[12]<470?-128:-72,el:36,dist:1000,at:[m[12],m[13],m[14]+40]}},'From above':()=>({az:-90,el:86,dist:5700,at:[130,-260,0]})}
const cam={follow:false,box:false,you:false,shown:0},clock=t=>Math.floor(t/60)+':'+String(Math.floor(t%60)).padStart(2,'0')
function setView(n){Object.assign(view,VIEWS[n]());cam.follow=false;cam.box=n==='The box';cam.you=n==='Where you are';if(stage.clientWidth<560)view.dist*=1.15;marks()}
function marks(){
 const s=(q,v)=>$(q).setAttribute('aria-pressed',v);$('#pause').textContent=app.paused?'Play':'Pause';s('#follow',cam.follow);s('#labels',scene.showLabels);$('#go').textContent=st.begun&&!st.done?'Go on with the week':'Start the week'
 document.querySelectorAll('#speeds button').forEach(b=>b.setAttribute('aria-pressed',b.textContent==='×'+app.speed));document.querySelectorAll('#colors button').forEach((b,k)=>b.setAttribute('aria-pressed',k===P3.finish))
}
function start(){if(st.busy)return;if(app.paused){app.paused=false}if(st.done)deal();P3.run(week);if(live)marks()}
const stop=()=>{if(st.busy){st.what='Stopping';P3.run(halt)}}
function page(){
 P3.buttons('#views',Object.keys(VIEWS),setView);P3.buttons('#speeds',['×1','×2','×4'],n=>{app.speed=+n.slice(1);marks()});P3.buttons('#colors',['Clay','Sage','Graphite'],n=>{P3.finish=['Clay','Sage','Graphite'].indexOf(n);marks()});$('#steps').innerHTML=STEPS.map(s=>'<li>'+s+'</li>').join('')
 $('#pause').onclick=()=>{app.paused=!app.paused;marks()};$('#follow').onclick=()=>{cam.follow=!cam.follow;cam.box=cam.you=false;if(cam.follow)view.dist=Math.min(view.dist,1900);marks()};$('#labels').onclick=()=>{scene.showLabels=!scene.showLabels;marks()};$('#plus').onclick=()=>P3.zoom(1/1.2);$('#minus').onclick=()=>P3.zoom(1.2)
 $('#go').onclick=start;$('#stop').onclick=()=>{stop();setTimeout(marks,50)};$('#new').onclick=()=>{deal();marks()}
 scene.labels=[{text:'Handle, 41 cm up',p:()=>at(caddy.m,[0,0,GRIP]),dx:40,dy:-30},{text:'Closed pill box',p:()=>at(pbox.m,[0,0,10]),dx:-150,dy:30},{text:'Water',p:()=>at(bottle.m,[0,0,0]),dx:60,dy:30},{text:'The robot’s own place',p:[455,HOME[1],60],dx:-60,dy:60}]
}
app.tick=dt=>{
 st.clock+=dt;if(st.busy)st.time+=dt;carry()
 if(++st.n%16===0){
  if(sim.q.some((q,i)=>!allowed(i,q))||sim.bad.some(b=>b))st.joints++
  if(!st.out&&!st.asleep){const b=P3.robotBase(),c=who.J.pelvis;st.now=1e9;if(Math.hypot(b[12]-c[0],b[13]-c[1])<1500){const f=P3.legFrames(),skip=['ua0','ua1','fa0','fa1','hand0','hand1','chest','head'];let g=1e9;for(const p of [[98,40,20],[98,-40,20],[-69,76,30],[-69,-76,30],[60,76,30],[60,-76,30]])g=Math.min(g,who.dist(at(b,p),skip));f.forEach((m,i)=>{g=Math.min(g,who.dist(at(m[2],i<2?[80,0,0]:foot[i].p),skip))});st.now=g;if(g<st.gap)st.gap=g}}
 }
}
app.frame=dt=>{
 show();if(cam.busy!==st.busy){cam.busy=st.busy;marks()}const e=1-Math.exp(-dt/.4);if(cam.follow){const b=bodyPose(),to=[b[0],b[1],110];view.at=view.at.map((x,k)=>x+(to[k]-x)*e)}if(cam.box){const m=pbox.m;view.at=view.at.map((x,k)=>x+([m[12],m[13],m[14]+40][k]-x)*e)}
 if(cam.you&&st.busy){const v=VIEWS['Where you are']();view.at=view.at.map((x,k)=>x+(v.at[k]-x)*e);if(cam.place!==st.place+st.asleep){cam.place=st.place+st.asleep;view.az=v.az}}
 if(performance.now()-cam.shown>150){cam.shown=performance.now();P3.stats([['Now',DAYS[st.day]+' '+hhmm(st.T)],['Right lid opened',st.log.filter(l=>l&&l.kind!=='bad').length+' of 7 days'],['Visits',st.visits],['On its tray',load_()+' g'],['Nearest to your legs',st.gap>900?'over 90 cm':(st.gap/10).toFixed(0)+' cm'],['Doing',st.what]])}
}
app.overlay=fg=>{
 const W=stage.clientWidth,H=stage.clientHeight;fg.textBaseline='middle'
 if(!st.fade){                                              // the seven lids, as the robot is told them
  const p=P3.project(P3.add([pbox.m[12],pbox.m[13],pbox.m[14]],[0,0,pbox.where==='caddy'&&caddy.where==='tray'?400:75]));if(p&&p[2]<4200){fg.font='700 11px system-ui';const x=clamp(p[0]-77,4,W-160),y=clamp(p[1]-34,4,H-30);fg.fillStyle='#ffffffe6';fg.beginPath();fg.roundRect(x,y,156,24,6);fg.fill();lids.forEach((l,k)=>{fg.fillStyle=l.a>20?'#ffffff':LIDS[k];fg.strokeStyle=k===st.day?'#10261c':LIDS[k];fg.lineWidth=k===st.day?2.5:1.5;fg.beginPath();fg.roundRect(x+5+k*21,y+4,18,16,3);fg.fill();fg.stroke();fg.fillStyle=l.a>20?'#10261c':'#ffffff';fg.textAlign='center';fg.fillText(DAYS[k][0],x+14+k*21,y+12.5)});fg.textAlign='left'}}
 fg.font='600 14px system-ui'
 for(const t of talk){
  if(t.until<st.clock||st.fade>.5||(t.by==='you'&&(st.out||st.asleep)))continue;const b=bodyPose(),p=P3.project(t.by==='you'?P3.add(who.J.head,[0,0,110]):[b[0],b[1],470]);if(!p)continue
  const words=t.text.split(' '),lines=[''],max=Math.min(230,W-40);for(const w of words){const l=lines[lines.length-1];if(l&&fg.measureText(l+' '+w).width>max)lines.push(w);else lines[lines.length-1]=l?l+' '+w:w}
  const w=Math.max(...lines.map(l=>fg.measureText(l).width))+22,h=lines.length*19+13,x=clamp(p[0]-w/2,6,W-w-6),y=clamp(p[1]-h-(t.by==='you'?20:44),6,H-h-20)
  fg.fillStyle=t.by==='you'?'#ffffff':t.by==='contact'?'#ffe9d6':'#9ad3b4';fg.strokeStyle='#10261c';fg.lineWidth=1.5;fg.beginPath();fg.roundRect(x,y,w,h,10);fg.fill();fg.stroke();fg.beginPath();fg.moveTo(clamp(p[0]-7,x+10,x+w-24),y+h-.8);fg.lineTo(clamp(p[0],x+4,x+w-4),y+h+14);fg.lineTo(clamp(p[0]+7,x+24,x+w-10),y+h-.8);fg.fill();fg.stroke();fg.fillStyle='#10261c';lines.forEach((l,k)=>fg.fillText(l,x+11,y+16+k*19))
 }
 if(st.fade){fg.fillStyle='rgba(12,20,17,'+(.82*st.fade)+')';fg.fillRect(0,0,W,H);fg.globalAlpha=st.fade;fg.fillStyle='#f2faf7';fg.textAlign='center';fg.font='600 '+Math.min(34,W/14)+'px system-ui';fg.fillText(st.card,W/2,H/2-6);fg.font='500 16px system-ui';fg.fillStyle='#9ad3b4';fg.fillText(hhmm(st.T),W/2,H/2+30);fg.textAlign='left';fg.globalAlpha=1}
}
const wants=typeof location!=='undefined'&&new URLSearchParams(location.search).get('seed')
deal(wants?+wants:undefined);carry()
if(live){who.build();const first_=scene.objects.length;room();movables();DECOR_LIVING.join(first_,look);scene.centre=[150,-250,300];scene.radius=2950;scene.sky='#dfe2da';scene.sun=P3.norm([-.42,-.62,.95]);DECOR.sunbeam({u:-420,z:850,w:1400,h:1200,k:.5});Object.assign(view,{min:300,max:9000});page();app.speed=2;setView('Flat');marks();P3.start()}
return {st,caddy,pbox,bottle,lids,who,deal,start,stop,nav,offers,pickPlaces,seat,setView,OVER,GOOD,hhmm,
 report:()=>({seed:st.seed,t:Math.round(st.time),day:st.day,T:hhmm(st.T),what:st.what,place:st.out?'out':st.asleep?'asleep':st.place,box:pbox.where,caddy:caddy.where,visits:st.visits,picks:st.picks,gap:Math.round(st.gap),joints:st.joints,fails:st.fails,ended:st.ended,log:st.log.map(l=>l?l.kind:'-').join()})}
})()
if(typeof module!=='undefined')module.exports=PILLS
