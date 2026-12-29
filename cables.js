'use strict'
// Clearing the cables off the floor by a desk: the room, the leads, how the robot decides what to take and the routine.
// Loaded after play3d.js and play3d-rope.js. x east, y north, z up, mm. The wall is y = 0 and the room lies on its -y side.
// The leads are simulated (play3d-rope.js): weight, friction, contact with each other and with the furniture, and the pull they
// give. The robot goes through the same kinematics as the other pages: gait for the feet, claw joints solved from where the claw has to be.
const CABLES=(()=>{
const {box,roundBox,tube,cylinder,ring,cushion,merge,view,scene,bot,app,TICK,mix,wrap}=P3
const live=!!gl
const put=live?P3.put:(g,o={})=>({model:P3.ONE,visible:true,glow:0,emit:0,...o,paint(){}})
let seed=1
const rnd=()=>{seed=seed+0x6D2B79F5|0;let t=Math.imul(seed^seed>>>15,1|seed);t=t+Math.imul(t^t>>>7,61|t)^t;return ((t^t>>>14)>>>0)/4294967296}
const between=(a,b)=>a+(b-a)*rnd(),flat=(a,b)=>Math.hypot(a[0]-b[0],a[1]-b[1]),clock=t=>Math.floor(t/60)+':'+String(Math.floor(t%60)).padStart(2,'0')

// ---- the room
const SKIRT=14,SH=90                                       // skirting board: thickness and height
const EDGE=-160                                            // floor further from the wall than this counts as walking area
const DESK={x:[0,1450],y:-640,top:[702,726],legs:[[62,-590],[1390,-590]],r:21}
const STRIP={lo:[80,-78,0],hi:[430,-26,38]},OUT=-86        // power strip on the floor by the wall; y at which the leads come out of their plugs
const HOOKX=[540,800,1060,1320,1580,1840,2100,2360],HOOK=[-31,41]   // open hooks on the skirting board: where along it; distance from the wall and height of a lead lying in one
const PEG=[1390,-636,62]                                   // a peg on the front desk leg for a loose lead
const GROMMET=[1236,-30,700]                               // the hole at the back of the desk that the lamp's lead comes down through
const LANE=-212,YH=-190                                    // body centre: walking along the wall, and facing it to use a hook
const CHAIR={h:190,r:15,x:900,y:-900,a:0,lift:0}
const chairLegs=(c=CHAIR)=>[[-1,-1],[1,-1],[-1,1],[1,1]].map(([u,v])=>{const p=at(turnZ(c.a),[u*c.h,v*c.h,0]);return [c.x+p[0],c.y+p[1]]})
const posts=[...DESK.legs.map(([x,y])=>({x,y,r:DESK.r,h:700})),...chairLegs().map(([x,y])=>({x,y,r:CHAIR.r,h:430}))],shoes=legs.map(()=>({x:0,y:0,z:99,r:9}))
const boards=[{lo:[-900,-SKIRT,0],hi:[2900,60,SH]},STRIP,{lo:[-900,0,SH],hi:[2900,60,2400]}]
const KIT='#ff6a00',DARK='#2b2f33'

// ---- the leads. at: which socket; ends: what is at the two ends; free: may be moved. Weights are for ordinary leads of this kind.
const KINDS={
 charger:{name:'phone charger lead',length:1700,r:2.2,mass:.024,bend:22,color:'#f4f2ec',plug:0},
 laptop:{name:'laptop supply',length:2060,r:2.7,mass:.045,bend:38,color:'#202326',plug:3,lumps:[{at:900,len:110,r:15,mass:.2,stiff:true}]},
 lamp:{name:'lamp lead',length:2300,r:2.8,mass:.045,bend:36,color:'#b0452c',plug:1,drop:GROMMET},
 pad:{name:'game controller lead',length:1480,r:2.4,mass:.028,bend:26,color:'#2f6fb0',plug:2},
 phones:{name:'headphone lead',length:1180,r:1.9,mass:.016,bend:13,color:'#1f8f78',plug:-1}}
const socket=n=>STRIP.lo[0]+44+n*76
let R=null,leads=[]
const S={fall:0,busy:false,what:'Waiting',time:0,snags:0,worst:0,pull:0,first:null,now:null,trapped:null,said:'',asked:false,stuck:false,throws:0,missed:0,slips:0,log:[]}
const tow={node:null,off:[0,0,0]},claw={node:null},moving=[]          // what the tow hook and the claw hold; points on their way into a hook
const TOW=[114,-20,42],GRIPP=[65.2,0,12],OPEN=60,SHUT=11              // tow hook on the body; the spot between a claw's pads, in the shin's frame

/** A random way for a lead to have been thrown: a line that wanders and curls, from a start and a heading, back towards the middle of the floor. */
function wander(len,s,z,from,a,to){
 const pts=[[from[0],from[1],from[2]]],curl=between(.005,.0105);let [x,y]=from,k=0
 for(let d=s,j=1;j<=Math.round(len/s);d+=s,j++){
  k=clamp(k*.88+(rnd()-.5)*curl,-.023,.023)
  const left=len-d,home_=to?to:[950,-880],far=Math.hypot(home_[0]-x,home_[1]-y),aim=Math.atan2(home_[1]-y,home_[0]-x),e=Math.atan2(Math.sin(aim-a),Math.cos(aim-a))
  const pullin=to?(left<far*1.35?.24:0):(x<120||x>2050||y<-1500||y>-330)&&j>8?.16:.004
  a+=k*s+e*pullin;x+=s*Math.cos(a);y+=s*Math.sin(a);if(y>-60)y=-60
  const up=Math.min(1,d/160);pts.push([x,y,from[2]+(z+d*.02-from[2])*up])
 }
 return pts
}
const polygon=(pts,p)=>{let c=0;for(let i=0;i<pts.length;i++){const a=pts[i],b=pts[(i+1)%pts.length];if((a[0]>p[0])!==(b[0]>p[0])&&a[1]+(b[1]-a[1])*(p[0]-a[0])/(b[0]-a[0])<p[1])c+=b[0]>a[0]?1:-1}return c}
/** Throws the leads down: a new random mess, let fall and come to rest by the simulation, and a chair somewhere in it. */
function throwDown(n){
 seed=(n*7919+13)|0;S.throws=n
 const list=['charger','laptop'];if(rnd()<.85)list.push('lamp');if(rnd()<.6)list.push('pad');if(rnd()<.75||list.length<3)list.push('phones')
 const layer=list.map((_,i)=>i);for(let i=layer.length-1;i>0;i--){const j=Math.floor(rnd()*(i+1));[layer[i],layer[j]]=[layer[j],layer[i]]}
 const defs=list.map((id,i)=>{
  const K=KINDS[id],z=36+58*layer[i],s=20
  let pts
  if(id==='phones')pts=wander(K.length,s,z,[between(500,1500),between(-1150,-450),z],between(-3,3))
  else if(id==='lamp'){
   const floor=K.length-GROMMET[2];let best=null
   for(let t=0;t<60;t++){const p=wander(floor,s,z,[socket(K.plug),OUT,50],between(-2.2,-.7),[GROMMET[0],-70]),e=flat(p[p.length-1],[GROMMET[0],-70]);if(!best||e<best.e)best={p,e}}
   pts=best.p;const N=pts.length-1,ex=GROMMET[0]-pts[N][0],ey=-45-pts[N][1];pts=pts.map((p,j)=>[p[0]+ex*j/N,p[1]+ey*j/N,j>N-6?p[2]+(10-p[2])*(j-N+6)/6:p[2]])
   for(let d=s;d<=GROMMET[2]-9;d+=s)pts.push([GROMMET[0],-45+15*d/700,10+d])
  }else pts=wander(K.length,s,z,[socket(K.plug),OUT,50],between(-2.3,-.6))
  return {...K,id,s,place:(d,j)=>pts[Math.min(j,pts.length-1)].slice()}
 })
 const make=on=>{
  const r=makeRope({ropes:defs,boxes:boards,posts:on?posts:[],feet:shoes})
  r.ropes.forEach((q,k)=>{const d=defs[k];if(d.plug>=0){r.hold(q.a,[socket(d.plug),OUT,50],{plug:true});r.hold(q.a+1,[socket(d.plug),OUT-17,42],{plug:true})}if(d.drop)r.hold(q.a+q.n-1,d.drop,{plug:true})})
  return r
 }
 for(const f of shoes)f.z=99
 R=make(false);for(let t=0;t<2.6;t+=R.DT)R.step()                         // where they come to rest, worked out ahead so that the chair can be stood among them
 leads=defs.map((d,k)=>({k,id:d.id,name:d.name,color:d.color,kind:d.drop?'both':d.plug<0?'loose':'end',rope:R.ropes[k],plugX:d.plug<0?null:socket(d.plug),lump:d.lumps?d.lumps[0]:null,fails:0,state:'',hangs:0,limit:d.drop?1.1:d.lumps?2.6:1.4,taut:d.drop?.5:d.lumps?2.1:.75}))
 S.trapped=null;standChair(rnd()<.25)
 const rest=R.X.slice()
 R=make(false);for(const l of leads)l.rope=R.ropes[l.k]
 S.rest=rest;S.fall=.0001;S.first=null;S.snags=0;S.worst=0;S.time=0;S.stuck=false;S.missed=0;S.slips=0;tow.node=claw.node=null;moving.length=0;hung.clear();S.fresh=true
}
/** The fall is over: the chair counts again, and if one of its legs is on a lead that lead is held there. */
function landed(){S.fall=0;R.posts.push(...posts);if(S.trapped)R.hold(S.trapped.i,R.pos(S.trapped.i),{chair:true})
 for(const l of leads)l.hangs=l.kind==='both'?R.tension(l.rope.a+l.rope.n-2):0}
function setChair(c){Object.assign(CHAIR,c);chairLegs().forEach(([x,y],i)=>Object.assign(posts[i+2],{x,y}))}
/** Finds a place for the chair among the leads. on: with one leg on top of a lead, as happens. Its other legs stand clear, and never inside the lamp's lead. */
function standChair(on,near){
 const lamp=leads.find(l=>l.kind==='both'),ring_=lamp&&Array.from({length:lamp.rope.n-34},(_,j)=>R.pos(lamp.rope.a+j)),all=Array.from({length:R.n},(_,i)=>R.pos(i))
 for(let t=0;t<900;t++){
  const c={a:between(-45,45),x:between(420,1300),y:between(-1180,-700)};let on_=null
  if(near){c.x=near[0]+between(-1,1)*(150+t*2);c.y=clamp(near[1]+between(-1,1)*(150+t*2),-1300,-470);c.a=between(-12,12)}
  if(on&&t<450){
   const l=leads[Math.floor(rnd()*leads.length)];if(l.kind!=='end')continue
   const i=l.rope.a+Math.floor(between(.3,.8)*l.rope.n),p=R.pos(i);if(R.R[i]>6)continue
   const q=chairLegs({...c,h:CHAIR.h})[Math.floor(rnd()*4)];c.x+=p[0]-q[0];c.y+=p[1]-q[1];on_={i,l}
  }
  const L=chairLegs({...c,h:CHAIR.h})
  if(L.some(p=>p[1]>-440||p[0]<260||p[0]>1700||DESK.legs.some(d=>flat(p,d)<300)))continue
  if(L.some(p=>all.some((q,i)=>!(on_&&Math.abs(i-on_.i)<4&&flat(p,on_.i!==undefined?R.pos(on_.i):p)<1)&&flat(p,q)<26)))continue
  if(ring_&&L.some(p=>polygon(ring_,p)))continue
  if(near&&L.some(p=>flat(p,sim.pose)<260))continue
  setChair(c);S.trapped=on_;if(on_)on_.leg=2+chairLegs().map(p=>flat(p,R.pos(on_.i))).reduce((m,d,k,a)=>d<a[m]?k:m,0);return true
 }
 if(!near){setChair({a:12,x:1900,y:-1500});S.trapped=null}
 return false
}

// ---- what the robot is told about the leads: where they are, which lies on top, how much is still in the way
const nearPeg=(x,y)=>Math.hypot(x-PEG[0],y-PEG[1])<100
const lying=l=>R.lengthWhere(l.k,(x,y)=>y<EDGE&&!nearPeg(x,y))
const onFloor=()=>leads.reduce((s,l)=>s+lying(l),0)
const hung=new Map()                                        // point of a lead -> hook number, or 'peg'
const inHooks=l=>[...hung.keys()].filter(i=>R.of[i]===l.k).length
const tidy=l=>lying(l)<70&&(l.kind==='loose'?inHooks(l)>=4:inHooks(l)>=2)
/** How many times another lead lies over this one, out on the floor. */
const under=l=>leads.reduce((s,o)=>s+(o===l?0:R.crossings(l.k,o.k).filter(c=>!c.over&&c.y<-110).length),0)
/** The point to take hold of. A free end: a little way in from the plug. Both ends fast: where the slack folds in two along the wall. A loose lead: the nearer end. */
function handle(l){
 const q=l.rope,e=q.a+q.n-1
 if(l.kind==='loose'){const c=sim.pose,a=flat(R.pos(q.a),c),b=flat(R.pos(e),c);return a<b?q.a+2:e-2}
 if(l.kind==='end')return e-2
 if(l.fails){let far=q.a+5;for(let i=q.a+5;i<e-40;i++)if(R.X[3*i+1]<R.X[3*far+1])far=i;return far}          // second try: the point that sticks out furthest
 return R.node(l.k,(q.length-GROMMET[2]+GROMMET[0]-l.plugX)/2)
}

// ---- finding the way: a grid search that keeps the legs of the furniture on the right side of the lead being drawn
const G=40,X0=-320,X1=2600,Y0=-1880,CLEAR=140,TURN=166
const crossed=(sig,a,b)=>{posts.forEach((p,n)=>{if((a[0]>p.x)!==(b[0]>p.x)&&a[1]+(b[1]-a[1])*(p.x-a[0])/(b[0]-a[0])<p.y)sig[n]+=b[0]>a[0]?1:-1});return sig}
const windings=pts=>{const s=posts.map(()=>0);for(let i=1;i<pts.length;i++)crossed(s,pts[i-1],pts[i]);return s}
const room_=(x,y)=>{let d=1e9;for(const p of posts){const v=Math.hypot(x-p.x,y-p.y)-p.r;if(v<d)d=v}return d}
/** Way for the body's centre from a to b. want: how the way has to pass the furniture legs (one number each, from windings), or null for any way. */
function route(a,b,want){
 const nx=Math.round((X1-X0)/G),ny=Math.round((LANE-Y0)/G),cx=p=>clamp(Math.round((p[0]-X0)/G),0,nx),cy=p=>clamp(Math.round((LANE-p[1])/G),0,ny),pt=(i,j)=>[X0+i*G,LANE-j*G]
 const gi=cx(b),gj=cy(b),open=[],best=new Map(),key=(i,j,s)=>i+','+j+(s?';'+s:'')
 const push=(f,e)=>{let k=open.length;open.push([f,e]);while(k){const p=(k-1)>>1;if(open[p][0]<=f)break;open[k]=open[p];k=p}open[k]=[f,e]}
 const pop=()=>{const top=open[0],last=open.pop();if(open.length){let k=0;for(;;){let c=2*k+1;if(c>=open.length)break;if(c+1<open.length&&open[c+1][0]<open[c][0])c++;if(open[c][0]>=last[0])break;open[k]=open[c];k=c}open[k]=last}return top[1]}
 const cost=(x,y)=>{const d=room_(x,y);if(d<CLEAR)return Math.hypot(x-a[0],y-a[1])<230||Math.hypot(x-b[0],y-b[1])<120?(d<40?null:9):null;return d<CLEAR+35?2.2:d<CLEAR+90?1.3:1}
 const start={i:cx(a),j:cy(a),g:0,sig:want?crossed(posts.map(()=>0),a,pt(cx(a),cy(a))):null,up:null};push(0,start);best.set(key(start.i,start.j,start.sig),0)
 let n=0
 while(open.length&&n++<60000){
  const c=pop();if(c.done)continue;c.done=true
  if(c.i===gi&&c.j===gj&&(!want||c.sig.every((v,k)=>want[k]===null||v===want[k]))){
   const pts=[];for(let e=c;e;e=e.up)pts.push(pt(e.i,e.j));pts.reverse();pts[0]=a.slice(0,2);if(b[1]<=LANE)pts[pts.length-1]=b.slice(0,2)
   return smooth(pts)
  }
  const here=pt(c.i,c.j)
  for(let u=-1;u<=1;u++)for(let v=-1;v<=1;v++){
   if(!u&&!v)continue;const i=c.i+u,j=c.j+v;if(i<0||j<0||i>nx||j>ny)continue
   const p=pt(i,j),k=cost(p[0],p[1]);if(k===null)continue
   let sig=null;if(want){sig=crossed(c.sig.slice(),here,p);let far=false;for(let m=0;m<sig.length;m++)if(want[m]===null)sig[m]=0;else if(Math.abs(sig[m]-want[m])>2)far=true;if(far)continue}
   const g=c.g+Math.hypot(u,v)*k,id=key(i,j,sig);if(best.has(id)&&best.get(id)<=g+1e-9)continue
   best.set(id,g);push(g+Math.hypot(i-gi,j-gj),{i,j,g,sig,up:c})
  }
 }
 return null
}
/** Rounds the corners off a way, as far as the furniture allows. */
function smooth(pts){
 let p=[];for(let i=0;i<pts.length-1;i++){const n=Math.max(1,Math.round(flat(pts[i],pts[i+1])/20));for(let k=0;k<n;k++)p.push(mix(pts[i],pts[i+1],k/n))}p.push(pts[pts.length-1])
 for(let r=0;r<60;r++)for(let i=1;i<p.length-1;i++){const q=[(p[i-1][0]+p[i+1][0])/2,(p[i-1][1]+p[i+1][1])/2];if(room_(...q)>=Math.min(CLEAR,room_(...p[i])))p[i]=q}
 return p
}
const say=t=>{if(S.said!==t){S.said=t;const e=$('#task');if(e)e.textContent=t}}
const spin=(v,a)=>{const c=Math.cos(a*D),s=Math.sin(a*D);return [c*v[0]-s*v[1],s*v[0]+c*v[1]]}
const heading=v=>Math.atan2(v[1],v[0])/D
/** Follow a way. back: walk it backwards, so the front, and the camera, stay turned to the lead that is being drawn along. */
function* follow(p,top=100,back_=false){
 let k=0
 for(let n=0;n<240*150;n++){
  const c=sim.pose,held=tow.node!==null?leads[R.of[tow.node]].limit:9;while(k<p.length-1&&flat(p[k],c)<75)k++
  const e=[p[k][0]-c[0],p[k][1]-c[1]],end=flat(p[p.length-1],c);if(end<10)break
  const want=heading(e)+(back_?180:0),da=end<70?0:wrap(want-c[2]),v=Math.min(top,end*2.4+6)*(Math.abs(da)>50?.12:Math.abs(da)>25?.5:1)*(S.pull>held*.6?.45:1),b=spin([e[0],e[1]],-c[2]),l=Math.hypot(...b)||1
  sim.order=P3.rein([b[0]/l*v,b[1]/l*v,clamp(da*2.2,-45,45)]);yield
 }
 sim.order=[0,0,0];while(!P3.still())yield
}
/** Room to turn on the spot: clear of furniture, wall and power strip. */
const turnsAt=(x,y,e)=>room_(x,y)>=TURN&&y<=LANE+e&&!(x>STRIP.lo[0]-165&&x<STRIP.hi[0]+165&&y>STRIP.lo[1]-197)
/** Close to furniture there is no room to turn. This gives the nearest place with room, reached from the pose by a straight slide without turning; the pose itself if it has room. */
function hub(pose){
 if(turnsAt(pose[0],pose[1],4))return pose
 for(let d=30;d<=330;d+=15)for(let k=0;k<24;k++){
  const a=(pose[2]+180+(k&1?-1:1)*((k+1)>>1)*15)*D,q=[pose[0]+d*Math.cos(a),pose[1]+d*Math.sin(a),pose[2]];if(!turnsAt(q[0],q[1],2))continue
  let ok=true;for(let u=0;u<=d&&ok;u+=20)ok=fits([pose[0]+u*Math.cos(a),pose[1]+u*Math.sin(a),pose[2]]);if(ok)return q
 }
 return null
}
/** Slide out of a tight place, to where there is room to turn. */
/** Free space between the robot standing at a pose and the nearest furniture leg: body and feet, mm. */
const spare=pose=>{let d=1e9;for(const p of posts){const b=toBody(pose,[p.x,p.y]),x=Math.abs(b[0])-98,y=Math.abs(b[1])-76;d=Math.min(d,(x>0&&y>0?Math.hypot(x,y):Math.max(x,y))-p.r);for(let i=0;i<4;i++)d=Math.min(d,flat(toWorld(pose,home(i)),[p.x,p.y])-p.r-10)}return d}
/** Runs a walk, but stops it when the next 0.3 s would bring the robot against a furniture leg. */
function* guard(walk){
 for(;;){
  if(walk.next().done)return
  const o=sim.order,c=sim.pose;let p=null;if(o[0]||o[1]||o[2]){const m=spin([o[0]*.3,o[1]*.3],c[2]);p=[c[0]+m[0],c[1]+m[1],c[2]+o[2]*.3]}
  if(p&&room_(c[0],c[1])<230){const a=spare(p);if(a<4&&a<spare(c)-.1){S.refused=(S.refused||0)+1;sim.order=[0,0,0];while(!P3.still())yield;return}}
  yield
 }
}
const go=(...a)=>guard(P3.walk(...a))
function* outOf(){const h=hub(sim.pose);if(h&&h!==sim.pose&&flat(h,sim.pose)>10)yield* go(h,60,8,6)}
/** Is the straight walk between two poses free of furniture, turning included? */
const freeWalk=(a,b)=>{const w=wrap(b[2]-a[2]);for(let k=1;k<=16;k++){const u=k/16,q=[...mix(a.slice(0,2),b.slice(0,2),u),a[2]+w*u];if(!fits(q)&&room_(q[0],q[1])<=room_(a[0],a[1])+1)return false}return true}
/** Walk to a pose round the furniture. Stays where it is if there is no free way: the caller then finds the lead out of reach and tries another. */
function* goTo(pose,top=115){
 const c=sim.pose,d=flat(pose,c),clearLine=d<700&&Math.abs(wrap(pose[2]-c[2]))<25&&Array.from({length:12},(_,k)=>mix(c.slice(0,2),pose.slice(0,2),k/11)).every(q=>room_(...q)>CLEAR-8)
 if(d>60&&!clearLine||!freeWalk(c,pose)){yield* outOf();const h=hub(pose)||pose,w=route(sim.pose,h,null);if(w)yield* guard(follow(w,top));if(h!==pose&&freeWalk(sim.pose,h))yield* go(h,90,6,3)}
 if(!freeWalk(sim.pose,pose)){S.refused=(S.refused||0)+1;return}
 yield* go(pose,90,3,2)
}

// ---- where to stand so that a claw reaches
const LEANS=[0,1].map(i=>P3.leanFor(i,legs.map((_,k)=>home(k))))
const reach1=(i,p,c)=>P3.reach(i,p,GRIPP,c,-90,-150,-15)
/** Joint angles for a point, or for one within 3 mm of it where the point itself is just outside a limit. */
const can=(i,p,c)=>{for(const [x,y,z] of [[0,0,0],[0,0,1.5],[0,0,-1.5],[2.5,0,0],[0,2.5,0],[0,-2.5,0],[0,0,3]]){const q=reach1(i,[p[0]+x,p[1]+y,p[2]+z],c);if(q)return q}return null}
/** The claw's pose above a point; close to the leg it cannot be straight above, so it comes in from a little further out. */
function above(i,p,d,c){
 const h=[C.HX,(i?-1:1)*C.HY],l=Math.hypot(p[0]-h[0],p[1]-h[1])||1,u=[(p[0]-h[0])/l,(p[1]-h[1])/l]
 for(let k=0;k<=60;k+=6){const q=can(i,[p[0]+u[0]*k,p[1]+u[1]*k,p[2]+d],c);if(q)return q}
 return null
}
const canHold=(i,p)=>can(i,p,OPEN)&&can(i,p,SHUT)
/** Lifting a claw shifts the body over the other three feet: is that free too? */
const leanFits=(pose,leg)=>{const c=[...toWorld(pose,LEANS[leg]),pose[2]];return posts.every(p=>{const b=toBody(c,[p.x,p.y]);return Math.abs(b[0])>=100+p.r||Math.abs(b[1])>=78+p.r})}
/** The same with a little to spare all round, for choosing where to stand. */
const wellHeld=(i,p,m=6)=>canHold(i,p)&&[[m,0],[-m,0],[0,m],[0,-m]].every(([x,y])=>can(i,[p[0]+x,p[1]+y,p[2]],OPEN))
/** Is there room to stand at a pose? Feet and body against the furniture, the strip and the wall. */
function fits(pose){
 for(let i=0;i<4;i++){const f=toWorld(pose,home(i));if(f[1]>-56||f[0]<-400||f[0]>2680||f[1]<-1980)return false;if(f[0]>STRIP.lo[0]-16&&f[0]<STRIP.hi[0]+16&&f[1]>STRIP.lo[1]-40)return false;for(const p of posts)if(flat(f,[p.x,p.y])<p.r+20)return false}
 for(const p of posts){const b=toBody(pose,[p.x,p.y]);if(Math.abs(b[0])<104+p.r&&Math.abs(b[1])<82+p.r)return false}
 return true
}
const PICKS=[0,1].map(i=>{const out=[];for(const d of [52,60,68])for(const t of [-30,-10,10,30,50]){const a=(i?-t:t)*D,p=[C.HX+d*Math.cos(a),(i?-1:1)*C.HY+d*Math.sin(a),6-34];if(wellHeld(i,p)&&above(i,p,28,OPEN))out.push({p,a:i?-t:t})}return out})
/** Where to stand to pick up the point W off the floor with the left claw. face: the heading it would like. dir: which way the lead runs there; the claw should close across it. */
function stanceFor(W,face,dir,close){
 let best=null
 for(const s of PICKS[0])for(let h=-180;h<180;h+=15){
  const o=spin([s.p[0]+LEANS[0][0],s.p[1]+LEANS[0][1]],h),pose=[W[0]-o[0],W[1]-o[1],h];if(!fits(pose)||!leanFits(pose,0))continue
  const across=Math.abs(Math.cos((h+s.a-dir)*D)),c=Math.abs(wrap(h-face))*1.2+across*90+flat(pose,sim.pose)*(close?.8:.03)+(room_(pose[0],pose[1])<TURN?60:0)
  if(!best||c<best.c){if(!hub(pose))continue;best={pose,c,leg:0}}
 }
 return best
}
/** Where to stand, facing the wall or the peg, so that one claw reaches both a point of the lead on the floor and the place it goes to. at_: list of {i, W (floor), to}. */
function stanceBoth(list,ys){
 let best=null
 for(const c of list)for(const leg of [0,1])for(const y of ys)for(let dx=-60;dx<=60;dx+=12){
  const L=LEANS[leg],x=c.to[0]-(leg?1:-1)*C.HY+L[1]+dx,pose=[x,y,90],bodyAt=[x-L[1],y+L[0],90]
  const b=toBody(bodyAt,c.to),a=toBody(bodyAt,c.W),lat=Math.abs(a[1]-(leg?-1:1)*C.HY)
  const k=lat*.5+Math.abs(b[1]-(leg?-1:1)*C.HY)*.3+Math.abs(x-sim.pose[0])*.12+c.cost;if(best&&k>=best.k)continue
  const p2=[b[0],b[1],c.to[2]-34],p1=[a[0],a[1],Math.max(6,c.W[2])-34]
  if(!wellHeld(leg,p1,5)||!canHold(leg,p2)||!above(leg,p2,24,SHUT)||!above(leg,p1,26,OPEN)||!fits(pose)||!leanFits(pose,leg))continue
  best={...c,pose,leg,k}
 }
 return best
}

// ---- the arm
const tip=i=>at(P3.legFrames()[i][2],GRIPP)
const inBody=w=>back(P3.robotBase(),w)
function* grip(a){const q=sim.arm.q.slice();q[3]=a;yield* P3.arm(q)}
/** Bring the claw to a point given in the room; from above. Returns false if it cannot. */
function* bring(w,c,over=26,rate=130){
 const i=sim.arm.leg,p=inBody(w),q=can(i,p,c);if(!q)return false
 const up=above(i,p,over,c);if(up)yield* P3.armVia(up,190)
 yield* P3.arm(q,rate);return true
}
/** Close the claw on point i of a lead, or on a point next to it if that one has moved out of reach. Returns the point it holds, or null. */
function* pinch(i){
 const q=R.ropes[R.of[i]],leg=sim.arm.leg
 for(let t=0;t<4;t++){
  let j=null,w
  for(const d of [0,1,-1,2,-2,3,-3]){const k=i+d;if(k<q.a+1||k>q.a+q.n-2||(d&&(hung.has(k)||R.R[k]>6)))continue;w=R.pos(k);w[2]=Math.max(w[2],5);const p=inBody(w);if(can(leg,p,OPEN)&&can(leg,p,SHUT)&&above(leg,p,26,OPEN)){j=k;break}}
  if(j===null||!(yield* bring(w,OPEN)))return null
  if(flat(tip(leg),R.pos(j))<9){yield* grip(SHUT);claw.node=j;claw.leg=leg;return j}
 }
 return null
}
/** Pinch a point and take it to its hook or peg. */
function* pinchAndLay(c){const i=yield* pinch(c.i);return i!==null&&(yield* lay({...c,i,j:i+c.j-c.i}))}
const letGo=()=>{if(claw.node!==null){R.free(claw.node);claw.node=null}}
/** Set down what the claw holds, as near under the claw as it can reach. */
function* lower(){
 const i=sim.arm.leg,sy=i?-1:1;let best=null
 const h=back(P3.robotBase(),tip(i))
 for(const d of [50,58,66,74])for(let t=-70;t<=70;t+=14){const p=[C.HX+d*Math.cos(t*D),sy*C.HY+d*Math.sin(t*D),6-34],e=Math.hypot(p[0]-h[0],p[1]-h[1]);if((!best||e<best.e)&&canHold(i,p))best={p,e}}
 if(best){const q=can(i,best.p,SHUT),up=above(i,best.p,24,SHUT);if(up)yield* P3.armVia(up,170);yield* P3.arm(q,130)}
 letGo();yield* grip(OPEN)
}
function* raise(d=30){const p=back(P3.robotBase(),tip(sim.arm.leg)),q=above(sim.arm.leg,p,d,sim.arm.q[3]);if(q)yield* P3.arm(q,190)}
/** Hang the lead the claw has just picked up into the tow hook on the front of the tray. */
function* hitch(){
 yield* P3.armVia([...above(0,TOW,14,SHUT).slice(0,3),SHUT],170);yield* P3.arm(can(0,TOW,SHUT),120)
 tow.node=claw.node;claw.node=null;tow.off=[0,0,0];tow.load=0;yield* grip(OPEN);yield* raise(16);yield* P3.plantLeg()
}
/** Take it out again and lay it on the floor. */
function* unhitch(){
 if(tow.node===null)return
 yield* P3.freeLeg(0);yield* P3.armVia([...above(0,TOW,14,OPEN).slice(0,3),OPEN],170)
 if(tow.node===null){yield* P3.plantLeg();return}
 yield* P3.arm(can(0,TOW,OPEN),130);yield* grip(SHUT);claw.node=tow.node;claw.leg=0;tow.node=null
 yield* lower();yield* raise(24);yield* P3.plantLeg()
}
/** From wherever a routine was stopped: everything let go, four feet on the floor. */
function* recover(){
 sim.order=[0,0,0]
 if(sim.arm){if(claw.node!==null)yield* lower();else if(sim.arm.q[3]<OPEN-5)yield* grip(OPEN);yield* P3.plantLeg()}
 letGo();if(sim.leanAim)yield* P3.lean(null)
 if(tow.node!==null){R.free(tow.node);tow.node=null}
}

// ---- drawing a lead out
/** Runs a walk while watching the pull on the tow hook. Ends early with 'snag' when it stays above the limit, 'gone' if the hook let go. */
function* watch(l,walk,limit){
 let over=0
 for(;;){
  const r=walk.next();if(r.done)return 'ok'
  if(tow.node===null){sim.order=[0,0,0];while(!P3.still())yield;return 'gone'}
  over=S.pull>limit?over+TICK:0;if(over>.12){sim.order=[0,0,0];while(!P3.still())yield;return 'snag'}
  yield
 }
}
/** Lead from its fixed end (or its last hook) to point i, as seen from above. */
const lineTo=(l,i)=>{const p=[];for(let k=l.rope.a;k<=i;k++)p.push(R.pos(k));return p}
/** For the peg: come past it on the open side, so that the rest of the lead ends up lying in front of it, where the claw can reach it. */
function pegGoal(from){
 let best=null
 for(const y of [-718,-735,-755])for(const u of [180,0,195,-15,210,-30,225,-45])for(const f of [50,75,30]){
  const c=Math.cos(u*D),s=Math.sin(u*D),W=[PEG[0]-f*c,y],o=spin([TOW[0],TOW[1]],u),C_=[W[0]-o[0],W[1]-o[1],u];let ok=true
  for(let d=0;d<=400&&ok;d+=25)ok=fits([C_[0]+d*c,C_[1]+d*s,u]);if(!ok)continue
  const via=[C_[0]+400*c,C_[1]+400*s],k=flat(via,from)+(-718-y)*3;if(room_(...via)<CLEAR)continue;if(!best||k<best.k)best={k,hook:W,via,pose:C_}
 }
 return best||{hook:[PEG[0]+50,-718],pose:[PEG[0]+164,-738,180]}
}
function goal(l,i=handle(l)){
 if(l.kind==='loose')return pegGoal(sim.pose)
 const a=R.along(i),x=l.kind==='both'?Math.min(l.plugX+a*.94,GROMMET[0]+Math.max(20,l.rope.length-GROMMET[2]-a)*.72):l.plugX+a*.955;return {hook:[x,-117],lane:[x+114,LANE],pose:[x+66.5,LANE+4,135],via:l.lump&&[clamp(sim.pose[0]-100,l.plugX+l.lump.at*.8,x-300),LANE]}
}
/** Name of a furniture leg, as seen from the room: back is towards the wall. */
function legName(m){
 if(m<2)return 'the '+(m?'right':'left')+' desk leg'
 const c=posts.slice(2),p=posts[m],bx=c.reduce((s,q)=>s+q.x,0)/4,by=c.reduce((s,q)=>s+q.y,0)/4,back_=p.y>by,right=p.x>bx
 return c.filter(q=>(q.y>by)===back_&&(q.x>bx)===right).length>1?'a chair leg':'the '+(back_?'back ':'front ')+(right?'right':'left')+' chair leg'
}
/** Where a lead that will not come is caught: the outermost point that lies against a furniture leg. {i, leg} or null. */
function caught(l,e){
 for(let i=e-5;i>l.rope.a+3;i--)for(let m=0;m<posts.length;m++){const p=posts[m],q=R.pos(i);if(q[2]<60&&flat(q,[p.x,p.y])<p.r+R.R[i]+5)return {i,leg:m}}
 return null
}
/** Why a lead is still out on the floor, for the message at the end. */
function whyNot(l){
 if(lying(l)<70)return 'The '+l.name+' lies along the wall, but not enough hooks hold it'
 if(S.trapped&&S.trapped.l===l)return cap(legName(S.trapped.leg))+' stands on the '+l.name
 if(l.snagged)return 'The '+l.name+(l.at?' hangs on '+legName(l.at.leg):' is caught')+', and pulling harder could damage it or drag something down'
 return 'The '+l.name+' is not cleared: '+(l.why||'part of it is still out on the floor')
}
const cap=t=>t[0].toUpperCase()+t.slice(1)
/** Would moving the chair help? */
const chairInWay=l=>lying(l)>=70&&(S.trapped&&S.trapped.l===l||l.snagged&&l.at&&l.at.leg>1)
/** The point just beyond the power brick, on the side of the free end. */
const pastBrick=l=>R.node(l.k,l.lump.at+l.lump.len+50)
const brickOut=l=>{if(!l.lump)return false;const b=R.pos(R.node(l.k,l.lump.at+l.lump.len/2));return b[1]<-270||windings(lineTo(l,pastBrick(l))).some(v=>v)}
/** Draw a lead to the wall. The heavy brick goes first, held close by, because dragged along on the long end it jams behind the furniture legs.
 *  If the lead catches on a leg, take hold right beside that leg and lead it round, then go back for the end. */
function* fetch_(l){
 if(l.lump&&brickOut(l)){
  const r=yield* draw_(l,pastBrick(l),'Next: the '+l.name+'. '+l.reason+' Its heavy brick would jam behind the legs, so that goes first: taking hold right beside it.')
  if(r==='snag'&&l.pinned)return r
 }
 let r=yield* draw_(l)
 for(let n=0;n<2&&r==='snag'&&l.at&&!l.pinned;n++){
  const c=l.at,i=clamp(c.i+5,l.rope.a+6,l.rope.a+l.rope.n-3)
  const q=yield* draw_(l,R.R[i]>6?pastBrick(l):i,'The '+l.name+' hangs on '+legName(c.leg)+'. Taking hold right beside it, to lead it round.')
  if(q==='snag'&&l.pinned)return q
  r=yield* draw_(l)
 }
 return r
}
function* draw_(l,node,tell){
 let g=goal(l),i=node??handle(l),c=null,told=false
 const i0=i
 S.what='Fetching it'
 // the way the end has to travel, so that the lead does not wind round a chair leg; then where to stand to set off along it
 const wind=(n,to)=>l.kind==='loose'?null:windings([...lineTo(l,n),to]).map((v,m)=>S.trapped&&S.trapped.l===l&&S.trapped.leg===m?null:-v)
 for(const back_ of [0,2,5,9,14,20,27,35]){                          // a free end that lies where the robot cannot stand: take hold a little further in
  const n=node||l.kind==='both'?i0+(back_%2?-back_:back_):i0>l.rope.a+l.rope.n/2?i0-back_:i0+back_,W=R.pos(n),w=route(W,g.lane||g.via||g.pose,wind(n,W));if(!w)continue
  let k=0;while(k<w.length-1&&flat(w[k],W)<240)k++
  const face=heading([W[0]-w[k][0],W[1]-w[k][1]]),a=R.pos(n-1),b=R.pos(n+1);c=stanceFor(W,face,heading([b[0]-a[0],b[1]-a[1]]));if(!c)continue
  i=n;if(!told){told=true;if(tell)say(tell);else if(node)say('The rest of the '+l.name+' lies behind the leg. Bringing the next length round to the front.');else say('Next: the '+l.name+'. '+l.reason+' Walking to '+(l.kind==='both'?'the middle of its slack, since both its ends are fast.':'its free end.'))}
  yield* goTo(c.pose);if(flat(sim.pose,c.pose)<45)break;c=null                            // could not get there past the furniture: a little further along the lead
 }
 if(!c){l.why='there is no free way to its end';return 'cannot'}
 for(let t=0;t<4;t++){                                       // its feet may have nudged the lead on the way: step to where it lies now
  const W=R.pos(i),L=LEANS[0],a=toBody([...toWorld(sim.pose,L),sim.pose[2]],W);if(canHold(0,[a[0],a[1],Math.max(5,W[2])-34]))break
  const p=R.pos(i-1),q=R.pos(i+1),n=stanceFor(W,c.pose[2],heading([q[0]-p[0],q[1]-p[1]]),true);if(!n)break;yield* (freeWalk(sim.pose,n.pose)?go(n.pose,60,3,2):goTo(n.pose))
 }
 yield* P3.freeLeg(0);S.what='Taking hold'
 i=yield* pinch(i);if(i===null){yield* P3.plantLeg();l.why='the claw missed it';return 'missed'}
 if(l.kind!=='loose')g=goal(l,i)
 yield* hitch();S.what='Drawing it out'
 say(l.kind==='both'?'Bringing the slack to the wall, gently: a lamp hangs on the other end of this lead.':l.kind==='loose'?'Nothing is on either end of this one. Taking it to the peg on the desk leg.':'Walking backwards with the end, so that the camera keeps the lead in view. The hook feels how hard it pulls.')
 yield* outOf();let way=route(sim.pose,g.via||g.lane||g.pose,wind(i,sim.pose));if(way&&g.via)way=g.lane?smooth([...way,g.lane]):[...way,...Array.from({length:20},(_,k)=>mix(g.via,g.pose.slice(0,2),(k+1)/20))];if(!way){yield* unhitch();l.why='no way round the furniture';return 'cannot'}
 let r=yield* watch(l,guard(follow(way,70,true)),l.limit)
 const straight=()=>{if(tow.node===null)return 0;const a=R.pos(l.rope.a),b=R.pos(tow.node);return Math.hypot(a[0]-b[0],a[1]-b[1])/R.along(tow.node)}
 const taut=()=>straight()>.95||straight()>.9&&R.tension(l.rope.a+2)>.5*S.pull      // straight, or nearly so with the pull felt right back at the plug
 if(r==='snag'&&l.kind==='end'&&!node&&taut()){                // out of lead before it reached the wall: swing in to the wall with what there is
  const x=l.plugX+flat(R.pos(l.rope.a),R.pos(tow.node))*.97;say('The lead is straight already. Swinging its end in to the wall.')
  g.pose=[x+66.5,LANE+4,135];r=yield* watch(l,go([sim.pose[0]+(x-R.pos(tow.node)[0])*.5,sim.pose[1]+30,sim.pose[2]],50,8,6),l.limit*1.2)
 }
 if(r==='ok'){
  r=yield* watch(l,go(g.pose,55,4,3),l.limit)
  if(r==='ok'&&l.kind!=='loose'){                           // the last bit slowly, until the pull shows that it lies straight
   say('Slowly now, until the pull rises a little: then it lies straight.')
   r=yield* watch(l,(function*(){for(let t=0;t<12&&S.pull<l.taut&&R.pos(tow.node)[0]<l.plugX+R.along(tow.node)+4;t+=TICK){const v=spin([20,clamp((g.pose[1]-sim.pose[1])*2,-15,15)],-sim.pose[2]);sim.order=P3.rein([v[0],v[1],clamp(wrap(135-sim.pose[2])*2,-20,20)]);yield}sim.order=[0,0,0];while(!P3.still())yield})(),l.limit)
  }
 }
 if(r==='gone'){l.why='it came out of the tow hook';l.snagged=true;S.snags++;S.what='Snag';say('The '+l.name+' caught so suddenly that the hook let go of it by itself. Leaving it for now.');yield* P3.wait(.6);return r}
 if(r==='snag'&&l.kind==='end'&&!node&&taut()&&R.pos(tow.node)[1]>-190)r='ok'   // and the end is by the wall: that is all the lead there is
 if(r==='snag'){
  S.snags++;l.snagged=true;S.what='Snag';l.at=caught(l,tow.node);l.pinned=!!(S.trapped&&S.trapped.l===l&&(!l.at||l.at.leg===S.trapped.leg))
  say('The pull on the '+l.name+' went up to '+S.pull.toFixed(1)+' N and it is not straight yet: it is caught on something. Stopping, stepping back towards it to take the pull off.')
  S.log.push(['snag',l.id,Math.round(S.time),sim.pose.map(Math.round)])
  const f=spin([90,0],sim.pose[2]),p=[sim.pose[0]+f[0],sim.pose[1]+f[1],sim.pose[2]];yield* go(fits(p)?p:sim.pose,45,6,5)
 }
 yield* unhitch();return r
}

// ---- laying it in the hooks
const free_=i=>!hung.has(i)&&R.R[i]<6
/** Points of a lead that lie near a hook and could go into it: one beside the hook for the claw, its neighbour for the hook. */
function chances(l,h,out_=EDGE-10){
 const x=HOOKX[h],out=[],q=l.rope,far=l.kind==='both'?(l.fails?q.a+q.n-Math.ceil(GROMMET[2]/q.s)-3:handle(l)+1):q.a+q.n-3
 if(l.lump){const m=R.pos(R.node(l.k,l.lump.at+l.lump.len/2));if(Math.abs(m[0]-x)<130)return out}                       // the brick is too heavy to hang; it stays on the floor by the wall
 for(let i=q.a+4;i<far;i++)for(const s of [1,-1]){
  const W=R.pos(i),e=Math.abs(W[0]-(x+s*22));if(e>75||W[1]<out_||W[2]>30||!free_(i)||!free_(i-s))continue
  const d=R.pos(i+1)[0]-R.pos(i-1)[0];if(d*1<8)continue                                                              // it runs along the wall, away from the strip
  out.push({i,j:i-s,h,W,to:[x+s*22,HOOK[0]-1,HOOK[1]+2],cost:e*.6})
 }
 return out.sort((a,b)=>a.cost-b.cost).slice(0,7)
}
const slot=h=>[...hung.values()].filter(v=>v===h).length
const slipped=i=>{hung.delete(i);S.slips++}
/** Carry a pinched point to its hook or peg and leave its neighbour lying in it. */
function* lay(c){
 const w=c.to;const up=above(sim.arm.leg,inBody(w),24,SHUT);if(!up)return false
 yield* P3.armVia(up,150);const q=can(sim.arm.leg,inBody(w),SHUT);if(!q)return false
 yield* P3.arm(q,120)
 if(claw.node===null)return false                      // it slipped out of the claw on the way: nothing to hang up
 const n=slot(c.h),home_=c.h==='peg'?[PEG[0]+(n%2?2:-2),PEG[1]-18+n*5,PEG[2]+(n%3)*2]:[HOOKX[c.h],HOOK[0]+(n%2?2.4:-2.4),HOOK[1]-4+n*3.4]
 hung.set(c.j,c.h);moving.push({i:c.j,from:R.pos(c.j),to:home_,t:0});letGo();yield* grip(OPEN);return true
}
/** The lead lies too far out to reach both it and the hook from one place: step back, lift it and set it down nearer the wall. */
function* inwards(l,h){
 const c=stanceBoth(chances(l,h,-330).map(c=>({...c,to:[HOOKX[h],Math.min(-88,c.W[1]+50),6]})),[-215,-230,-245,-260,-280,-300,-320,-340]);if(!c)return
 say('The '+l.name+' lies too far out here. Lifting it in towards the wall first.');yield* goTo(c.pose);yield* P3.freeLeg(c.leg)
 if((yield* pinch(c.i))!==null){const i=c.leg,p=inBody(c.to),up=above(i,p,16,SHUT),q=can(i,p,SHUT);if(up&&q){yield* P3.armVia(up,130);yield* P3.arm(q,130)}letGo();yield* grip(OPEN);yield* raise(22)}
 yield* P3.plantLeg()
}
function* hang(l){
 S.what='Laying it in the hooks';const seen=new Set(),pulled=new Set()
 for(;;){
  let best=null
  for(let h=0;h<HOOKX.length;h++){
   if(seen.has(h)||[...hung].some(([i,v])=>v===h&&R.of[i]===l.k))continue
   const list=chances(l,h);let c=list.length?stanceBoth(list,[YH,YH-8,YH+6,YH-16]):null
   if(!c&&!pulled.has(h)){pulled.add(h);yield* inwards(l,h);c=stanceBoth(chances(l,h),[YH,YH-8,YH+6,YH-16])}
   if(c){best=c;break}                                       // from the strip outwards, so that the slack runs out to the free end
  }
  if(!best)break
  say('Laying the '+l.name+' into the open hooks on the skirting board, starting at the strip, so that the slack runs out to the far end.')
  seen.add(best.h);yield* goTo(best.pose)
  // the feet may have nudged the lead on the way: look again from here, and step over if it now lies out of reach
  let again=null
  for(let t=0;t<4&&!again;t++){
   const L=LEANS[best.leg],at_=[sim.pose[0]-L[1],sim.pose[1]+L[0],90],reach_=w=>{const a=toBody(at_,w);return canHold(best.leg,[a[0],a[1],Math.max(6,w[2])-34])}
   again=chances(l,best.h).find(c=>reach_(c.W)&&reach_(c.to))||null
   if(!again){const c=stanceBoth(chances(l,best.h),[YH,YH-8,YH+6,YH-16]);if(!c)break;best=c;yield* (freeWalk(sim.pose,c.pose)?go(c.pose,70,3,2):goTo(c.pose))}
  }
  if(!again){S.missed++;continue}
  yield* P3.freeLeg(best.leg)
  if(yield* pinchAndLay(again))yield* raise(20);else{S.missed++;if(claw.node!==null)yield* lower()}
  yield* P3.plantLeg()
 }
}
/** A loose lead: loop after loop over the peg, always from the longer end that still hangs off it. */
function* coil(l){
 S.what='Hanging it on the peg'
 const q=l.rope,e=q.a+q.n-1,STEP=7;let idle=0,moves=0,skip=0,fetched=0
 for(let n=0;n<40&&idle<6&&moves<18;n++){
  const on=[...hung.keys()].filter(i=>R.of[i]===l.k).sort((a,b)=>a-b);let from,dir
  if(on.length){const a=on[0]-q.a,b=e-on[on.length-1];if(Math.max(a,b)<STEP+1)break;from=a>b?on[0]:on[on.length-1];dir=a>b?-1:1}
  else{const a=flat(R.pos(q.a),PEG)<flat(R.pos(e),PEG);from=a?q.a-5:e+5;dir=a?1:-1}
  const list=[];for(let k=STEP-3;k<=STEP+5+skip;k++){const i=from+dir*k;if(i<=q.a||i>=e)continue;for(const s of [1,-1])list.push({i,j:i,h:'peg',W:R.pos(i),to:[PEG[0]+s*20,PEG[1]-6,PEG[2]+6],cost:Math.abs(k-STEP)*5})}
  let ready=null
  if(sim.arm){const i=sim.arm.leg;ready=list.sort((a,b)=>a.cost-b.cost).find(c=>{const a=inBody([c.W[0],c.W[1],Math.max(6,c.W[2])]),b=inBody(c.to);return canHold(i,a)&&above(i,a,26,OPEN)&&canHold(i,b)&&above(i,b,24,SHUT)})}
  if(!ready){                                              // out of reach from here: stand somewhere else, then look again
   if(sim.arm)yield* P3.plantLeg()
   const c=stanceBoth(list,[-808,-800,-792,-816,-784,-824]);if(!c){if(skip<4)skip+=4;else if(fetched++<3){skip=0;yield* draw_(l,clamp(from+dir*11,q.a+2,e-2));S.what='Hanging it on the peg'}else break;continue}
   say('Hanging the '+l.name+' over the peg on the desk leg, loop by loop.');moves++;yield* goTo(c.pose);yield* P3.freeLeg(c.leg);continue
  }
  if(yield* pinchAndLay(ready)){yield* raise(16);yield* P3.wait(.15);idle=skip=0}else{S.missed++;if(claw.node!==null)yield* lower();idle++}
 }
 if(sim.arm)yield* P3.plantLeg()
}

// ---- the whole job
const count=n=>['no','one','two','three','four','five','six'][n]||n
/** Which lead to take next, and why. The one the visitor clicked; otherwise the one with least lying over it, and a lead that has snagged goes to the back of the queue. */
function choose(){
 const open=leads.filter(l=>!tidy(l)&&l.fails<3);if(!open.length)return null
 if(S.first&&open.includes(S.first)){const l=S.first;S.first=null;const u=under(l);l.reason=u?'You picked it. Another lead lies over it in '+count(u)+' place'+(u>1?'s':'')+', so it may drag that along.':'You picked it.';return l}
 for(const l of open)l.under=under(l)
 open.sort((a,b)=>a.fails-b.fails||a.under+(a.kind==='loose'&&a.under?9:0)-b.under-(b.kind==='loose'&&b.under?9:0)||flat(R.pos(handle(a)),sim.pose)-flat(R.pos(handle(b)),sim.pose))
 const l=open[0];l.reason=l.fails?'Trying it once more, now that others are out of the way.':l.under?'Every lead has another over it somewhere; this one has the fewest.':open.length>1?'Nothing lies on top of it.':'';return l
}
function* job(){
 S.busy=true;S.stuck=false;S.time=0;S.snags=0;S.worst=0;S.missed=0;S.slips=0;for(const l of leads){l.fails=0;l.tries=0;l.snagged=false;l.at=null;l.pinned=false;l.was=lying(l);l.why='';l.state=tidy(l)?'done':''}
 while(S.fall)yield
 yield* recover();list_()
 for(let look=0;look<3;look++){                            // when it thinks it is done it steps back and looks again: its own feet may have moved a lead
 for(let l;(l=choose());){
  S.now=l;l.state='now';l.tries++;list_()
  // hooks that hold a lead which has been pulled out into the room again are emptied first, so that it can be drawn straight
  if(lying(l)>70&&l.kind!=='loose')for(const [i] of [...hung])if(R.of[i]===l.k){hung.delete(i);R.free(i)}
  let r='ok';l.at=null;l.pinned=false;l.snagged=false;if(l.kind==='loose'?!inHooks(l):lying(l)>70)r=yield* (l.kind==='end'?fetch_(l):draw_(l))
  if(r!=='ok'&&l.kind==='end'&&lying(l)<200&&!l.lump)r='ok'                                     // the snag came loose when the pull was taken off, and it lies by the wall after all
  if(r==='ok')yield* (l.kind==='loose'?coil(l):hang(l))
  if(!tidy(l)){const left=lying(l);const better=left<l.was*.85&&l.tries<6;l.fails+=r==='snag'||r==='gone'?(better?.75:1.5):better?0:1;l.was=left;if(l.pinned)l.fails=3;l.state=l.fails>=3?'stuck':'';if(r==='ok')l.why=l.why||'part of it is still out on the floor';S.log.push([l.id,r,l.why,Math.round(lying(l)),inHooks(l)])}else l.state='done'
  S.now=null;list_()
 }
 S.what='Stepping away';yield* goTo([clamp(sim.pose[0],500,2100),-420,sim.pose[2]],90)
 if(!leads.some(l=>!tidy(l)&&l.fails<3))break
 }
 S.busy=false;S.what='Done';const bad=leads.filter(l=>!tidy(l)),m=(onFloor()/1000).toFixed(2)
 S.stuck=bad.some(chairInWay);list_()
 if(!bad.length)say('Done in '+clock(S.time)+'. All '+count(leads.length)+' leads are off the walking area'+(onFloor()>9?', apart from '+Math.round(onFloor()/10)+' cm that still sticks out':'')+'. The most any plug or the lamp felt was '+S.worst.toFixed(1)+' N.')
 else say('Finished in '+clock(S.time)+(bad.every(l=>lying(l)<70)?'. The floor is clear. ':' with help needed. ')+bad.map(whyNot).join('. ')+'. '+(bad.every(l=>lying(l)<70)?'':m+' m is still on the walking area.')+(S.stuck?' Press Move the chair, then start again.':''))
}
function* halt(){S.what='Stopping';yield* recover();S.busy=false;if(S.now)S.now.state='';S.now=null;list_();S.what='Stopped';say('Stopped. The robot has let go of the lead and stands on four feet.')}
/** The visitor lifts the chair away. */
function moveChair(){
 if(S.busy||S.fall||S.hop)return
 const c={x:CHAIR.x,y:CHAIR.y,a:CHAIR.a};if(S.trapped){R.free(S.trapped.i)}
 const old=S.trapped;if(!standChair(false,[clamp(CHAIR.x,500,1200),-760])){S.trapped=old;if(old)R.hold(old.i,R.pos(old.i),{chair:true});say('There is no clear floor for the chair near here.');return}
 S.trapped=null;S.hop={from:c,to:{x:CHAIR.x,y:CHAIR.y,a:CHAIR.a},t:0};S.stuck=false;for(const p of posts.slice(2))p.h=-1;say('Chair moved to a clear piece of floor.')
}

// ---- every tick
function tick(dt){
 if(S.fresh&&!S.fall)S.fresh=false
 if(S.fall){S.fall+=dt;if(S.fall>2.6)landed()}
 if(S.hop){S.hop.t+=dt/1.1;if(S.hop.t>=1){S.hop=null;posts.slice(2).forEach(p=>{p.h=430})}}
 sim.feet.forEach((f,i)=>{const s=shoes[i];if(sim.arm&&sim.arm.leg===i){s.z=99}else{s.x=f[0];s.y=f[1];s.z=f[2]}})
 if(claw.node!==null&&sim.arm)R.hold(claw.node,tip(claw.leg),{limit:3,slip:()=>{claw.node=null;S.slips++}})
 S.pull=0
 if(tow.node!==null){                                        // the tow hook sits on a small spring: it gives a little, and that is how the pull is felt
  const f=R.pullVec(tow.node),h=at(P3.robotBase(),TOW);S.pull=Math.hypot(...f);const e=1-Math.exp(-dt/.05),k=Math.min(11,34/Math.max(.01,S.pull));tow.off=tow.off.map((v,n)=>v+(f[n]*k-v)*e)
  R.hold(tow.node,h.map((v,n)=>v+tow.off[n]),{limit:3.4,slip:()=>{tow.node=null}})
 }else if(claw.node!==null)S.pull=R.pull(claw.node)
 for(let n=moving.length-1;n>=0;n--){const m=moving[n];m.t+=dt/.22;const u=Math.min(1,m.t);if(!hung.has(m.i)){moving.splice(n,1);continue}R.hold(m.i,mix(m.from,m.to,u*u*(3-2*u)),{limit:3,slip:slipped});if(u>=1)moving.splice(n,1)}
 if(hand.node!==null){const d=P3.sub(hand.to,hand.p),l=P3.len(d),v=Math.min(l,R.pull(hand.node)>4?0:900*dt);if(l>.01)hand.p=P3.add(hand.p,P3.mulS(d,v/l));R.hold(hand.node,hand.p,{limit:9,slip:()=>{hand.node=null}})}
 R.step()
 if(S.busy){S.time+=dt;for(const l of leads){const q=l.rope;if(l.plugX!==null)S.worst=Math.max(S.worst,R.tension(q.a+1));if(l.kind==='both')S.worst=Math.max(S.worst,R.tension(q.a+q.n-2)-l.hangs)}}
}
app.tick=tick
const hand={node:null,p:[0,0,0],to:[0,0,0],far:0}

// ---- the picture
const kit=[],things=[],leadObj=[]
/** The home office. */
function build(){
 const Q=DECOR,K=DECOR_STUDY,M=Q.M,WALL='#a9b8bc',TOP='#a4703f',LEG='#8a5b33',north=e=>e[1]>0,above=e=>e[2]>2400,T=DESK.top[1],up={hide:above}
 scene.sky='#e3e4df';scene.centre=[1050,-650,250];scene.radius=2300;scene.sun=P3.norm([-.38,-.72,.95])
 Q.planks({x0:-1500,y0:-3600,x1:3200,y1:0,w:165,l:1900,color:'#c9a97f',vary:.07,seed:3})
 Q.wall({from:[3200,0],to:[-1500,0],color:WALL,h:2500,skirt:false});Q.wall({from:[3200,-3600],to:[3200,0],color:'#e6dfd2',h:2500});Q.wall({from:[-1500,0],to:[-1500,-3600],color:'#e6dfd2',h:2500})
 K.skirting({from:[3200,0],to:[-1500,0],t:SKIRT,h:SH,hide:north})
 // the desk: fixed to the wall at the back, two round legs in front. Its top is left out when looking down through it
 put(roundBox([DESK.x[0],DESK.y,DESK.top[0]],[DESK.x[1],-2,T],6,3),{...Q.wood(TOP,Q.X),hide:above})
 for(const [x,y] of DESK.legs){put(Q.lathe(x,y,[[0,0],[DESK.r-3,0],[DESK.r-3,3],[DESK.r,5],[DESK.r,44],[DESK.r-1.5,46],[0,46]],24),{...M.brass});put(cylinder([x,y,45],[x,y,DESK.top[0]],DESK.r-1.5,24),{...Q.wood(LEG,Q.Z)});put(Q.lathe(x,y,[[0,686],[46,686],[48,690],[48,702],[0,702]],24),{...M.steel})}
 put(merge([roundBox([DESK.x[0]+40,-44,640],[DESK.x[1]-40,-4,702],3,1),roundBox([90,-606,655],[1362,-580,702],3,1)]),{...Q.wood(LEG,Q.X)})
 {const g=[],z=612,A=[250,-205],B=[1130,-70];for(let k=0;k<=5;k++)g.push(tube([[A[0],A[1]+k*(B[1]-A[1])/5,z],[B[0],A[1]+k*(B[1]-A[1])/5,z]],1.8,6));for(let x=A[0];x<=B[0];x+=80)g.push(tube([[x,A[1],700],[x,A[1],z],[x,B[1],z],[x,B[1],650]],2,6));put(merge(g),{color:'#3a3f43',mat:'metal'})}
 // on the desk
 put(roundBox([400,-545,T],[1120,-215,T+3],2.5,1),{color:'#46545a',mat:'cloth',hide:above})
 K.monitor({at:[700,-36,T],w:640,h:374,z:345,sx:0,y:-120,...up});K.keyboard({at:[690,-395,T+3],...up});K.mouse({at:[1010,-390,T+3],turn:8,...up});K.penCup({at:[1105,-110,T],...up});K.headphones({at:[330,-430,T],turn:24,...up})
 Q.mug({at:[215,-250,T],color:'#d9864a',drink:'#4a2f1f',turn:200,...up});Q.bookStack({at:[215,-90,T],n:3,turn:4,colors:['#32455a','#e6dcc6','#c9785a'],seed:9,...up});Q.plant({at:[1360,-110,T],h:300,r:52,kind:'succulent',color:'#e8e2d5',potMat:'ceramic',...up});Q.magazines({at:[205,-500,T],scale:.72,turn:-6,colors:['#f3eee2','#e6dcc6','#f3eee2'],...up})
 K.deskLamp({at:[1250,-200,T],color:'#b0452c',reach:[-190,-130],h:400,...up});scene.lamps.push({p:[1070,-330,T+300],color:'#ffdba6',power:.6,reach:900})
 put(K.lead([[GROMMET[0],GROMMET[1],T-8],[GROMMET[0],GROMMET[1]-4,T+12],[1240,-70,T+6],[1248,-140,T+6]],2.8),{color:'#b0452c',mat:'plastic',rough:.35,hide:above});put(merge([ring([GROMMET[0],GROMMET[1],701],16,3,[0,0,1],20),ring([GROMMET[0],GROMMET[1],T+.5],17,3,[0,0,1],24)]),{...M.black})
 // on the wall: a shelf with folders, a pin board, the window, a picture
 put(roundBox([60,-250,1395],[760,0,1420],4,2),{...Q.wood(TOP,Q.X),hide:north});put(merge([140,680].map(x=>tube([[x,-6,1290],[x,-6,1392],[x,-215,1392]],6,8))),{...M.iron,hide:north});K.binders({at:[90,-125,1420],scale:.82,hide:north});Q.plant({at:[610,-125,1420],h:190,r:62,kind:'trailing',color:'#e6dcc6',potMat:'ceramic',trail:20,hide:north});Q.candle({at:[480,-130,1420],color:'#efe6d2',hide:north})
 K.pinBoard({at:[1200,0,1640],w:620,h:460,hide:north});Q.window({at:[2050,0,830],w:900,h:1120,view:'garden',blind:'#efe7d6',lowered:.28,hide:north});Q.picture({at:[-420,0,1560],w:460,h:600,art:'lines',frame:'#3a332c',colors:['#c9785a','#e0b765','#6f8f8a','#32455a'],hide:north})
 // the strip, its lead and the wall socket
 K.powerStrip({lo:STRIP.lo,hi:STRIP.hi,sockets:[0,1,2,3].map(socket)});Q.socket({at:[-90,0,232],hide:north});K.plug({at:[-90,0,210],color:'#f0ede4',r:3.4,path:[[4,-26,-150],[30,-40,-201],[130,-52,-202],[174,-52,-192]],hide:north})
 // away from where it works: a drawer unit with a printer, a book case, a tall plant, a paper basket
 Q.cabinet({at:[-830,-250,0],w:640,d:440,h:600,color:TOP,rows:[['d'],['d'],['d']],legs:70,knob:'black'});K.printer({at:[-830,-250,600]});Q.plant({at:[2860,-200,0],h:1450,kind:'olive',r:125,color:'#d8d3c6',potMat:'ceramic'});Q.bookshelf({at:[3035,-1250,0],turn:-90,w:900,h:1500,n:4,color:'#b98a5c',seed:6});Q.basket({at:[-420,-230,0],r:120,h:250,handles:false,color:'#b58a55'})
 Q.sunbeam({at:[1050,-650],u:520,z:560,w:1300,h:1300,far:2100,k:.45})
 // hooks and peg: stick-on parts
 const hooks=HOOKX.flatMap(x=>[roundBox([x-9,-SKIRT-3,30],[x+9,-SKIRT,74],2.5,2),tube(K.curve([[x,-SKIRT-2,52],[x,-SKIRT-4,35],[x,-24,31.5],[x,-37,31.5],[x,-44,36],[x,-46.5,56]],3),2.3,10),K.ball([x,-46.5,56],3,8)])
 put(merge(hooks),{color:KIT,mat:'plastic',rough:.35})
 put(merge([ring([PEG[0],DESK.legs[1][1],PEG[2]-5],DESK.r+2,3,[0,0,1],24),tube(K.curve([[PEG[0],DESK.legs[1][1]-DESK.r,PEG[2]-6],[PEG[0],PEG[1]-26,PEG[2]-6],[PEG[0],PEG[1]-32,PEG[2]+14]],4),3.6,12),K.ball([PEG[0],PEG[1]-32,PEG[2]+14],4.4,8)]),{color:KIT,mat:'plastic',rough:.35})
 // the chair can be moved: its parts share one frame
 things.chair=K.deskChair({h:CHAIR.h,r:CHAIR.r,color:'#3f6159',wood_:'#a4703f'})
 // the tow hook on the front of the tray
 kit.push(put(merge([roundBox([54,-30,55],[63,-14,64],2,2),tube([[60,-20,61],[80,-20,61],[96,-20,50],[108,-20,TOW[2]-7],[118,-20,TOW[2]-7],[121,-20,TOW[2]+7]],2.4,8)]),{color:KIT,mat:'plastic',rough:.35}))
}
/** A frame with its x axis from a to b. */
const between_=(a,b)=>{const x=P3.norm(P3.sub(b,a)),y=P3.norm(P3.cross([0,0,1],x)),z=P3.cross(x,y);return [...x,0,...y,0,...z,0,...a,1]}
function showLeads(){
 if(S.shown!==R){                                            // a new throw: new shapes
  for(const o of leadObj)scene.objects.splice(scene.objects.indexOf(o.obj),1),o.ends.forEach(e=>scene.objects.splice(scene.objects.indexOf(e.obj),1))
  leadObj.length=0;S.shown=R
  for(const l of leads){
   const q=l.rope,e=q.a+q.n-1,o={l,obj:put(R.mesh(l.k),{color:l.color,dynamic:true,mat:'plastic',rough:l.id==='laptop'?.5:.3}),ends:[]};leadObj.push(o)
   const part=(g,a,b,c=l.color,mat='plastic')=>o.ends.push({obj:put(g,{color:c,mat}),a,b}),L_=DECOR.lathe,X_=DECOR.turnY(90),bar=(...p)=>P3.moved(L_(0,0,p,18),X_)
   if(l.plugX!==null)put_(o,merge([roundBox([l.plugX-17,-70,38],[l.plugX+17,-36,68],8,3),roundBox([l.plugX-12,-73,44],[l.plugX+12,-66,62],3,2),tube([[l.plugX,-66,53],[l.plugX,OUT-2,50]],4.4,10),...[0,1,2,3].map(k=>ring([l.plugX,-74-k*3.6,52.4-k*.5],5,1.1,[0,1,.12],14))]),l.color)
   if(l.kind==='end'&&l.id!=='laptop'){part(merge([roundBox([-6,-6,-3.6],[16,6,3.6],2.6,3),bar([0,-20],[l.rope.r+.4,-20],[l.rope.r+1.5,-6],[0,-6]),...[0,1,2].map(k=>ring([-9-k*4,0,0],l.rope.r+1.1,.8,[1,0,0],12))]),e-1,e);part(merge([box([16,-4.2,-1.5],[24,4.2,1.5])]),e-1,e,'#c4c8ca','steel');part(box([17,-3,-.6],[24.2,3,.6]),e-1,e,'#24272a')}
   if(l.id==='laptop'){const a=R.node(l.k,l.lump.at),b=R.node(l.k,l.lump.at+l.lump.len),n=l.lump.len;part(merge([roundBox([-4,-25,-15],[n+4,25,15],7,3),bar([0,-20],[3.6,-20],[6,-3],[0,-3]),bar([0,n+3],[6,n+3],[3.6,n+20],[0,n+20])]),a,b,'#26292c');part(merge([roundBox([n*.2,-15,14.6],[n*.8,15,15.4],.4,1)]),a,b,'#8f9598','paper');part(bar([0,-22],[3.2,-22],[5.5,-8],[6,8],[5.2,11],[0,11]),e-1,e,'#26292c');part(bar([0,10],[2.8,10],[2.8,20],[2.2,21.5],[0,21.5]),e-1,e,'#c4c8ca','steel')}
   if(l.kind==='loose')for(const [a,b] of [[e-1,e],[q.a+1,q.a]]){part(bar([0,-12],[2,-12],[3.6,-3],[3.9,8],[3.6,14],[0,14]),a,b,DARK);part(bar([0,14],[1.75,14],[1.75,18],[1.5,18.4],[1.75,18.8],[1.75,22],[1.3,22.6],[1.6,24],[.9,27],[0,27]),a,b,'#d8b45a','brass')}
  }
 }
 for(const o of leadObj){
  if(o.l.rope.moved){if(live)P3.refresh(o.obj.mesh,R.mesh(o.l.k));for(const p of o.ends)if(p.a!==undefined){p.obj.model=between_(R.pos(p.a),R.pos(p.b));if(o.l.id==='laptop'&&p.b-p.a>1){const c=R.pos(p.a);p.obj.model[14]=Math.max(c[2],15.2)}}}
  const hot=o.l===S.now||o.l===S.first||(hand.node!==null&&R.of[hand.node]===o.l.k)||o.l.k===S.over;o.obj.emit=hot?.6:0
 }
}
const put_=(o,g,c)=>o.ends.push({obj:put(g,{color:c,mat:'plastic',rough:.35})})
function showThings(){
 const h=S.hop,u=h?h.t:1,e=u*u*(3-2*u),c=h?{x:h.from.x+(h.to.x-h.from.x)*e,y:h.from.y+(h.to.y-h.from.y)*e,a:h.from.a+(h.to.a-h.from.a)*e}:CHAIR
 const m=mul(move(c.x,c.y,h?Math.sin(Math.PI*u)*260:S.trapped?3:0),turnZ(c.a));for(const o of things.chair)o.model=m
 for(const k of kit)k.model=P3.robotBase()
}

// ---- the page
const VIEWS={Room:{az:-74,el:22,dist:4150,at:[1060,-620,430]},'Under the desk':{az:-62,el:13,dist:2500,at:[760,-420,230]},Hooks:{az:-66,el:17,dist:2000,at:[1010,-90,150]},Peg:{az:-40,el:16,dist:1300,at:[1330,-600,100]},'From above':{az:-90,el:86,dist:4300,at:[1100,-760,0]}}
const cam_={follow:false,auto:true,shown:0}
function list_(){
 const e=$('#steps');if(!e)return
 e.innerHTML=leads.map(l=>'<li class="'+(l.state==='done'?'done':l.state==='now'?'now':'')+'"><i style="display:inline-block;width:18px;height:5px;border-radius:3px;margin:0 7px 3px 2px;background:'+(l.id==='laptop'?'#59626a':l.color)+'"></i>'+l.name[0].toUpperCase()+l.name.slice(1)+(l.state==='stuck'?(lying(l)<70?': by the wall, not hooked in':l.snagged?': caught, needs a person':': not cleared'):l.state!=='done'&&l.snagged&&S.busy?': snagged, once more later':'')+'</li>').join('')
}
function marks_(){
 $('#pause').textContent=app.paused?'Play':'Pause';$('#follow').setAttribute('aria-pressed',cam_.follow);$('#labels').setAttribute('aria-pressed',scene.showLabels)
 document.querySelectorAll('#speeds button').forEach(b=>b.setAttribute('aria-pressed',b.textContent==='×'+app.speed))
 document.querySelectorAll('#colors button').forEach((b,k)=>b.setAttribute('aria-pressed',k===P3.finish))
}
function again(n){P3.run(null);S.busy=false;S.now=null;S.hop=null;S.what='Waiting';P3.teleport(2050,-820,170);throwDown(n);list_();say('A new tangle. Press Clear the cables, or click a lead to have that one cleared first.')}
function page(){
 P3.buttons('#views',Object.keys(VIEWS),n=>{Object.assign(view,VIEWS[n],{at:VIEWS[n].at.slice()});cam_.follow=false;marks_()})
 P3.buttons('#speeds',['×1','×2','×4'],n=>{app.speed=+n.slice(1);marks_()})
 P3.buttons('#colors',['Clay','Sage','Graphite'],n=>{P3.finish=['Clay','Sage','Graphite'].indexOf(n);marks_()})
 $('#pause').onclick=()=>{app.paused=!app.paused;marks_()}
 $('#follow').onclick=()=>{cam_.follow=!cam_.follow;cam_.auto=true;if(cam_.follow){view.dist=Math.min(view.dist,1500);view.el=22}marks_()}
 $('#labels').onclick=()=>{scene.showLabels=!scene.showLabels;marks_()}
 $('#plus').onclick=()=>P3.zoom(1/1.2);$('#minus').onclick=()=>P3.zoom(1.2)
 $('#go').onclick=()=>{if(S.busy)return;if(leads.every(tidy)){say('Every lead is already off the walking area. Press Throw them down again, or drag one out yourself.');return}app.paused=false;marks_();P3.run(job)}
 $('#stop').onclick=()=>{if(S.busy||sim.arm||tow.node!==null)P3.run(halt)}
 $('#throw').onclick=()=>{again(1+Math.floor(Math.random()*1e6));app.paused=false;marks_()}
 $('#chair').onclick=()=>{if(S.busy){say('The robot is working. Press Stop first, then move the chair.');return}moveChair();app.paused=false;marks_()}
 // drag a lead by any point; a click without a drag asks for that lead first
 app.onGrab=ray=>{const p=!S.fall&&R.pick(ray,9+view.dist*.006);if(!p||[...R.pins].some(([i,v])=>i===p.i&&(v.plug||v.chair)))return false
  hand.node=p.i;hand.k=p.k;hand.p=R.pos(p.i);hand.to=hand.p.slice();hand.far=0;hand.z=Math.max(hand.p[2],14);hand.grip=false;S.over=p.k
  if(claw.node===p.i)claw.node=null;if(tow.node===p.i)tow.node=null;hung.delete(p.i);return true}
 app.onDrag=ray=>{if(hand.node===null||ray.dir[2]>-.01)return;const t=(hand.z-ray.from[2])/ray.dir[2],p=P3.add(ray.from,P3.mulS(ray.dir,t));p[0]=clamp(p[0],-500,2700);p[1]=clamp(p[1],-1850,-20);if(!hand.from)hand.from=p.slice();hand.far=Math.max(hand.far,flat(p,hand.from));if(hand.far>8)hand.to=[p[0],p[1],hand.z]}
 app.onDrop=()=>{
  const k=hand.k,drag=hand.far>8;if(hand.node!==null)R.free(hand.node);hand.node=null;hand.from=null;S.over=null
  if(!drag&&k!==undefined){const l=leads[k];if(tidy(l))say('The '+l.name+' is already put away.');else{S.first=l;l.fails=Math.min(l.fails,2);say(S.busy?'The '+l.name+' comes next, after the one in hand.':'The '+l.name+' first, then.');if(!S.busy){app.paused=false;marks_();P3.run(job)}}}
  hand.k=undefined
 }
 app.onHover=ray=>{const p=!S.fall&&R.pick(ray,9+view.dist*.006);S.over=p?p.k:null;stage.style.cursor=p?'pointer':''}
 stage.addEventListener('pointermove',e=>{if(e.buttons&&hand.node===null)cam_.auto=false})
 scene.labels=[
  {p:[HOOKX[4],-40,55],text:'Open hooks, stuck on the skirting board',dx:20,dy:-60},{p:[PEG[0],PEG[1]-24,PEG[2]],text:'Peg for a loose lead',dx:40,dy:60},{p:[STRIP.lo[0]+40,-52,40],text:'Power strip: the robot leaves the plugs alone',dx:-90,dy:70},
  {p:()=>at(P3.robotBase(),TOW),text:'Tow hook on a spring: feels the pull',dx:40,dy:-90},{p:()=>{const l=leads.find(q=>q.lump);return l&&R.pos(R.node(l.k,l.lump.at+50))},text:'Power brick, 200 g: dragged, not lifted',dx:40,dy:50},{p:()=>leads.some(l=>l.kind==='both')?[GROMMET[0],GROMMET[1],330]:null,text:'This lead ends in the lamp on the desk',dx:60,dy:-40}]
 app.speed=2;marks_()
}
app.frame=dt=>{
 showLeads();showThings()
 const b=at(P3.robotBase(),[0,0,0])
 if(cam_.follow){const k=1-Math.exp(-dt/.4);view.at=[view.at[0]+(b[0]-view.at[0])*k,view.at[1]+(b[1]-view.at[1])*k,view.at[2]+(60-view.at[2])*k];if(cam_.auto)view.az+=wrap((b[1]>-330?-62:-80)-view.az)*(1-Math.exp(-dt/1.5))}
 if(performance.now()-cam_.shown>150){cam_.shown=performance.now()
  P3.stats([['Lead on the walking area',(onFloor()/1000).toFixed(2)+' m'],['Pull on the lead',S.pull.toFixed(1)+' N'],['Most felt by a plug or the lamp',S.worst.toFixed(1)+' N'],['Snags',S.snags],['Time',clock(S.time)],['Now',S.what]])}
}
app.overlay=fg=>{
 if(tow.node===null)return
 const l=leads[R.of[tow.node]],p=P3.project(R.pos(tow.node));if(!p)return
 const w=86,x=p[0]-w/2,y=p[1]-46,k=Math.min(1,S.pull/3)
 fg.fillStyle='#ffffffe8';fg.fillRect(x-6,y-18,w+12,32);fg.strokeStyle='#10261c';fg.lineWidth=1;fg.strokeRect(x-6,y-18,w+12,32)
 fg.fillStyle='#10261c';fg.font='600 12px system-ui';fg.textBaseline='middle';fg.fillText('Pull '+S.pull.toFixed(1)+' N',x,y-8)
 fg.fillStyle='#d5dcd8';fg.fillRect(x,y+2,w,6);fg.fillStyle=S.pull>l.limit?'#d0332a':'#2f9d6a';fg.fillRect(x,y+2,w*k,6);fg.fillStyle='#d0332a';fg.fillRect(x+w*l.limit/3-1,y-1,2,12)
}
if(live)build()
P3.teleport(2050,-820,170)
throwDown(live?1+Math.floor(Math.random()*1e6):1)
Object.assign(view,VIEWS.Room,{at:VIEWS.Room.at.slice(),min:350,max:7000})
if(live){page();list_();say('Press Clear the cables, or click a lead to have that one cleared first. You can also drag any lead about.');P3.start()}
const report=()=>({n:S.throws,time:Math.round(S.time),busy:S.busy,what:S.what,floor:Math.round(onFloor()),snags:S.snags,worst:Math.round(S.worst*100)/100,missed:S.missed,slips:S.slips,stuck:S.stuck,trapped:S.trapped?S.trapped.l.id:null,leads:leads.map(l=>l.id+':'+(tidy(l)?'ok':'NO')+'/'+Math.round(lying(l))+'/'+inHooks(l)).join(' ')})
return {S,job,halt,again,moveChair,report,get leads(){return leads},get R(){return R},route,windings,handle,under,lying,tidy,choose,tow,claw,hung,posts,CHAIR,fits,room_,view:VIEWS,cam:cam_,hand,_:{stanceFor,goal,lineTo,PICKS,LEANS,chances,stanceBoth}}
})()
