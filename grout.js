'use strict'
// Scrubbing the joints of a tiled bathroom floor: the room, the dirt in every joint, the brush, how hard this robot can press, and the
// routine over several nights. Loaded after play3d.js. x east, y north, z up, mm. Also runs in Node without a screen (module.exports).
// The dirt is removed only where the brush head really passes, by force times the length rubbed (an assumed law, see WORK below).
const GROUT=(()=>{
const {box,roundBox,tube,cylinder,ring,cushion,merge,moved,view,scene,bot,app,TICK,mix,wrap}=P3
const live=!!gl
const put=live?P3.put:(g,o={})=>({model:P3.ONE,visible:true,mesh:{},...o,paint(c){this.color=c}})
const refresh=live?P3.refresh:()=>{}
let seed=1
const rnd=()=>{seed=seed+0x6D2B79F5|0;let t=Math.imul(seed^seed>>>15,1|seed);t=t+Math.imul(t^t>>>7,61|t)^t;return ((t^t>>>14)>>>0)/4294967296}
const R=(a,b)=>a+(b-a)*rnd(),hyp=(a,b)=>Math.hypot(a[0]-b[0],a[1]-b[1])
function remove(list){for(const o of list){const k=scene.objects.indexOf(o);if(k>=0)scene.objects.splice(k,1);if(live){gl.deleteVertexArray(o.mesh.vao);for(const b of ['pb','nb','ub','ib'])if(o.mesh[b])gl.deleteBuffer(o.mesh[b])}}list.length=0}

// ---- numbers. Assumed ones are named on the page.
const RX=2100,RY=1700                                      // the room: x 0..RX, y -RY..0
const JOINT=5,CELL=10                                      // width of a joint; the dirt is counted for every 10 mm of it
const MASS=.7,LOAD=.1,G=9.81                               // kg: the robot, and the two tools with their soaked rests on its tray
const MU_FOOT=.4,MU_BRUSH=.5                               // friction: rubber foot on damp tile, brush on a joint
const SHARE=.6                                             // it presses with this share of what would lift a foot
const WORK=570                                             // N·mm for each mm of joint: how much rubbing the dirt stands (about 800 for the worst joint)
const TIP=130                                              // how fast the brush is rubbed, mm/s
const CLEAN=.05,DRY=20*60,NIGHT=3*3600,T0=23*3600          // counts as clean below this; drying time; length and start of a night's work, s
const need=m=>m<=CLEAN?0:WORK/.65*Math.log((.35+.65*m)/(.35+.65*CLEAN))   // N·mm per mm left to do
const rubbed=(m,dose)=>Math.max(0,((.35+.65*m)*Math.exp(-.65*dose/WORK)-.35)/.65)   // what is left of m after that much rubbing

// ---- the room. Boxes the robot must not touch: [x0,y0,x1,y1]; low is how high above the floor the thing starts.
const FIXED=[
 {name:'the shower',b:[1300,-800,RX,0]},{name:'the toilet',b:[640,-470,860,0]},
 {name:'the wall',b:[-200,0,RX+200,200]},{name:'the wall',b:[-200,-RY-200,RX+200,-RY]},{name:'the wall',b:[RX,-RY-200,RX+200,200]},{name:'the wall',b:[-200,-RY-200,0,200]}]
const things=[]                                            // left on the floor, different every time: a mat, a bin, scales, a stool
const solids=()=>[...FIXED,...things]
const inRect=(b,x,y,r=0)=>x>b[0]-r&&x<b[2]+r&&y>b[1]-r&&y<b[3]+r
const away=(b,x,y)=>Math.hypot(Math.max(b[0]-x,0,x-b[2]),Math.max(b[1]-y,0,y-b[3]))
const DOOR=[230,-1330,0]                                   // where it waits, by the door

// ---- the joints: straight lines cut into cells
const floor={pitch:300,off:[0,0],brick:false,cells:[],bins:new Map()}
let m=new Float32Array(0),loose=m,stain=m,wetTill=m,tries=m
const wet=new Set()
const total={dirt:0,len:0}
function layJoints(){
 const cells=floor.cells=[],P=floor.pitch,[ox,oy]=floor.off;let line=0
 const run=(vertical,fix,a,b)=>{line++;for(let s=Math.ceil(a/CELL)*CELL,k=0;s+CELL<=b;s+=CELL,k++){const x=vertical?fix:s+CELL/2,y=vertical?s+CELL/2:fix;if(FIXED.slice(0,2).some(f=>inRect(f.b,x,y,4)))continue;cells.push({x,y,v:vertical,line,k,n:cells.length})}}
 for(let y=-RY+oy;y<-8;y+=P)if(y>-RY+8)run(false,y,4,RX-4)
 let row=0;for(let y=-RY+oy-P;y<0;y+=P,row++){const a=Math.max(-RY+4,y+JOINT/2),b=Math.min(-4,y+P-JOINT/2);if(b-a<CELL)continue;for(let x=ox-P+(floor.brick&&row%2?P/2:0);x<RX-8;x+=P)if(x>8)run(true,x,a,b)}
 floor.bins=new Map();for(const c of cells){const k=Math.floor(c.x/100)+','+Math.floor(c.y/100);if(!floor.bins.has(k))floor.bins.set(k,[]);floor.bins.get(k).push(c)}
 const n=cells.length;m=new Float32Array(n);loose=new Float32Array(n);stain=new Float32Array(n);wetTill=new Float32Array(n);tries=new Float32Array(n);wet.clear()
}
const around=(x,y,r)=>{const out=[];for(let a=Math.floor((x-r)/100);a<=Math.floor((x+r)/100);a++)for(let b=Math.floor((y-r)/100);b<=Math.floor((y+r)/100);b++){const l=floor.bins.get(a+','+b);if(l)for(const c of l)out.push(c)}return out}
/** Soap and hair by the shower, dust and worse round the toilet, shoes by the door, and patches nobody can explain. */
function addDirt(){
 const spots=Array.from({length:3+Math.floor(R(0,4))},()=>[R(100,RX-100),R(-RY+100,-100),R(90,260),R(.25,.7)]),ks=R(.6,.95),kt=R(.45,.85),kd=R(.15,.4),w=[R(0,9),R(0,9),R(0,9)]
 for(const c of floor.cells){
  const noise=.5+.25*Math.sin(c.x*.021+w[0]+2*Math.sin(c.y*.013+w[1]))+.25*Math.sin(c.y*.027+w[2]+c.x*.008)
  let v=.07+ks*Math.exp(-away(FIXED[0].b,c.x,c.y)/230)+kt*Math.exp(-away(FIXED[1].b,c.x,c.y)/140)+kd*Math.exp(-hyp([c.x,c.y],[0,-1250])/380)
  for(const s of spots)v+=s[3]*Math.exp(-((hyp([c.x,c.y],s)/s[2])**2))
  m[c.n]=clamp(v*(.45+.75*noise)*R(.8,1.15),0,1);stain[c.n]=m[c.n]>.3?.1+.35*rnd()**3:.05*rnd()
 }
 total.dirt=m.reduce((s,v)=>s+v,0);total.len=floor.cells.length*CELL
}
const KINDS={mat:{name:'the bath mat',w:[560,400],h:12},bin:{name:'the bin',w:[190,190],h:260},scales:{name:'the scales',w:[290,290],h:45},stool:{name:'the stool',w:[330,330],h:400}}
/** Something left on the floor. It covers the joints under it. Weighs too much for this robot, so it works round it. */
function leave(kind){
 const K=KINDS[kind];for(let n=0;n<200;n++){
  const t=rnd()<.5,w=t?[K.w[1],K.w[0]]:K.w,near=kind==='mat'?[R(1050,1500),R(-1150,-1050)]:kind==='bin'?[R(120,560),R(-160,-110)]:[R(0,RX),R(-RY,0)],c=near,b=[c[0]-w[0]/2,c[1]-w[1]/2,c[0]+w[0]/2,c[1]+w[1]/2]
  if(b[0]<5||b[2]>RX-5||b[1]<-RY+5||b[3]>-5||hyp(c,DOOR)<430||solids().some(s=>b[0]<s.b[2]+12&&b[2]>s.b[0]-12&&b[1]<s.b[3]+12&&b[3]>s.b[1]-12))continue
  things.push({kind,name:K.name,b,h:K.h,t});return true}
 return false
}
const covered=c=>things.some(t=>inRect(t.b,c.x,c.y,3))
const dirty=c=>m[c.n]>CLEAN
const report=()=>{let d=0,len=0,bad=0,far=0,cov=0,st=0;for(const c of floor.cells){d+=m[c.n]+loose[c.n];if(dirty(c)){bad++;if(covered(c))cov++;else if(state.what==='Done'||tries[c.n]>2||!state.can[c.n])far++}else if(stain[c.n]>.3)st++;if(!dirty(c))len++}return {gone:1-d/total.dirt,clean:len*CELL,left:bad*CELL,covered:cov*CELL,far:far*CELL,stained:st*CELL}}

// ---- how hard can it press? The robot stands on three feet; the push of the brush on the floor comes back up through the claw.
/** Loads on three feet (world points) that carry a force `up` acting at p. */
function loads(A,p,up){const [a,b,c]=A,det=(b[0]-a[0])*(c[1]-a[1])-(c[0]-a[0])*(b[1]-a[1]),x=p[0]-a[0],y=p[1]-a[1],nb=(x*(c[1]-a[1])-(c[0]-a[0])*y)/det,nc=((b[0]-a[0])*y-x*(b[1]-a[1]))/det;return [up*(1-nb-nc),up*nb,up*nc]}
/** The largest press at p before a foot comes off the floor or the feet slide, rubbing along direction u. foot: which one goes first. */
function press(feet,com,p,u){
 const W=(MASS+LOAD)*G,n0=loads(feet,com,W),n1=loads(feet,p,1);let lift=1e9,foot=-1
 n0.forEach((v,k)=>{if(n1[k]>1e-6&&v/n1[k]<lift){lift=v/n1[k];foot=k}})
 // sliding: the drag of the brush pushes and twists the robot; each foot takes its share, the feet must hold it with what weight is left on them
 const mid=[0,1].map(k=>(feet[0][k]+feet[1][k]+feet[2][k])/3),J=feet.reduce((s,f)=>s+hyp(f,mid)**2,0)
 const holds=F=>{const T=MU_BRUSH*F*((p[0]-mid[0])*u[1]-(p[1]-mid[1])*u[0]);let need=0,have=0;feet.forEach((f,k)=>{const tx=MU_BRUSH*F*u[0]/3-T*(f[1]-mid[1])/J,ty=MU_BRUSH*F*u[1]/3+T*(f[0]-mid[0])/J;need+=Math.hypot(tx,ty);have+=MU_FOOT*Math.max(0,n0[k]-F*n1[k])});return need<=have}
 let slip=0;while(slip<lift&&holds(slip+.05))slip+=.05
 return {lift,slip,foot,max:Math.min(lift,slip),n:F=>n0.map((v,k)=>v-F*n1[k])}
}

// ---- the arm: the left front leg with a tool in its claw. The tool's tip is 40 mm past the claw.
const WP=[110,0,5],PMIN=-128,PMAX=-42
const REST={brush:[25,108,-78,15],sponge:[55,104,-84,15]},UP={brush:[25,96,-66,15],sponge:[55,92,-72,15]}
const openQ=q=>[q[0],q[1],q[2],24]
const pitch=q=>q[1]-q[2]
/** Joint angles that put the tool's tip at p in the body's frame. */
function ik(p,near){
 let best=null
 for(const b of [-1,1]){const q=solve(0,p,WP,b,15);if(q&&allowed(0,q)&&pitch(q)>PMIN&&pitch(q)<PMAX){const s=near?Math.max(...q.map((v,k)=>Math.abs(v-near[k]))):Math.abs(pitch(q)+80);if(!best||s<best.s)best={q,s}}}
 return best&&best.q
}
const home4=legs.map((_,i)=>home(i))
const margin=(pts,c)=>{const g=[0,1].map(k=>pts.reduce((s,p)=>s+p[k],0)/pts.length),o=pts.slice().sort((p,q)=>Math.atan2(p[1]-g[1],p[0]-g[0])-Math.atan2(q[1]-g[1],q[0]-g[0]));let d=1e9;o.forEach((p,n)=>{const q=o[(n+1)%o.length],l=hyp(p,q);d=Math.min(d,((q[0]-p[0])*(c[1]-p[1])-(q[1]-p[1])*(c[0]-p[0]))/l)});return d}
/** Can the three standing legs hold the body shifted by L? feet in the frame of the unshifted body. */
const holdsLean=(feet,L)=>margin([feet[1],feet[2],feet[3]],L)>=13&&[1,2,3].every(i=>allowed(i,place(i,[feet[i][0]-L[0],feet[i][1]-L[1],-set.height])))
const LEANS=[[-30,0],[0,-30],[-22,-40]].filter(L=>holdsLean(home4,L))
// where the tip can be on the floor, in the body's frame, every 10 mm
const MX=-20,MY=-90,MW=32,MH=34,mask=new Uint8Array(MW*MH)
for(let a=0;a<MW;a++)for(let b=0;b<MH;b++)if(ik([MX+a*10,MY+b*10,-set.height]))mask[a*MH+b]=1
const canTouch=(x,y)=>{const a=Math.round((x-MX)/10),b=Math.round((y-MY)/10);return a>=0&&b>=0&&a<MW&&b<MH&&mask[a*MH+b]===1}
const hipAt=(pose,L)=>toWorld(pose,[79+L[0],63.8+L[1]])
/** Is there room for the claw above a cell? It is about 40 mm wide. */
function roomFor(c,hip){
 const u=P3.norm([c.x-hip[0],c.y-hip[1],0]),pts=[[8,0],[-14,20],[-14,-20],[-60,21],[-60,-21]].map(([a,b])=>[c.x+u[0]*a-u[1]*b,c.y+u[1]*a+u[0]*b])
 return !solids().some(s=>pts.some(p=>inRect(s.b,p[0],p[1],2)))
}

// ---- places to stand
const BODY=[152,-144,130]                                  // front, rear, side of the standing robot
function fits(pose,b){                                      // the robot's outline against a box: tried along both pairs of axes
 const c=Math.cos(pose[2]*D),s=Math.sin(pose[2]*D),h=[(BODY[0]-BODY[1])/2+5,BODY[2]+5],o=(BODY[0]+BODY[1])/2,x=pose[0]+c*o,y=pose[1]+s*o,d=[(b[0]+b[2])/2-x,(b[1]+b[3])/2-y],e=[(b[2]-b[0])/2,(b[3]-b[1])/2],C_=Math.abs(c),S_=Math.abs(s)
 return Math.abs(d[0])>e[0]+h[0]*C_+h[1]*S_||Math.abs(d[1])>e[1]+h[0]*S_+h[1]*C_||Math.abs(d[0]*c+d[1]*s)>h[0]+e[0]*C_+e[1]*S_||Math.abs(-d[0]*s+d[1]*c)>h[1]+e[0]*S_+e[1]*C_
}
const free=(x,y,r=186)=>solids().every(s=>away(s.b,x,y)>r&&!inRect(s.b,x,y))
let places=[]
/** Every spot and heading it could work from, with the joints it would reach there. Worked out once a night, when the floor's things are known. */
function survey(){
 places=[];state.can=new Uint8Array(floor.cells.length);const S=solids()
 for(let x=140;x<RX-130;x+=36)for(let y=-RY+140;y<-130;y+=36){
  if(!S.every(s=>away(s.b,x,y)>128))continue
  const cells=around(x,y,275).filter(c=>dirty(c)&&!covered(c)&&hyp([c.x,c.y],[x,y])<285);if(!cells.length)continue
  for(let a=0;a<360;a+=45){
   const pose=[x,y,a];if(!S.every(s=>fits(pose,s.b)))continue
   let hub=null;for(let b=0;b<=120&&!hub;b+=15){const h=[x-Math.cos(a*D)*b,y-Math.sin(a*D)*b];if(free(...h))hub=h};if(!hub)continue
   const got=[];for(const c of cells){const p=toBody(pose,[c.x,c.y]);if(LEANS.some(L=>canTouch(p[0]-L[0],p[1]-L[1])&&roomFor(c,hipAt(pose,L)))){got.push(c.n);state.can[c.n]=1}}
   if(got.length)places.push({pose,hub,got})
  }
 }
}
/** The next place: much dirt within reach, not far, and not standing in what is still wet. */
function choose(){
 const here=sim.pose;let best=null
 for(const p of places){
  let g=0,n=0;for(const k of p.got)if(m[k]>CLEAN&&tries[k]<3){n++;g+=.35+m[k]}
  if(n<3)continue                                          // a last centimetre here and there is left
  let s=g-hyp(p.pose,here)/60-Math.abs(wrap(p.pose[2]-here[2]))/45
  if(state.first)s=g>1?20-hyp(p.pose,state.first)/20+g*.3:-99
  if(!best||s>best.s){if(wet.size&&!dryFeet(p.pose))continue;best={s,p,n}}
 }
 return best&&best.p
}

// ---- wet joints: it does not step on them
const FOOT=17                                              // a foot's middle stays this far from the middle of a wet joint
const dry=(x,y)=>{for(const k of wet){const c=floor.cells[k];if(Math.abs(c.x-x)<(c.v?FOOT:FOOT+3)&&Math.abs(c.y-y)<(c.v?FOOT+3:FOOT))return false}return true}
const RINGS=[[0,0]];for(const r of [9,18,27,36])for(let k=0;k<8;k++)RINGS.push([r*Math.cos(k*Math.PI/4),r*Math.sin(k*Math.PI/4)])
/** The dry spot nearest to where a foot would like to go, that the leg can reach from pose b. */
function dryFoot(i,w,b){
 if(dry(w[0],w[1]))return w
 for(const [x,y] of RINGS){const q=[w[0]+x,w[1]+y];if(dry(...q)&&allowed(i,place(i,[...toBody(b,q),-set.height]))&&!solids().some(s=>inRect(s.b,...q,14)))return q}
 return null
}
const dryFeet=pose=>home4.every((h,i)=>dryFoot(i,toWorld(pose,h),pose))
const nearWet=(a,b)=>{for(const k of wet){const c=floor.cells[k],dx=b[0]-a[0],dy=b[1]-a[1],t=clamp(((c.x-a[0])*dx+(c.y-a[1])*dy)/(dx*dx+dy*dy||1),0,1);if(Math.hypot(a[0]+dx*t-c.x,a[1]+dy*t-c.y)<230)return true}return false}

// ---- getting about: a grid for the way, the quick walk on dry floor, one careful foot at a time near wet joints
const GS=30,GW=Math.ceil(RX/GS)+1,GH=Math.ceil(RY/GS)+1
let open=new Uint8Array(GW*GH)
const gx=k=>[Math.floor(k/GH)*GS,-(k%GH)*GS],gk=(x,y)=>clamp(Math.round(x/GS),0,GW-1)*GH+clamp(Math.round(-y/GS),0,GH-1)
const mapWays=()=>{for(let k=0;k<GW*GH;k++)open[k]=free(...gx(k))?1:0}
const clearLine=(a,b)=>{const n=Math.ceil(hyp(a,b)/20);for(let k=1;k<n;k++)if(!free(a[0]+(b[0]-a[0])*k/n,a[1]+(b[1]-a[1])*k/n,180))return false;return true}
function way(from,to){
 if(clearLine(from,to))return [to]
 const near=p=>{let b=-1,d=1e9;for(let k=0;k<open.length;k++)if(open[k]){const e=hyp(gx(k),p);if(e<d){d=e;b=k}}return b},s=near(from),e=near(to),dist=new Float32Array(GW*GH).fill(1e9),prev=new Int32Array(GW*GH).fill(-1),heap=[[0,s]];dist[s]=0
 while(heap.length){
  let b=0;for(let k=1;k<heap.length;k++)if(heap[k][0]<heap[b][0])b=k
  const [d,k]=heap[b];heap[b]=heap[heap.length-1];heap.pop();if(k===e)break;if(d>dist[k]+hyp(gx(k),gx(e))+.01)continue
  for(const a of [-1,0,1])for(const c of [-1,0,1]){if(!a&&!c)continue;const i=Math.floor(k/GH)+a,j=k%GH+c;if(i<0||j<0||i>=GW||j>=GH)continue;const q=i*GH+j;if(!open[q])continue;const nd=dist[k]+GS*Math.hypot(a,c);if(nd<dist[q]-.01){dist[q]=nd;prev[q]=k;heap.push([nd+hyp(gx(q),gx(e)),q])}}
 }
 if(dist[e]>1e8)return null
 const pts=[to];for(let k=e;k>=0;k=prev[k])pts.push(gx(k));pts.reverse()
 const out=[];let c=from;for(let k=0;k<pts.length;){let j=pts.length-1;while(j>k&&!clearLine(c,pts[j]))j--;out.push(pts[j]);c=pts[j];k=j+1}
 return out
}
const ORDER=[3,1,2,0]
/** One careful foot at a time: the body creeps on, every foot is put down only where it is dry. */
function* creep(to){
 sim.order=[0,0,0];while(!P3.still())yield
 let settle=0,n=0
 for(;n<900;n++){
  const i=ORDER[n%4],a=sim.pose.slice(),d=hyp(to,a),da=wrap(to[2]-a[2]),k=Math.min(1,20/Math.max(d,.01),8/Math.max(Math.abs(da),.01)),end=d<.5&&Math.abs(da)<.3,b=end?a:[a[0]+(to[0]-a[0])*k,a[1]+(to[1]-a[1])*k,a[2]+da*k]
  const on=t=>{const u=end?0:Math.min(1/Math.max(k,1e-6),t);return [a[0]+(b[0]-a[0])*u,a[1]+(b[1]-a[1])*u,a[2]+(b[2]-a[2])*u]},aim=on(2.6)
  let w=dryFoot(i,toWorld(aim,home(i)),b)||dryFoot(i,toWorld(b,home(i)),b);if(end){if(++settle>4)break}
  if(!w){state.wetSteps++;w=toWorld(b,home(i))}
  if(end&&hyp(w,sim.feet[i])<4)continue
  const mid=on(.5),L0=(sim.leanAim||sim.lean).slice(),L1=P3.leanFor(i,sim.feet.map(f=>toBody(mid,f))),T1=Math.max(.09,hyp(L0,L1)/200),T2=.17,f0=sim.feet[i].slice()
  for(let t=0;t<T1+T2;t+=TICK){
   const u=Math.min(1,(t+TICK)/(T1+T2));sim.pose=[a[0]+(b[0]-a[0])*u,a[1]+(b[1]-a[1])*u,a[2]+(b[2]-a[2])*u]
   const l=Math.min(1,t/T1);sim.leanAim=mix(L0,L1,l*l*(3-2*l))
   if(t>T1){const s=Math.min(1,(t-T1+TICK)/T2),e=ease(s);sim.feet[i]=[f0[0]+(w[0]-f0[0])*e,f0[1]+(w[1]-f0[1])*e,set.step*arc(s)]}
   yield
  }
  sim.feet[i]=[w[0],w[1],0];state.steps++
  if(!dry(w[0],w[1]))state.wetFeet++
 }
 sim.pose[2]=wrap(sim.pose[2]);yield* P3.lean(null)
}
/** Go to a pose. False if there is no way. */
function* go(to,hub){
 const pts=way(sim.pose,hub||to);if(!pts)return false
 if(state.skip){                                           // not watched: put it there, count the time it would have taken
  let l=0,a=sim.pose;for(const p of [...pts,to]){l+=hyp(a,p);a=p};state.clock+=3+l/50+Math.abs(wrap(to[2]-sim.pose[2]))/40;yield
  sim.pose=to.slice();sim.v=[0,0,0];sim.air=[false,false,false,false];sim.moving=false;sim.lean=[0,0];sim.leanAim=null;bot.z=0
  sim.feet=legs.map((_,i)=>[...(dryFoot(i,toWorld(to,home(i)),to)||toWorld(to,home(i))),0]);sim.from=sim.feet.map(f=>f.slice());for(const f of sim.feet)if(!dry(f[0],f[1]))state.wetFeet++
  return true
 }
 for(const [k,p] of pts.entries()){
  const last=k===pts.length-1,h=last?to[2]:Math.atan2(p[1]-sim.pose[1],p[0]-sim.pose[0])/D,far=hyp(p,sim.pose)>260,face=far||!last?(Math.abs(wrap(h-sim.pose[2]))>100&&!far?sim.pose[2]:h):to[2]
  if(nearWet(sim.pose,p)){if(far&&Math.abs(wrap(face-sim.pose[2]))>25)yield* creep([sim.pose[0],sim.pose[1],face]);yield* creep([p[0],p[1],last&&!far?to[2]:face])}
  else yield* P3.walk([p[0],p[1],face],85,last?6:22,last?5:12)
 }
 yield* nearWet(sim.pose,to)||hyp(to,sim.pose)<40&&Math.abs(wrap(to[2]-sim.pose[2]))<8?creep(to):P3.walk(to,60,3,1.5)
 return true
}

// ---- the tools on the tray and in the claw
const tool={held:null,parts:{brush:[],sponge:[]},grime:0}
/** Is the arm with its tool clear of the robot's own body and tray, and above the floor? */
const OWN=[[[-69,-77,0],[67,77,56]],[[-60,-54,40],[60,54,60]],[[54,-13,41],[71,13,65]]]
function armClear(q,low=2){
 if(!allowed(0,q))return false;if(!tool.held)return true;const f=frames(0,q)[2]
 for(const x of [72,84,97,110]){const p=at(f,[x,0,5]),r=x>95?6:4;if(p[2]<-sim.h+(x>95?low:6))return false;for(const [lo,hi] of OWN)if(p[0]>lo[0]-r&&p[0]<hi[0]+r&&p[1]>lo[1]-r&&p[1]<hi[1]+r&&p[2]>lo[2]-r&&p[2]<hi[2]+r)return false}
 return true
}
const clearArm=(a,b,low)=>{const n=Math.ceil(Math.max(...a.map((v,k)=>Math.abs(b[k]-v)))/5)||1;for(let k=1;k<n;k++)if(!armClear(mix(a,b,k/n),low))return false;return true}
function route(a,b,low=2){
 if(clearArm(a,b,low))return [b]
 const c=b[3],vias=[[a[0],b[1],b[2],c],[b[0],a[1],a[2],c],[a[0],80,-20,c],[b[0],80,-20,c],[a[0],96,-60,c],[b[0],96,-60,c],[45,60,0,c],[a[0],100,-40,c],[b[0],100,-40,c],[a[0],60,0,c],[b[0],60,0,c],[a[0],50,-30,c],[b[0],50,-30,c],[60,40,20,c]].filter(v=>armClear(v,low))
 for(const v of vias)if(clearArm(a,v,low)&&clearArm(v,b,low))return [v,b]
 for(const v of vias)if(clearArm(a,v,low))for(const w of vias)if(w!==v&&clearArm(v,w,low)&&clearArm(w,b,low))return [v,w,b]
 return null
}
const armTo=function*(q,rate){if(!state.skip){yield* P3.arm(q,rate);return}state.clock+=Math.max(.12,...sim.arm.q.map((v,k)=>Math.abs(q[k]-v)/(k===3?260:rate)));sim.arm={...sim.arm,q:q.slice()}}
function* swing(q,rate=230,low=2){if(state.skip){yield* armTo(q,rate);return}const w=route(sim.arm.q,q,low);if(!w){state.forced++;yield* P3.armVia(q,rate);return}for(const v of w)yield* armTo(v,rate)}
function* take(name){if(tool.held===name)return;yield* swing(openQ(UP[name]),230,-99);yield* armTo(openQ(REST[name]),150);yield* armTo(REST[name],150);tool.held=name;yield* armTo(UP[name],170)}
function* stow(){if(!tool.held)return;const n=tool.held;yield* swing(UP[n]);yield* armTo(REST[n],150);yield* armTo(openQ(REST[n]),150);tool.held=null;yield* armTo(openQ(UP[n]),200)}
/** Shift the body over the three feet it stands on. */
function* leanTo(L){if(state.skip){state.clock+=.12+hyp(sim.leanAim||[0,0],L)/70;sim.leanAim=L.slice();sim.lean=L.slice();return}const a=(sim.leanAim||[0,0]).slice(),T=Math.max(.1,hyp(a,L)/70);for(let t=0;t<T;t+=TICK){const u=t/T;sim.leanAim=mix(a,L,u*u*(3-2*u));yield}sim.leanAim=L.slice();yield* P3.wait(.12)}
/** Left front foot back on the floor, on a dry spot. */
function* plant(){
 if(!sim.arm)return
 yield* stow();yield* leanTo(P3.leanFor(0,sim.feet.map(f=>toBody(sim.pose,f))))
 const b=bodyPose(),w=dryFoot(0,toWorld(sim.pose,home(0)),b)||toWorld(sim.pose,home(0)),q=place(0,[...toBody(b,w),-sim.h])
 if(allowed(0,q)){sim.feet[0]=[w[0],w[1],0];if(!dry(...w))state.wetFeet++;yield* swing(q,170,-99)}else yield* (state.skip?armTo(sim.arm.from,140):P3.armVia(sim.arm.from,140))
 sim.arm=null;if(state.skip){sim.leanAim=null;sim.lean=[0,0];state.clock+=.6;yield}else yield* P3.lean(null)
}

// ---- the work at one place
const state={run:false,time:0,clock:0,night:0,nights:[],what:'Waiting',stage:-1,said:'',lapse:true,first:null,can:new Uint8Array(0),steps:0,wetSteps:0,wetFeet:0,forced:0,stands:0,force:0,limit:0,limitWhy:'',passes:0,tip:null,skip:false,each:1,push:false}
const say=t=>{if(state.said!==t){state.said=t;const e=live&&$('#task');if(e)e.textContent=t}}
const standFeet=()=>[1,2,3].map(i=>sim.feet[i])
const bodyMid=()=>toWorld(bodyPose(),[0,0])
/** Runs of neighbouring cells within reach from where the body is now. keep(c): which cells are wanted. */
function runsHere(keep){
 const b=bodyPose(),hip=at(P3.robotBase(),[79,63.8,0]),wanted=around(b[0],b[1],290).filter(c=>!covered(c)).map(c=>{const p=toBody(b,[c.x,c.y]);return {c,p}}).filter(o=>canTouch(...o.p)).sort((p,q)=>p.c.line-q.c.line||p.c.k-q.c.k),runs=[];let r=null
 for(const o of wanted){
  const q=ik([...o.p,-sim.h],r&&r.c[r.c.length-1].line===o.c.line&&r.c[r.c.length-1].k===o.c.k-1?r.q[r.q.length-1]:null),ok=q&&armClear(q,-9)&&roomFor(o.c,hip)
  if(ok&&r&&r.c[r.c.length-1].line===o.c.line&&r.c[r.c.length-1].k===o.c.k-1&&Math.max(...q.map((v,k)=>Math.abs(v-r.q[r.q.length-1][k])))<20){r.c.push(o.c);r.q.push(q)}
  else{r=ok?{c:[o.c],q:[q]}:null;if(r)runs.push(r)}
 }
 const out=[];for(const r of runs){let a=r.c.findIndex(keep),b=r.c.length-1;if(a<0)continue;while(!keep(r.c[b]))b--;a=Math.max(0,a-1);b=Math.min(r.c.length-1,b+1);out.push({c:r.c.slice(a,b+1),q:r.q.slice(a,b+1)})}
 return out
}
const above=q=>{const p=at(frames(0,q)[2],WP);return ik([p[0],p[1],p[2]+22],q)||ik([p[0],p[1],p[2]+12],q)}
function* glide(qs,speed){if(state.skip){state.clock+=(qs.length-1)*CELL/speed;sim.arm={...sim.arm,q:qs[qs.length-1].slice()};return}for(let k=1;k<qs.length;k++){const a=sim.arm.q,b=qs[k],T=CELL/speed;for(let t=0;t<T;t+=TICK){sim.arm={...sim.arm,q:mix(a,b,Math.min(1,t/T))};yield}sim.arm={...sim.arm,q:b.slice()}}}
function* down(q){const u=above(q);if(u){yield* swing(u);yield* armTo(q,120)}else yield* swing(q,230,-99)}
function* off(){state.force=0;const u=above(sim.arm.q);if(u)yield* armTo(u,150)}
/** Rub one run of cells to and fro until it is clean or no longer gets cleaner. In time-lapse one stroke drawn stands for many. */
function* scrub(run){
 const u=run.c[0].v?[0,1]:[1,0],feet=standFeet(),com=bodyMid(),ends=[run.c[0],run.c[run.c.length-1]].flatMap(c=>[press(feet,com,[c.x,c.y],u),press(feet,com,[c.x,c.y],[-u[0],-u[1]])]),w=ends.reduce((a,b)=>b.max<a.max?b:a),F=SHARE*w.max
 state.limit=w.max;state.limitWhy=w.lift<=w.slip?'a foot lifts':'its feet slide'
 yield* down(run.q[0]);state.force=F
 let a=0,b=run.c.length-1,count=0;const one=(b-a)*CELL/TIP+.1,most=Math.max(...run.c.map(c=>need(m[c.n])))/F,N=state.lapse?Math.max(1,Math.ceil(most/(state.skip?1:4))):1
 for(;count<1600;count+=N){
  if(!run.c.some(dirty))break
  while(a<b-2&&!run.c.slice(a,a+2).some(dirty))a++;while(b>a+2&&!run.c.slice(b-1,b+1).some(dirty))b--   // what is clean already is left out of the stroke
  const qs=run.q.slice(a,b+1),i=sim.arm.q,near=Math.max(...i.map((v,k)=>Math.abs(v-qs[0][k])))<=Math.max(...i.map((v,k)=>Math.abs(v-qs[qs.length-1][k])))
  if(!near)qs.reverse()
  yield* armTo(qs[0],120);state.each=N
  const cs=run.c.slice(a,b+1);yield* glide(qs,TIP);state.clock+=(N-1)*((b-a)*CELL/TIP+.1);state.passes+=N
  for(const c of cs){const was=m[c.n],now=rubbed(was,F*N);m[c.n]=now;loose[c.n]=Math.min(1,loose[c.n]+was-now);soak(c)}
  shown.dirty=true
 }
 state.each=1;for(const c of run.c)if(dirty(c))tries[c.n]++
 yield* off()
}
const soak=c=>{wetTill[c.n]=state.clock+DRY;wet.add(c.n)}
function* wipe(run){
 yield* down(run.q[0])
 yield* glide(run.q,110)
 for(const c of run.c){tool.grime+=loose[c.n];loose[c.n]*=.04;soak(c)}
 shown.dirty=true;yield* off();yield
}
function* workHere(){
 state.stands++;if(state.skip){sim.leanAim=P3.leanFor(0,sim.feet.map(f=>toBody(sim.pose,f)));sim.lean=sim.leanAim.slice();const q=place(0,[...toBody(bodyPose(),sim.feet[0]),-sim.h]);sim.arm={leg:0,q:q||stand[0].slice(),from:q||stand[0].slice()};state.clock+=.8;yield}else yield* P3.freeLeg(0)
 const feet=sim.feet.map(f=>toBody(sim.pose,f)),safe=P3.leanFor(0,feet),leans=LEANS.map(L=>{for(let t=0;t<=.8;t+=.2){const l=mix(L,safe,t);if(holdsLean(feet,l))return l}return null}).filter(Boolean),used=[]
 state.what='Taking the brush';yield* take('brush')
 for(const L of leans){
  if(state.clock>NIGHT)break
  yield* leanTo(L);const list=runsHere(c=>dirty(c)&&tries[c.n]<3).filter(r=>r.c.length>1);if(!list.length)continue
  used.push(L);state.what='Scrubbing'
  for(const r of list)if(r.c.some(dirty)){stage(2);say('Scrubbing '+r.c.length+' cm of joint'+(state.lapse?', in time-lapse':'')+'. It presses with about '+(SHARE*100)+' % of what would make '+(state.limitWhy||'a foot lift').replace('lifts','lift').replace('slide','slide')+'.');yield* scrub(r)}
 }
 if(used.length){
  state.what='Taking the sponge';stage(3);say('Wiping up the loosened dirt with a damp sponge.');yield* stow();yield* take('sponge');state.what='Wiping'
  for(const L of used.reverse()){yield* leanTo(L);for(const r of runsHere(c=>loose[c.n]>.004))yield* wipe(r)}
 }
 yield* plant();return used.length
}
const STEPS=['Look round: which joints are dirty, and what stands on the floor','Go to the dirtiest joints near by, stepping over wet ones','Scrub to and fro with the small brush','Wipe up the loosened dirt with a damp sponge','Stop after three hours, wait by the door until the floor is dry','Next night: go on with what is left']
const stage=n=>{if(state.stage===n)return;state.stage=n;if(live)document.querySelectorAll('#steps li').forEach((li,k)=>{li.className=k===n?'now':''})}
const metres=v=>(v/1000).toFixed(1)+' m'
/** What still keeps the job from being finished, in words. */
function rest(){const r=report(),w=[];if(r.covered>=50)w.push(metres(r.covered)+' under '+things.filter(t=>floor.cells.some(c=>dirty(c)&&inRect(t.b,c.x,c.y,3))).map(t=>t.name).join(' and '));if(r.far>=50&&state.what==='Done')w.push(metres(r.far)+' in corners and odd bits it cannot get its claw to');return w}
function* job(){
 state.run=true;yield* recover()
 for(;;){
  if(state.clock>=NIGHT||state.night===0){if(state.night)yield* morning();state.night++;state.clock=0;state.before=report();state.t0=state.passes;wet.clear()}
  stage(0);state.what='Looking round';say('Night '+state.night+'. Looking for dirty joints.');survey();mapWays();state.nav=true;yield* P3.wait(state.skip?0:.8)
  let done=false
  while(state.clock<NIGHT){
   const p=choose();if(!p){done=true;break}
   state.first=null;stage(1);state.what='Walking';say(wet.size?'On to the next joints. It puts its feet only where the floor is dry.':'Walking to the dirtiest joints near by.')
   if(!(yield* go(p.pose,p.hub))){for(const k of p.got)tries[k]++;continue}
   if(!(yield* workHere()))for(const k of p.got)tries[k]++
  }
  yield* log();stage(4);state.what='Walking';say('Off the floor and to the door, so that the joints can dry.');yield* go(DOOR)
  if(done&&!(floor.cells.some(c=>dirty(c)&&covered(c))&&state.night<7&&state.nights[state.nights.length-1].len>60))break
  state.clock=NIGHT
 }
 finish_()
}
function* log(){const r=report();state.nights.push({n:state.night,len:r.clean-state.before.clean,h:Math.min(state.clock,NIGHT+900)/3600,gone:r.gone});showLog()}
/** The day between: somebody uses the room, things on the floor end up somewhere else. */
function* morning(){
 stage(5);state.what='Drying';const w=rest();say('Morning after night '+state.night+'. The floor is dry.'+(w.length?' Not done: '+w.join(', ')+'.':'')+' During the day the things on the floor are moved.')
 yield* P3.wait(state.skip?.1:3);const kinds=things.map(t=>t.kind);things.length=0;for(const k of kinds)if(k!=='mat'||rnd()<.4)leave(k);tries.fill(0);showThings()
 if(!free(sim.pose[0],sim.pose[1],150)){sim.pose=[...DOOR]}
}
function finish_(){
 state.run=false;state.what='Done';stage(-1);const r=report(),w=rest()
 say('Done after '+state.nights.length+' night'+(state.nights.length>1?'s':'')+': '+Math.round(r.gone*100)+' % of the dirt is out of the joints.'+(w.length?' Left: '+w.join(', ')+'.':'')+(r.stained>50?' '+metres(r.stained)+' stays darker: stained right through, brushing does not help.':''))
}
/** From wherever a routine was stopped: tool away, four feet down. */
function* recover(){sim.order=[0,0,0];while(!P3.still())yield;state.force=0;state.tip=null;state.each=1;if(sim.arm)yield* plant();else if(sim.leanAim){sim.feet.forEach(f=>{f[2]=0});yield* P3.lean(null)}sim.feet.forEach(f=>{f[2]=0})}
function* halt(){state.what='Stopping';yield* recover();state.run=false;state.skip=false;stage(-1);state.what='Stopped';say('Stopped. The tools are back on the tray and all four feet are down. Press Scrub the joints to go on.')}
/** Show what happens when it presses harder than its weight allows. */
function* tooHard(){
 state.run=true;yield* recover();state.what='Pressing test';say('Finding a joint to press on.')
 let best=null
 for(let n=0;n<16&&!best;n++){if(runsNear(sim.pose))best=sim.pose;else{const a=n*45*D,p=[sim.pose[0]+60*(1+n/8|0)*Math.cos(a),sim.pose[1]+60*(1+n/8|0)*Math.sin(a),sim.pose[2]];if(free(p[0],p[1])&&runsNear(p))best=p}}
 if(!best){const c=floor.cells.filter(c=>free(c.x-170,c.y-60)).sort((a,b)=>hyp([a.x,a.y],sim.pose)-hyp([b.x,b.y],sim.pose))[0];best=[c.x-170,c.y-60,0]}
 mapWays();yield* go(best);yield* P3.freeLeg(0);yield* take('brush');yield* leanTo(mix(LEANS[0],P3.leanFor(0,sim.feet.map(f=>toBody(sim.pose,f))),.4))
 const r=runsHere(()=>true).sort((a,b)=>b.c.length-a.c.length)[0]
 if(r){
  const k=r.c.length>>1,c=r.c[k],u=c.v?[0,1]:[1,0],feet=standFeet(),com=bodyMid(),P=press(feet,com,[c.x,c.y],u),name=['right front','left rear','right rear'][P.foot];yield* down(r.q[k])
  state.limit=P.max;state.limitWhy=P.lift<=P.slip?'a foot lifts':'its feet slide'
  for(let F=0;F<P.lift;F+=TICK*.55){state.force=F;say('Pressing harder: '+F.toFixed(1)+' N. The '+name+' foot now carries '+P.n(F)[P.foot].toFixed(1)+' N.');yield}
  const [A,B]=[0,1,2].filter(j=>j!==P.foot).map(j=>feet[j]);say('At '+P.lift.toFixed(1)+' N the '+name+' foot comes off the floor. The robot is too light to press harder. That is about the weight of '+Math.round(P.lift/G*100)*10+' g.')
  for(let t=0;t<3.2;t+=TICK){state.tip={A,B,off:feet[P.foot],a:3.4*Math.min(1,t/.7)*Math.min(1,(3.2-t)/.6)};yield}
  state.tip=null;yield* off()
 }
 yield* plant();state.run=false;state.what='Waiting';say('So when it scrubs it presses with '+SHARE*100+' % of that, and makes up for it with patience.')
}
const runsNear=p=>around(p[0],p[1],260).some(c=>{const b=toBody(p,[c.x,c.y]);return canTouch(b[0]-LEANS[0][0],b[1]-LEANS[0][1])&&!covered(c)})

// ---- every tick: the clock, drying, and tipping when it presses too hard
let tickN=0
app.tick=dt=>{
 if(state.run){state.time+=dt;state.clock+=dt}
 if(++tickN%60===0)for(const k of wet)if(wetTill[k]<state.clock){wet.delete(k);shown.dirty=true}
 if(state.tip){                                            // the robot turns about the line through the two feet that stay down
  const {A,B,off,a}=state.tip,l=hyp(A,B),n=[-(B[1]-A[1])/l,(B[0]-A[0])/l],s=Math.sign((off[0]-A[0])*n[0]+(off[1]-A[1])*n[1]),b=bodyPose(),g=[n[0]*s,n[1]*s],d=(b[0]-A[0])*g[0]+(b[1]-A[1])*g[1],c=Math.cos(b[2]*D),z=Math.sin(b[2]*D)
  sim.tilt=[a*(g[0]*c+g[1]*z),a*(-g[0]*z+g[1]*c)];bot.z=Math.sin(a*D)*d
 }
 if(audit.on)audit.look()
}
const audit={on:false,n:0,hits:[],joints:0,floor:0,look(){
 if(++this.n%8)return
 const M=P3.robotBase()
 for(let i=0;i<4;i++){if(sim.bad[i]||!allowed(i,sim.q[i]))this.joints++;for(const b of boxes(i,sim.q[i])){const c=at(M,b.c);for(const s of solids())if(c[2]<(s.h||400)&&inRect(s.b,c[0],c[1],-2)&&this.hits.length<20)this.hits.push([s.name,i,sim.pose.map(Math.round).join(),state.what])}}
 if(sim.arm&&tool.held&&state.what!=='Taking the brush'&&at(mul(M,frames(0,sim.q[0])[2]),WP)[2]<-4)this.floor++
}}

// ---- a new bathroom
const groups={floor:[],things:[]},grouts=[],shown={dirty:true,t:0}
function fresh(n){
 seed=n??Math.floor(Math.random()*1e9);state.seed=seed;things.length=0;for(let k=0;k<5;k++)rnd()
 floor.pitch=rnd()<.5?250:300;floor.brick=rnd()<.45;floor.off=[R(60,floor.pitch-20),R(60,floor.pitch-20)];layJoints();addDirt()
 const pick=['mat','bin','scales','stool'].sort(()=>rnd()-.5).slice(0,2+(rnd()<.5?1:0));for(const k of pick)leave(k)
 Object.assign(state,{run:false,time:0,clock:0,night:0,nights:[],what:'Waiting',first:null,can:new Uint8Array(floor.cells.length).fill(1),steps:0,wetSteps:0,wetFeet:0,forced:0,stands:0,force:0,passes:0,tip:null,skip:false,each:1,limit:0,limitWhy:''})
 tool.held=null;tool.grime=0;app.job=null;P3.teleport(...DOOR);drawFloor();showThings();showLog();shown.dirty=true
}

// ---- drawing
const TILE=['#9db0ae','#93a8a7','#a7b7b3','#8ba0a0']
const blend=(a,b,t)=>'#'+[1,3,5].map(k=>Math.round(parseInt(a.slice(k,k+2),16)*(1-t)+parseInt(b.slice(k,k+2),16)*t).toString(16).padStart(2,'0')).join('')
const LEVELS=9,tone=(k,w)=>{const c=blend('#ece8dc','#2f251b',Math.pow(k/(LEVELS-1),.55));return w?blend(c,'#26343a',.30):c}        // from clean cement to old dirt; wet cement is darker
let quads=null,beside=[];const edges=[]
function drawFloor(){
 remove(groups.floor);const F=groups.floor,P=floor.pitch,[ox,oy]=floor.off,sets=TILE.map(()=>[]),j=JOINT/2;let row=0
 for(let y=-RY+oy-P;y<0;y+=P,row++)for(let x=ox-2*P+(floor.brick&&row%2?P/2:0);x<RX;x+=P){const lo=[Math.max(0,x+j),Math.max(-RY,y+j)],hi=[Math.min(RX,x+P-j),Math.min(0,y+P-j)];if(hi[0]-lo[0]<4||hi[1]-lo[1]<4)continue;sets[Math.floor(rnd()*4)].push(roundBox([lo[0],lo[1],-9],[hi[0],hi[1],0],1.6,2))}
 sets.forEach((g,k)=>g.length&&F.push(put(merge(g),{color:TILE[k],mat:'tile',rough:.3,cast:false})))
 const V=[],h=CELL/2;for(const c of floor.cells){const [a,b]=c.v?[j,h]:[h,j];for(const [u,v] of [[-1,-1],[1,-1],[1,1],[-1,1]])V.push(c.x+u*a,c.y+v*b,-.7)}
 const film=[];for(const c of floor.cells){for(const s of [-1,1])for(const [u,v] of [[0,-1],[1,-1],[1,1],[0,1]]){const e=s*(j+.8+u*7),f=v*h;film.push(c.x+(c.v?e:f),c.y+(c.v?f:e),.25)}}
 // old dirt also creeps a little over the edges of the tiles beside a joint: a narrow stain that goes when the joint is scrubbed
 edges.length=0;for(let k=0;k<3;k++){const o=put({p:film,i:[0,0,0]},{color:blend(TILE[0],'#5a4a38',[.13,.28,.46][k]),mat:'tile',rough:.6,cast:false,dynamic:true});edges.push(o);F.push(o)}
 const by=new Map(floor.cells.map(c=>[(c.v?'v':'h')+Math.round(c.x)+' '+Math.round(c.y),c.n])),near_=(c,s)=>{for(const d of [0,-1,1]){const k=by.get((c.v?'v':'h')+(c.v?Math.round(c.x)+' '+(Math.round(c.y+s*CELL)+d):(Math.round(c.x+s*CELL)+d)+' '+Math.round(c.y)));if(k!==undefined)return k}return -1};beside=floor.cells.map(c=>[near_(c,-1),near_(c,1)])
 quads={p:new Float32Array(V),film:new Float32Array(film)};grouts.length=0
 for(const w of [0,1])for(let k=0;k<LEVELS;k++){const o=put({p:V,i:[0,0,0]},{color:tone(k,w),mat:'concrete',scale:.5,rough:w?.22:.95,cast:false,dynamic:true});grouts.push(o);F.push(o)}
 quads.wet=put({p:film,i:[0,0,0]},{color:'#8aa09f',mat:'glass',rough:.06,cast:false,dynamic:true});F.push(quads.wet)
}
function showDirt(){
 shown.dirty=false;const I=grouts.map(()=>[]),W=[],j=JOINT/2,h=CELL/2,V=floor.cells.map(c=>clamp(m[c.n]*.92+stain[c.n]*.5+loose[c.n]*.55,0,1)),EP=edges.map(()=>[]),EI=edges.map(()=>[]),wide=(n,k)=>Math.max(0,V[n]-.2-k*.13)*(1.25-.3*k)*(.7+.6*Math.abs(Math.sin(n*12.9898+k))),two=(l,o)=>l.push(o,o+1,o+2,o,o+2,o+3,o+4,o+6,o+5,o+4,o+7,o+6)
 for(const c of floor.cells){const v=V[c.n],w=wet.has(c.n)?1:0,o=4*c.n;I[w*LEVELS+Math.round(v*(LEVELS-1))].push(o,o+1,o+2,o,o+2,o+3);if(w)two(W,2*o);else for(let k=0;k<3;k++){const a=wide(c.n,k),[l,r]=beside[c.n],u0=7*(a+(l<0||wet.has(l)?0:wide(l,k)))/2,u1=7*(a+(r<0||wet.has(r)?0:wide(r,k)))/2;if(u0+u1<.25)continue;const p=EP[k];for(const s of [-1,1]){const q=p.length/3,z=.12+k*.05,e=[[0,-h],[u0,-h],[u1,h],[0,h]];for(const [u,f] of e){const d=s*(j+.8+u);p.push(c.x+(c.v?d:f),c.y+(c.v?f:d),z)}EI[k].push(q,q+1,q+2,q,q+2,q+3)}}}
 grouts.forEach((o,k)=>refresh(o.mesh,{p:quads.p,i:I[k]}));refresh(quads.wet.mesh,{p:quads.film,i:W});edges.forEach((o,k)=>{o.visible=EI[k].length>0;if(o.visible)refresh(o.mesh,{p:EP[k],i:EI[k]})})
}
function showThings(){
 remove(groups.things);const T=groups.things
 for(const t of things){
  const [x0,y0,x1,y1]=t.b,cx=(x0+x1)/2,cy=(y0+y1)/2
  if(t.kind==='mat')T.push(...DECOR_HALL.bathMat({x0,y0,x1,y1,h:12,color:'#d9b7a0'}))
  if(t.kind==='bin')T.push(...DECOR_HALL.pedalBin({at:[cx,cy,0],turn:20,r:88,h:252,color:'#e6e2d6',mat:'gloss'}))
  if(t.kind==='scales')T.push(...DECOR_HALL.scales({at:[cx,cy,0],w:x1-x0,d:y1-y0,h:42}))
  if(t.kind==='stool')T.push(...DECOR.piece({at:[cx,cy,0]},to=>{const Q=DECOR,w=(x1-x0)/2,W=c=>Q.wood('#c69a67',c);to(W(Q.Z),...[-1,1].flatMap(a=>[-1,1].map(b=>Q.taper(a*(w-34),b*(w-34),0,382,11,15,a*12,b*12))));to(W(Q.X),...[-1,1].map(b=>tube([[-w+28,b*(w-28),150],[w-28,b*(w-28),150]],7,8)),...[-2,-1,0,1,2].map(k=>roundBox([-w,k*w*.4-w*.19,380],[w,k*w*.4+w*.19,402],4,2)));to(W(Q.Y),roundBox([-w+30,-w+10,362],[-w+54,w-10,381],3,1),roundBox([w-54,-w+10,362],[w-30,w-10,381],3,1))}))
 }
}
function room(){
 const Q=DECOR,H=DECOR_HALL,M=Q.M,UP='#e4d3c0',WT={color:'#f3f3ec',b:'#c5d5cf',share:.16,grout:'#d5d3c8',tw:150,cast:false},hN=e=>e[1]>0,hE=e=>e[0]>RX,hW=e=>e[0]<0,hS=e=>e[1]<-RY
 H.batch(()=>{
 put(box([0,-RY,-9.5],[RX,0,-.95]),{color:'#cfcabd',mat:'concrete',cast:false})
 // the room next door, so that the floor does not end in the air
 Q.planks({x0:-1500,y0:-RY-1400,x1:-4,y1:900,w:130,color:'#b98d60',dir:'y',seed:3});Q.planks({x0:-4,y0:-RY-1400,x1:RX+500,y1:-RY-60,w:130,color:'#b98d60',dir:'y',seed:5});put(box([-4,-RY-60,-12],[RX,-RY,-1]),{color:'#b9ab97',mat:'paint',cast:false})
 H.walls([[RX,0],[0,0],[0,-RY],[RX,-RY],[RX,0]],{h:2350,color:UP,skirt:false,openings:{1:[{a:780,b:1500,z0:0,z1:2040}]},each:{0:{hide:hN},1:{hide:hW},2:{hide:hS},3:{hide:hE}}})
 Q.piece({at:[0,-1140,0],turn:90,cast:false,hide:hW},to=>{H.casing(to,720,2040);to(Q.wood('#b08a5c',Q.X),roundBox([-360,-5,-3],[360,30,3],2,1))})
 // tiles on the walls: up to a metre, higher in the shower
 H.wallTiles({...WT,at:[0,0,0],w:1300,z1:1050,trim:'#7f9b96',hide:hN});H.wallTiles({...WT,at:[1300,0,0],w:800,z1:2100,trim:'#7f9b96',seed:7,hide:hN});H.wallTiles({...WT,at:[RX,0,0],turn:-90,w:900,z1:2100,trim:'#7f9b96',seed:5,hide:hE});H.wallTiles({...WT,at:[RX,-900,0],turn:-90,w:800,z1:1050,trim:'#7f9b96',seed:9,hide:hE})
 // the shower: a low tray with a waste, a curtain drawn aside, a hand shower and a big head, things to wash with
 Q.piece({cast:false},to=>{to(M.porcelain,roundBox([1300,-800,0],[1342,0,46],9,4),roundBox([1300,-800,0],[RX,-758,46],9,4),roundBox([1300,-14,0],[RX,0,46],5,2),roundBox([RX-14,-800,0],[RX,0,46],5,2),Q.sheet(16,16,(u,v)=>{const x=1335+u*(RX-1335-8),y=-765+v*757,d=hyp([x,y],[1700,-380]);return [x,y,24+7*clamp(d/520,0,1)]}));to(M.chrome,Q.lathe(1700,-380,[[0,24],[44,24],[47,26],[44,29],[34,29],[32,27],[0,27]],32));to(M.black,...[...Array(8)].map((_,k)=>cylinder([1700+20*Math.cos(k*45*D),-380+20*Math.sin(k*45*D),26.8],[1700+20*Math.cos(k*45*D),-380+20*Math.sin(k*45*D),27.6],3.4,8)))})
 Q.piece({cast:false},to=>{to(M.chrome,tube([[1322,-2,1960],[1322,-745,1960],[1328,-768,1960],[1342,-780,1960],[RX-2,-780,1960]],11,12),cylinder([1322,-8,1960],[1322,0,1960],26,24),cylinder([RX-8,-780,1960],[RX,-780,1960],26,24))})
 H.curtain({at:[1322,-20,1946],turn:-90,w:240,drop:1890,color:'#8fb0ae',band:'#f3efe2',n:8,depth:28})
 H.showerSet({at:[RX-8,-400,1040],turn:-90,up:860,arm:250,head:105});H.shelf({at:[1760,-8,1130],w:330,d:100,color:'#e9e6dc',mat:'gloss',metal:'chrome'});H.bottle({at:[1660,-58,1130],kind:'pump',h:190,color:'#c9785a',label:'#f3ead6'});H.bottle({at:[1745,-58,1130],kind:'flat',h:170,color:'#e9e2d2',label:'#7f9b96'});H.bottle({at:[1840,-58,1130],kind:'round',h:140,color:'#7f9b96',label:'#f3ead6'})
 // the toilet, its roll, a picture and a plant over it
 H.toilet({at:[750,-8,0],reach:560,seat:430,cist:786,w:182,cw:190,cd:176,lid:'down',foot:104});Q.plant({at:[850,-95,786],kind:'fern',h:240,r:52,color:'#c9785a',seed:5});Q.candle({at:[665,-95,786],r:30,h:62,glass:'#e4d3c0'})
 Q.piece({at:[985,-8,720],cast:false},to=>{to(M.chrome,moved(cylinder([0,0,0],[0,0,6],24,24),mul(move(-70,0,0),turnX(90))),tube([[-70,-4,0],[-70,-62,0],[-62,-70,0],[62,-70,0]],6,10));H.into(to,H.rollParts(52,100,{tail:70}),move(0,-70,0))})
 Q.picture({at:[750,0,1500],w:380,h:480,art:'leaf',frame:'#b98d60',hide:hN});H.towelRail({at:[300,-8,1240],w:430,metal:'chrome',towels:[{x:-95,w:170,len:430,color:'#c9785a',band:'#f3e2cf'},{x:100,w:170,len:380,color:'#f0eadc',band:'#7f9b96'}]});H.shelf({at:[300,0,1560],w:480,d:180,color:'#b98d60'});H.towelStack({at:[190,-92,1560],w:210,d:160,n:3,colors:['#7f9b96','#f0eadc','#c9785a']});Q.basket({at:[420,-92,1560],r:72,h:110,handles:false})
 // the washbasin on its cabinet, hung clear of the floor
 H.vanity({at:[RX,-1210,0],turn:-90,w:620,d:430,h:830,z0:425,color:'#b98d60',drawers:2,knob:'steel',hide:hE});H.brushCup({at:[RX-90,-985,830],color:'#c9785a',hide:hE});H.soapDish({at:[RX-130,-1430,830],hide:hE});H.bottle({at:[RX-80,-1450,830],kind:'pump',h:160,color:'#7f9b96',label:'#f3ead6',turn:-90,hide:hE})
 Q.mirror({at:[RX,-1210,1480],turn:-90,w:520,h:720,frame:'#b98d60',hide:hE});H.sconce({at:[RX,-860,1560],turn:-90,on:true,metal:'steel',hide:hE})
 })
 scene.centre=[1050,-850,150];scene.radius=1900;scene.sun=P3.norm([-.5,-.45,1]);scene.sky='#e6e4dc'
 // evening: the light in the bathroom is on
 scene.sunlight=[1.02,.94,.82];scene.skylight=[.40,.43,.46];scene.lamps.push({p:[RX-130,-860,1700],color:'#ffdcae',power:1.3,reach:2600})
}
function makeTools(){
 const DARK='#2b2f33',bar=cylinder([62,-12,5],[62,12,5],3.6,10),B=tool.parts.brush,S=tool.parts.sponge
 const tuft=[];for(let k=0;k<19;k++){const a=k*2.4,r=1.15*Math.sqrt(k);tuft.push(tube([[95,r*Math.cos(a),5+r*Math.sin(a)],[110,1.25*r*Math.cos(a),5+1.25*r*Math.sin(a)]],.85,5))}
 B.push(put(merge([cylinder([50,0,5],[90,0,5],3.4,12),bar,cylinder([88,0,5],[97,0,5],6.2,16)]),{color:'#ff6a00',shine:.25}),put(merge(tuft),{color:'#f4efdf',shine:0}))
 S.push(put(merge([cylinder([50,0,5],[96,0,5],3.4,12),bar]),{color:'#2f8a8f',shine:.25}));S.pad=put(cushion([101,0,5],[10,12,12],.7,.7,12),{color:'#f2d468',grain:[.5,.5,.5],shine:0});S.push(S.pad)
 const posts=[];for(const n of ['brush','sponge']){const f=frames(0,REST[n])[2];tool.parts[n].frame=f;for(const x of [78,103]){const p=at(f,[x,0,5]);posts.push(box([p[0]-7,p[1]-7,58.5],[p[0]+7,p[1]+7,p[2]-(x>90?6:4)]))}}
 tool.posts=put(merge(posts),{color:DARK,shine:.1})
}
function showTools(){
 const base=P3.robotBase();tool.posts.model=base
 for(const n of ['brush','sponge']){const M=mul(base,tool.held===n?frames(0,sim.q[0])[2]:tool.parts[n].frame);for(const o of tool.parts[n])o.model=M}
 const c=blend('#f2d468','#7b6a4a',Math.min(.8,tool.grime/160));if(c!==tool.parts.sponge.pad.color)tool.parts.sponge.pad.paint(c)
}
function showLog(){
 if(!live)return;const e=$('#log');if(!e)return
 e.innerHTML=state.nights.length?state.nights.map(n=>'<li>Night '+n.n+': '+(n.len/1000).toFixed(1)+' m clean in '+n.h.toFixed(1)+' h, '+(n.len/1000/Math.max(.1,n.h)).toFixed(1)+' m an hour</li>').join(''):'<li>Nothing yet.</li>'
}
/** The floor from above, as the robot keeps it in mind. */
function drawMap(){
 const c=$('#map');if(!c)return;const w=c.width=Math.round((c.clientWidth||310)*Math.min(2,devicePixelRatio||1)),h=c.height=Math.round(w*RY/RX),x=c.getContext('2d'),k=w/RX,Y=y=>-y*k
 x.fillStyle='#e6eae8';x.fillRect(0,0,w,h);x.fillStyle='#b9c6c5';for(const f of FIXED.slice(0,2))x.fillRect(f.b[0]*k,Y(f.b[3]),(f.b[2]-f.b[0])*k,(f.b[3]-f.b[1])*k)
 for(const c of floor.cells){const v=clamp(m[c.n]*.92+stain[c.n]*.4,0,1);x.fillStyle=wet.has(c.n)?'#3f9fd0':m[c.n]>CLEAN?blend('#d9b77a','#5b2d12',v):stain[c.n]>.3?'#9a8f80':'#b7dcc6';const s=(m[c.n]>CLEAN?11:8)*k;x.fillRect(c.x*k-s*.6,Y(c.y)-s*.6,s*1.3,s*1.3)}
 x.fillStyle='#8fa7b166';for(const t of things)x.fillRect(t.b[0]*k,Y(t.b[3]),(t.b[2]-t.b[0])*k,(t.b[3]-t.b[1])*k)
 const p=sim.pose;x.save();x.translate(p[0]*k,Y(p[1]));x.rotate(-p[2]*D);x.fillStyle='#d0501f';x.fillRect(-75*k,-65*k,150*k,130*k);x.fillStyle='#fff';x.fillRect(40*k,-40*k,18*k,80*k);x.restore()
}

// ---- the page
const VIEWS={Room:{az:-117,el:27,dist:3700,at:[1080,-760,330]},'By the shower':{az:-118,el:24,dist:2000,at:[1350,-950,60]},'By the toilet':{az:-105,el:22,dist:1900,at:[760,-560,80]},'From above':{az:-90,el:87,dist:4300,at:[1050,-850,0]},Brush:{az:75,el:16,dist:560,at:[0,0,30],follow:true}}
/** The direction nearest to the wished one that looks into the room (towards the two walls that are drawn) and in which nothing tall stands in front of the robot. Stays with the last choice while that is good. */
let lookFrom=null
function clearAz(want){
 const tall=[[572,-570,934,0,480],...things.filter(t=>KINDS[t.kind].h>100).map(t=>[...t.b,KINDS[t.kind].h+30])],e=Math.cos(view.el*D),h=Math.tan(view.el*D),p=sim.pose
 const free=o=>[-24,-12,0,12,24].every(w=>{const a=(o+w*.6)*D;return tall.every(b=>{for(let r=110;r<Math.min(view.dist*e,b[4]/Math.max(.1,h));r+=40){const x=p[0]+r*Math.cos(a),y=p[1]+r*Math.sin(a);if(x>b[0]-30&&x<b[2]+30&&y>b[1]-30&&y<b[3]+30)return false}return true})})
 const cost=o=>Math.abs(wrap(o-want))+(free(o)?0:400)+(o===lookFrom?-35:0);let best=null
 for(let o=-175;o<=-95;o+=10)if(best===null||cost(o)<cost(best))best=o
 return lookFrom=best
}
const cam={follow:false,brush:false,auto:true,shown:0,map:0}
const clockText=()=>{const t=T0+Math.min(state.clock,NIGHT+3600);return String(Math.floor(t/3600)%24).padStart(2,'0')+':'+String(Math.floor(t/60)%60).padStart(2,'0')}
function marks(){
 $('#pause').textContent=app.paused?'Play':'Pause';$('#follow').setAttribute('aria-pressed',cam.follow);$('#labels').setAttribute('aria-pressed',scene.showLabels);$('#lapse').setAttribute('aria-pressed',state.lapse)
 document.querySelectorAll('#speeds button').forEach(b=>b.setAttribute('aria-pressed',b.textContent==='×'+app.speed))
 document.querySelectorAll('#colors button').forEach((b,k)=>b.setAttribute('aria-pressed',k===P3.finish))
}
function page(){
 P3.buttons('#views',Object.keys(VIEWS),n=>{const v=VIEWS[n];Object.assign(view,{az:v.az+(v.follow?sim.pose[2]:0),el:v.el,dist:v.dist,at:v.follow?at(P3.robotBase(),[150,60,-20]):v.at.slice()});cam.follow=cam.brush=!!v.follow;cam.auto=true;marks()})
 P3.buttons('#speeds',['×1','×2','×4'],n=>{app.speed=+n.slice(1);marks()})
 P3.buttons('#colors',['Clay','Sage','Graphite'],n=>{P3.finish=['Clay','Sage','Graphite'].indexOf(n);marks()})
 $('#steps').innerHTML=STEPS.map(s=>'<li>'+s+'</li>').join('')
 $('#pause').onclick=()=>{app.paused=!app.paused;marks()}
 $('#follow').onclick=()=>{cam.follow=!cam.follow;cam.brush=false;cam.auto=true;if(cam.follow){view.dist=Math.min(view.dist,1250);view.el=clamp(view.el,18,40)}marks()}
 $('#labels').onclick=()=>{scene.showLabels=!scene.showLabels;marks()}
 $('#plus').onclick=()=>P3.zoom(1/1.2);$('#minus').onclick=()=>P3.zoom(1.2)
 $('#lapse').onclick=()=>{state.lapse=!state.lapse;marks()}
 const begin=()=>{if(app.paused)app.paused=false;if(state.what==='Done'){say('These joints are done. Press New bathroom floor for another one.');return false}if(!cam.follow){cam.follow=true;view.dist=1350;view.el=30}marks();return true}
 $('#go').onclick=()=>{if(state.run&&state.what!=='Pressing test')return;if(begin())P3.run(job)}
 $('#skip').onclick=()=>{if(state.what==='Done'){begin();return}state.skip=true;state.skipTo=state.night+(state.run&&state.night?0:state.night&&state.clock<NIGHT?0:1);if(!state.run)P3.run(job);app.paused=false;marks()}
 $('#stop').onclick=()=>{state.skip=false;P3.run(halt)}
 $('#hard').onclick=()=>{state.skip=false;if(begin()||state.what==='Done'){app.paused=false;cam.follow=true;view.dist=700;view.el=12;P3.run(tooHard)}marks()}
 $('#again').onclick=()=>{state.skip=false;fresh();cam.follow=false;Object.assign(view,VIEWS.Room,{at:VIEWS.Room.at.slice()});marks();stage(-1);hello()}
 let from=null
 stage_.addEventListener('pointermove',e=>{if(from&&Math.hypot(e.clientX-from[0],e.clientY-from[1])>6)cam.auto=false})
 stage_.addEventListener('pointerdown',e=>{from=[e.clientX,e.clientY,performance.now()]})
 stage_.addEventListener('pointerup',e=>{
  if(!from||Math.hypot(e.clientX-from[0],e.clientY-from[1])>5||performance.now()-from[2]>500){from=null;return}
  from=null
  const b=stage_.getBoundingClientRect(),r=P3.ray(e.clientX-b.left,e.clientY-b.top),t=-r.from[2]/r.dir[2];if(!(t>0))return
  const p=[r.from[0]+r.dir[0]*t,r.from[1]+r.dir[1]*t];if(!inRect([0,-RY,RX,0],...p))return
  const c=floor.cells.filter(dirty).sort((a,b)=>hyp([a.x,a.y],p)-hyp([b.x,b.y],p))[0]
  if(!c||hyp([c.x,c.y],p)>160){say('The joints there are clean already.');return}
  state.first=[c.x,c.y];if(state.run)say('That spot comes next, when it has finished here.');else if(begin())P3.run(job)
 })
 const tip=()=>at(mul(P3.robotBase(),tool.held?frames(0,sim.q[0])[2]:tool.parts.brush.frame),WP)
 scene.labels=[{p:[1300,-600,40],text:'Shower: soap and hair in the joints',dx:-150,dy:-90},{p:[750,-470,10],text:'Toilet',dx:-90,dy:40},{p:[1800,-1210,300],text:'Wash stand, 30 cm above the floor: it works under it',dx:-40,dy:100},{p:[20,-1140,5],text:'Door',dx:-30,dy:40},
  {p:()=>tool.held==='sponge'?null:tip(),text:'Small stiff brush',dx:40,dy:-50},{p:()=>tool.held==='sponge'?tip():null,text:'Damp sponge',dx:40,dy:-50},{p:()=>{for(const k of wet){const c=floor.cells[k];return [c.x,c.y,0]}return null},text:'Wet joint: no feet here',dx:-160,dy:50},
  ...[0,1,2,3].map(k=>({p:()=>things[k]?[(things[k].b[0]+things[k].b[2])/2,(things[k].b[1]+things[k].b[3])/2,things[k].h]:null,get text(){const t=things[k]?things[k].name:'';return t.replace('the ','')[0]?.toUpperCase()+t.slice(5)+': left on the floor'},dx:20,dy:-60}))]
 app.speed=2;marks();stage(-1);hello()
}
const stage_=typeof document!=='undefined'?$('#stage'):null
const hello=()=>say('Every joint has its own dirt. Press Scrub the joints, or click a dirty joint to have that one done first.')
app.frame=dt=>{
 if(state.skip&&state.run&&!app.paused){const t=performance.now();while(performance.now()-t<26&&app.job&&state.skip){for(let k=0;k<3&&app.job;k++){if(app.job.next().done)app.job=null;P3.stepRobot(TICK);app.tick(TICK)}if(state.nights.length>=state.skipTo||!app.job){state.skip=false;cam.follow=false;Object.assign(view,{az:VIEWS.Room.az,el:VIEWS.Room.el,dist:VIEWS.Room.dist,at:VIEWS.Room.at.slice()});marks()}}}
 const now=performance.now()
 if(shown.dirty&&now-shown.t>160){shown.t=now;showDirt()}
 showTools()
 if(cam.follow&&cam.auto)view.az+=wrap(clearAz(sim.pose[2]+(cam.brush?75:52))-view.az)*(1-Math.exp(-dt/1.1))
 if(cam.follow){const k=1-Math.exp(-dt/.4),b=cam.brush&&sim.arm?at(mul(P3.robotBase(),frames(0,sim.q[0])[2]),[70,0,5]):at(P3.robotBase(),[cam.brush?100:40,cam.brush?40:0,0]);view.at=[view.at[0]+(b[0]-view.at[0])*k,view.at[1]+(b[1]-view.at[1])*k,view.at[2]+(30-view.at[2])*k]}
 if(now-cam.map>500){cam.map=now;drawMap()}
 if(now-cam.shown>150){cam.shown=now;const r=report()
  P3.stats([['Night',state.night?state.night+', '+clockText():'not started'],['Joints clean',(r.clean/1000).toFixed(1)+' of '+(total.len/1000).toFixed(1)+' m'],['Dirt removed',Math.round(Math.max(0,r.gone)*100)+' %'],['Pressing with',state.force?state.force.toFixed(1)+' N':'–'],['Limit',state.limit?state.limit.toFixed(1)+' N, then '+state.limitWhy:'–'],['Now',state.what+(state.each>1?' (1 stroke = '+state.each+')':'')]])}
}
room();makeTools();fresh(live?undefined:1)
Object.assign(view,VIEWS.Room,{at:VIEWS.Room.at.slice(),min:260,max:7000})
if(live){page();P3.start()}
return {state,floor,things,tool,audit,fresh,job,halt,tooHard,report,rest,survey,choose,press,LEANS,mask,wet,places:()=>places,get m(){return m},step:(s,until)=>{for(let t=0;t<s;t+=TICK){if(app.job){if(app.job.next().done)app.job=null}P3.stepRobot(TICK);app.tick(TICK);if(until&&until())return true}return false}}
})()
if(typeof module!=='undefined'&&module)module.exports=GROUT
