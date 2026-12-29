'use strict'
// A glass falls and breaks: the shards and where they fly, seeing them by their glints, sweeping them up without stepping on them, and
// how sure the robot can be afterwards. Loaded after play3d.js. x east, y north, z up, mm. Also runs in Node without a screen.
// The kitchen cabinets stand along y=0, open floor to the south. The robot only knows a piece of glass once a facet has flashed at its camera.
const GLASS=(()=>{
const {box,roundBox,tube,cylinder,cushion,merge,view,scene,bot,app,TICK,mix,wrap}=P3
const live=!!gl
const put=live?P3.put:(g,o={})=>({model:P3.ONE,visible:true,mesh:{},...o,paint(c){this.color=c}})
const refresh=live?P3.refresh:()=>{}
let seed=1
const rnd=()=>{seed=seed+0x6D2B79F5|0;let t=Math.imul(seed^seed>>>15,1|seed);t=t+Math.imul(t^t>>>7,61|t)^t;return ((t^t>>>14)>>>0)/4294967296}
const R=(a,b)=>a+(b-a)*rnd(),hyp=(a,b)=>Math.hypot(a[0]-b[0],a[1]-b[1])
function remove(list){for(const o of list){const k=scene.objects.indexOf(o);if(k>=0)scene.objects.splice(k,1);if(live){gl.deleteVertexArray(o.mesh.vao);for(const b of ['pb','nb','ub','ib'])if(o.mesh[b])gl.deleteBuffer(o.mesh[b])}}list.length=0}

// ---- the place
const KICK=55,KH=100,FRX=[1600,2200],FGAP=22               // toe recess under the cabinets: depth, height; the fridge: from x to x, gap under it
const X0=-950,X1=3400,Y0=-2550                             // where the robot may go
const LOW=30,HIGH=40                                       // body height with the brush on the floor, and with it lifted 10 mm
const HALF=140,BX=182                                      // the front tool: half its width, how far its front edge is ahead of the body's middle
const TUFT=48                                              // a soft tuft on its left end reaches under the cabinets
const ROW=-(HALF+6)                                        // the body's line when it sweeps along the cabinets
const TOP=-262                                             // the lanes towards the cabinets end here
const DOCK=[2900,-900,180],PARK=2270                       // charging place; where the scoop waits, its mouth facing west
const SC={w:288,l:175,h:26}                                // the scoop
const chair={on:false,c:[0,0],a:0,legs:[]}
const hurt=30                                              // chair leg thickness

// ---- the glass. A tumbler of about 220 g becomes one thick base, some big pieces, many small ones and a lot of slivers.
let S=[]
const DENS=.0025                                           // g per mm³
const drop={on:false,t:0,at:[0,0],from:[0,0,900],spin:0,done:false}
function makeShard(kind){
 const s=kind==='base'?R(26,32):kind==='big'?R(17,40):kind==='small'?R(3,10):R(.35,2.6),h=kind==='base'?R(11,15):kind==='big'?R(2.2,3.4):kind==='small'?R(1.2,2.4):R(.5,1.2)
 const n=kind==='base'?9:3+Math.floor(R(0,3)),p=[];for(let k=0;k<n;k++){const a=(k+(kind==='base'?0:R(-.3,.3)))/n*2*Math.PI,r=s*(kind==='base'?R(.93,1):R(.55,1.1));p.push([Math.cos(a)*r,Math.sin(a)*r])}
 let area=0;p.forEach((q,k)=>{const w=p[(k+1)%n];area+=(q[0]*w[1]-q[1]*w[0])/2})
 // every broken edge is a small mirror with its own tilt; rough edges spread the light by some degrees
 const facets=p.map((q,k)=>{const w=p[(k+1)%n],e=[w[0]-q[0],w[1]-q[1]],l=Math.hypot(...e),t=R(-6,42)*D;return {n:[e[1]/l*Math.cos(t),-e[0]/l*Math.cos(t),Math.sin(t)],A:l*h*.5,tol:Math.cos(R(9,19)*D)}})
 if(kind==='base'||kind==='big')for(let k=0;k<2;k++){const a=R(0,6.3),t=R(5,35)*D;facets.push({n:[Math.cos(a)*Math.cos(t),Math.sin(a)*Math.cos(t),Math.sin(t)],A:s*h,tol:Math.cos(R(25,45)*D)})}   // the bent wall of the glass shines over a wide angle
 return {kind,s,h,p,facets,mass:Math.abs(area)*h*DENS,x:0,y:0,z:0,a:R(0,6.3),v:[0,0,0],w:R(-9,9),where:'none',known:false,r1:false,r2:false,flash:0,lag:R(0,1),slip:0,tilt:0}
}
function shatter(){
 S=[makeShard('base')];const big=Math.floor(R(7,14)),small=Math.floor(R(26,52)),sliver=Math.floor(R(70,150))
 for(let k=0;k<big;k++)S.push(makeShard('big'));for(let k=0;k<small;k++)S.push(makeShard('small'));for(let k=0;k<sliver;k++)S.push(makeShard('sliver'))
 const lean=R(0,6.3)                                       // the glass hits with some sideways motion: more goes one way
 for(const s of S){
  const a=R(0,6.3),fast=s.kind==='base'?R(.05,.35):s.kind==='big'?R(.2,1.2):s.kind==='small'?R(.25,2):R(.15,2.4)*Math.sqrt(R(.2,1)),k=1+.35*Math.cos(a-lean)
  s.x=drop.at[0]+Math.cos(a)*R(5,30);s.y=drop.at[1]+Math.sin(a)*R(5,30);s.z=R(4,30);s.v=[Math.cos(a)*fast*k*1000,Math.sin(a)*fast*k*1000,(s.kind==='base'?R(.1,.5):R(.3,1.9))*1000];s.where='fly'
 }
}
/** A shard in the air, bouncing, then sliding to a stop. */
function fly(s,dt){
 s.x+=s.v[0]*dt;s.y+=s.v[1]*dt;s.z+=s.v[2]*dt;s.v[2]-=9810*dt;s.a+=s.w*dt;const deep=s.x>FRX[0]&&s.x<FRX[1]?260:KICK,gap=s.x>FRX[0]&&s.x<FRX[1]?FGAP:s.x<FRX[1]&&s.x>0?KH:0
 if(s.y>-s.s*.5&&s.z>gap-s.h){if(s.y<14||!gap){s.y=-s.s*.5;s.v[1]=-Math.abs(s.v[1])*.3}else if(gap){s.z=gap-s.h;s.v[2]=Math.min(0,s.v[2])}}
 if(gap&&s.y>deep-4){s.y=deep-4;s.v[1]=-Math.abs(s.v[1])*.25}
 for(const l of chair.legs)if(Math.abs(s.x-l[0])<hurt/2+2&&Math.abs(s.y-l[1])<hurt/2+2){const d=[s.x-l[0],s.y-l[1]],k=Math.abs(d[0])>Math.abs(d[1])?0:1;s.v[k]=Math.sign(d[k]||1)*Math.abs(s.v[k])*.35;if(k)s.y=l[1]+Math.sign(d[1]||1)*(hurt/2+3);else s.x=l[0]+Math.sign(d[0]||1)*(hurt/2+3)}
 if(s.z<=0){
  s.z=0;if(s.v[2]<-300){s.v[2]*=-.28;s.v[0]*=.75;s.v[1]*=.75;s.w*=.6}else{s.v[2]=0;const v=Math.hypot(s.v[0],s.v[1]),n=Math.max(0,v-.32*9810*dt);if(v>0){s.v[0]*=n/v;s.v[1]*=n/v};s.w*=.97;if(n===0){s.where='floor';s.w=0}}
 }
}
const onFloor=s=>s.where==='floor'
const isUnder=s=>s.y>-3                                    // under the fridge or the cabinets

// ---- seeing: a piece is noticed when one of its edges throws the lamp's light into the camera
const CAM=[72,0,48],FOV=Math.cos(38*D),NEEDA=2.1e-6         // the camera on the body; half its view; how much facet for the distance squared it takes
const eye={on:false,round:0,looks:0}
const blockers=()=>[...chair.legs.map(l=>[l[0]-hurt/2,l[1]-hurt/2,l[0]+hurt/2,l[1]+hurt/2]),...(person.on?person.feet.map(f=>[f[0]-100,f[1]-100,f[0]+100,f[1]+100]):[])]
const cuts=(a,b,r)=>{let t0=0,t1=1;for(const k of [0,1]){const d=b[k]-a[k],lo=r[k],hi=r[k+2];if(Math.abs(d)<1e-6){if(a[k]<lo||a[k]>hi)return false;continue}let u=(lo-a[k])/d,v=(hi-a[k])/d;if(u>v)[u,v]=[v,u];t0=Math.max(t0,u);t1=Math.min(t1,v);if(t0>t1)return false}return true}
function look(){
 const M=P3.robotBase(),c=at(M,CAM),lamps=[at(M,[176,-120,-10]),at(M,[176,120,-10])],a=bodyPose()[2]*D,f=[Math.cos(a),Math.sin(a)],B=blockers();eye.looks++
 for(const s of S){
  if(s.where!=='floor')continue;const dx=s.x-c[0],dy=s.y-c[1],d=Math.hypot(dx,dy);if(d>2200||d<95||(dx*f[0]+dy*f[1])/d<FOV)continue
  if(s.y>0&&s.x>FRX[0]&&s.x<FRX[1]&&c[2]*s.y/(s.y-c[1])>FGAP)continue
  let sees=false;const ca=Math.cos(s.a),sa=Math.sin(s.a),v=P3.norm([-dx,-dy,c[2]-s.h/2])
  for(const L of lamps){
   const l=P3.norm([L[0]-s.x,L[1]-s.y,Math.max(4,L[2])-s.h/2]),dl=Math.hypot(L[0]-s.x,L[1]-s.y),H=P3.norm([l[0]+v[0],l[1]+v[1],l[2]+v[2]])
   for(const q of s.facets){if(q.A/(d*dl)<NEEDA)continue;const n=[q.n[0]*ca-q.n[1]*sa,q.n[0]*sa+q.n[1]*ca,q.n[2]];if(n[0]*H[0]+n[1]*H[1]+n[2]*H[2]>q.tol){sees=true;break}}
   if(sees)break
  }
  if(!sees||B.some(b=>cuts(c,[s.x,s.y],b)))continue
  s.flash=1;if(!s.known){s.known=true;if(!s.ever){s.ever=true;state.found++}}if(eye.round===1)s.r1=true;if(eye.round===2)s.r2=true;if(eye.round===3)s.late=true
 }
}
const known=()=>S.filter(s=>s.known&&onFloor(s))

// ---- a person who can be posed: one smooth skin over a set of bones, bent by the bones every time the pose changes.
// A stand-in for scale and distance, not a model of a person. mm. In its own rest pose it stands, faces -y, side 1 is at +x.
// Pose: {at:[x,y,z] pelvis, up, lat (pelvis: towards the chest, towards side 1), upC, latC (chest), upH, latH (head),
//        hands:[{to,pole,dir,palm}×2], feet:[{to,pole,dir}×2], sh:[[x,y,z]×2] shift of the shoulders}; index 0 is side 1.
const FIG=FIGURE
// ---- the person: at home in socks, put on edge by the noise, out by the door, and back with shoes on
const DOORX=3700,DOORY=[-2370,-1530],OUT=[4080,1100]        // the east wall with its doorway; where somebody waits unseen behind it
const HIP=896,ANK=70,EYES=1590
const person={on:true,shod:false,mode:'stand',x:0,y:0,a:0,v:0,feet:[[0,0],[0,0]],turn:[0,0],swing:null,last:1,way:null,done:0,back:0,sway:0,shock:-1,calm:0,look:[0,.1],careful:0}
const sideAt=(x,y,a,k,w=88)=>{const s=k?-1:1,c=Math.cos(a*D),q=Math.sin(a*D);return [x-q*w*s,y+c*w*s]}      // k 0: left foot, 1: right foot; heading a, 0 = east
function standAt(x,y,a){Object.assign(person,{x,y,a,v:0,swing:null,way:null,done:0,back:0,last:1});person.feet=[0,1].map(k=>sideAt(x,y,a,k));person.turn=[a,a]}
/** Somebody stands at the east side of the kitchen, turned to the worktop. */
function placePerson(){standAt(R(3170,3240),R(-1840,-1760),148);Object.assign(person,{on:true,shod:false,mode:'stand',shock:-1,calm:0,look:[0,.1],careful:0})}
/** One step of time along person.way; the first person.back mm are walked backwards, still facing `face`. Feet are put down one at a time and stay. */
function tread(dt,speed,face){
 const p=person,w=p.way;let there=true,want=face??p.a,back=false,dir=[Math.cos(p.a*D),Math.sin(p.a*D)]
 if(w&&w.length>1){
  const c=[0];for(let k=1;k<w.length;k++)c.push(c[k-1]+hyp(w[k],w[k-1]));const full=c[c.length-1],left=full-p.done
  const spot=s=>{s=clamp(s,0,full);let k=1;while(k<c.length-1&&c[k]<s)k++;const t=(s-c[k-1])/((c[k]-c[k-1])||1);return [w[k-1][0]+(w[k][0]-w[k-1][0])*t,w[k-1][1]+(w[k][1]-w[k-1][1])*t]}
  back=p.done<p.back;there=left<4
  if(!there){
   const q=spot(p.done+(back?60:260)),l=hyp(q,[p.x,p.y])||1,head=Math.atan2(q[1]-p.y,q[0]-p.x)/D,off=wrap(head-p.a);dir=[(q[0]-p.x)/l,(q[1]-p.y)/l];if(!back&&left>180)want=head
   const go_=Math.min(back?330:speed,Math.sqrt(2*500*left)+15)*(!back&&Math.abs(off)>70&&left>180?.12:1);p.v+=clamp(go_-p.v,-900*dt,(back?350:600)*dt);p.done=Math.min(full,p.done+p.v*dt)
   const e=spot(p.done),k=1-Math.exp(-dt/.12);p.x+=(e[0]-p.x)*k;p.y+=(e[1]-p.y)*k
  }else p.v+=clamp(-p.v,-900*dt,900*dt)
 }else p.v=0
 p.a=wrap(p.a+clamp(wrap(want-p.a),-120*dt,120*dt))
 const T=back?.72:clamp(.78-p.v*.00035,.45,.78)
 if(p.swing){
  const q=p.swing;q.t+=dt;const u=Math.min(1,q.t/q.T),e=u*u*(3-2*u),n=q.k,ahead=p.v*(q.T-q.t+T*.45);if(u<.75)q.to=sideAt(p.x+dir[0]*ahead,p.y+dir[1]*ahead,p.a,n)
  p.feet[n]=[q.from[0]+(q.to[0]-q.from[0])*e,q.from[1]+(q.to[1]-q.from[1])*e];p.turn[n]=q.a+wrap(p.a-q.a)*e;q.h=Math.sin(u*Math.PI)*clamp(25+p.v*.05,25,70);if(u>=1){p.last=n;p.swing=null}
 }else{
  const off=[0,1].map(k=>hyp(p.feet[k],sideAt(p.x,p.y,p.a,k))+Math.abs(wrap(p.turn[k]-p.a))*2),n=p.v>30?1-p.last:off[0]>off[1]?0:1
  if(p.v>30||off[n]>45)p.swing={k:n,t:0,T:p.v>30?T:.5,from:p.feet[n].slice(),to:p.feet[n].slice(),a:p.turn[n],h:0}
 }
 const st=p.swing?(p.swing.k?1:-1):0;p.sway+=(st*22-p.sway)*(1-Math.exp(-dt/.15));return there&&!p.swing&&p.v<5
}
const segGap=(q,a,b)=>{const d=[b[0]-a[0],b[1]-a[1]],l=d[0]*d[0]+d[1]*d[1]||1,t=clamp(((q[0]-a[0])*d[0]+(q[1]-a[1])*d[1])/l,0,1);return Math.hypot(q[0]-a[0]-d[0]*t,q[1]-a[1]-d[1]*t)}
/** How near any piece on the floor, noticed or not, lies to a way on foot. */
const glassNear=w=>{let m=1e9;for(const s of S)if(s.where==='floor'||s.where==='fly')for(let k=1;k<w.length;k++)m=Math.min(m,segGap([s.x,s.y],w[k-1],w[k]));return m}
/** Backwards out of the kitchen, then round and through the door. Of a few ways the one that keeps farthest from the glass. */
function leaveKitchen(){
 let best=null;for(const y of [-1950,-2080,-1840])for(const x of [3620,3540,3700]){const w=[[person.x,person.y],[x,y],[DOORX+230,-1950],[OUT[0],-1700],OUT],g=Math.min(700,glassNear(w))-Math.abs(x-3620)*.1-Math.abs(y+1950)*.1;if(!best||g>best.g)best={g,w}}
 Object.assign(person,{mode:'leave',way:best.w,done:0,back:hyp(best.w[0],best.w[1])})
}
/** Back to the edge of the kitchen, with shoes on; in the doorway itself if glass should lie near the threshold. */
function comeBack(){
 if(person.mode==='back'||person.mode==='wait')return
 let w=null;for(const x of [3230,3330,3450,3600,3800]){w=[OUT,[OUT[0],-1650],[DOORX+230,-1930],[x,-1950]];if(glassNear(w)>420)break}
 standAt(...OUT,-90);Object.assign(person,{on:true,shod:true,mode:'back',way:w,done:0,shock:-1,calm:0})
}
function movePerson(dt){
 const p=person;if(!p.on)return
 if(p.shock>=0)p.shock+=dt
 const b=bodyPose(),glass=[drop.at[0],drop.at[1]],to=p.mode==='stand'&&(p.shock<0||p.shock<2.4)?glass:[b[0],b[1]],dir=t=>Math.atan2(t[1]-p.y,t[0]-p.x)/D
 let aim=[0,.1]
 if(p.mode==='stand'){tread(dt,0,148);if(p.shock>.12)aim=[clamp(wrap(dir(to)-p.a),-60,60),clamp(Math.atan2(EYES,hyp(to,[p.x,p.y]))*.6,.1,.5)]}
 if(p.mode==='leave'){
  const back=p.done<p.back,t=dir(glass);if(back)aim=[clamp(wrap(t-p.a),-60,60),.35];p.careful+=((back?1:0)-p.careful)*(1-Math.exp(-dt/.4))
  if(tread(dt,780,back?t:-90)){p.on=false;p.mode='gone';p.careful=0}
 }
 if(p.mode==='back'||p.mode==='wait'){const t=dir([b[0],b[1]]);if(tread(dt,680,t))p.mode='wait';if(p.way&&p.done>p.way.length&&p.x<DOORX+200)aim=[clamp(wrap(t-p.a),-60,60),clamp(Math.atan2(EYES,hyp(b,[p.x,p.y]))*.55,.1,.5)]}
 const k=1-Math.exp(-dt/(p.shock>=0&&p.shock<1?.09:.3));p.look=[p.look[0]+(aim[0]-p.look[0])*k,p.look[1]+(aim[1]-p.look[1])*k];p.calm+=dt
}
const ease=u=>{u=clamp(u,0,1);return u*u*(3-2*u)}
/** The figure's pose: standing, startled, stepping or walking. */
function personPose(){
 const p=person,c=Math.cos(p.a*D),s=Math.sin(p.a*D),f=[c,s,0],l=[-s,c,0],V=(a,b,h)=>[f[0]*a+l[0]*b,f[1]*a+l[1]*b,h],N=P3.norm,lift=p.shod?12:0,ank=ANK+lift
 // a start: shoulders and hands fly up, the body goes back; then one hand stays at the chest
 const t=p.shock,up=t<0?0:ease((t-.1)/.2)*(1-ease((t-1.1)/1.1)),chest=t<0||p.mode!=='stand'&&p.mode!=='leave'?0:ease((t-1)/1.1)*(p.mode==='leave'?p.careful:1),out=p.mode==='leave'?p.careful:0,breath=Math.sin(p.calm*1.7)
 const ph=[0,1].map(k=>(p.feet[k][0]-p.x)*c+(p.feet[k][1]-p.y)*s),far=Math.max(...[0,1].map(k=>Math.hypot(ph[k],(p.feet[k][1]-p.y)*c-(p.feet[k][0]-p.x)*s-(k?-88:88))))
 const z=Math.min(HIP+lift,ank+Math.sqrt(Math.max(0,817*817-far*far))+10)-up*9-out*12,at_=[p.x+l[0]*p.sway-f[0]*up*14,p.y+l[1]*p.sway-f[1]*up*14,z],twist=clamp((ph[0]-ph[1])/1400,-.2,.2)
 const h=p.look[0]*D,ch=Math.cos(h),sh=Math.sin(h),latH=V(-sh,ch,0),fH=V(ch,sh,0),dn=p.look[1],yaw=.35*h,latC=V(-Math.sin(yaw+twist),Math.cos(yaw+twist),0)
 const mixHand=(a,b,u)=>u<=0?a:{to:mix(a.to,b.to,u),pole:mix(a.pole,b.pole,u),dir:N(mix(a.dir,b.dir,u)),palm:N(mix(a.palm,b.palm,u))},P_=(a,b,q)=>{const v=V(a,b,q);return [at_[0]+v[0],at_[1]+v[1],at_[2]+v[2]]}
 return {floor:0,at:at_,up:N(V(.03-.1*up,0,1)),lat:l,upC:N(V(.05-.17*up+.05*out+.004*breath,0,1)),latC:N(latC),upH:N([fH[0]*dn-f[0]*up*.05,fH[1]*dn-f[1]*up*.05,1]),latH,sh:[0,1].map(()=>[0,0,up*34+breath*1.5]),
  hands:[0,1].map(k=>{const b=k?-1:1,q=ph[1-k]*.45
   let H={to:P_(q+30,b*205,-55+breath),pole:V(-1,b*.3,0),dir:N(V(.12+q/700,0,-1)),palm:V(0,-b,0)}
   if(k===0)H=mixHand(H,{to:P_(150,b*300,40),pole:V(-1,b*.5,-.2),dir:N(V(.75,b*.35,-.2)),palm:N(V(.1,0,-1))},out)
   else H=mixHand(H,{to:P_(178,b*92,372+breath*2),pole:V(-.25,b,-.75),dir:N(V(-.05,-b,.42)),palm:N(V(-1,.05,0))},chest)
   return mixHand(H,{to:P_(265,b*235,455),pole:V(-.2,b*.8,-1),dir:N(V(.16,-b*.08,1)),palm:N(V(1,-b*.15,0))},up)}),
  feet:[0,1].map(k=>{const w=p.swing&&p.swing.k===k?p.swing:null,b=p.turn[k]*D,u=w?w.t/w.T:0,fw=p.done>=p.back;return {to:[p.feet[k][0],p.feet[k][1],ank+(w?w.h:0)+(fw&&u&&u<.5?26*Math.sin(u*2*Math.PI):0)],pole:f,dir:N([Math.cos(b),Math.sin(b),-.25-(fw&&u?Math.max(0,.5-u)*.9:0)])}})}
}
const figure=FIG.make({top:'cardigan',bottom:'chinos',shirt:'#d9a441',trousers:'#44566b',hair:'#4a3024',hairStyle:'bob',skin:FIG.TONES.tan,socks:'#efe9dc',shoes:'#2f6f73',brow:'#3a261c',age:.3})

// ---- the robot's front tool, and what it does to glass on the floor
const gear={tool:'brush',scoop:'park',at:[PARK,ROW],lift:null,swap:0,load:0}
const brushDown=()=>sim.h<LOW+2
const inScoop=(x,y)=>x>gear.at[0]+4&&x<gear.at[0]+SC.l&&Math.abs(y-gear.at[1])<SC.w/2
/** The brush pushes whatever stands on the floor in front of it. Slivers sometimes slip through between the bristles. */
function pushGlass(){
 const M=P3.robotBase(),a=bodyPose()[2]*D,ca=Math.cos(a),sa=Math.sin(a),ox=M[12],oy=M[13],going=sim.v[0]
 for(const s of S){
  if(s.where!=='floor')continue;const dx=s.x-ox,dy=s.y-oy,x=dx*ca+dy*sa,y=-dx*sa+dy*ca;if(x<120||x>BX+34||Math.abs(y)>HALF+TUFT+4)continue
  const side=y>HALF;if(side&&(gear.tool!=='brush'||Math.abs(wrap(sim.pose[2]))>12))continue;if(y<-HALF)continue
  if(gear.tool==='pad'){
   if(x<BX&&x>BX-34){if(s.s<3.2){if(s.pass!==state.pass){s.pass=state.pass;if(rnd()<.8){s.where='pad';gear.load+=s.mass;state.padded++;continue}}}else if(going>0){s.y+=0;move_(s,BX+.5,y,ox,oy,ca,sa)}else if(going<0&&x>BX-30)move_(s,Math.min(x,BX-34),y,ox,oy,ca,sa)}
   continue
  }
  const line=BX+s.s*.6+s.lag*Math.min(26,4+state.pushed*.35);if(x>=line||going<=0)continue
  const was=line-x;if(was>60)continue
  if(s.s<2.2&&!s.held){s.slip+=was;if(s.slip>30){s.slip=0;if(rnd()<.018){s.held=state.pass;continue}}}
  if(s.held===state.pass)continue;s.held=0
  move_(s,line,side?y-was*.35:y-clamp(y,-1,1)*was*.02,ox,oy,ca,sa);s.a+=was*.01*(s.lag-.5)
  if(gear.scoop==='set'&&inScoop(s.x,s.y)){s.where='scoop';s.sx=s.x-gear.at[0];s.sy=s.y-gear.at[1];s.h0=R(2,7);state.scooped+=s.mass}
 }
}
function move_(s,x,y,ox,oy,ca,sa){s.x=ox+x*ca-y*sa;s.y=oy+x*sa+y*ca;if(s.y>KICK-2)s.y=KICK-2;state.moved=true}
/** A foot comes down: is there glass under it? Slivers can stick to it and drop off somewhere else. */
const stuck=[[],[],[],[]]
function footDown(i){
 const f=sim.feet[i];state.steps++
 for(const s of S)if(s.where==='floor'&&Math.hypot(s.x-f[0],s.y-f[1])<11+s.s*.6){if(s.known&&s.s>1)state.trodKnown++;else state.trod++;if(s.s<2.6&&rnd()<.25){s.where='foot';stuck[i].push(s)}}
 stuck[i]=stuck[i].filter(s=>{if(rnd()<.12){s.where='floor';s.known=false;s.x=f[0]+R(-8,8);s.y=f[1]+R(-8,8);s.z=0;return false}return true})
}

// ---- getting about without stepping on glass it knows of
const GS=40,GW=Math.round((X1-X0)/GS)+1,GH=Math.round(-Y0/GS)+1,open=new Uint8Array(GW*GH)
const gx=k=>[X0+Math.floor(k/GH)*GS,-(k%GH)*GS],gk=(x,y)=>clamp(Math.round((x-X0)/GS),0,GW-1)*GH+clamp(Math.round(-y/GS),0,GH-1)
const front=x=>x>0-170&&x<FRX[1]+170?-140:-140
let clearK=160
function blocksAt(x,y,r=clearK){
 if(y>front(x)+4)return true
 for(const l of chair.legs)if(Math.hypot(l[0]-x,l[1]-y)<r+14)return true
 if(person.on)for(const f of person.feet)if(Math.hypot(f[0]-x,f[1]-y)<r+90)return true
 if(gear.scoop!=='on'&&x>gear.at[0]-r&&x<gear.at[0]+SC.l+r&&y>gear.at[1]-SC.w/2-r)return true
 return false
}
let hazards=[]
const onGlass=(x,y,r=clearK)=>state.keep&&Math.hypot(drop.at[0]-x,drop.at[1]-y)<state.keep||hazards.some(s=>Math.abs(s.x-x)<r+20&&Math.hypot(s.x-x,s.y-y)<r+s.s*.6)
const mapWays=()=>{hazards=known();for(let k=0;k<GW*GH;k++){const p=gx(k);open[k]=blocksAt(...p)?0:onGlass(...p)?2:1}}   // 0 furniture, 1 clear, 2 too near to glass it knows of
const clearLine=(a,b,r=clearK-4)=>{const n=Math.ceil(hyp(a,b)/25);for(let k=1;k<=n;k++){const x=a[0]+(b[0]-a[0])*k/n,y=a[1]+(b[1]-a[1])*k/n;if(blocksAt(x,y,r)||onGlass(x,y,r))return false}return true}
function way(from,to){
 mapWays();if(clearLine(from,to))return [to]
 // it may find itself hemmed in by pieces it has just noticed: near by, the way out may pass close to glass, at a high price
 const near=(p,far,ok)=>{let b=-1,d=1e9;for(let k=0;k<open.length;k++)if(ok(open[k])){const e=hyp(gx(k),p);if(e<d){d=e;b=k}}return d<far?b:-1},s=near(from,200,o=>o>0),e=near(to,130,o=>o===1)
 if(s<0||e<0)return null
 const dist=new Float32Array(GW*GH).fill(1e9),prev=new Int32Array(GW*GH).fill(-1),heap=[[0,s]];dist[s]=0
 while(heap.length){
  let b=0;for(let k=1;k<heap.length;k++)if(heap[k][0]<heap[b][0])b=k
  const [d,k]=heap[b];heap[b]=heap[heap.length-1];heap.pop();if(k===e)break;if(d>dist[k]+hyp(gx(k),gx(e))+.01)continue
  for(const a of [-1,0,1])for(const c of [-1,0,1]){if(!a&&!c)continue;const i=Math.floor(k/GH)+a,j=k%GH+c;if(i<0||j<0||i>=GW||j>=GH)continue;const q=i*GH+j;if(!open[q]||open[q]===2&&hyp(gx(q),from)>480)continue;const nd=dist[k]+GS*Math.hypot(a,c)*(open[q]===2?12:1);if(nd<dist[q]-.01){dist[q]=nd;prev[q]=k;heap.push([nd+hyp(gx(q),gx(e)),q])}}
 }
 if(dist[e]>1e8)return null
 const pts=[to];for(let k=e;k>=0;k=prev[k])pts.push(gx(k));pts.reverse()
 const out=[];let c=from;for(let k=0;k<pts.length;){let j=pts.length-1;while(j>k&&!clearLine(c,pts[j]))j--;out.push(pts[j]);c=pts[j];k=j+1}
 return out
}
function* height(h){set.height=h;while(Math.abs(sim.h-h)>.05)yield}
/** Turn towards the way, walk it, turn at the end. Plans again when a new piece shows up on the way. False if there is no way. */
function* go(to,o={}){
 yield* height(HIGH)
 for(let tries=0;tries<14;tries++){
  const pts=way(sim.pose,to);if(!pts)return false
  let again=false
  for(const [k,p] of pts.entries()){
   const last=k===pts.length-1,d=hyp(p,sim.pose),h=Math.atan2(p[1]-sim.pose[1],p[0]-sim.pose[0])/D,face=d<(o.slide??150)?(last?to[2]:sim.pose[2]):h
   if(Math.abs(wrap(face-sim.pose[2]))>25)yield* P3.walk([sim.pose[0],sim.pose[1],face],60,25,10)
   let n=state.found,t=0;while(!P3.drive([p[0],p[1],face],o.top||110,last?8:30,last?5:14)){yield;t+=TICK;if(t>40)break;if(state.found!==n){n=state.found;hazards=known();if(!clearLine(sim.pose,p,clearK-22)){again=true;break}}}
   if(again)break
  }
  if(again){while(!P3.still()){sim.order=[0,0,0];yield}continue}
  if(Math.abs(wrap(to[2]-sim.pose[2]))>4)yield* P3.walk([sim.pose[0],sim.pose[1],to[2]],60,25,3)
  yield* P3.walk(to,50,4,2);return true
 }
 return false
}
/** Straight on (or back) along its own heading by keeping to a line. */
function* line(to,top){for(let t=0;t<90;t+=TICK){if(P3.drive(to,top,5,2.5))break;yield}sim.order=[0,0,0];while(!P3.still())yield}

// ---- the routine
const state={run:false,time:0,since:0,what:'Waiting',stage:-1,said:'',found:0,scooped:0,padded:0,pushed:0,moved:false,mapDirty:true,steps:0,trod:0,trodKnown:0,pass:0,keep:0,rounds:0,placed:false,lamp:false,alarm:false,reveal:false,est:null,cant:[],result:null,looks:[],trace:[]}
const say=t=>{if(state.said!==t){state.said=t;const e=live&&$('#task');if(e)e.textContent=t}}
const STEPS=['Warn everybody at once, and stand between the glass and the people','Look for glints from the edge, twice, with a lamp close to the floor','Sweep lanes towards the cabinets, from the outside in','Sweep along the cabinets into the scoop','Wipe the floor with a damp pad for the slivers','Look again, wipe where something still glints','Say how sure it is, and stay until a person has checked']
const stage=n=>{state.stage=n;if(live)document.querySelectorAll('#steps li').forEach((li,k)=>{li.className=k<n?'done':k===n?'now':''})}
const spread=()=>{const k=known().filter(s=>!isUnder(s)),b=[1e9,1e9,-1e9,-1e9];for(const s of k){b[0]=Math.min(b[0],s.x);b[1]=Math.min(b[1],s.y);b[2]=Math.max(b[2],s.x);b[3]=Math.max(b[3],s.y)}return k.length?b:null}
/** A walk round the known glass, as near as is safe, facing it at every stop. dir: which way round. */
function* round(dir){
 const c=drop.at,N=7;eye.on=true;let far=620
 for(let n=0;n<(dir>0?N:N-1);n++){
  const k=dir>0?n:N-1.5-n,a=(-172+164*k/(N-1))*D;let got=false
  for(let r=far;r<1900&&!got;r+=120){
   const p=[c[0]+Math.cos(a)*r,Math.min(ROW-10,c[1]+Math.sin(a)*r)];hazards=known();if(blocksAt(...p,170)||onGlass(...p,175))continue
   const face=Math.atan2(c[1]-p[1],c[0]-p[0])/D;if(yield* go([p[0],p[1],face]))got=true;else continue
   // turn a little to both sides: other edges flash
   for(const t of [16,-16,0])yield* P3.walk([sim.pose[0],sim.pose[1],face+t],50,30,3)
  }
 }
}
/** How many there may be, from two rounds of looking: if both rounds see mostly the same pieces, few were missed (capture and recapture). */
function estimate(){
 const a=S.filter(s=>s.r1).length,b=S.filter(s=>s.r2).length,both=S.filter(s=>s.r1&&s.r2).length;return {a,b,both,all:Math.round((a+1)*(b+1)/(both+1)-1),seen:S.filter(s=>s.r1||s.r2).length}
}
const laneFree=(x,y0,y1)=>chair.legs.every(l=>Math.abs(l[0]-x)>HALF+hurt/2+4||l[1]<y0-150||l[1]>y1+HALF)
/** The lanes that between them sweep the most known glass towards the cabinets. */
function nextLane(tried){
 const k=known().filter(s=>s.y<TOP-6&&!s.skip);let best=null;if(!k.length)return null
 for(let x=X0+300;x<X1-300;x+=20){
  const col=k.filter(s=>Math.abs(s.x-x)<HALF-14).sort((a,b)=>b.y-a.y);if(!col.length)continue
  // as far south as the lane is open
  let y=null,n=0;for(const s of col){const st=s.y-s.s-34-BX;if(!laneFree(x,st,TOP))break;y=st;n++}
  if(y===null||y<Y0+20)continue;if(tried.has(Math.round(x/40)+','+Math.round(y/60)))continue
  const low=col.slice(0,n).reduce((m,s)=>Math.min(m,s.y),0),sc=n+Math.min(8,-low/160)-Math.abs(sim.pose[0]-x)/500
  if(!best||sc>best.sc)best={x,y,n,sc}
 }
 return best
}
function* lanes(){
 const tried=new Set();stage(2)
 for(let g=0;g<40;g++){
  const l=nextLane(tried);if(!l)break
  state.what='Walking round';say('Round the glass to the next lane. It does not walk where it has seen a piece.')
  let ok=yield* go([l.x,l.y,90]);if(!ok){clearK=142;ok=yield* go([l.x,l.y,90]);clearK=160}
  if(!ok){tried.add(Math.round(l.x/40)+','+Math.round(l.y/60));continue}
  yield* height(LOW);state.pass++;state.what='Sweeping';state.pushed=0;say('Sweeping a lane 28 cm wide towards the cabinets. The brush goes first, so its feet step only where it has swept.')
  yield* line([l.x,TOP-BX,90],85);yield* height(HIGH);state.what='Backing out';yield* line([l.x,Math.min(l.y,TOP-BX-170),90],80)
  tried.add(Math.round(l.x/40)+','+Math.round(l.y/60))
 }
}
/** Backs up to the scoop where it waits, carries it to the end of the row of glass, sets it down with its mouth towards the glass. */
function* setScoop(){
 stage(3);const k=known().filter(s=>s.y>=TOP-10&&s.y<0),east=Math.max(drop.at[0]+150,...k.map(s=>s.x)),x=Math.min(PARK,east+50)
 state.what='Fetching the scoop';say('Fetching the scoop. It carries it behind it and walks backwards.')
 const hx=gear.at[0]+SC.l+150;yield* go([hx+60,ROW-330,0]);clearK=100;yield* line([hx+60,ROW,0],60);yield* line([hx,ROW,0],40);yield* height(LOW);gear.scoop='on';yield* height(HIGH)
 yield* line([x+SC.l+150,ROW,0],75);yield* height(LOW);gear.at=[x,ROW];gear.scoop='set';state.placed=true;yield* height(HIGH);yield* line([x+SC.l+230,ROW,0],60);yield* line([x+SC.l+230,ROW-360,0],50);clearK=160
}
function* row(text){
 const k=known().filter(s=>s.y>=TOP-12&&s.y<KICK&&s.x<gear.at[0]),west=Math.min(drop.at[0]-150,...k.map(s=>s.x)),x=Math.max(X0+20,west-40-BX)
 if(!(yield* go([x,ROW,0],{slide:60})))return false
 yield* height(LOW);state.pass++;state.pushed=0;state.what='Sweeping';say(text);yield* line([gear.at[0]+95-BX,ROW,0],58);yield* P3.wait(.2);yield* height(HIGH);state.what='Backing out';yield* line([x,ROW,0],80);return true
}
/** The claw takes the brush off the front and hangs the damp pad there instead. */
const TRAYQ=[45,104,-78,15],HOOKQ=(()=>{let b=null;for(const z of [-8,0,8])for(const x of [172,165,158])for(const y of [30,45,15])for(const s of [-1,1]){const q=solve(0,[x,y,z],[70,0,5],s,15);if(q&&allowed(0,q)&&!b)b=q}return b})()
function* swap(){
 stage(4);state.what='Changing the tool';say('Brush off, damp pad on.');yield* height(34);yield* P3.freeLeg(0);const open_=q=>[q[0],q[1],q[2],24]
 yield* P3.armVia(open_(HOOKQ),200);yield* P3.arm(HOOKQ,200);gear.lift='brush';yield* P3.armVia(TRAYQ,170);gear.lift=null;gear.tool='none';yield* P3.wait(.3)
 gear.lift='pad';yield* P3.armVia(HOOKQ,170);gear.lift=null;gear.tool='pad';yield* P3.arm(open_(HOOKQ),200);yield* P3.plantLeg();yield* height(HIGH)
}
function* padLanes(){
 const b=state.area,W=2*HALF-30,n=Math.max(1,Math.ceil((b[2]-b[0]+120)/W)),w=(b[2]-b[0]+120)/n;state.what='Wiping';say('Wiping the whole area with the damp pad. It picks up slivers too small to see.')
 for(let k=n-1;k>=0;k--){
  const x0=b[0]-60+w*(k+.5);let segs=[]
  // round the chair: shift the lane a little, or wipe in two parts
  let x=x0,y0=b[1]-130-BX,ok=false;for(const d of [0,20,-20,40,-40]){if(laneFree(x0+d,y0,TOP)){x=x0+d;ok=true;break}}
  if(ok)segs=[[y0,-10-BX]];else{const ls=chair.legs.filter(l=>Math.abs(l[0]-x)<=HALF+hurt/2+4).map(l=>l[1]),hi=Math.max(...ls),lo=Math.min(...ls);if(hi+165+BX<-60)segs.push([hi+160,-10-BX]);if(lo-40-BX>y0)segs.push([y0,lo-26-BX])}
  for(const [a,z] of segs){const top=Math.min(z,x>gear.at[0]-HALF-10&&x<gear.at[0]+SC.l+HALF+10?gear.at[1]-SC.w/2-14-BX:z);if(top<a+60)continue;if(!(yield* go([x,a,90],{slide:420})))continue;state.pass++;yield* height(LOW);yield* line([x,top,90],115);yield* line([x,a,90],85);yield* height(HIGH)}
 }
 const x=b[0]-60-BX;if(yield* go([x,ROW,0],{slide:60})){state.pass++;yield* height(LOW);yield* line([gear.at[0]-14-BX,ROW,0],110);yield* line([x,ROW,0],85);yield* height(HIGH)}
}
/** Walk over the wiped floor, look from close by, wipe where something still flashes. */
function* recheck(){
 stage(5);eye.on=true;const b=state.area
 for(let r=0;r<2;r++){
  eye.round=3;state.what='Looking again';say('Looking again, from close by and from several sides.')
  for(const s of S)if(onFloor(s)&&!isUnder(s)){s.known=false;s.late=false}
  const k_=p=>Math.round(p[0]/560)%2===0,pts=[];for(let x=b[0]+60,k=0;x<=b[2]+30;x+=560,k++)for(const y of k%2?[b[1]+60,-520]:[-520,b[1]+60])pts.push([x,y])
  for(const p of pts){hazards=known();if(blocksAt(...p,175))continue;for(const face of k_(p)?[90,-30]:[90,210]){if(!(yield* go([p[0],p[1],face])))break}}
  const left=known().filter(s=>!isUnder(s));state.looks.push(left.length);if(!left.length)break
  if(r===0){say('Something still glints in '+left.length+' place'+(left.length>1?'s':'')+'. Wiping there once more.');state.what='Wiping';clearK=125
   for(const s of left){if(!onFloor(s))continue;const y=Math.max(Y0+20,Math.min(s.y-50-BX,-250-BX));if(!laneFree(s.x,y,s.y))continue;clearK=70;const ok=yield* go([s.x,y,90]);if(!ok)continue;state.pass++;yield* height(LOW);const t=Math.min(-10,s.y+40)-BX;yield* line([s.x,t,90],70);yield* line([s.x,y,90],70);yield* height(HIGH)}
   clearK=160}
 }
 eye.round=0
}
const count=l=>l.length+' piece'+(l.length===1?'':'s')
function verdict(){
 const there=S.filter(s=>s.where!=='scoop'&&s.where!=='pad'),under=known().filter(isUnder),open_=known().filter(s=>!isUnder(s)),e=state.est
 state.result={total:S.length,seen:S.filter(s=>s.known||s.where==='scoop'&&(s.r1||s.r2||s.known)).length,scoop:S.filter(s=>s.where==='scoop').length,pad:S.filter(s=>s.where==='pad').length,left:there.length,hidden:there.filter(s=>!s.known).length,under:there.filter(s=>s.where==='floor'&&isUnder(s)).length,feet:S.filter(s=>s.where==='foot').length,big:there.filter(s=>s.s>=3&&!isUnder(s)).length,seenUnder:under.length,seenOpen:open_.length}
 return 'I swept up all I could see'+(open_.length?', except '+count(open_)+' I could not get to'+(open_.every(s=>chair.legs.some(l=>hyp(l,[s.x,s.y])<330))?' because of the chair':''):'')+(under.length?'. '+count(under)+' lie'+(under.length===1?'s':'')+' under the fridge or a cabinet, out of my reach':'')+'. But I do not see everything. After two rounds of looking I reckoned on about '+e.all+' pieces; in the end I had noticed '+state.found+'. '+(state.found>e.all*1.05?'So my estimate was too low, and I':'I')+' may still have missed some, the finest most of all. Please put shoes on, check the floor, and vacuum it. The full scoop is too heavy for me. Bare feet, children and animals stay out until then.'
}
/** Warns, goes between the person and the glass, and stays there until the person has left the kitchen. */
function* guard(){
 if(!person.on||person.shod)return
 state.alarm=true;state.keep=560;eye.on=true;stage(0);state.what='Warning';say('“Stop, please. Broken glass. Stay where you are.” It warns at once, from where it stands, before it moves.');yield* P3.wait(1.8)
 if(person.mode==='stand'){
  state.what='Standing guard';say('It goes between the glass and the person, and faces the person.')
  const c=drop.at,a=Math.atan2(person.y-c[1],person.x-c[0])/D;for(const [r,q] of [[1350,0],[1350,-8],[1350,8],[1200,0],[1500,-6],[1200,-14],[1500,10]]){const b=(a+q)*D,p=[c[0]+Math.cos(b)*r,c[1]+Math.sin(b)*r];if(yield* go([p[0],p[1],Math.atan2(person.y-p[1],person.x-p[0])/D]))break}
  yield* P3.wait(.6);say('“Please walk backwards out of the kitchen, and put shoes on.”');yield* P3.wait(1.6);leaveKitchen()
 }
 state.what='Standing guard';say('The person steps back, away from the glass, and leaves. The robot stays between until they are out.');for(let t=0;person.on&&person.y<DOORY[1]&&t<30;t+=TICK)yield
 state.alarm=false
}
/** The report. The person comes back to the edge of the kitchen for it, now with shoes on. */
function* finish(){
 state.checked=true;stage(6);state.what='Waiting for you';say('It is done, and calls: “You can look now. Shoes on, please.”');yield* go([gear.at[0]-60,ROW-420,-60]);yield* height(34);state.lamp=false;eye.on=false
 comeBack();for(let t=0;person.mode!=='wait'&&t<30;t+=TICK)yield
 say(verdict());state.run=false;state.what='Done, please check';state.done=true;stage(7);showResult()
}
function* job(){
 state.run=true;yield* recover()
 if(!drop.done){drop.on=true;stage(0);state.what='A glass breaks';say('A glass slips off the worktop.');while(!drop.done)yield}
 yield* guard()
 state.lamp=true;stage(1);eye.round=1;state.what='Looking, first round';say('Looking for glints with the lamp low over the floor. A piece shows only when one of its edges throws the light back at the camera.');yield* round(1);state.rounds=1
 eye.round=2;state.what='Looking, second round';say('A second round the other way. What both rounds see tells it how much one round misses.');yield* round(-1)
 eye.round=0;state.keep=0;state.est=estimate();const b=spread()||[drop.at[0]-300,-600,drop.at[0]+300,0]
 state.area=[b[0]-60,Math.min(b[1]-60,-700),b[2]+60,0]
 say('It has seen '+state.est.seen+' pieces and reckons there are about '+state.est.all+'.');yield* P3.wait(1.5)
 yield* lanes();yield* setScoop();yield* row('Sweeping along the cabinets into the scoop. A soft tuft on the end of the brush reaches under them.')
 yield* lanes();if(known().some(s=>s.y>=TOP-12&&s.y<0&&s.x<gear.at[0]))yield* row('Once more along the cabinets, for what was left.')
 const spot=[clamp((state.area[0]+state.area[2])/2,200,2200),state.area[1]-240,90];yield* go(spot);yield* swap();yield* padLanes();yield* recheck()
 yield* finish()
}
function* recover(){sim.order=[0,0,0];clearK=160;gear.lift=null;if(sim.arm){if(gear.tool==='none')gear.tool='pad';yield* P3.plantLeg()}else if(sim.leanAim)yield* P3.lean(null);while(!P3.still())yield;yield* height(HIGH)}
function* halt(){const at_=state.stage;state.alarm=false;state.what='Stopping';yield* recover();if(gear.scoop==='on'){yield* height(LOW);const b=bodyPose();gear.at=[b[0]-150-SC.l,b[1]];gear.scoop='set';yield* height(HIGH)}
 yield* height(34);state.run=false;state.what='Stopped';state.stopped=at_;say('Stopped, standing on four feet. The glass is still there: keep out. Press Clear up the glass to go on.')}
/** Goes on after a stop: what was done stays done. */
function* resume(){
 state.run=true;yield* recover();if(state.checked){yield* finish();return}
 yield* guard();state.lamp=true;eye.on=true;state.alarm=false
 if(!state.est){state.keep=560;stage(1);eye.round=1;state.what='Looking, first round';say('Looking for glints again.');if(!state.rounds){yield* round(1);state.rounds=1}eye.round=2;state.what='Looking, second round';yield* round(-1);eye.round=0;state.keep=0;state.est=estimate();const b=spread()||[drop.at[0]-300,-600,drop.at[0]+300,0];state.area=[b[0]-60,Math.min(b[1]-60,-700),b[2]+60,0]}
 if(gear.tool==='brush'){yield* lanes();if(!state.placed)yield* setScoop();stage(3);yield* row('Sweeping along the cabinets into the scoop.');yield* go([clamp((state.area[0]+state.area[2])/2,200,2200),state.area[1]-240,90]);yield* swap()}else if(gear.tool==='none')gear.tool='pad'
 stage(4);yield* padLanes();yield* recheck();yield* finish()
}

// ---- every tick
let tickN=0,airWas=[false,false,false,false]
app.tick=dt=>{
 if(state.run){state.time+=dt}
 if(drop.on&&!drop.done){drop.t+=dt;const h=900-.5*9810*Math.max(0,drop.t-.55)**2;drop.h=h;if(h<=60){drop.done=true;drop.on=false;shatter();person.shock=0;state.moved=true;state.time=0}}
 if(S.length&&S[0].where!=='none'){let f=false;for(const s of S)if(s.where==='fly'){fly(s,dt);f=true}if(f)state.moved=true}
 movePerson(dt);tickN++
 for(let i=0;i<4;i++){if(airWas[i]&&!sim.air[i]&&S.length)footDown(i);airWas[i]=sim.air[i]}
 if(brushDown()&&tickN%4===0&&S.length)pushGlass()
 if(eye.on&&S.length&&tickN%20===0)look()
}

// ---- drawing
const groups={chair:[]},shardObj={}
/** A white and oak kitchen. The run of cabinets, the fridge and the doorway stand where the plan has them; everything else stands where the robot never goes. */
function room(){
 const Q=DECOR,K=DECOR_KITCHEN,x0=-1150,x1=DOORX,W=600,OAK='#c3a077',WALL='#e6e6df',north=e=>e[1]>W-10,on=898,L=1596
 Q.planks({x0,y0:-3900,x1,y1:W,w:168,l:1900,color:'#b69c79',vary:.075,seed:12})
 Q.wall({from:[x1,W],to:[x0,W],h:2450,color:WALL,crown:false,hide:north});Q.wall({from:[x0,W],to:[x0,-3900],h:2450,color:'#c5cdc6',crown:false})
 Q.wall({from:[x1,-3900],to:[x1,W],h:2450,color:WALL,crown:false,openings:[{a:DOORY[0]+3900,b:DOORY[1]+3900,z0:0,z1:2034}]})
 Q.door({at:[x1,(DOORY[0]+DOORY[1])/2,0],turn:-90,w:DOORY[1]-DOORY[0]-8,open:104,side:-1,color:'#f1eee6',handle:'steel',hide:e=>e[0]>x1})
 // the hall behind the doorway
 const hall=e=>e[0]>x1;Q.planks({x0:x1,y0:-3000,x1:x1+1100,y1:1700,w:168,l:1900,color:'#b69c79',vary:.075,seed:3,hide:hall});Q.wall({from:[x1+1100,-3000],to:[x1+1100,1700],h:2450,color:'#c5cdc6',crown:false,hide:hall});Q.picture({at:[x1+1100,-1850,1500],turn:-90,art:'abstract',w:520,h:680,frame:'#c3a077',hide:hall});Q.rug({x0:x1+230,y0:-2900,x1:x1+870,y1:900,style:'stripes',c:['#d9cdb6','#7f938c','#b0563c','#4f6470'],hide:hall})
 // the run of cabinets: door faces at y=-16, toe board at y=KICK, worktop from y=-34
 K.units({at:[0,-16,0],set:KICK+16,plinth:KH,h:860,d:606,style:'flat',color:'#eeefea',plinthColor:'#4d5552',grip:'bar',metal:'steel',list:[{w:532,kind:'door'},{w:532,kind:'drawers'},{w:532,kind:'sinkdoors'}]})
 K.worktop({x0:-14,x1:L+2,y0:-34,y1:W,z:on,color:OAK,hole:[1124,1536,170,510],seed:9});K.sink({at:[1330,340,on],w:412,d:340,deep:170});K.tap({at:[1330,545,on],style:'pull',metal:'black',h:300,reach:190});K.soap({at:[1520,555,on],color:'#7f9aa0'})
 K.tiles({at:[0,W,0],x0:-14,x1:1600,z0:on,z1:1330,w:100,h:100,offset:false,color:'#c9d6d0',vary:.06,wob:1,grout:'#e6e6df',holes:[[870,1590,1140,2000]]})
 // two gas rings let into the worktop, far from where the glass stands
 Q.piece({at:[205,330,on]},to=>{to({color:'#1b1e20',mat:'glass',rough:.12},roundBox([-150,-210,0],[150,210,8],3,2));for(const y of [-95,100])K.burner((m,...g)=>to(m,g.flat().map(q=>P3.moved(q,move(0,0,8)))),0,y,40);to(Q.M.iron,K.grate(-125,-190,125,190,[[0,-95],[0,100]]).map(q=>P3.moved(q,move(0,0,8))));for(const y of [-30,30])K.knobShape((m,...g)=>to(m,g.flat().map(q=>P3.moved(q,mul(move(122,y,8),turnX(-90))))),0,0,0,12)})
 K.pan({at:[205,430,on+40],r:92,h:112,lid:true,turn:120});
 // window over the sink, oak shelves with the rest of the glasses to the left of it
 Q.window({at:[1230,W,1180],w:560,h:800,bars:[1,2],view:'garden',seed:8,hide:north});Q.plant({at:[1030,W-50,1180],h:260,r:48,kind:'herb',seed:4,color:'#e8e2d5',potMat:'ceramic'});Q.plant({at:[1440,W-52,1180],h:190,r:52,kind:'succulent',seed:2})
 for(const z of [1390,1740])K.shelf({at:[400,W,z],w:790,d:215,color:OAK,bracket:'steel'})
 for(let k=0;k<4;k++)for(const y of [150,70])if(!(k===3&&y===70))K.glass({at:[70+k*84,W-y,1418],r:33,h:108})
 K.plates({at:[520,W-108,1418],n:8,r:94,color:'#eef0ec'});K.bowls({at:[700,W-108,1418],n:4,r:66,colors:['#7f938c','#e6e6df','#c9785a','#e6e6df']})
 Q.plant({at:[90,W-110,1768],h:240,r:62,kind:'trailing',seed:6,color:'#e8e2d5',potMat:'ceramic',trail:220});Q.books&&Q.piece({at:[200,W-190,1768]},to=>Q.books(to,0,0,0,260,{seed:14,h:210,colors:['#e6e6df','#7f938c','#c9785a','#4f6470','#d9c7a0']}));K.jug({at:[560,W-105,1768],h:180,color:'#eef0ec',turn:-150});K.canister({at:[700,W-105,1768],r:52,h:130,color:'#7f938c',lid:'wood'})
 K.boards({at:[560,W-8,on],dx:[0,95],list:[[230,350,'#c3a077','r'],[190,290,'#7a5638','h']]});K.kettle({at:[905,455,on],kind:'electric',color:'#33393b',turn:-150});K.paperRoll({at:[1050,500,on]});K.fruit({at:[760,430,on],list:[[0,0,14,38,'#d9a63a','orange'],[74,16,14,36,'#d9a63a','orange'],[34,-52,14,35,'#a9b04a','pear']]});Q.piece({at:[790,425,on]},to=>to({color:'#eef0ec',mat:'ceramic'},Q.lathe(0,0,[[0,0],[80,0],[84,3],[124,12],[127,15],[123,16],[84,9],[0,8]],40)))
 // the fridge over its gap, an oak cupboard above it
 K.fridge({at:[(FRX[0]+FRX[1])/2,-22,0],w:FRX[1]-FRX[0]-8,h:1850,d:612,gap:FGAP,join:700,color:'#e9ebe9',mat:'gloss',rough:.28});K.units({at:[FRX[0]+4,60,0],wall:true,z0:1876,h:2300,d:540,style:'flat',mat:Q.wood(OAK,Q.Z,'oak'),color:OAK,grip:'lip',metal:'steel',list:[{w:592,kind:'doors'}]})
 // west of the cabinets: an open oak shelf; east of the fridge: a console with a lamp, pictures
 Q.bookshelf({at:[-560,445,0],w:760,h:1750,color:OAK,seed:5});Q.plant({at:[-1000,380,0],h:1500,r:150,kind:'fig',color:'#e8e2d5',potMat:'ceramic'})
 Q.cabinet({at:[2960,420,0],w:1050,d:340,h:760,color:OAK,front:'#eeefea',knob:'wood',rows:[['c','c','c']],legs:150});Q.tableLamp({at:[2590,420,760],on:true,color:'#7f938c',h:420});scene.lamps.push({p:[2590,330,1030],color:'#ffd9a0',power:.45,reach:1100});Q.flowers({at:[3270,430,760],h:420,color:'#e8e2d5',c:['#f3efe2','#e0b13f','#c9785a']});Q.bookStack({at:[2930,420,760],turn:8,colors:['#4f6470','#e6e6df','#c9785a']})
 Q.picture({at:[2790,W,1500],art:'hills',w:430,h:560,frame:'#c3a077'});Q.picture({at:[3250,W,1500],art:'leaf',w:430,h:560,frame:'#c3a077'});Q.socket({at:[2320,W,300]});Q.socket({at:[120,W-7,1090],gang:2})
 K.pendant({at:[2050,-3150,1500],style:'rattan',color:'#b98a5c',cord:0,visible:false})
 // a bench with cushions and hooks on the east wall, beside the door
 Q.piece({at:[x1-190,-760,0],turn:-90},to=>{const w=Q.wood(OAK,Q.X);to(w,roundBox([-460,-170,410],[460,170,442],6,2),roundBox([-400,-14,150],[400,14,176],4,1));to(Q.wood(OAK,Q.Z),...[[-400,-130],[400,-130],[400,130],[-400,130]].map(([a,b])=>Q.taper(a,b,0,412,13,20,Math.sign(a)*18,Math.sign(b)*12)));to({color:'#7f938c',mat:'linen'},Q.puff([-440,-165,442],[440,165,494],22,8,3,2));to({color:'#c9785a',mat:'knit'},P3.moved(Q.pillow(360,360,120,{seed:4}),mul(move(-250,70,662),turnX(-16))))})
 Q.piece({at:[x1,-760,1640],turn:-90,cast:false},to=>{to(Q.wood(OAK,Q.X),roundBox([-420,-22,-40],[420,0,40],6,2));for(let k=0;k<5;k++)to(Q.wood(OAK,Q.Y),P3.moved(Q.lathe(0,0,[[0,0],[11,0],[10,50],[16,62],[16,70],[0,74]],16),mul(move(-330+k*165,-20,0),turnX(82))))})
 Q.piece({at:[x1-70,-600,1650],turn:-90},to=>{to({color:'#4f6470',mat:'denim'},Q.sheet(30,24,(u,v)=>{const w=70+150*Math.min(1,v*2.4),a=(u-.5)*Math.PI;return [Math.sin(a)*w,-Math.cos(a)*(26+34*Math.min(1,v*2))-8*Math.sin(u*26)*v,-v*860+14*Math.cos(a*2)*(1-v)]}))})
 // the charging place: a rubber mat, the dock with its two contacts and a light
 put(roundBox([2740,-1010,0],[3000,-790,5],2,2),{color:'#59666a',mat:'rubber',cast:false});{const r=[];for(let y=-996;y<-800;y+=14)r.push(box([2752,y,4.6],[2976,y+6,5.8]));put(merge(r),{color:'#6b797d',mat:'rubber',cast:false})}
 Q.piece({},to=>{to({color:'#e9ebe6',mat:'plastic'},P3.moved(K.loft([K.rrect(0,0,50,220,14,0),K.rrect(0,0,50,220,14,96),K.rrect(3,0,42,208,14,114),K.rrect(6,0,28,190,10,120)],true,true),move(3015,-900,0)));to(Q.M.brass,...[-34,34].map(y=>roundBox([2987,-900+y-9,46],[2991,-900+y+9,64],1.5,1)));to({color:'#94edbd',mat:'flat',emit:1.2},roundBox([2988.5,-914,86],[2991,-886,90],1,1));to(Q.M.black,tube([[3040,-900,14],[3110,-880,4],[3240,-700,3.5],[3420,-420,3.5],[3660,60,3.5],[3690,300,60]],3.2,6))})
 scene.centre=[1350,-900,400];scene.radius=2900;scene.sun=P3.norm([-.45,-.75,1]);scene.sky='#e8e6df';scene.panes={u:0,z:700,w:1500,h:1500,far:1270,cols:2,rows:2,k:.42}
}
/** The chair: square legs where the plan has them, a bent back, a woven seat. Its back is on the south side. */
function drawChair(){
 remove(groups.chair);if(!chair.on||!live)return;const Q=DECOR,K=DECOR_KITCHEN,[cx,cy]=chair.c,h=hurt/2,OAK='#8a6240',Wz=Q.wood(OAK,Q.Z),lx=185
 groups.chair.push(...Q.piece({at:[cx,cy,0]},to=>{
  const leg=(x,y,top,b=0)=>K.loft([K.rrect(x,y,22,22,5,0),K.rrect(x,y,24,24,5,30),K.rrect(x,y,hurt,hurt,7,330),K.rrect(x,y,hurt,hurt,7,430),...(top>500?[K.rrect(x,y-b*.3,26,28,8,620),K.rrect(x,y-b,22,24,8,top-12),K.rrect(x,y-b,16,18,6,top)]:[])],true,true)
  to(Wz,leg(-lx,lx,430),leg(lx,lx,430),leg(-lx,-lx,860,34),leg(lx,-lx,860,34));to(Q.wood(OAK,Q.X),...[lx,-lx].map(y=>roundBox([-lx+h,y-9,372],[lx-h,y+9,428],3,1)));to(Q.wood(OAK,Q.Y),...[-lx,lx].map(x=>roundBox([x-9,-lx+h,372],[x+9,lx-h,428],3,1)))
  const back=(z0,z1,o)=>K.loft([...Array(15)].map((_,k)=>{const u=k/14*2-1,x=u*(lx+22),y=-lx-26-34*(1-u*u)+o,z=(z0+z1)/2,e=(z1-z0)/2*(1-.22*u*u);return [[x,y-8,z-e+6],[x,y-4,z-e],[x,y+4,z-e],[x,y+8,z-e+6],[x,y+8-4,z+e-6],[x,y+4-4,z+e],[x,y-4-4,z+e],[x,y-8-4,z+e-6]]}),true,true)
  to(Q.wood(OAK,Q.X),back(690,850,0));const seat=[];for(let k=0;k<27;k++)seat.push(tube([[-205,-205+k*15.8,447],[0,-205+k*15.8,441],[205,-205+k*15.8,447]],7.2,6));to({color:'#d8c49a',mat:'wicker'},seat);to(Q.wood(OAK,Q.X),tube(K.rrect(0,0,424,424,24,443),13,8,true))
 }))
}
const T={brush:[],pad:[],scoop:[],lamp:[]}
function tools(){
 const B=T.brush,x=BX,DARK='#2f3538'
 const tuft=[];for(let y=-HALF+4;y<=HALF-3;y+=7)for(const u of [-9,-3])tuft.push(tube([[x+u-2,y,-14],[x+u+1,y+R(-1.5,1.5),-LOW]],1.9,5))
 for(let k=0;k<9;k++)tuft.push(tube([[x-8,HALF-4+k,-16],[x-2+k,HALF+18+k*2,-22],[x+k,HALF+TUFT-9+k,-LOW+1]],1.1,5))
 B.push(put(merge([roundBox([x-13,-HALF,-15],[x+2,HALF,0],4,2),cylinder([x-6,18,2],[x-6,42,2],3.4,10),box([x-9,16,-2],[x-3,19,4]),box([x-9,41,-2],[x-3,44,4])]),{color:'#ee6a24',mat:'plastic'}),put(merge(tuft),{color:'#4a433c',mat:'plastic',rough:.7}))
 T.pad.push(put(merge([roundBox([x-34,-HALF,-20],[x,HALF,-10],3,2),cylinder([x-6,18,2],[x-6,42,2],3.4,10),box([x-9,16,-12],[x-3,19,4]),box([x-9,41,-12],[x-3,44,4])]),{color:'#2f8a8f',mat:'plastic'}));T.pad.cloth=put(roundBox([x-36,-HALF-2,-LOW],[x+2,HALF+2,-19],5,3),{color:'#8fc6d6',mat:'velvet'});T.pad.push(T.pad.cloth)
 // the holder on the body, with the lamp at both ends
 T.hold=put(merge([tube([[66,-30,12],[110,-34,20],[x-22,-60,10],[x-22,-60,-4]],3.4,8),tube([[66,30,12],[110,34,20],[x-22,60,10],[x-22,60,-4]],3.4,8),tube([[x-22,-122,-4],[x-22,122,-4]],3.6,8)]),{color:DARK,shine:.3})
 T.lamp.push(put(merge([roundBox([x-28,-134,-12],[x-12,-112,2],3,2),roundBox([x-28,112,-12],[x-12,134,2],3,2)]),{color:'#fff2c4',emit:.1,shine:.3}))
 T.beacon=put(cushion([-52,0,72],[13,13,12],1,1,12),{color:'#ffb02e',emit:.1,shine:.4});T.bpost=put(cylinder([-52,0,54],[-52,0,64],5,10),{color:DARK})
 // scoop: x from its mouth to its back, y across
 const w=SC.w/2,l=SC.l,P=[],I=[],quad=(a,b,c,d)=>{const o=P.length/3;P.push(...a,...b,...c,...d);I.push(o,o+1,o+2,o,o+2,o+3)};quad([0,-w,.6],[l,-w,3],[l,w,3],[0,w,.6]);quad([l,-w,3],[l+8,-w,SC.h],[l+8,w,SC.h],[l,w,3]);for(const s of [-1,1])quad([0,s*w,.6],[l,s*w,3],[l+8,s*w,SC.h],[20,s*w,SC.h*.7])
 T.scoop.push(put({p:P,i:I},{color:'#d9482c',mat:'plastic',rough:.32}),put(tube([[l+4,-26,18],[l+22,-22,24],[l+22,22,24],[l+4,26,18]],3.6,8),{color:DARK}))
 T.hook=put(merge([tube([[-66,-14,16],[-120,-14,20],[-139,-14,2]],3.2,8),tube([[-66,14,16],[-120,14,20],[-139,14,2]],3.2,8)]),{color:DARK,shine:.3})
 // the glass: clear, drawn after the rest; the hidden copies only throw a shadow
 const none={p:[0,0,0,1,0,0,0,1,0],i:[0,1,2]};shardObj.o=live?DECOR_KITCHEN.clear(none,{dynamic:true,tint:'#d3ece6',a:.07,edge:1.15,sparkle:5}):{mesh:{}};shardObj.dark=put(none,{hide:()=>true,dynamic:true})
 const cup_=live&&DECOR.lathe(0,0,[[0,0],[27,0],[28.4,3],[33,106],[32.2,108],[31,106],[27,13],[0,11]],40);drop.obj=live?DECOR_KITCHEN.clear(cup_,{tint:'#cfe4df',a:.12,edge:.6}):{};drop.dark=live?put(cup_,{hide:()=>true}):{}
 if(live)figure.build()
}
function drawShards(){
 state.moved=false;const P=[],I=[]
 for(const s of S){
  let x=s.x,y=s.y,z=s.z,tilt=0;if(s.where==='pad'||s.where==='foot'||s.where==='none')continue;if(s.where==='scoop'){x=gear.at[0]+s.sx;y=gear.at[1]+s.sy;z=s.h0}
  // broken edges are sharp and slanted; the big pieces are still bent like the wall of the glass they came from
  const c=Math.cos(s.a),q=Math.sin(s.a),o=P.length/3,n=s.p.length,fat=s.s<2?1.5:1,bend=s.kind==='big'?Math.min(9,s.s*s.s/70):0,rise=u=>bend*Math.max(0,1-(u*u)/(s.s*s.s));tilt=s.where==='fly'&&s.z>1?Math.sin(s.a*2)*.8:0
  const pt=(u,v,h)=>P.push(x+(u*c-v*q)*fat,y+(u*q+v*c)*fat,z+h+rise(u)+u*tilt),cut=k=>.80+.17*((k*7+Math.floor(s.s*13))%5)/5
  for(const [u,v] of s.p)pt(u,v,0);s.p.forEach(([u,v],k)=>pt(u*cut(k),v*cut(k),s.h));pt(0,0,s.kind==='base'?s.h*.62:s.h)
  for(let k=0;k<n;k++){const j=(k+1)%n;I.push(o+2*n,o+n+k,o+n+j,o+k,o+j,o+n+j,o+k,o+n+j,o+n+k)}
 }
 if(I.length){refresh(shardObj.o.mesh,{p:P,i:I});refresh(shardObj.dark.mesh,{p:P,i:I})}shardObj.o.visible=shardObj.dark.visible=I.length>0
}
function showAll(){
 const base=P3.robotBase(),tip=sim.arm?at(frames(0,sim.q[0])[2],[70,0,5]):null,hang=[BX-6,30,2]
 for(const n of ['brush','pad']){let M;if(gear.lift===n&&tip)M=mul(base,move(tip[0]-hang[0],tip[1]-hang[1],tip[2]-hang[2]));else if(gear.tool===n)M=base;else M=mul(base,n==='pad'?move(-(BX-18)+22,0,60+LOW):move(-(BX-6)-22,0,60+LOW));for(const o of T[n])o.model=M}
 T.hold.model=T.bpost.model=T.beacon.model=T.hook.model=base;for(const o of T.lamp)o.model=base
 const blink=state.alarm&&Math.floor(performance.now()/260)%2===0;T.beacon.emit=blink?1.6:.05;for(const o of T.lamp)o.emit=state.lamp?1.3:.05
 const SM=gear.scoop==='on'?mul(base,move(-150-SC.l,0,-LOW)):move(gear.at[0],gear.at[1],0);for(const o of T.scoop)o.model=SM
 drop.obj.visible=!drop.done;const h=drop.done?0:(drop.h??898),k=drop.on?Math.min(1,drop.t/.55):0,fall=drop.on?Math.max(0,drop.t-.55):0,ya=drop.on?20+(drop.at[1]-20)*Math.min(1,k*.35+fall*1.6):60;drop.obj.model=mul(move(drop.at[0],ya,Math.max(40,h)),turnX(drop.on?k*50+fall*260:0));drop.dark.model=drop.obj.model;drop.dark.visible=drop.obj.visible
 scene.lamps.length=1;if(state.lamp)for(const y of [-1,1]){const p=at(base,[BX+26,y*96,2]);scene.lamps.push({p:[p[0],p[1],Math.max(16,p[2])],color:'#fff0c4',power:.55,reach:620})}if(blink)scene.lamps.push({p:at(base,[-52,0,96]),color:'#ff9a2e',power:.9,reach:520})
 if(person.on&&!(app.paused&&figure.J))figure.pose(personPose());figure.show(person.on,person.shod)
 if(state.moved)drawShards()
}
function showResult(){
 if(!live)return;const e=$('#result'),r=state.result;if(!r){e.innerHTML='<li>Not known until the end.</li>';$('#truth').hidden=true;return}
 $('#truth').hidden=false;e.innerHTML=[['Really broken into',count(S)],['In the scoop',r.scoop+', '+Math.round(state.scooped)+' g'],['Stuck to the damp pad',r.pad],['Still there',r.left+(r.under?', '+(r.under===r.left?'all':r.under)+' of them under the fridge or cabinets':'')],['Still there and not noticed',r.hidden],['Bigger than 3 mm, on the open floor',r.big],['On the robot’s own feet',r.feet],['Times a foot came down on a piece',state.trod+state.trodKnown]].map(([a,b])=>'<li>'+a+': <strong>'+b+'</strong></li>').join('')
}

// ---- a new accident
function fresh(n){
 seed=n??Math.floor(Math.random()*1e9);state.seed=seed;for(let k=0;k<5;k++)rnd()
 drop.at=[R(450,1350),R(-420,-150)];Object.assign(drop,{on:false,done:false,t:0,h:898});S=[]
 chair.on=rnd()<.7;chair.legs=[];if(chair.on){for(let k=0;k<50;k++){chair.c=[R(200,1900),R(-1500,-850)];if(Math.abs(chair.c[0]-drop.at[0])>120)break}const [x,y]=chair.c;chair.legs=[[x-185,y+185],[x+185,y+185],[x-185,y-185],[x+185,y-185]]}
 placePerson();gear.tool='brush';gear.scoop='park';gear.at=[PARK,ROW];gear.lift=null;gear.load=0;for(const l of stuck)l.length=0
 Object.assign(state,{run:false,time:0,what:'Waiting',found:0,scooped:0,padded:0,pushed:0,moved:true,mapDirty:true,steps:0,trod:0,trodKnown:0,pass:0,keep:0,rounds:0,placed:false,lamp:false,alarm:false,reveal:false,est:null,result:null,looks:[],area:null,done:false,checked:false,stopped:null})
 eye.on=false;eye.round=0;app.job=null;set.height=34;P3.teleport(...DOCK);airWas=[false,false,false,false];drawChair();showResult()
}

// ---- the page
// The first view is wide while the person is there, and moves closer for the work, as long as nobody has turned the camera
const WORK={az:-100,el:19,dist:4300,at:[1500,-560,360]}
const VIEWS={Kitchen:{az:-113,el:17,dist:5250,at:[2230,-860,480],glide:true},'By the glass':{az:-72,el:24,dist:2100,at:[0,0,30],glass:true},'Under the fridge':{az:-104,el:4,dist:1500,at:[1820,-200,70]},'From above':{az:-90,el:87,dist:4600,at:[1150,-1050,0]},'Robot’s eye':{eye:true}}
const cam={follow:false,auto:true,eye:false,shown:0,glide:true,last:null,near:0}
const nowView=()=>[view.az,view.el,view.dist,...view.at]
/** Wide or close, and the way between them in about three seconds. */
function glide(dt){
 if(!cam.glide)return;if(cam.last&&nowView().some((v,k)=>Math.abs(v-cam.last[k])>1e-3)){cam.glide=false;return}
 const aim=drop.done&&!person.on&&!state.checked?1:0;cam.near+=clamp(aim-cam.near,-dt/3,dt/3);const u=ease(cam.near),a=VIEWS.Kitchen,q=k=>a[k]+(WORK[k]-a[k])*u
 Object.assign(view,{az:q('az'),el:q('el'),dist:q('dist'),at:mix(a.at,WORK.at,u)});cam.last=nowView()
}
function marks(){
 $('#pause').textContent=app.paused?'Play':'Pause';$('#follow').setAttribute('aria-pressed',cam.follow);$('#labels').setAttribute('aria-pressed',scene.showLabels);$('#truth').setAttribute('aria-pressed',state.reveal)
 document.querySelectorAll('#speeds button').forEach(b=>b.setAttribute('aria-pressed',b.textContent==='×'+app.speed))
 document.querySelectorAll('#colors button').forEach((b,k)=>b.setAttribute('aria-pressed',k===P3.finish))
}
function page(){
 P3.buttons('#views',Object.keys(VIEWS),n=>{const v=VIEWS[n];cam.eye=!!v.eye;bot.visible=!cam.eye;cam.follow=false;cam.glide=!!v.glide;cam.last=null;view.fov=cam.eye?60:30;if(cam.eye){view.min=60}else{view.min=350;Object.assign(view,{az:v.az,el:v.el,dist:v.dist,at:v.glass?[drop.at[0],drop.at[1]-80,20]:v.at.slice()})}marks()})
 P3.buttons('#speeds',['×1','×2','×4','×10'],n=>{app.speed=+n.slice(1);marks()})
 P3.buttons('#colors',['Clay','Sage','Graphite'],n=>{P3.finish=['Clay','Sage','Graphite'].indexOf(n);marks()})
 $('#steps').innerHTML=STEPS.map(s=>'<li>'+s+'</li>').join('')
 $('#pause').onclick=()=>{app.paused=!app.paused;marks()}
 $('#follow').onclick=()=>{if(cam.eye)document.querySelector('#views button').click();cam.follow=!cam.follow;cam.glide=false;cam.auto=true;if(cam.follow){view.dist=Math.min(view.dist,1700);view.el=clamp(view.el,20,40)}marks()}
 $('#labels').onclick=()=>{scene.showLabels=!scene.showLabels;marks()}
 $('#plus').onclick=()=>P3.zoom(1/1.2);$('#minus').onclick=()=>P3.zoom(1.2)
 $('#go').onclick=()=>{if(state.run)return;app.paused=false;marks();if(state.done){say('This one is done and waits for a person. Press Another glass for a new accident.');return}P3.run(drop.done?resume:job)}
 $('#stop').onclick=()=>{if(state.done)return;if(drop.on){say('The glass is already falling.');return}P3.run(halt)}
 $('#again').onclick=()=>{fresh();marks();stage(-1);hello()}
 $('#truth').onclick=()=>{state.reveal=!state.reveal;marks()}
 let from=null
 stage_.addEventListener('pointerdown',e=>{from=[e.clientX,e.clientY]});stage_.addEventListener('pointermove',e=>{if(from&&Math.hypot(e.clientX-from[0],e.clientY-from[1])>6)cam.auto=false});stage_.addEventListener('pointerup',()=>{from=null})
 scene.labels=[{p:()=>drop.done?[drop.at[0],drop.at[1],5]:null,text:'The glass broke here',dx:-190,dy:-60},{p:[(FRX[0]+FRX[1])/2,-22,FGAP],text:'Gap under the fridge, 2.2 cm: it can look in, not reach in',dx:-60,dy:-90},{p:[500,-8,60],text:'Recess under the cabinets',dx:-230,dy:-70},
  {p:()=>gear.scoop==='on'?null:[gear.at[0]+90,gear.at[1],20],text:'Scoop',dx:40,dy:50},{p:()=>at(P3.robotBase(),[BX,-100,-10]),get text(){return gear.tool==='pad'?'Damp pad':'Brush, 28 cm wide'},dx:-150,dy:50},{p:()=>at(P3.robotBase(),CAM),text:'Camera; the lamps are beside the brush, 2 cm up',dx:40,dy:-80},{p:()=>chair.on?[chair.c[0],chair.c[1],450]:null,text:'Chair: it cannot move it',dx:40,dy:-50},{p:()=>person.on&&person.x<DOORX+100?[person.x,person.y,person.shod?90:80]:null,get text(){return person.shod?'Shoes on now':'Somebody in socks'},dx:40,dy:50}]
 app.speed=2;marks();stage(-1);hello()
}
const stage_=typeof document!=='undefined'?$('#stage'):null
const hello=()=>say('A glass stands too near the edge. Press Drop the glass. Every time it breaks into other pieces.')
const clock=t=>Math.floor(t/60)+':'+String(Math.floor(t%60)).padStart(2,'0')
app.frame=dt=>{
 showAll();const go_=$('#go'),t=drop.done||drop.on?'Clear up the glass':'Drop the glass';if(go_.textContent!==t)go_.textContent=t
 if(cam.eye){const M=P3.robotBase(),c=at(M,CAM),a=bodyPose()[2];view.az=a+180;view.el=7;view.dist=300;view.at=[c[0]+Math.cos(a*D)*298,c[1]+Math.sin(a*D)*298,c[2]-36]}
 else if(cam.follow){const k=1-Math.exp(-dt/.4),b=at(P3.robotBase(),[80,0,0]);view.at=[view.at[0]+(b[0]-view.at[0])*k,view.at[1]+(b[1]-view.at[1])*k,view.at[2]+(30-view.at[2])*k];if(cam.auto){const w=-90+clamp(wrap(sim.pose[2]+90+40),-60,60)*.6;view.az+=wrap(w-view.az)*(1-Math.exp(-dt/1.6))}}
 glide(dt);const now=performance.now()
 if(now-cam.shown>150){cam.shown=now;const e=state.est;P3.stats([['Time since it broke',drop.done?clock(state.time):'–'],['Pieces noticed',String(state.found)],['Its own estimate',e?'about '+e.all:'–'],['In the scoop',Math.round(state.scooped)+' g'],['Slivers wiped up',String(state.padded)],['Now',state.what]])}
}
/** Light fan of the lamp, a flash for every piece noticed, and the marks. Drawn over the picture. */
app.overlay=fg=>{
 if(live)DECOR_KITCHEN.clearPass()
 const P=P3.project,M=P3.robotBase()
 if(state.lamp&&!cam.eye){const o=at(M,[BX-20,0,0]),a=bodyPose()[2]*D,pts=[[o[0],o[1],1]];for(let k=-6;k<=6;k++){const b=a+k*6*D;pts.push([o[0]+Math.cos(b)*760,Math.min(-1,o[1]+Math.sin(b)*760),1])}
  const s=pts.map(P);if(s.every(q=>q)){const g=fg.createRadialGradient(s[0][0],s[0][1],4,s[0][0],s[0][1],Math.max(30,Math.hypot(s[7][0]-s[0][0],s[7][1]-s[0][1])));g.addColorStop(0,'#fff6c8a8');g.addColorStop(1,'#fff6c800');fg.fillStyle=g;fg.beginPath();s.forEach((q,k)=>k?fg.lineTo(q[0],q[1]):fg.moveTo(q[0],q[1]));fg.closePath();fg.fill()}}
 for(const s of S){
  if(s.where!=='floor')continue;const p=P([s.x,s.y,s.h]);if(!p)continue
  if(s.flash>0){const r=4+10*s.flash;fg.strokeStyle='#ffffff';fg.lineWidth=1.6;fg.beginPath();for(const [u,v] of [[1,0],[0,1]]){fg.moveTo(p[0]-u*r,p[1]-v*r);fg.lineTo(p[0]+u*r,p[1]+v*r)}fg.stroke();if(!app.paused)s.flash=Math.max(0,s.flash-.06)}
  if(s.known){fg.strokeStyle='#0b7a63';fg.lineWidth=1.5;fg.beginPath();fg.arc(p[0],p[1],s.s>9?6.5:4,0,7);fg.stroke()}
  else if(state.reveal){fg.fillStyle='#d3261c';fg.beginPath();fg.arc(p[0],p[1],s.s>3?4.5:3,0,7);fg.fill()}
 }
}
if(live){const all=DECOR_KITCHEN.gather();room();all.join()}tools();fresh(live?undefined:1)
Object.assign(view,{az:VIEWS.Kitchen.az,el:VIEWS.Kitchen.el,dist:VIEWS.Kitchen.dist,at:VIEWS.Kitchen.at.slice(),min:350,max:9000})
if(live){page();P3.start()}
return {leaveKitchen,comeBack,figure,personPose,state,drop,gear,chair,person,eye,fresh,job,halt,resume,estimate,known,HOOKQ,get S(){return S},step:(s,until)=>{for(let t=0;t<s;t+=TICK){if(app.job){if(app.job.next().done)app.job=null}P3.stepRobot(TICK);app.tick(TICK);if(until&&until())return true}return false}}
})()
if(typeof module!=='undefined'&&module)module.exports=GLASS
