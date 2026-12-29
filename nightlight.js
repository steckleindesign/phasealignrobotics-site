'use strict'
// Lights the way at 3 am: a dark home, somebody who has to get up, and a robot that walks ahead with two small hooded lamps.
// Loaded after play3d.js. mm, degrees, z up; x east, y north. What is worked out here: how much light reaches every spot from where the
// lamps are, with the shadows; the footsteps; what lies in the way and how it is pushed aside; how far the robot keeps from the feet.
const NIGHTLIGHT=(()=>{
const {box,roundBox,cushion,cylinder,ring,tube,merge,refresh,view,scene,bot,app,TICK,mix,wrap}=P3
const live=!!gl,put=live?P3.put:(g,o={})=>({model:P3.ONE,visible:true,rgb:[0,0,0],mesh:{},...o,paint(){}})
let seed=(Math.random()*2**31)|0
const rnd=()=>{seed=seed+0x6D2B79F5|0;let t=Math.imul(seed^seed>>>15,1|seed);t=t+Math.imul(t^t>>>7,61|t)^t;return ((t^t>>>14)>>>0)/4294967296}
const between=(a,b)=>a+(b-a)*rnd(),chance=p=>rnd()<p,pick=a=>a[Math.floor(rnd()*a.length)],bell=()=>Math.sqrt(-2*Math.log(1-rnd()))*Math.cos(2*Math.PI*rnd())
const gap2=(a,b)=>Math.hypot(a[0]-b[0],a[1]-b[1])
// ---- a person who can be posed: one smooth skin over a set of bones, bent by the bones every time the pose changes.
// A stand-in for scale and distance, not a model of a person. mm. In its own rest pose it stands, faces -y, side 1 is at +x.
// Pose: {at:[x,y,z] pelvis, up, lat (pelvis: towards the chest, towards side 1), upC, latC (chest), upH, latH (head),
//        hands:[{to,pole,dir,palm}×2], feet:[{to,pole,dir}×2], sh:[[x,y,z]×2] shift of the shoulders}; index 0 is side 1.
const FIG=FIGURE                                           // the person: play3d-figure.js
// ================= the home: bedroom, hall with the bathroom behind it, kitchen, in one row. x east, y north, z up, mm. =================
const X0=-3400,X1=5200,Y0=-1500,Y1=1500,WALL_H=2400
const BED={x0:-3050,x1:-1850,y0:-520,y1:1480,z:500},STAND=[-1800,1130,-1440,1480]
const DOOR1=[-1350,-500],HALLN=-200,DOOR2=[1450,2250],OPEN3=[-1400,-300]                    // bedroom door (y from, to), hall's north wall, bathroom door (x from, to), way into the kitchen
const COUNTER=[3300,880,5200,1500],DINER=[4250,-1150,4950,-450]
const TUB=[60,740,1330,1500],BASIN=[1420,1080,1960,1500],LOO=[2150,860,2530,1500]
const walls=[                                              // [x0,y0,x1,y1,where]
 [X0-100,Y1,X1+100,Y1+100,'north'],[X0-100,Y0-100,X1+100,Y0,'south'],[X0-100,Y0,X0,Y1,'west'],[X1,Y0,X1+100,Y1,'east'],
 [-100,DOOR1[1],0,Y1,'inner'],[-100,Y0,0,DOOR1[0],'inner'],[0,HALLN,DOOR2[0],HALLN+100,'inner'],[DOOR2[1],HALLN,2600,HALLN+100,'inner'],
 [2600,OPEN3[1],2700,Y1,'inner'],[2600,Y0,2700,OPEN3[0],'inner']]
const furniture=[[BED.x0,BED.y0,BED.x1,BED.y1],STAND,[-3400,-1500,-2300,-1050],COUNTER,TUB,BASIN,LOO,[-150,DOOR1[1],-100,DOOR1[1]+820],...[[DINER[0]+30,DINER[1]+30],[DINER[2]-30,DINER[1]+30],[DINER[0]+30,DINER[3]-30],[DINER[2]-30,DINER[3]-30]].map(([x,y])=>[x-25,y-25,x+25,y+25])]
// ================= getting about =================
const G={c:50,x:X0,y:Y0,w:Math.round((X1-X0)/50),h:Math.round((Y1-Y0)/50)},ROBOT_R=172
const cellOf=(x,y)=>clamp(Math.floor((y-G.y)/G.c),0,G.h-1)*G.w+clamp(Math.floor((x-G.x)/G.c),0,G.w-1),midOf=k=>[G.x+(k%G.w+.5)*G.c,G.y+(((k/G.w)|0)+.5)*G.c]
const roomTo=(b,x,y)=>Math.hypot(Math.max(b[0]-x,0,x-b[2]),Math.max(b[1]-y,0,y-b[3]))
/** Squares of the floor where a round thing of radius r cannot stand. */
function floorMap(rects,r=ROBOT_R){
 const shut=new Uint8Array(G.w*G.h),I=x=>clamp(Math.floor((x-G.x)/G.c),0,G.w-1),J=y=>clamp(Math.floor((y-G.y)/G.c),0,G.h-1)
 for(const b of rects)for(let j=J(b[1]-r);j<=J(b[3]+r);j++)for(let i=I(b[0]-r);i<=I(b[2]+r);i++)if(roomTo(b,G.x+(i+.5)*G.c,G.y+(j+.5)*G.c)<r)shut[j*G.w+i]=1
 return shut
}
function route(shut,a,b){                                  // A* over the squares, then pulled straight
 const near=p=>{let s=cellOf(...p);if(!shut[s])return s;let best=1e9,n=-1;for(let k=0;k<shut.length;k++)if(!shut[k]){const e=gap2(midOf(k),p);if(e<best){best=e;n=k}}return n}
 const s=near(a),t=near(b),g=new Float32Array(shut.length).fill(1e9),prev=new Int32Array(shut.length).fill(-1),tm=midOf(t),bins=[],push=(k,f)=>{const q=Math.floor(f/40);(bins[q]=bins[q]||[]).push(k)}
 g[s]=0;push(s,gap2(midOf(s),tm));const done=new Uint8Array(shut.length)
 out:for(let q=0;q<bins.length;q++){const l=bins[q];if(!l)continue;for(let n=0;n<l.length;n++){const k=l[n];if(done[k])continue;done[k]=1;if(k===t)break out;const i=k%G.w,j=(k/G.w)|0
  for(let u=-1;u<2;u++)for(let v=-1;v<2;v++){if(!u&&!v||i+u<0||j+v<0||i+u>=G.w||j+v>=G.h)continue;const o=k+v*G.w+u;if(shut[o]||shut[k+u]||shut[k+v*G.w])continue;const e=g[k]+(u&&v?70.7:50);if(e<g[o]-.01){g[o]=e;prev[o]=k;push(o,Math.max(e+gap2(midOf(o),tm),q*40))}}}}
 if(g[t]>1e8)return null
 const pts=[[b[0],b[1]]];let k=t;while(prev[k]>=0){k=prev[k];pts.push(midOf(k))}pts.push([a[0],a[1]]);pts.reverse();if(shut[cellOf(...b)])pts[pts.length-1]=tm
 const open=(p,q)=>{const n=Math.ceil(gap2(p,q)/20)||1;for(let m=0;m<=n;m++)if(shut[cellOf(p[0]+(q[0]-p[0])*m/n,p[1]+(q[1]-p[1])*m/n)])return false;return true}
 const w=[pts[0]];for(let i=0;i<pts.length-1;){let j=pts.length-1;while(j>i+1&&!open(pts[i],pts[j]))j--;w.push(pts[j]);i=j}return w
}
const wayLength=w=>w.slice(1).reduce((s,p,k)=>s+gap2(p,w[k]),0)
/** As P3.rein, in finer steps: the fastest the legs can do of a wanted motion (reach, joint limits, servo speed). */
const reined=new Map()
function pull(v){
 const q=[Math.round(v[0]/20)*20,Math.round(v[1]/20)*20,Math.round(v[2]/24)*24],key=[set.rate,set.step,set.height,set.stance,...q].join()
 if(!reined.has(key)){let k=1;if(q.some(x=>x))while(k>.2&&!check(1,q.map(x=>x*k)).ok)k*=.9;reined.set(key,k)}
 const k=reined.get(key);return v.map(x=>x*k)
}
/** Follow a line of points, looking where it goes, and stop at the last one. stop(): give up on the way when this is true. Returns whether it got there. */
function* follow(pts,face,top=200,stop=()=>false,ahead=true){
 const c=[0];for(let k=1;k<pts.length;k++)c.push(c[k-1]+gap2(pts[k],pts[k-1]))
 const full=c[c.length-1],spot=s=>{s=clamp(s,0,full);let k=1;while(k<c.length-1&&c[k]<s)k++;const t=(s-c[k-1])/((c[k]-c[k-1])||1);return [pts[k-1][0]+(pts[k][0]-pts[k-1][0])*t,pts[k-1][1]+(pts[k][1]-pts[k-1][1])*t]}
 let done=0
 for(let n=0;n<240*90&&full>20;n++){
  if(stop()){sim.order=[0,0,0];return false}
  const p=sim.pose;for(let k=0;k<6;k++){if(done<full&&gap2(spot(done+4),p)<=gap2(spot(done),p))done+=4;else break}
  if(full-done<14)break
  const g=spot(done+70),e=toBody(p,g),l=Math.hypot(...e)||1,h=spot(done+130),near=full-done<150,want=near||!ahead?face:Math.atan2(h[1]-p[1],h[0]-p[0])/D,da=wrap(want-p[2])
  const v=Math.min(top,(full-done)*2+20)*(Math.abs(da)>60&&ahead&&!near?.3:1);sim.order=pull([e[0]/l*v,e[1]/l*v,Math.abs(da)<(ahead?8:25)?0:clamp(da*2.4,-70,70)]);yield
 }
 for(let n=0;!P3.drive([pts[pts.length-1][0],pts[pts.length-1][1],face],Math.min(80,top),10+n/60,4+n/200);n++){if(stop()){sim.order=[0,0,0];return false}yield}
 sim.order=[0,0,0];return true
}
// ================= a person who walks: the feet are put down one at a time and stay where they are =================
const HIP=888,ANK=70,wk={x:0,y:0,a:0,v:0,feet:[[0,0],[0,0]],turn:[0,0],swing:null,last:1,way:null,done:0,sway:0,bob:0}
const sideAt=(x,y,a,k,w=88)=>{const s=k?-1:1,c=Math.cos(a*D),q=Math.sin(a*D);return [x-q*w*s,y+c*w*s]}      // k 0: left foot, 1: right foot; heading a, 0 = east
function standAt(x,y,a){Object.assign(wk,{x,y,a,v:0,swing:null,way:null,done:0});wk.feet=[0,1].map(k=>sideAt(x,y,a,k));wk.turn=[a,a]}
/** One step of time. speed: how fast the person would like to go along wk.way (mm/s); face: the way to look when standing. True once there. */
function walkStep(dt,speed,face){
 const w=wk.way;let there=true,want=face??wk.a
 if(w&&w.length>1){
  const c=[0];for(let k=1;k<w.length;k++)c.push(c[k-1]+gap2(w[k],w[k-1]));const full=c[c.length-1],left=full-wk.done
  const spot=s=>{s=clamp(s,0,full);let k=1;while(k<c.length-1&&c[k]<s)k++;const t=(s-c[k-1])/((c[k]-c[k-1])||1);return [w[k-1][0]+(w[k][0]-w[k-1][0])*t,w[k-1][1]+(w[k][1]-w[k-1][1])*t]}
  there=left<4
  if(!there){
   const q=spot(wk.done+260),off=wrap(Math.atan2(q[1]-wk.y,q[0]-wk.x)/D-wk.a);if(left>180)want=Math.atan2(q[1]-wk.y,q[0]-wk.x)/D
   const go=Math.min(speed,Math.sqrt(2*500*left)+15)*(Math.abs(off)>70&&left>180?.15:1);wk.v+=clamp(go-wk.v,-900*dt,600*dt);wk.done=Math.min(full,wk.done+wk.v*dt)
   const p=spot(wk.done),k=1-Math.exp(-dt/.12);wk.x+=(p[0]-wk.x)*k;wk.y+=(p[1]-wk.y)*k
  }else wk.v+=clamp(-wk.v,-900*dt,900*dt)
 }else wk.v=0
 wk.a+=clamp(wrap(want-wk.a),-110*dt,110*dt);wk.a=wrap(wk.a)
 const T=clamp(.78-wk.v*.00035,.45,.78),c=Math.cos(wk.a*D),s=Math.sin(wk.a*D)
 if(wk.swing){
  const q=wk.swing;q.t+=dt;const u=Math.min(1,q.t/q.T),e=u*u*(3-2*u),n=q.k,spot_=sideAt(wk.x+c*wk.v*(q.T-q.t+T*.45),wk.y+s*wk.v*(q.T-q.t+T*.45),wk.a,n)
  if(u<.75)q.to=spot_                                      // where it will come down is settled in the last quarter
  wk.feet[n]=[q.from[0]+(q.to[0]-q.from[0])*e,q.from[1]+(q.to[1]-q.from[1])*e];wk.turn[n]=q.a+wrap(wk.a-q.a)*e;q.h=Math.sin(u*Math.PI)*clamp(25+wk.v*.05,25,70)
  if(u>=1){wk.last=n;wk.swing=null}
 }else{
  const off=[0,1].map(k=>gap2(wk.feet[k],sideAt(wk.x,wk.y,wk.a,k))+Math.abs(wrap(wk.turn[k]-wk.a))*2),n=wk.v>30?1-wk.last:off[0]>off[1]?0:1
  if(wk.v>30||off[n]>45)wk.swing={k:n,t:0,T:wk.v>30?T:.5,from:wk.feet[n].slice(),to:wk.feet[n].slice(),a:wk.turn[n],h:0}
 }
 const st=wk.swing?(wk.swing.k?1:-1):0;wk.sway+=(st*22-wk.sway)*(1-Math.exp(-dt/.15))
 return there&&!wk.swing&&wk.v<5
}
/** The figure's pose while it stands or walks. o: slouch 0..1, hands: [left, right] or null, look: where the eyes go. */
function uprightPose(o={}){
 const c=Math.cos(wk.a*D),s=Math.sin(wk.a*D),f=[c,s,0],l=[-s,c,0],sl=o.slouch||0,ph=[0,1].map(k=>(wk.feet[k][0]-wk.x)*c+(wk.feet[k][1]-wk.y)*s)
 const spread=Math.max(Math.abs(ph[0]),Math.abs(ph[1])),z=Math.min(HIP,ANK+Math.sqrt(Math.max(0,(815)**2-spread*spread))+8)-sl*18,at_=[wk.x+l[0]*wk.sway,wk.y+l[1]*wk.sway,z]
 const V=(a,b,h)=>[f[0]*a+l[0]*b,f[1]*a+l[1]*b,h],twist=clamp((ph[0]-ph[1])/1400,-.2,.2)
 return {floor:0,at:at_,up:P3.norm(V(.03+.05*sl,0,1)),lat:l,upC:P3.norm(V(.05+.2*sl,0,1)),latC:P3.norm([l[0]-f[0]*twist*-1,l[1]-f[1]*twist*-1,0]),upH:P3.norm(V(o.down?.55:.08+.3*sl,0,1)),latH:l,sh:[[0,0,0],[0,0,0]],
  hands:[0,1].map(k=>o.hands&&o.hands[k]||(()=>{const b=k?-1:1,q=ph[1-k]*.45,p=[at_[0]+f[0]*(q+30+sl*50)+l[0]*b*205,at_[1]+f[1]*(q+30+sl*50)+l[1]*b*205,z-55];return {to:p,pole:V(-1,b*.3,0),dir:P3.norm(V(.12+q/700,0,-1)),palm:V(0,-b,0)}})()),
  feet:[0,1].map(k=>{const h=wk.swing&&wk.swing.k===k?wk.swing.h:0,b=wk.turn[k]*D,u=wk.swing&&wk.swing.k===k?wk.swing.t/wk.swing.T:0;return {to:[wk.feet[k][0],wk.feet[k][1],ANK+h+(u&&u<.5?26*Math.sin(u*2*Math.PI):0)],pole:[f[0],f[1],0],dir:P3.norm([Math.cos(b),Math.sin(b),-.25-(u?Math.max(0,.5-u)*.9:0)])}})}
}
/** Bent down to the floor, one hand (k) at a point. */
function stoopPose(p,k){
 const c=Math.cos(wk.a*D),s=Math.sin(wk.a*D),f=[c,s,0],l=[-s,c,0],V=(a,b,h)=>[f[0]*a+l[0]*b,f[1]*a+l[1]*b,h],P=uprightPose({down:true}),b=k?-1:1,at_=[wk.x-f[0]*70,wk.y-f[1]*70,455]
 const knee=[at_[0]+f[0]*330-l[0]*b*150,at_[1]+f[1]*330-l[1]*b*150,560]
 return {...P,at:at_,up:P3.norm(V(.62,0,.8)),upC:P3.norm(V(1,0,.42)),upH:P3.norm(V(1,0,.12)),hands:[0,1].map(n=>n===k?{to:P3.add(p,[-f[0]*70,-f[1]*70,45]),pole:V(0,b,.6),dir:P3.norm(V(.8,0,-.6)),palm:[0,0,-1]}:{to:knee,pole:V(-.3,-b,.3),dir:P3.norm(V(.6,0,-.5)),palm:[0,0,-1]})}
}
const smoothTo=(a,b,k)=>typeof a==='number'?a+(b-a)*k:Array.isArray(a)?a.map((v,i)=>smoothTo(v,b[i],k)):a&&typeof a==='object'?Object.fromEntries(Object.keys(b).map(i=>[i,a[i]===undefined?b[i]:smoothTo(a[i],b[i],k)])):b
// ================= the lamps, and what is assumed about them =================
// Two on the robot, each under a hood that lets nothing out above a line just below level. Light at a point: candela x cosine / distance squared.
const LAMPS=[{at:[86,0,74],a:0},{at:[-76,0,98],a:180}],CUT=[-1.5,-5],WIDE=[62,82],CD=[2,6,15],MOONLUX=.02,SEE=.2      // where (robot's frame), which way; hood edge from dark to full (deg); beam half width; candela; lux in the dark; lux by which one sees where to step
const st={busy:false,what:'Charging',said:'',stage:-1,time:0,clock:3*3600,rate:1,on:0,want:0,ended:'',alone:false,near:1e9,joints:0,trod:[],moved:0,n:0,lux:[],step:0,glare:0,force:0,walked:0}
let level=1
const say=t=>{if(st.said!==t){st.said=t;const e=$('#task');if(e)e.textContent=t}}
const talk={you:{text:'',until:0},robot:{text:'',until:0}},speak=(who_,text,s=2.6)=>{talk[who_]={text,until:st.now+s}};st.now=0
const lampPos=k=>at(P3.robotBase(),LAMPS[k].at),ramp=(x,a,b)=>{const t=clamp((x-a)/(b-a),0,1);return t*t*(3-2*t)}
/** How strongly lamp k shines in the direction d (unit), candela. */
function beam(k,d){
 const el=Math.asin(clamp(d[2],-1,1))/D,az=Math.abs(wrap(Math.atan2(d[1],d[0])/D-sim.pose[2]-LAMPS[k].a)),s=Math.max(.02,-d[2])
 return CD[level]*st.on*ramp(el,CUT[0],CUT[1])*(1-ramp(az,WIDE[0],WIDE[1]))*Math.min(1,(.1564/s)**2)
}
const blocks=[]                                            // things that stop light: [x0,y0,z0,x1,y1,z1]
const stops=(b,o,d,l)=>{let a=1,z=l-1;for(let k=0;k<3;k++){const i=1/(d[k]||1e-9);let u=(b[k]-o[k])*i,v=(b[k+3]-o[k])*i;if(u>v){const q=u;u=v;v=q}if(u>a)a=u;if(v<z)z=v}return a<z}
/** Light on a spot (lux) with its upright n. The person's own legs count as things in the way. */
function luxAt(p,n=[0,0,1],legs_=true){
 let s=MOONLUX;if(st.on<.01)return s
 for(const k of [0,1]){const L=lampPos(k),v=P3.sub(p,L),r=P3.len(v),d=P3.mulS(v,1/r),c=-P3.dot(d,n);if(c<=0||r>4000)continue;const I=beam(k,d);if(I<.001)continue
  if(blocks.some(b=>stops(b,L,d,r))||legs_&&who.caps&&who.vis&&who.caps.some(q=>/^(sh|ft)/.test(q[4])&&capHit(q,L,d,r)))continue;s+=I*c/(r*r)*1e6}
 return s
}
function capHit(q,o,d,l){for(let k=1;k<=5;k++){const b=mix(q[0],q[1],(k-.5)/5),v=P3.sub(b,o),t=P3.dot(v,d);if(t>0&&t<l-60&&P3.len(P3.sub(v,P3.mulS(d,t)))<(q[2]+q[3])/2)return true}return false}
// ================= the sleeper =================
const who=FIG.make({top:'pyjama',bottom:'pyjama',shirt:'#b9a6cf',trousers:'#b9a6cf',piping:'#f4eee2',hairStyle:'bun',hair:'#a9a5a1',skin:'#dcae8e',socks:'#dcae8e',barefoot:true,brow:'#8d8782',age:.8});who.vis=true
who.pose_=P=>{const {T,J}=FIG.solvePose(P);who.J=J;who.caps=FIG.CAPS(J);who.T=T}
const me={mode:'asleep',t:0,x:0,y:0,kind:{}},go_=m=>{me.mode=m;me.t=0}
let body=null
const LAID={at:[0,0,104],up:[0,1,0],lat:[1,0,0],upC:[0,1,.05],latC:[1,0,0],upH:[0,1,.12],latH:[.8,0,-.6],hands:[{to:[330,20,52],pole:[1,-.2,.1],dir:[.1,-1,0],palm:[0,0,-1]},{to:[-40,240,215],pole:[-1,0,-.2],dir:[.95,.25,-.1],palm:[0,0,-1]}],feet:[{to:[130,-800,60],pole:[.3,0,1],dir:[.3,-.4,.85]},{to:[-110,-805,60],pole:[-.2,0,1],dir:[-.25,-.4,.87]}]}
const lay=P=>{const m=p=>[p[0]+me.x,p[1]+me.y,p[2]+BED.z-14];return {floor:BED.z-14,...P,at:m(P.at),sh:[[0,0,0],[0,0,0]],hands:P.hands.map(h=>({...h,to:m(h.to)})),feet:P.feet.map(f=>({...f,to:m(f.to)}))}}
const SITX=BED.x1-80,FEETX=BED.x1+320
function sitPose(s=.6){
 const y=me.y;return {floor:0,at:[SITX,y,BED.z+88],up:P3.norm([-.05,0,1]),lat:[0,1,0],upC:P3.norm([.1+.35*s,0,1]),latC:[0,1,0],upH:P3.norm([.1+.6*s,0,1]),latH:[0,1,0],sh:[[0,0,0],[0,0,0]],
  hands:[1,-1].map(b=>({to:[SITX+40,y+b*300,BED.z+42],pole:[-.6,b,0],dir:P3.norm([.75,b*.6,-.12]),palm:[0,0,-1]})),feet:[1,-1].map(b=>({to:[FEETX,y+88*b,ANK],pole:[1,0,.4],dir:P3.norm([1,.12*b,-.25])}))}
}
const inBed=()=>['asleep','lying down'].includes(me.mode),upright=()=>['standing up','walking','inside','turning'].includes(me.mode)
const DOORX=1850,DOORSTEP=[DOORX,-640],INSIDE=[DOORX,330],WAIT=[1215,-395,0],DOCK=[-2050,-1230,0],ASIDE=[-930,720,209]
let there=null,home_=null,line=[]                          // the way there and back for the person, and the one in use
const spotOn=(w,s)=>{let k=1;for(;k<w.length-1;k++){const l=gap2(w[k],w[k-1]);if(s<l)break;s-=l}const l=gap2(w[k],w[k-1])||1,t=clamp(s/l,0,1);return [w[k-1][0]+(w[k][0]-w[k-1][0])*t,w[k-1][1]+(w[k][1]-w[k-1][1])*t,Math.atan2(w[k][1]-w[k-1][1],w[k][0]-w[k-1][0])/D]}
const offLine=(w,p)=>{let b={d:1e9,s:0};let s=0;for(let k=1;k<w.length;k++){const a=w[k-1],e=w[k],l=gap2(a,e)||1,u=clamp(((p[0]-a[0])*(e[0]-a[0])+(p[1]-a[1])*(e[1]-a[1]))/(l*l),0,1),q=[a[0]+(e[0]-a[0])*u,a[1]+(e[1]-a[1])*u],d=gap2(q,p);if(d<b.d)b={d,s:s+u*l,q,side:Math.sign((e[0]-a[0])*(p[1]-a[1])-(e[1]-a[1])*(p[0]-a[0]))||1,a:Math.atan2(e[1]-a[1],e[0]-a[0])/D};s+=l}return b}
/** Is the robot in front, and how far (straight) from the person's body? */
function ahead(){const p=[wk.x,wk.y],b=sim.pose,d=gap2(p,b),c=Math.cos(wk.a*D),s=Math.sin(wk.a*D);return {d,front:(b[0]-p[0])*c+(b[1]-p[1])*s>-60,side:Math.abs(-(b[0]-p[0])*s+(b[1]-p[1])*c)}}
function personStep(dt){
 me.t+=dt;let P,tau=.4,th=.25;const k=me.kind
 if(me.mode==='asleep')P=lay(LAID)
 else if(me.mode==='sitting up'){P=sitPose();tau=me.t<1?.5:.35;if(me.t>3){go_('sitting');me.dur=k.sits;if(st.alone)me.dur=2.5}}
 else if(me.mode==='sitting'){P=sitPose(.7);const ready=st.alone||me.ready;if(me.t>me.dur&&(ready||me.t>me.dur+k.patience*2.5)){go_('standing up');standAt(FEETX,me.y,0);if(!ready)speak('you','I cannot wait.',2)}}
 else if(me.mode==='standing up'){const u=clamp(me.t/1.4,0,1);P=uprightPose({slouch:1-u*.5});if(u<.6){P.upC=P3.norm([.8,0,1]);P.at=[SITX+(FEETX-SITX)*u/.6,me.y,BED.z+110+u*250]}tau=.25;if(me.t>2){go_('walking');me.leg='there';line=there;wk.way=there.map(p=>p.slice());wk.way[0]=[wk.x,wk.y];wk.done=0}}
 else if(me.mode==='walking'){
  const a=ahead(),lit=st.step>=SEE,held=!st.alone&&a.front&&a.d<760&&a.side<330&&offLine(line,sim.pose).d<330;let v=k.pace*(lit?1:st.alone?.75:.45)
  if(held)v=Math.min(v,a.d<600?0:clamp((a.d-600)*2,0,Math.hypot(sim.v[0],sim.v[1])))
  if(!st.alone&&a.front&&a.d<460&&!held)v*=.6
  me.held=held&&!st.asked?me.held+dt:Math.max(0,me.held-dt*2);if(!st.alone&&me.held>(k.pace>430?k.patience:14)&&!me.pass){me.pass=true;speak('you',pick(['Let me past, please.','I know the way. Thank you.','I am in a hurry.']),2.6)}
  if(st.asked&&!me.pass&&a.d<1500)v=0;if(me.ouch>0){me.ouch-=dt;v=0}
  const done=walkStep(dt,v,me.leg==='there'?90:0);P=uprightPose({slouch:.55,down:true});tau=.12;th=.05
  if(done){if(me.leg==='there'){go_('inside');wk.way=[[wk.x,wk.y],INSIDE];wk.done=0;me.held=0}else if(gap2([wk.x,wk.y],[FEETX,me.y])<60)go_('turning')}
 }
 else if(me.mode==='inside'){                               // the door is shut behind the person; what happens there is private
  if(!me.shut){const d=walkStep(dt,Math.min(k.pace,380),90);P=uprightPose({slouch:.5,down:true});tau=.12;th=.05;if(d){me.shut=true;me.t=0;st.rate=20}}
  else{P=uprightPose({slouch:.5});if(me.t>7){st.rate=1;me.shut=false;go_('walking');me.leg='back';me.pass=false;line=home_;wk.way=[[wk.x,wk.y],...home_];wk.done=0;me.held=0}}
 }
 else if(me.mode==='turning'){walkStep(dt,0,0);if(me.t<1.6)P=uprightPose({slouch:.7,down:true});else P=sitPose(.6);tau=me.t<1.6?.12:.45;if(me.t>4.5)go_('lying down')}
 else if(me.mode==='lying down'){P=lay(LAID);tau=.6;if(me.t>3.5)go_('asleep')}
 if(!body)body=P
 const a=1-Math.exp(-dt/tau),h=1-Math.exp(-dt/th),f=upright()&&me.mode!=='standing up'&&!(me.mode==='turning'&&me.t>=1.6)?1-Math.exp(-dt/.04):a,clean=q=>{const o={to:q.to,pole:q.pole};if(q.dir)o.dir=q.dir;if(q.palm)o.palm=q.palm;return o},feet=smoothTo(body.feet,P.feet,f),hands=smoothTo(body.hands.map(clean),P.hands.map(clean),Math.max(a,h))
 body=smoothTo(body,{...P,hands:P.hands.map(clean)},a);body.feet=feet;body.hands=hands;body.floor=P.floor;body.asleep=me.mode==='asleep';who.vis=!me.shut
}
// ================= what lies on the floor: found by the robot only when its light falls on it =================
const KINDS={car:{name:'a toy car',r:58,h:62,kg:.09,mu:.25},ball:{name:'a ball',r:55,h:110,kg:.06,mu:.05,rolls:true},bricks:{name:'toy bricks',r:62,h:45,kg:.06,mu:.35},slipper:{name:'a slipper',r:115,h:60,kg:.16,mu:.4},shoe:{name:'a shoe',r:125,h:85,kg:.34,mu:.45},book:{name:'a book',r:105,h:32,kg:.4,mu:.35},
 basket:{name:'the washing basket',r:225,h:330,kg:3.2,mu:.35,big:true},dog:{name:'the dog',r:290,h:210,kg:19,mu:.6,big:true}}
const things=[]
let shutR=null,shutP=null
/** The plan both walk by: walls, furniture, and the big things the robot has seen so far. */
function plan(){
 const big=things.filter(t=>KINDS[t.kind].big&&(t.seen||st.alone&&false)).map(t=>[t.p[0]-t.r*.72,t.p[1]-t.r*.72,t.p[0]+t.r*.72,t.p[1]+t.r*.72]),all=[...walls,...furniture,...big]
 shutR=floorMap(all);shutP=floorMap(all,215)
}
function wayFor(shut,pts){const w=[pts[0]];for(let k=1;k<pts.length;k++){const r=route(shut,w[w.length-1],pts[k]);if(!r)return null;w.push(...r.slice(1))}return w.filter((p,k)=>!k||gap2(p,w[k-1])>3)}
const VIA=[[-60,-930],[950,-960]]
function lines(from,back_){
 const a=from||(back_?DOORSTEP:[FEETX,me.y]),v=back_?[...VIA].reverse():VIA,left=v.filter(p=>back_?p[0]<a[0]-150:p[0]>a[0]+150),end=back_?[FEETX,me.y]:DOORSTEP
 return wayFor(shutP,[a,...left,end])||wayFor(shutP,[a,end])||[a,end]
}
const inWay=t=>!KINDS[t.kind].big&&!t.left&&offLine(line,t.p).d<t.r+185
// ================= the robot =================
const QUICK={gait:'Trot',rate:2.5,step:10,height:34},KEEP={start:900,far:1250,gap:850}
const pace=on=>{Object.assign(set,on?QUICK:{gait:'Trot',rate:1.7,step:12,height:34});set.stance=0}
const STEPS=['Your feet touch the floor: it wakes and turns on a dim light','Goes ahead, never under your feet','Shows what lies in the way, pushes small things aside, leads round big ones','Waits beside the bathroom door','Leads you back to bed','Light off, back to the charger']
const phase=n=>{if(st.stage===n)return;st.stage=n;document.querySelectorAll('#steps li').forEach((li,k)=>{li.className=k<n?'done':k===n?'now':''})}
/** Things its light falls on, near enough for its camera. New big ones change the way. */
function notice(){
 let fresh=null
 for(const t of things){if(t.seen)continue;const d=gap2(t.p,sim.pose);if(d>1250+t.r)continue;const L=lampPos(0),v=[t.p[0]-L[0],t.p[1]-L[1]],off=Math.abs(wrap(Math.atan2(v[1],v[0])/D-sim.pose[2]));if(off>70||st.on<.3)continue
  const p=[t.p[0],t.p[1],Math.min(t.h,90)],q=P3.sub(p,L),l=P3.len(q);if(blocks.some(b=>b.of!==t&&stops(b,L,P3.mulS(q,1/l),l-t.r)))continue;t.seen=true;fresh=t
  if(KINDS[t.kind].big){plan();const back_=me.leg==='back';if(!back_)home_=lines(null,true);if(offLine(line,t.p).d<t.r+225){line=lines(upright()?[wk.x,wk.y]:null,back_);if(back_)home_=line;else there=line;if(me.mode==='walking'){wk.way=line.map(p=>p.slice());wk.done=0}speak('robot',t.kind==='dog'?'The dog. This way round.':'Round the basket.',2.6)}}}
 return fresh
}
/** Carry on along the person's way, some distance ahead. stop(): give up. */
function* leadOn(end,stop){
 let hold=0
 while(true){
  if(stop())return false
  const o=offLine(line,sim.pose),L=wayLength(line),gap=upright()?gap2(sim.pose,[wk.x,wk.y]):0
  const t=things.find(t=>t.seen&&inWay(t)&&offLine(line,t.p).s>(upright()?Math.min(o.s-150,offLine(line,[wk.x,wk.y]).s+520):o.s-500)&&offLine(line,t.p).s<o.s+420);if(t){yield* aside(t);continue}
  if(o.s>=L-end-8)return true
  if(!upright()&&o.s>=KEEP.start||upright()&&gap>KEEP.far){sim.order=[0,0,0];hold+=TICK;if(hold>1&&st.what!=='Waiting for you'){st.what='Waiting for you'}yield;continue}
  hold=0;st.what='Lighting the way';const c=spotOn(line,o.s+110),h=spotOn(line,o.s+190),e=toBody(sim.pose,c),l=Math.hypot(...e)||1,da=wrap(Math.atan2(h[1]-sim.pose[1],h[0]-sim.pose[0])/D-sim.pose[2]),want=upright()?clamp((KEEP.far-gap)*1.6,60,225):200,v=want*(Math.abs(da)>55?.3:1)
  sim.order=pull([e[0]/l*v,e[1]/l*v,Math.abs(da)<6?0:clamp(da*2.4,-70,70)]);yield
 }
}
/** Push a small thing off the way with its front feet: to the side with more room, half a metre from where the feet will go. */
function* aside(t){
 const o=offLine(line,t.p),K=KINDS[t.kind],F=K.mu*K.kg*9.81,free=(p,r=60)=>!furniture.some(f=>roomTo(f,...p)<r)&&!walls.some(f=>roomTo(f,...p)<r)
 let best=null
 for(const side of [1,-1])for(const far of [470,400,340]){const n=[-Math.sin(o.a*D)*side,Math.cos(o.a*D)*side],to=[o.q[0]+n[0]*far,o.q[1]+n[1]*far],from=[t.p[0]-n[0]*(t.r+168),t.p[1]-n[1]*(t.r+168)];if(!free(to,t.r*.8)||shutR[cellOf(...from)]||gap2(from,[wk.x,wk.y])<500&&upright())continue;const c=gap2(t.p,to)+(470-far)*3;if(!best||c<best.c)best={c,n,to,from,h:Math.atan2(n[1],n[0])/D};break}
 st.what='Making room';phase(2);speak('robot','Wait. There is '+K.name+'.',2.6);say('There is '+K.name+' where your feet will go. It pushes it aside: about '+F.toFixed(1)+' newtons, and its legs manage 4.')
 st.force=Math.max(st.force,F);st.asked=true
 if(!best){t.left=true;speak('robot','Mind '+K.name+'.',3);say('It cannot get behind '+K.name+' here. It stands beside it with its light on it.');yield* P3.wait(1.5);st.asked=false;return}
 const w=route(shutR,sim.pose,best.from);yield* follow(w||[[sim.pose[0],sim.pose[1]],best.from],best.h,170,()=>false)
 st.push=t;const L=gap2(t.p,best.to);const e=[best.from[0]+best.n[0]*(L+20),best.from[1]+best.n[1]*(L+20)];yield* follow([[sim.pose[0],sim.pose[1]],e],best.h,130,()=>offLine(line,t.p).d>t.r+330,false);st.push=null;st.asked=false
 st.moved++;const b=offLine(line,sim.pose),back_=spotOn(line,b.s+120);yield* follow([[sim.pose[0],sim.pose[1]],[back_[0],back_[1]]],back_[2],200)
}
/** Make way for somebody faster: to the side with more room, and stand still with the light on. */
function* makeWay(){
 const o=offLine(line,sim.pose);st.what='Letting you past';say('You are faster than it is. It steps to the wall, stands still and keeps the light on the floor while you pass.');let p=null
 for(const d of [470,420,360])for(const s of [1,-1]){const q=[o.q[0]-Math.sin(o.a*D)*s*d,o.q[1]+Math.cos(o.a*D)*s*d];if(!p&&!shutR[cellOf(...q)])p=q}
 if(p)yield* follow([[sim.pose[0],sim.pose[1]],p],o.a,215,()=>false,false);me.held=0
 for(let t=0;t<9&&ahead().front;t+=TICK)yield
 speak('robot','After you.',1.6)
}
const passing=()=>me.pass&&me.mode==='walking'&&ahead().front
function* job(){
 st.busy=true;yield* settle()
 if(st.alone){st.what='Without the robot';say('The same night without it. Nobody turned the big light on, so as not to wake up for good.');if(me.mode==='asleep')go_('sitting up');while(me.mode!=='asleep'||me.leg!=='back')yield;finish();return}
 if(me.mode==='asleep'&&me.leg!=='back'){go_('sitting up');phase(0);st.what='Listening';say('Somebody sits up in bed.');while(me.t<2.2&&me.mode==='sitting up')yield}
 pace(true)
 if(me.leg!=='back'){
  phase(0);st.want=1;st.what='Turning its lamps on';say('Two feet on the floor. It turns its lamps on slowly, and only as bright as the floor needs.');yield* P3.wait(.8)
  phase(1);const s=spotOn(line,KEEP.start)
  if(!upright()){st.what='Going in front of you';say('It goes round to a place about a metre in front of your feet, not nearer.');const o=offLine(line,sim.pose);if(o.d>200||o.s<KEEP.start-250){const w=wayFor(shutR,[[sim.pose[0],sim.pose[1]],[s[0],s[1]]]);if(w)yield* follow(w,s[2],215,()=>upright()&&gap2(sim.pose,[wk.x,wk.y])<650)}}
  for(let n=0;n<4&&!upright();n++){const t=things.find(t=>t.seen&&inWay(t)&&offLine(line,t.p).s<KEEP.start+350);if(!t)break;yield* aside(t);const w=route(shutR,sim.pose,s);if(w&&!upright())yield* follow(w,s[2],215,()=>upright()&&gap2(sim.pose,[wk.x,wk.y])<650)}
  me.ready=true;say('Ready. When you get up it walks ahead. One lamp lights the way, the other the floor in front of your toes.')
  yield* leg(false);if(me.mode!=='inside'&&!(me.mode==='walking'&&me.leg==='back')){while(me.mode!=='inside')yield}
  phase(3);st.what='Waiting at the door';say('It waits beside the door, on the side towards the bed, with its light on the floor.');st.want=.45
  while(me.mode==='inside'||me.mode==='standing up')yield
 }
 st.want=1;phase(4);speak('robot','This way.',1.6);say('Back the same way. What it moved aside stays aside.')
 yield* leg(true)
 st.what='Lighting the bedside';const w=route(shutR,sim.pose,ASIDE);if(w)yield* follow(w,ASIDE[2],200)
 while(!inBed())yield;yield* P3.wait(1.5);phase(5);st.want=0;st.what='Going to charge';say('You are lying down. It turns its lamps off and goes back in the dark, by the plan it knows.');pace(false);speak('robot','Good night.',2)
 yield* P3.wait(1);const h=route(shutR,sim.pose,DOCK);if(h)yield* follow(h,DOCK[2],150);finish()
}
/** One way: lead, or follow behind somebody who has gone past. */
function* leg(back_){
 const end=()=>back_?620:0,stop=()=>passing()||me.mode==='inside'||me.mode==='turning'||inBed()
 while(true){
  if(me.mode==='inside'&&!back_||back_&&(me.mode==='turning'||inBed()))break
  const o=offLine(line,sim.pose)
  if(passing()){yield* makeWay();continue}
  if(me.pass){                                             // it follows now, with its front lamp on the floor behind the feet
   st.what='Following with the light';say('You are ahead now. It follows as fast as it can. Its light comes from behind, so your own legs throw a shadow on your next step.')
   const goal=back_?ASIDE:WAIT,w=route(shutR,sim.pose,goal);let n=0;if(!w||(yield* follow(w,goal[2],225,()=>++n%60===0&&!ahead().front&&ahead().d<620&&!(me.mode==='inside'))))break;while(!ahead().front&&ahead().d<760&&me.mode==='walking')yield;continue
  }
  if(!back_&&sim.pose[0]>780){const w=route(shutR,sim.pose,WAIT);if(w)yield* follow(w,WAIT[2],215,()=>false);if(!upright()||gap2(sim.pose,WAIT)<90)break;continue}
  if(st.stage!==2||!st.push)phase(back_?4:things.some(t=>t.seen)?2:1)
  if(yield* leadOn(back_?700:0,()=>stop()||!back_&&sim.pose[0]>800))break
 }
}
function finish(){st.busy=false;st.ended='done';st.what='Done';phase(st.alone?-1:6);say(st.alone?'Back in bed. Look at what the feet met on the way.':'Everybody is in the dark again.');results()}
function* settle(){sim.order=[0,0,0];st.push=null;st.asked=false;while(!P3.still())yield}
function* halt(){st.what='Stopping';yield* settle();st.busy=false;st.what='Stopped';say('Stopped. It stands still and leaves the light on, so that nobody is left in the dark. Press Start to go on.')}
const results=()=>{
 const el=$('#result');if(!el)return;el.hidden=!st.ended;if(!st.ended)return;const l=[...st.lux].sort((a,b)=>a-b),q=l[l.length>>1]||0,ok=l.filter(v=>v>=SEE).length
 el.innerHTML='<div class="tag">'+(st.alone?'THE SAME NIGHT WITHOUT IT':'THIS NIGHT')+'</div><p>'+(st.trod.length?'<strong>Stepped on: '+[...new Set(st.trod)].map(k=>KINDS[k].name).join(', ')+'.</strong> ':'<strong>Stepped on nothing.</strong> ')+l.length+' steps. '+Math.round(100*ok/(l.length||1))+' % of them came down on a spot with enough light to see by. Middle value: '+q.toFixed(2)+' lux.</p>'+(st.alone?'':'<p>Moved aside: '+st.moved+'.'+(st.over?' Seen in the light and stepped over: '+st.over+'.':'')+' Nearest it came to your feet: '+(st.near<9e8?Math.round(st.near/10)+' cm':'-')+'. Light straight from a lamp into your eyes: '+(st.glare<.001?'none':st.glare.toFixed(2)+' lux')+'.</p>')
}
const clockText=s=>{const q=Math.floor(s);return String(Math.floor(q/3600)).padStart(2,'0')+':'+String(Math.floor(q/60)%60).padStart(2,'0')}
// ================= a new night =================
function deal(s,alone=false){
 seed=s??(Math.random()*2**31)|0;st.seed=seed;for(let k=0;k<4;k++)rnd()
 Object.assign(st,{busy:false,what:'Charging',stage:-1,time:0,clock:3*3600+between(-40,50)*60,rate:1,on:0,want:0,ended:'',alone,near:1e9,joints:0,trod:[],moved:0,lux:[],step:0,glare:0,force:0,push:null,asked:false,over:0})
 Object.assign(me,{mode:'asleep',t:0,x:between(-2400,-2200),y:between(380,480),leg:'',ready:false,pass:false,held:0,shut:false,ouch:0,kind:{pace:chance(.3)?between(450,720):between(170,400),patience:between(2,5),sits:between(5,11)}})
 things.length=0;wk.way=null;body=null;for(const w of ['you','robot'])talk[w]={text:'',until:0}
 plan();there=line=lines();home_=lines(null,true)
 // the evening's leftovers: some right where the feet will go, some beside it
 const big=[];if(chance(.55))big.push('dog');if(chance(.3))big.push('basket')
 const small=['car','ball','bricks','slipper','shoe','book'].sort(()=>rnd()-.5).slice(0,3+Math.floor(rnd()*3)),L=wayLength(line)
 for(const kind of [...big,...small])for(let t=0;t<(KINDS[kind].big?25:60);t++){
  const K=KINDS[kind],o=spotOn(line,between(K.big?900:500,L-700)),off=(K.big?bell()*330:t<25&&chance(.7)?bell()*90:bell()*380),p=[o[0]-Math.sin(o[2]*D)*off,o[1]+Math.cos(o[2]*D)*off];if(K.big&&p[0]>0)p[1]=chance(.75)?-1268+rnd()*30:-430       // in the hall a dog lies along the wall
  if([...walls,...furniture].some(f=>roomTo(f,...p)<K.r*(K.big?.75:1)+10)||things.some(q=>gap2(q.p,p)<q.r+K.r+(K.big||KINDS[q.kind].big?160:60))||gap2(p,DOCK)<K.r+260||gap2(p,WAIT)<K.r+330||gap2(p,[FEETX,me.y])<K.r+260||gap2(p,ASIDE)<K.r+260||K.big&&(Math.abs(p[0]+50)<620||p[0]>1350))continue
  const q={kind,p,a:Math.round(between(0,360)),r:K.r,h:K.h,v:[0,0],seen:false,left:false}
  if(K.big){q.seen=true;things.push(q);plan();const ok=wayFor(shutP,[[FEETX,me.y],...VIA,DOORSTEP])&&route(shutR,DOCK,WAIT)&&!shutR[cellOf(...WAIT)];q.seen=false;if(!ok){things.pop();plan();continue}plan()}else things.push(q)
  break
 }
 pace(false);P3.teleport(...DOCK);body=lay(LAID);body.asleep=true;who.pose_(body);who.vis=true;phase(-1);app.job=null;solidsNow()
 say(alone?'The same night, the same things on the floor, no robot.':'Three in the morning. Everything is dark and still. Press Start.');results()
}
function solidsNow(){blocks.length=0;for(const w of walls)blocks.push([w[0],w[1],0,w[2],w[3],2400]);for(const f of furniture)blocks.push([f[0],f[1],0,f[2],f[3],500]);for(const t of things){const b=[t.p[0]-t.r*.7,t.p[1]-t.r*.7,0,t.p[0]+t.r*.7,t.p[1]+t.r*.7,t.h];b.of=t;blocks.push(b)}}
const footSpot=k=>who.J?mix(who.J['ankle'+k],who.J['toe'+k],.45):[0,0,0]
let swinging=null
app.tick=dt=>{
 st.now+=dt;if(st.busy){st.time+=dt;st.clock+=dt*st.rate}st.on+=clamp(st.want-st.on,-dt/1.6,dt/2.2)
 if(++st.n%4===0&&body){personStep(4*dt);who.pose_(body)}
 // things being pushed, rolling or kicked
 if(st.push){const t=st.push,r=toBody(sim.pose,t.p),face=126+t.r;if(r[0]<face&&r[0]>0&&Math.abs(r[1])<125+t.r){const w=toWorld(sim.pose,[face,r[1]]);const v=[(w[0]-t.p[0])/dt,(w[1]-t.p[1])/dt],l=Math.hypot(...v),k=Math.min(1,260/(l||1));t.p[0]+=v[0]*k*dt;t.p[1]+=v[1]*k*dt;if(KINDS[t.kind].rolls)t.v=v.map(x=>x*Math.min(1,170/(l||1)))}}
 for(const t of things)if(t.v[0]||t.v[1]){const l=Math.hypot(...t.v),q=[t.p[0]+t.v[0]*dt,t.p[1]+t.v[1]*dt];if([...walls,...furniture].some(f=>roomTo(f,...q)<t.r*.8)){t.v=[0,0];continue}t.p=q;const f=(KINDS[t.kind].rolls?60:1500)*dt;t.v=l>f?t.v.map(x=>x*(1-f/l)):[0,0];t.roll=(t.roll||0)+l*dt/t.r/D}
 if(st.n%12===0){
  solidsNow();if(st.busy&&!st.alone&&st.on>.2)notice()
  if(upright()&&who.vis){const c=Math.cos(wk.a*D),s=Math.sin(wk.a*D),q=wk.swing?wk.swing.to:[wk.x+c*260,wk.y+s*260];st.step=luxAt([q[0]+c*60,q[1]+s*60,1])}else if(!upright())st.step=luxAt([FEETX+80,me.y,1])
  const e=who.J.head;if(who.vis)for(const k of [0,1]){const L=lampPos(k),v=P3.sub(e,L),r=P3.len(v),d=P3.mulS(v,1/r);st.glare=Math.max(st.glare,beam(k,d)/(r*r)*1e6)}
 }
 if(wk.swing!==swinging){if(swinging&&upright()&&who.vis&&st.busy){                    // a foot has just come down
   const k=swinging.k,c=Math.cos(wk.a*D),s=Math.sin(wk.a*D),p=[wk.feet[k][0]+c*55,wk.feet[k][1]+s*55];if(me.mode==='walking'&&wk.v>20)st.lux.push(luxAt([p[0]+c*60,p[1]+s*60,1],[0,0,1],false))
   for(const t of things)if(gap2(p,t.p)<t.r*.8+45&&!(t.hurt>st.now)){t.hurt=st.now+4;if(luxAt([t.p[0],t.p[1],t.h],[0,0,1],false)>=SEE*.6&&rnd()<.85){st.over++;continue}st.trod.push(t.kind);me.ouch=1.6;speak('you',t.kind==='dog'?'Oh! Sorry.':pick(['Ow!','Ouch.','What was that?']),2);if(!KINDS[t.kind].big){const d=gap2(p,t.p)||1;t.v=[(t.p[0]-p[0])/d*500+c*250,(t.p[1]-p[1])/d*500+s*250]}}
  }swinging=wk.swing}
 if(st.n%16===0){if(sim.bad.some(b=>b)||sim.q.some((q,i)=>!allowed(i,q)))st.joints++;if(upright()&&who.vis&&!st.alone&&who.J.toe0)for(const k of [0,1])for(const f of sim.feet)st.near=Math.min(st.near,segGap(f,who.J['ankle'+k],who.J['toe'+k])-52)}
}
const segGap=(p,a,b)=>{const d=[b[0]-a[0],b[1]-a[1]],u=clamp(((p[0]-a[0])*d[0]+(p[1]-a[1])*d[1])/(d[0]*d[0]+d[1]*d[1]||1),0,1);return Math.hypot(p[0]-a[0]-d[0]*u,p[1]-a[1]-d[1]*u)}
// ================= the picture: its own renderer, because the light comes from the robot =================
// Moonlight through the window (one direction, with shadows), a little blue from everywhere, and the two hooded lamps with real shadows.
const mine=[],{norm,sub,dot:dot3,cross}=P3
const putN=(g,o)=>{const q=P3.put(g,o);scene.objects.pop();mine.push(q);return q}
const persp_=(tx,ty,n,f)=>[1/tx,0,0,0,0,1/ty,0,0,0,0,(f+n)/(n-f),-1,0,0,2*f*n/(n-f),0],ortho_=(rx,ry,n,f)=>[1/rx,0,0,0,0,1/ry,0,0,0,0,-2/(f-n),0,0,0,-(f+n)/(f-n),1]
const look_=(e,t,up)=>{const f=norm(sub(t,e)),s=norm(cross(f,up)),u=cross(s,f);return [s[0],u[0],-f[0],0,s[1],u[1],-f[1],0,s[2],u[2],-f[2],0,-dot3(s,e),-dot3(u,e),dot3(f,e),1]}
const MOON=norm([-.9,-.2,.66]),MAPS={moon:[2048,2048],lamp0:[1024,512],lamp1:[1024,512]},maps={}
let pMain,pDepth,pAo,pBlur,half=null,none,bodyParts,moonBlock,moonAge=0
const QUAD='out vec2 q; void main(){q=vec2(gl_VertexID&1,gl_VertexID>>1)*2.;gl_Position=vec4(q*2.-1.,0.,1.);}'
function prog(vs,fs){const p=gl.createProgram();for(const [type,src] of [[gl.VERTEX_SHADER,vs],[gl.FRAGMENT_SHADER,fs]]){const s=gl.createShader(type);gl.shaderSource(s,'#version 300 es\n'+src);gl.compileShader(s);if(!gl.getShaderParameter(s,gl.COMPILE_STATUS))throw Error(gl.getShaderInfoLog(s));gl.attachShader(p,s)}gl.linkProgram(p);if(!gl.getProgramParameter(p,gl.LINK_STATUS))throw Error(gl.getProgramInfoLog(p));const u={};return {p,u:n=>u[n]??(u[n]=gl.getUniformLocation(p,n))}}
const NYLON=[[4,.28,.55,.72],[0,.10,1,0]],MOTOR=[[4,.2,.12,.40],[0,0,1,0]],FINISH={hip:MOTOR,knee:MOTOR,foot:MOTOR,micro:MOTOR,cam_tool:MOTOR,chip:MOTOR,rim:[[0,1,0,.30],[1,0,1,0]],lens:[[0,1,0,.06],[0,0,1,0]],shoe:[[4,.3,.6,.92],[0,0,1,0]],boot:[[4,.3,.6,.92],[0,0,1,0]],fpad:[[4,.3,.6,.92],[0,0,1,0]],ribbon:[[0,1,0,.35],[0,0,1,0]],board:[[0,1,0,.35],[0,0,1,0]],pi:[[0,1,0,.35],[0,0,1,0]]}
/** The robot's CAD triangles with directions per corner: round parts smooth, edges over 35 degrees sharp. */
function creased(v,f){
 const n=f.length/3,F=new Float32Array(3*n),A=new Float32Array(3*n),near=new Map(),id=new Int32Array(v.length/3);for(let k=0;k<id.length;k++){const key=(v[3*k]+32768)*4294967296+(v[3*k+1]+32768)*65536+v[3*k+2]+32768;let e=near.get(key);if(e===undefined){e=near.size;near.set(key,e)}id[k]=e}
 const at_=Array.from({length:near.size},()=>[]);for(let t=0;t<n;t++){const [a,b,c]=[3*f[3*t],3*f[3*t+1],3*f[3*t+2]],ux=v[b]-v[a],uy=v[b+1]-v[a+1],uz=v[b+2]-v[a+2],wx=v[c]-v[a],wy=v[c+1]-v[a+1],wz=v[c+2]-v[a+2],x=uy*wz-uz*wy,y=uz*wx-ux*wz,z=ux*wy-uy*wx,l=Math.hypot(x,y,z)||1;F.set([x/l,y/l,z/l],3*t);A.set([x,y,z],3*t);for(let k=0;k<3;k++)at_[id[f[3*t+k]]].push(t)}
 const P=new Int16Array(9*n),N=new Float32Array(9*n),I=3*n>65535?new Uint32Array(3*n):new Uint16Array(3*n)
 for(let t=0;t<n;t++)for(let k=0;k<3;k++){const o=3*t+k,q=f[o];let x=0,y=0,z=0;for(const e of at_[id[q]])if(F[3*e]*F[3*t]+F[3*e+1]*F[3*t+1]+F[3*e+2]*F[3*t+2]>.82){x+=A[3*e];y+=A[3*e+1];z+=A[3*e+2]}const l=Math.hypot(x,y,z)||1;P[3*o]=v[3*q];P[3*o+1]=v[3*q+1];P[3*o+2]=v[3*q+2];N[3*o]=l>1?x/l:F[3*t];N[3*o+1]=l>1?y/l:F[3*t+1];N[3*o+2]=l>1?z/l:F[3*t+2];I[o]=o}
 return {p:P,n:N,i:I}
}
function initLight(){
 pMain=prog(`layout(location=0) in vec3 vertex; layout(location=1) in vec3 normal; layout(location=2) in vec2 uv;
 uniform mat4 model,vp; uniform float unit; out vec3 p,n,o,no; out vec2 t;
 void main(){o=vertex*unit;vec4 w=model*vec4(o,1.);p=w.xyz;n=mat3(model)*normal;no=normal;t=uv;gl_Position=vp*w;}`,`precision highp float; precision highp sampler2DShadow;
 in vec3 p,n,o,no; in vec2 t; out vec4 pixel;
 uniform vec3 color,eyepos,moon,grain; uniform float smoothed,emit,byuv,quilt,on; uniform vec4 mA; uniform vec2 mB,screen; uniform sampler2D noises,ao; uniform mat4 moonM,lampM[2]; uniform vec3 lampP[2],lampA[2]; uniform float cd; vec3 base;
 uniform sampler2DShadow moonS,lampS0,lampS1;
 vec4 N4(vec2 q){return texture(noises,q);}
 float seen(sampler2DShadow s,mat4 m,vec3 q,vec2 e,float b){vec4 l=m*vec4(q,1.);if(l.w<=0.)return 0.;vec3 c=l.xyz/l.w*.5+.5;if(c.x<0.||c.x>1.||c.y<0.||c.y>1.||c.z>1.)return 1.;float v=0.;for(int x=-1;x<=1;x++)for(int y=-1;y<=1;y++)v+=texture(s,vec3(c.xy+vec2(x,y)*e,c.z-b));return v/9.;}
 vec3 lamp(int k,sampler2DShadow s,vec3 N,vec3 Ng,vec3 V,float rough,vec3 F){          // rgb: light on the spot; the shine is added by the caller's colour

  vec3 d=p-lampP[k];float r=length(d);d/=r;float c=-dot(d,N);if(c<=0.||r>4000.||cd*on<.001)return vec3(0.);
  float el=degrees(asin(clamp(d.z,-1.,1.))),az=degrees(acos(clamp(dot(normalize(d.xy),lampA[k].xy),-1.,1.)));
  float I=cd*on*(1.-smoothstep(${CUT[1].toFixed(1)},${CUT[0].toFixed(1)},el))*(1.-smoothstep(${WIDE[0].toFixed(1)},${WIDE[1].toFixed(1)},az))*min(1.,pow(.1564/max(.02,-d.z),2.));
  if(I<.001)return vec3(0.);
  float E=I*c/(r*r)*1e6*seen(s,lampM[k],p+Ng*5.,vec2(1./1024.,1./512.),.00004);
  return vec3(1.25,.80,.42)*E*(.30*base+F*(1.-rough)*1.6*pow(max(dot(N,normalize(V-d)),0.),mix(90.,8.,rough)));}
 void main(){
  vec3 V=normalize(eyepos-p),N=smoothed>.5?normalize(n):normalize(cross(dFdx(p),dFdy(p)));if(dot(N,V)<0.)N=-N;
${P3.SURFACE}  if(quilt>0.){vec2 q=abs(fract(t/quilt)-.5);c*=1.-.09*smoothstep(.455,.5,max(q.x,q.y));}
  if(k==3||k==2)N=normalize(mix(Ng,N,.3));                  // a low lamp would make the pile of a rug glitter
  float occ=texture(ao,gl_FragCoord.xy/screen).r,metal=mB.x,nv=max(dot(N,V),.001);rough=clamp(rough,.05,1.);
  vec3 F0=mix(vec3(.04),c,metal),F=F0+(max(vec3(1.-rough),F0)-F0)*pow(1.-nv,5.);base=c*(1.-metal*.9);
  float m=max(dot(N,moon),0.);if(m>0.)m*=seen(moonS,moonM,p+Ng*8.,vec2(1./2048.),.0012);
  // the eye has got used to the dark: a blue glimmer from everywhere, more from above and from the window's side
  vec3 l=mix(vec3(.092,.095,.120),vec3(.178,.212,.292),.5+.5*N.z)*(1.+.30*dot(N,normalize(vec3(-.8,-.5,.2))))*occ*cav;
  l+=vec3(.50,.64,.94)*m*mix(1.,occ,.4);
  vec3 R=reflect(-V,N);vec3 s=F*(1.-.6*rough)*occ*mix(vec3(.05,.055,.075),vec3(.16,.20,.30),smoothstep(-.1,.8,R.z-.5*R.x))+F*vec3(.42,.55,.84)*m*(1.-rough)*pow(max(dot(N,normalize(V+moon)),0.),mix(90.,8.,rough));
  vec3 g=lamp(0,lampS0,N,Ng,V,rough,F)+lamp(1,lampS1,N,Ng,V,rough,F);
  l=base*l+s+g*mix(1.,occ,.4)+mB.y*c*pow(1.-nv,3.)*vec3(.09,.11,.17)*occ+c*emit;l=l/(1.+l*.28);
  pixel=vec4(pow(max(l,0.),vec3(1./2.2))+(fract(52.9829*fract(dot(gl_FragCoord.xy,vec2(.06711,.00584))))-.5)/255.,1.);}`)
 pDepth=prog(`layout(location=0) in vec3 vertex; uniform mat4 model,vp; uniform float unit; void main(){gl_Position=vp*model*vec4(vertex*unit,1.);}`,`precision highp float; void main(){}`)
 // soft darkness where things meet, as in play3d.js
 pAo=prog(QUAD,`precision highp float; in vec2 q; uniform sampler2D z; uniform vec4 pr; uniform float radius; out vec4 o;
 float far(float d){return pr.w/(d*2.-1.+pr.z);}
 vec3 P(vec2 u){float d=far(texture(z,u).r);return vec3((u*2.-1.)*pr.xy*d,-d);}
 void main(){float raw=texture(z,q).r;if(raw>=1.){o=vec4(1);return;}
  vec2 px=1./vec2(textureSize(z,0));vec3 p=P(q),l=P(q-vec2(px.x,0)),r=P(q+vec2(px.x,0)),b=P(q-vec2(0,px.y)),t=P(q+vec2(0,px.y));
  vec3 dx=abs(l.z-p.z)<abs(r.z-p.z)?p-l:r-p,dy=abs(b.z-p.z)<abs(t.z-p.z)?p-b:t-p,N=normalize(cross(dx,dy));
  float an=6.283*fract(52.9829*fract(dot(gl_FragCoord.xy,vec2(.06711,.00584)))),s=0.;
  for(int k=0;k<2;k++){float R=k==0?radius:radius*.28,sr=R/(-p.z)/pr.y*.5;
   for(int i=0;i<9;i++){float f=(float(i)+.5)/9.,g=an+float(i)*2.4+float(k);vec2 u=q+vec2(cos(g)*pr.y/pr.x,sin(g))*sr*f;vec3 v=P(u)-p;float d2=dot(v,v),vn=dot(v,N);s+=max(vn-.012*-p.z*.02-R*.02,0.)/(sqrt(d2)+1e-3)*smoothstep(R*R,0.,d2)*(k==0?1.:.8);}}
  o=vec4(pow(clamp(1.-s/18.*4.2,0.,1.),1.5));}`)
 pBlur=prog(QUAD,`precision highp float; in vec2 q; uniform sampler2D z,a; uniform vec4 pr; out vec4 o; float far(float d){return pr.w/(d*2.-1.+pr.z);}
 void main(){vec2 px=1./vec2(textureSize(a,0));float d=far(texture(z,q).r),s=0.,w=0.;for(int x=-2;x<=2;x++)for(int y=-2;y<=2;y++){vec2 u=q+vec2(x,y)*px;float e=exp(-abs(far(texture(z,u).r)-d)/(d*.006+1.));s+=texture(a,u).r*e;w+=e;}o=vec4(s/w);}`)
 for(const [k,[w,h]] of Object.entries(MAPS)){
  const t=gl.createTexture();gl.bindTexture(gl.TEXTURE_2D,t);gl.texStorage2D(gl.TEXTURE_2D,1,gl.DEPTH_COMPONENT24,w,h);for(const [a,b] of [[gl.TEXTURE_MIN_FILTER,gl.LINEAR],[gl.TEXTURE_MAG_FILTER,gl.LINEAR],[gl.TEXTURE_WRAP_S,gl.CLAMP_TO_EDGE],[gl.TEXTURE_WRAP_T,gl.CLAMP_TO_EDGE],[gl.TEXTURE_COMPARE_MODE,gl.COMPARE_REF_TO_TEXTURE],[gl.TEXTURE_COMPARE_FUNC,gl.LEQUAL]])gl.texParameteri(gl.TEXTURE_2D,a,b)
  const f=gl.createFramebuffer();gl.bindFramebuffer(gl.FRAMEBUFFER,f);gl.framebufferTexture2D(gl.FRAMEBUFFER,gl.DEPTH_ATTACHMENT,gl.TEXTURE_2D,t,0);gl.drawBuffers([gl.NONE]);gl.readBuffer(gl.NONE);maps[k]={t,f,w,h}
 }
 gl.bindFramebuffer(gl.FRAMEBUFFER,null)
 const graphite={'#bd7558':'#41464b','#484644':'#303439','#e6cfaf':'#595f65','#b04a29':'#697077'}
 bodyParts=robot.meshes.map(([name,c,s],i)=>{const m=P3.upload(creased(cpu[i].v,cpu[i].f));m.surface=FINISH[name]||(name.startsWith('horn')?FINISH.rim:NYLON);m.colors=[c,s,graphite[c]??c].map(P3.lin);m.name=name;return m})
}
const NO=[0,0,0],brick=robot.meshes.findIndex(m=>m[0]==='brick'),drawer_=robot.meshes.findIndex(m=>m[0]==='drawer')
function passN(q,list,moonPass,eye_){
 const one=(m,model,o,rgb_)=>{gl.uniformMatrix4fv(q.u('model'),false,model);gl.uniform1f(q.u('unit'),m.unit);if(q===pMain){gl.uniform3fv(q.u('color'),rgb_);gl.uniform1f(q.u('smoothed'),m.smooth?1:0);gl.uniform3fv(q.u('grain'),o?o.grain:NO);gl.uniform1f(q.u('emit'),o?o.emit:0);gl.uniform1f(q.u('byuv'),o&&o.byuv?1:0);gl.uniform1f(q.u('quilt'),o?o.quilt:0);const s=o?o.surface:m.surface;gl.uniform4fv(q.u('mA'),s[0]);gl.uniform2f(q.u('mB'),s[1][0],s[1][1])}gl.bindVertexArray(m.vao);gl.drawElements(gl.TRIANGLES,m.count,m.type,0)}
 for(const o of list){if(!o.visible)continue;if(q===pDepth&&moonPass!=='look'?!o.cast||moonPass&&o.wall||!moonPass&&o.lampPart:o.hide&&o.hide(eye_))continue;one(o.mesh,o.model,o,o.rgb)}
 if(moonPass===true){one(moonBlock,P3.ONE);return}
 const base=P3.robotBase(),f=sim.q.map((j,i)=>frames(i,j));for(const [id,i,g] of robot.rig)if(id!==brick)one(bodyParts[id],i<0?base:mul(base,f[i][g]),null,bodyParts[id].colors[P3.finish])
}
/** Works out the soft darkness at half the size of the picture. */
function contact(VP,eye_){
 const w=Math.max(8,canvas.width>>1),h=Math.max(8,canvas.height>>1)
 if(!half||half.w!==w||half.h!==h){if(half){for(const k of ['z','a','b'])gl.deleteTexture(half[k]);for(const k of ['fz','fa','fb'])gl.deleteFramebuffer(half[k])}
  const tex=(f,l)=>{const t=gl.createTexture();gl.activeTexture(gl.TEXTURE0);gl.bindTexture(gl.TEXTURE_2D,t);gl.texStorage2D(gl.TEXTURE_2D,1,f,w,h);for(const [a,b] of [[gl.TEXTURE_MIN_FILTER,l],[gl.TEXTURE_MAG_FILTER,l],[gl.TEXTURE_WRAP_S,gl.CLAMP_TO_EDGE],[gl.TEXTURE_WRAP_T,gl.CLAMP_TO_EDGE]])gl.texParameteri(gl.TEXTURE_2D,a,b);return t},buf=(t,at)=>{const f=gl.createFramebuffer();gl.bindFramebuffer(gl.FRAMEBUFFER,f);gl.framebufferTexture2D(gl.FRAMEBUFFER,at,gl.TEXTURE_2D,t,0);if(at===gl.DEPTH_ATTACHMENT){gl.drawBuffers([gl.NONE]);gl.readBuffer(gl.NONE)}return f}
  const z=tex(gl.DEPTH_COMPONENT24,gl.NEAREST),a=tex(gl.R8,gl.LINEAR),b=tex(gl.R8,gl.LINEAR);half={w,h,z,a,b,fz:buf(z,gl.DEPTH_ATTACHMENT),fa:buf(a,gl.COLOR_ATTACHMENT0),fb:buf(b,gl.COLOR_ATTACHMENT0)};none=none||gl.createVertexArray()}
 gl.viewport(0,0,w,h);gl.bindFramebuffer(gl.FRAMEBUFFER,half.fz);gl.clear(gl.DEPTH_BUFFER_BIT);gl.useProgram(pDepth.p);gl.uniformMatrix4fv(pDepth.u('vp'),false,VP);passN(pDepth,mine,'look',eye_)
 const t=Math.tan(view.fov*D/2),n=Math.max(20,view.dist/40),f=view.dist*4+8000,pr=[t*stage.clientWidth/stage.clientHeight,t,-(f+n)/(f-n),-2*f*n/(f-n)];gl.disable(gl.DEPTH_TEST);gl.bindVertexArray(none)
 for(const [pg,fb,list] of [[pAo,half.fa,[['z',half.z]]],[pBlur,half.fb,[['z',half.z],['a',half.a]]]]){gl.bindFramebuffer(gl.FRAMEBUFFER,fb);gl.useProgram(pg.p);list.forEach(([u,x],k)=>{gl.activeTexture(gl.TEXTURE4+k);gl.bindTexture(gl.TEXTURE_2D,x);gl.uniform1i(pg.u(u),4+k)});gl.uniform4fv(pg.u('pr'),pr);if(pg===pAo)gl.uniform1f(pg.u('radius'),clamp(view.dist*.09,35,360));gl.drawArrays(gl.TRIANGLES,0,3)}
 gl.enable(gl.DEPTH_TEST);gl.bindVertexArray(null);gl.activeTexture(gl.TEXTURE0)
}
function render(){
 const W=stage.clientWidth,H=stage.clientHeight,a=view.az*D,e=clamp(view.el,2,88)*D,eye_=P3.add(view.at,P3.mulS([Math.cos(e)*Math.cos(a),Math.cos(e)*Math.sin(a),Math.sin(e)],view.dist)),t=Math.tan(view.fov*D/2)
 const VP=mul(persp_(t*W/H,t,Math.max(20,view.dist/40),view.dist*4+8000),look_(eye_,view.at,[0,0,1])),mid=[-1000,0,300],MM=mul(ortho_(3300,2600,10,9000),look_(P3.add(mid,P3.mulS(MOON,4500)),mid,[0,0,1]))
 gl.disable(gl.BLEND);gl.enable(gl.DEPTH_TEST);gl.useProgram(pDepth.p);gl.enable(gl.POLYGON_OFFSET_FILL)
 const LM=[0,1].map(k=>{const p=lampPos(k),an=(sim.pose[2]+LAMPS[k].a)*D,dn=30*D;return mul(persp_(Math.tan(74*D),Math.tan(34*D),14,4200),look_(p,P3.add(p,[Math.cos(an)*Math.cos(dn),Math.sin(an)*Math.cos(dn),-Math.sin(dn)]),[0,0,1]))})
 const shadow=(m,M,moonPass)=>{gl.bindFramebuffer(gl.FRAMEBUFFER,m.f);gl.viewport(0,0,m.w,m.h);gl.clear(gl.DEPTH_BUFFER_BIT);gl.uniformMatrix4fv(pDepth.u('vp'),false,M);passN(pDepth,mine,moonPass)}
 gl.polygonOffset(1.5,3);if(moonAge--<=0){shadow(maps.moon,MM,true);moonAge=8}
 gl.polygonOffset(1,2);if(st.on>.005)for(const k of [0,1])shadow(maps['lamp'+k],LM[k],false)
 gl.disable(gl.POLYGON_OFFSET_FILL);contact(VP,eye_);gl.bindFramebuffer(gl.FRAMEBUFFER,null);gl.viewport(0,0,canvas.width,canvas.height);gl.clearColor(.085,.115,.175,1);gl.clear(gl.COLOR_BUFFER_BIT|gl.DEPTH_BUFFER_BIT)
 gl.useProgram(pMain.p);gl.uniformMatrix4fv(pMain.u('vp'),false,VP);gl.uniformMatrix4fv(pMain.u('moonM'),false,MM);gl.uniform3fv(pMain.u('eyepos'),eye_);gl.uniform3fv(pMain.u('moon'),MOON);gl.uniform1f(pMain.u('on'),st.on);gl.uniform1f(pMain.u('cd'),CD[level])
 gl.uniformMatrix4fv(pMain.u('lampM[0]'),false,new Float32Array([...LM[0],...LM[1]]));gl.uniform3fv(pMain.u('lampP[0]'),new Float32Array([...lampPos(0),...lampPos(1)]));gl.uniform3fv(pMain.u('lampA[0]'),new Float32Array([0,1].flatMap(k=>{const an=(sim.pose[2]+LAMPS[k].a)*D;return [Math.cos(an),Math.sin(an),0]})))
 ;[['moonS','moon'],['lampS0','lamp0'],['lampS1','lamp1']].forEach(([u,k],n)=>{gl.activeTexture(gl.TEXTURE0+n);gl.bindTexture(gl.TEXTURE_2D,maps[k].t);gl.uniform1i(pMain.u(u),n)});gl.activeTexture(gl.TEXTURE5);gl.bindTexture(gl.TEXTURE_2D,half.b);gl.uniform1i(pMain.u('ao'),5);gl.activeTexture(gl.TEXTURE6);gl.bindTexture(gl.TEXTURE_2D,P3.noises);gl.uniform1i(pMain.u('noises'),6);gl.uniform2f(pMain.u('screen'),canvas.width,canvas.height);passN(pMain,mine,false,eye_);gl.activeTexture(gl.TEXTURE0);gl.bindVertexArray(null)
}
// ---- what there is to draw
let cover,hood=[],glow=[],mesh={},bathDoor,tail
const cam={follow:true,shown:0,view:'Bedroom'},DB=DECOR_BED
function drawHome(){
 DB.flat({night:true,floor:'#a98460',wall:'#c3cadb',wall2:'#ccd6dc',wall3:'#d5cfc6',wood:'#7d5636',wm:'walnut',bed:'buttons',fabric:'#5f6f9c',legs:'#3a2a1e',accent:'#7a5fa0',accent2:'#4f7f95',curtain:'#8a93b8',kitchen:'#6f86a0',fridge:'#dfe3e6',kettle:'#4f7f95',pot:'#dcd6ca',lamp:'#d8cdb8',
  rug:{style:'persian',c:['#6d7fa8','#e6dcc8','#8f4f5c','#38456b']},gown:'#8f6f9c',art:['#7a5fa0','#4f7f95','#e6dcc8','#c99a6a'],frame:'#d9d2c2',bathPattern:'checker',bathTile:210,pictures:[[-1180,1560,420,540,'leaf'],[-2450,1590,640,440,'lines']]})
 DB.dock({at:[-2050,-1230,0]});P3.put(box([-2181.2,-1250,80],[-2180,-1210,86]),{color:'#9ad3b4',emit:.8,cast:false})
 DB.bedPillow({at:[-2300,1255,BED.z-12],w:540,d:370,h:128,trim:'#6d7fa8',color:'#f7f3ea'});DECOR.piece({},p=>p(DECOR.wood('#9a6d45',DECOR.X,'oak'),roundBox([DOOR2[0],HALLN+10,0],[DOOR2[1],HALLN+90,14],5,2)))
 DB.compact()
 {const [a,b]=DOOR2,y=HALLN+30;bathDoor=DB.putParts([[{color:'#eceadf',mat:'gloss',rough:.42},merge([roundBox([a+4,y+2,14],[b-4,y+38,108],3,1),box([a+110,y,40],[b-110,y+40,96])])],[{color:'#8f7a62',mat:'oak',grain:[.004,.05,.05]},box([a+5,y+3,108],[b-5,y+37,112])],[{color:'#c9a259',mat:'brass'},cylinder([b-60,y+20,60],[b-60,y+20,92],7,12)]])}
 // what throws the moon's shadows: full walls, a ceiling, and a window left open
 const full=walls.filter(w=>w[4]!=='west').map(w=>box([w[0],w[1],0],[w[2],w[3],WALL_H])),W=[X0-100,X0];moonBlock=P3.upload(merge([...full,box([X0-100,Y0-100,WALL_H],[X1+100,Y1+100,WALL_H+50]),box([W[0],Y0,0],[W[1],Y1,885]),box([W[0],Y0,1920],[W[1],Y1,WALL_H]),box([W[0],Y0,885],[W[1],-500,1920]),box([W[0],500,885],[W[1],Y1,1920]),box([X0-40,-14,885],[X0,14,1920]),box([X0-40,-500,1390],[X0,500,1415])]))
}
function drawThings(){
 cover=DB.duvet({nx:CW,ny:CH,w:1500,l:2000,sub:2,thick:15,box:250,swell:.5,colors:['#7f93bf','#e4e2ea','#56699b'],face:DB.PRINT.pane(250,42,60),back:()=>1,rim:2})
 hood=[0,1].map(k=>{const f=k?-1:1,[x,,z]=LAMPS[k].at;return putN(merge([roundBox([Math.min(x-f*10,x+f*9),-17,z+7],[Math.max(x-f*10,x+f*9),17,z+12],2,2),roundBox([Math.min(x-f*10,x-f*6),-17,z-9],[Math.max(x-f*10,x-f*6),17,z+9],1.5,1),k?roundBox([-68,-6,56],[-60,6,100],2,1):roundBox([64,-6,62],[78,6,70],2,1)]),{color:'#30353a',mat:'plastic',lampPart:true})})
 glow=[0,1].map(k=>{const f=k?-1:1,[x,,z]=LAMPS[k].at;return putN(box([Math.min(x-f*5,x+f*1),-13,z-5],[Math.max(x-f*5,x+f*1),13,z+6]),{color:'#ffd08a',mat:'flat',cast:false})})
 const move_=(l,m)=>l.map(([a,g])=>[a,P3.moved(g,m)]),block=(x,y,z,l,w,a)=>P3.moved(merge([roundBox([-l/2,-w/2,0],[l/2,w/2,18],1.6,1),...Array.from({length:Math.round(l/16)},(_,k)=>[-1,1].map(s=>cylinder([(k+.5)*16-l/2,s*8,18],[(k+.5)*16-l/2,s*8,22],4.8,12))).flat()]),mul(move(x,y,z),turnZ(a)))
 mesh={car:DB.putParts(DB.carParts(55,31,62,'#c8452f')),ball:DB.putParts(DB.ballParts(55,['#e2b13c','#3a6ea5','#e9e2d2'])),
  bricks:DB.putParts([[{color:'#3f7fbf',mat:'gloss',rough:.2},merge([block(-28,-14,0,64,32,0),block(34,15,0,48,32,90)])],[{color:'#d6a92b',mat:'gloss',rough:.2},merge([block(-14,34,0,64,32,25),block(-20,-12,22,64,32,12)])]]),
  slipper:DB.putParts(DB.shoeParts({style:'slipper',l:230,w:88,color:'#b5573f'})),shoe:DB.putParts(DB.shoeParts({l:250,w:88,color:'#51708a'})),book:DB.putParts(DB.bookParts({w:200,h:144,t:32,color:'#8a5a96',mark:'moon'})),
  basket:[...DECOR.basket({r:213,h:300,color:'#c79a5f'}),...DB.dropped({r:150,h:90,color:'#d8d4ea',mat:'cotton'}).map(o=>(o.up=238,o))],dog:DB.putParts(DB.dogParts('#b07f4e'))}
 tail=DB.putParts([[{color:'#a9794a',mat:'fur'},DB.flesh(DB.grow([DB.bone([0,0,0],[-70,20,-8],24,22),DB.bone([-70,20,-8],[-130,70,-20],22,20),DB.bone([-130,70,-20],[-150,130,-28],20,12)],14),[-190,-40,-60],[40,170,40],9)]])
}
const CW=46,CH=52,heights=new Float32Array(CW*CH).fill(BED.z);let flung=0,fresh=true
/** The cover: a cloth that sinks on to whatever lies under it, over the edge of the mattress, thrown to the far side by whoever gets up. */
/** How far the cover has to go sideways, row by row, before it can hang down: a knee may stick out past the mattress. */
function coverEdge(caps,Y){const E=new Float32Array(CH).fill(BED.x1);for(let b=0;b<CH;b++){const y=Y[b*CW];for(const [p,q,ra,rb] of caps)for(let i=0;i<=6;i++){const t=i/6,r=ra+(rb-ra)*t+16,d=y-p[1]-(q[1]-p[1])*t;if(d*d<r*r&&p[2]+(q[2]-p[2])*t>BED.z-30)E[b]=Math.max(E[b],Math.min(BED.x1+170,p[0]+(q[0]-p[0])*t+Math.sqrt(r*r-d*d)))}}
 for(let b=1;b<CH;b++)E[b]=Math.max(E[b],E[b-1]-22);for(let b=CH-2;b>=0;b--)E[b]=Math.max(E[b],E[b+1]-22);return E}
function coverStep(dt){
 const up_=!inBed();flung+=clamp((up_?1:0)-flung,-dt*.6,dt*.9);const f=flung*flung*(3-2*flung),caps=who.caps.filter(c=>c[4]!=='head'&&!(up_&&/^(ua|fa|hand)/.test(c[4]))),P=new Float32Array(3*CW*CH)
 const xa=BED.x0-130,xb=mix([BED.x1+210],[BED.x0+560],f)[0],ya=BED.y0+25,yb=mix([me.y+330],[me.y+240],f)[0],T=BED.z+14,X=new Float32Array(CW*CH),Y=new Float32Array(CW*CH),low=new Float32Array(CW*CH),H=heights
 for(let b=0;b<CH;b++)for(let a=0;a<CW;a++){
  const k=b*CW+a,u=a/(CW-1),v=b/(CH-1),x=xa+(xb-xa)*u,y=ya+(yb-ya)*v+Math.sin(u*9+1)*9*(v>.9?1:0);let h=T+f*(38+34*Math.sin(u*17+v*5)+26*Math.sin(v*21-u*8))*Math.sin(Math.PI*clamp(u*1.02,0,1))+(Math.sin(x*.017+y*.006)+Math.sin(y*.02-x*.008))*4
  for(const [p,q,ra,rb,part] of caps){const more=/^(ua|fa|hand)/.test(part)?92:/foot|toe/.test(part)?40:36,dx=q[0]-p[0],dy=q[1]-p[1],l=dx*dx+dy*dy||1;let t=((x-p[0])*dx+(y-p[1])*dy)/l;t=t<0?0:t>1?1:t;const ex=x-p[0]-dx*t,ey=y-p[1]-dy*t,r=ra+(rb-ra)*t+more,d2=ex*ex+ey*ey;if(d2<r*r){const z=p[2]+(q[2]-p[2])*t+Math.sqrt(r*r-d2);if(z>h&&z<BED.z+420)h=z}if(q[2]>p[2]+60){const c=Math.hypot(x-q[0],y-q[1]),g=rb+18;if(c<g)h=Math.max(h,Math.min(BED.z+420,q[2]+Math.sqrt(g*g-c*c)))}}
  X[k]=x;Y[k]=y;low[k]=h
 }
 const g=fresh?1:1-Math.exp(-dt*9);fresh=false;for(let k=0;k<H.length;k++)H[k]+=(Math.max(low[k],H[k]-60)-H[k])*g
 for(let n=0;n<10;n++)for(let b=0;b<CH;b++)for(let a=0;a<CW;a++){const k=b*CW+a,m=(H[a?k-1:k]+H[a<CW-1?k+1:k]+H[b?k-CW:k]+H[b<CH-1?k+CW:k])/4-1.1;H[k]=Math.max(low[k],H[k]+(m-H[k])*.8)}
 const E=coverEdge(caps,Y);for(let k=0;k<H.length;k++){let x=X[k],z=H[k];const x1=E[k/CW|0],e=x-(x1+6),w=BED.x0-6-x;if(e>0){x=x1+6+Math.min(e,22)+Math.sin(Y[k]*.02)*7*Math.min(1,e/80);z-=Math.max(0,e-10)}else if(w>0){x=BED.x0-6-Math.min(w,22);z-=Math.max(0,w-10)}P[3*k]=x;P[3*k+1]=Y[k];P[3*k+2]=z}
 cover.update(P)
}
const people=[]
function show(dt){
 if(cam.seed!==st.seed+(st.alone?.5:0)){cam.seed=st.seed+(st.alone?.5:0);fresh=true;flung=0;heights.fill(BED.z);moonAge=0}
 who.pose(body);who.show(who.vis);const still=me.mode==='asleep'&&flung<.01&&cam.stillFor>1;cam.stillFor=me.mode==='asleep'?(cam.stillFor||0)+dt:0;if(!still)coverStep(Math.min(.05,dt*app.speed+.001))
 const B=P3.robotBase();for(const o of [...hood,...glow]){o.model=B;o.visible=!st.alone}for(const o of glow)o.emit=st.on*2.2+.02;for(const o of bathDoor)o.visible=!!me.shut
 for(const [k,l] of Object.entries(mesh)){const t=things.find(q=>q.kind===k);for(const o of l){o.visible=!!t;if(t)o.model=k==='ball'?mul(move(t.p[0],t.p[1],55),mul(turnZ(t.a),lift(t.roll||0))):mul(move(t.p[0],t.p[1],o.up||0),turnZ(t.a))}}
 const d=things.find(q=>q.kind==='dog');for(const o of tail)o.visible=!!d;if(d){const m=mul(mul(move(d.p[0],d.p[1],0),turnZ(d.a)),mul(move(-285,60,62),turnZ(d.seen&&st.busy?Math.sin(st.now*9)*16*Math.max(0,Math.sin(st.now*.9)):0)));for(const o of tail)o.model=m}
}
// ---- the page
const VIEWS={Bedroom:{az:-52,el:27,dist:5000,at:[-1500,0,300]},'At floor level':{az:-28,el:8,dist:2600,at:[-1100,150,250]},'Whole home':{az:-76,el:40,dist:8700,at:[-150,120,420]},Hall:{az:-62,el:30,dist:4200,at:[900,-600,250]},'From above':{az:-90,el:86,dist:8000,at:[-300,0,0]}}
function setView(n){const v=VIEWS[n];Object.assign(view,v,{at:v.at.slice()});if(innerWidth<700)view.dist*=1.25;cam.view=n;cam.follow=false;marks()}
function marks(){
 $('#pause').textContent=app.paused?'Play':'Pause';$('#follow').setAttribute('aria-pressed',cam.follow);$('#labels').setAttribute('aria-pressed',scene.showLabels);$('#lux').setAttribute('aria-pressed',!!cam.lux)
 document.querySelectorAll('#speeds button').forEach(b=>b.setAttribute('aria-pressed',b.textContent==='×'+app.speed));document.querySelectorAll('#colors button').forEach((b,k)=>b.setAttribute('aria-pressed',k===P3.finish));document.querySelectorAll('#levels button').forEach((b,k)=>b.setAttribute('aria-pressed',k===level));document.querySelectorAll('#paces button').forEach((b,k)=>b.setAttribute('aria-pressed',k===(me.kind.pace>430?1:0)))
}
function page(){
 P3.buttons('#views',Object.keys(VIEWS),setView);P3.buttons('#speeds',['×1','×2','×4'],n=>{app.speed=+n.slice(1);marks()});P3.buttons('#colors',['Clay','Sage','Graphite'],n=>{P3.finish=['Clay','Sage','Graphite'].indexOf(n);marks()})
 P3.buttons('#levels',['Dim','Middle','Bright'],n=>{level=['Dim','Middle','Bright'].indexOf(n);marks()});P3.buttons('#paces',['Slow','In a hurry'],n=>{me.kind.pace=n==='Slow'?260:600;if(n==='Slow')me.pass=false;marks()})
 $('#steps').innerHTML=STEPS.map(s=>'<li>'+s+'</li>').join('')
 $('#pause').onclick=()=>{app.paused=!app.paused;marks()};$('#follow').onclick=()=>{cam.follow=!cam.follow;if(cam.follow)view.dist=Math.min(view.dist,innerWidth<700?4600:3900);marks()};$('#labels').onclick=()=>{scene.showLabels=!scene.showLabels;marks()};$('#lux').onclick=()=>{cam.lux=!cam.lux;marks()}
 $('#plus').onclick=()=>P3.zoom(1/1.2);$('#minus').onclick=()=>P3.zoom(1.2)
 $('#go').onclick=()=>{if(app.paused)app.paused=false;if(st.ended||st.alone)deal();marks();P3.run(job)};$('#stop').onclick=()=>P3.run(halt);$('#another').onclick=()=>{deal();marks()}
 $('#without').onclick=()=>{const k=me.kind;deal(st.seed,true);me.kind=k;app.paused=false;marks();P3.run(job)}
 const l=(p,text,dx,dy)=>({p,text,dx,dy}),busy=f=>()=>st.on>.1?f():null
 scene.labels=[l(busy(()=>lampPos(0)),'Lamp for the way ahead',30,-70),l(busy(()=>lampPos(1)),'Lamp for your next step',-150,-50),l([DOORX,HALLN,60],'Bathroom, with a sill',20,-60),l([WAIT[0],WAIT[1],0],'It waits here',-90,-50),l([DOCK[0],DOCK[1],20],'Its charger',-60,50),l([-1400,0,5],'Moonlight',30,60)]
}
app.frame=dt=>{
 show(dt)
 if(cam.follow&&!st.alone){const b=bodyPose(),h=who.J.pelvis,near=clamp(1-(gap2(b,h)-1500)/3500,.12,.5),to=[b[0]+(h[0]-b[0])*near,b[1]+(h[1]-b[1])*near,upright()?430:260],e=1-Math.exp(-dt/.5);view.at=view.at.map((x,k)=>x+(to[k]-x)*e)}
 else if(cam.follow){const h=who.J.pelvis,to=[h[0],h[1],400],e=1-Math.exp(-dt/.5);view.at=view.at.map((x,k)=>x+(to[k]-x)*e)}
 if(performance.now()-cam.shown>150){cam.shown=performance.now();const up_=upright()&&who.vis
  P3.stats([['Night',clockText(st.clock)],['Light on your next step',st.step.toFixed(2)+' lux'],['Lamp in your eyes',st.glare<.001?'hidden by the hood':st.glare.toFixed(2)+' lux'],['Robot to your feet',up_&&!st.alone?(Math.max(0,Math.min(...sim.feet.flatMap(f=>[0,1].map(k=>segGap(f,who.J['ankle'+k],who.J['toe'+k])-52))))/1000).toFixed(2)+' m':'-'],['Moved aside',st.moved],['Stepped on',st.trod.length],['Now',st.what]])}
}
function bubble(fg,text,p,colour,W,H){
 fg.font='600 14px system-ui';fg.textBaseline='middle';fg.textAlign='left';const lines=[''],max=Math.min(230,W-40);for(const w of text.split(' ')){const l=lines[lines.length-1];if(l&&fg.measureText(l+' '+w).width>max)lines.push(w);else lines[lines.length-1]=l?l+' '+w:w}
 const w=Math.max(...lines.map(l=>fg.measureText(l).width))+22,h=lines.length*19+13,x=clamp(p[0]-w/2,6,W-w-6),y=clamp(p[1]-h-22,46,H-h-20)
 fg.fillStyle=colour;fg.beginPath();fg.roundRect(x,y,w,h,10);fg.fill();fg.beginPath();fg.moveTo(clamp(p[0]-7,x+10,x+w-24),y+h-.8);fg.lineTo(p[0],y+h+13);fg.lineTo(clamp(p[0]+7,x+24,x+w-10),y+h-.8);fg.fill();fg.fillStyle='#10261c';lines.forEach((l,k)=>fg.fillText(l,x+11,y+16+k*19))
}
app.overlay=fg=>{
 render();const W=stage.clientWidth,H=stage.clientHeight
 if(cam.lux&&st.on>.1){fg.textAlign='center';fg.textBaseline='middle';fg.font='600 10.5px system-ui';const c=sim.pose;for(let i=-6;i<=6;i++)for(let j=-6;j<=6;j++){const p=[Math.round(c[0]/250)*250+i*250,Math.round(c[1]/250)*250+j*250,2];if(shutP[cellOf(p[0],p[1])]&&furniture.concat(walls).some(f=>roomTo(f,p[0],p[1])<30))continue;const v=luxAt(p);if(v<.05)continue;const s=P3.project(p);if(!s)continue;fg.fillStyle=v>=SEE?'#fff3d8':'#8fb0e0';fg.fillText(v>=10?Math.round(v):v.toFixed(1),s[0],s[1])}}
 const h=who.J&&who.vis&&P3.project(P3.add(who.J.head,[0,0,130]));if(h&&body.asleep){fg.fillStyle='#c9d8f0';fg.textAlign='center';for(let k=0;k<3;k++){const u=(st.now*.35+k/3)%1;fg.globalAlpha=Math.sin(u*Math.PI);fg.font='700 '+Math.round(11+u*13)+'px system-ui';fg.fillText('z',h[0]+u*26+Math.sin(u*6)*5,h[1]-u*52)}fg.globalAlpha=1}
 fg.textAlign='left';fg.textBaseline='middle';fg.font='600 15px system-ui';const t=clockText(st.clock)+(st.rate>1?'  a few minutes pass, shown fast':'')+(st.alone?'  without the robot':'');fg.fillStyle='#0b100fd0';fg.fillRect(10,10,fg.measureText(t).width+20,28);fg.fillStyle=st.rate>1||st.alone?'#ffd257':'#eef5f2';fg.fillText(t,20,25)
 if(me.shut){const p=P3.project([DOORX,HALLN+50,110]);if(p)bubble(fg,'Occupied',p,'#ffe9d6',W,H)}
 if(talk.robot.until>st.now&&!st.alone){const b=bodyPose(),p=P3.project([b[0],b[1],170]);if(p)bubble(fg,talk.robot.text,p,'#9ad3b4',W,H)}
 if(talk.you.until>st.now&&who.J&&who.vis){const p=P3.project(P3.add(who.J.head,[0,0,120]));if(p)bubble(fg,talk.you.text,p,'#ffffff',W,H)}
}
if(live){initLight();drawHome();who.build();drawThings();mine.push(...scene.objects.splice(0));bot.visible=false;scene.sky='#0d141f';Object.assign(view,{min:350,max:14000});page()}
const wants=typeof location!=='undefined'&&new URLSearchParams(location.search).get('seed')
deal(wants?+wants:undefined)
if(live){app.speed=2;setView('Bedroom');cam.follow=true;marks();P3.start()}
return {st,me,wk,who,things,deal,job,halt,setView,luxAt,cam,setLevel:n=>{level=n},get line(){return line},get shapes(){return mine},get body(){return body},
 report:()=>({seed:st.seed,t:Math.round(st.time),what:st.what,ended:st.ended,alone:st.alone,mode:me.mode,leg:me.leg,pace:Math.round(me.kind.pace),pass:me.pass,trod:st.trod.join(),moved:st.moved,things:things.map(t=>t.kind+(t.seen?'*':'')+(t.left?'!':'')).join(),near:Math.round(st.near),joints:st.joints,steps:st.lux.length,lit:st.lux.filter(v=>v>=SEE).length,glare:+st.glare.toFixed(3),force:+st.force.toFixed(2),pose:sim.pose.map(Math.round),wk:[Math.round(wk.x),Math.round(wk.y)]})}
})()
if(typeof module!=='undefined')module.exports=NIGHTLIGHT
