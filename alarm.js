'use strict'
// The alarm that walks away: a bedroom in the morning, somebody asleep, and the phone rings on the robot's back.
// Loaded after play3d.js. mm, degrees, z up; x east, y north. The sleeper has a mind of their own (chance and how awake they are);
// the robot only reacts to what it could see and hear. Reach, throws, loudness, footsteps and who gets where first are worked out as
// they happen, so every morning runs differently and the sleeper sometimes wins.
const ALARM=(()=>{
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
// ================= the phone, its sound, and what is assumed =================
const LOUD={at1m:62,start:-8,most:4,rise:.12,pillow:12,wall:7,under:8,hear:42}             // dB; dB per second; what a pillow over the ears, a wall, a pillow on the phone take away
const TOP=215,HOPE=800,REACT=.35                          // robot's quick walk (mm/s, before the legs' own limits); fastest it expects you to walk; how long it takes to notice something (s)
const QUICK={gait:'Trot',rate:2.5,step:10,height:34}
const SEAT=[8,0,92]                                        // middle of the phone, standing in a holder on the tray
const st={busy:false,what:'Charging',said:'',stage:-1,time:0,clock:7*3600-40,rate:1,ringing:false,vol:LOUD.start,ear:0,taken:false,ended:'',why:'',near:1e9,joints:0,snoozed:0,hits:0,thrown:0,grabs:0,stops:0,shove:[0,0],covered:null,walked:0,far:0,wins:null,n:0,limit:15*60}
const phone={p:[0,0,0],m:P3.ONE,by:'robot'}
let snoozes=1
const say=t=>{if(st.said!==t){st.said=t;const e=$('#task');if(e)e.textContent=t}}
const talk={you:{text:'',until:0},robot:{text:'',until:0}},speak=(who_,text,s=2.6)=>{talk[who_]={text,until:st.now+s}}
st.now=0
// ================= the sleeper =================
const who=FIG.make({man:true,top:'pyjama',bottom:'pyjama',shirt:'#6f88ad',trousers:'#6f88ad',piping:'#eee7d8',hairStyle:'short',hair:'#5a4030',skin:'#cf9a78',socks:'#cf9a78',barefoot:true,brow:'#4a3428'})
const EAST=[1,0,0],me={mode:'asleep',t:0,A:0,lie:'side',x:0,y:0,lean:0,want:0,hand:null,next:3,plan:null,force:null,calm:0,moved:0,pillows:[],hide:false,kind:{}}
let body=null,aimPose=null
const inBed=()=>['asleep','reach','throw','hide','snooze','lying back'].includes(me.mode),sitting=()=>me.mode==='sitting up'||me.mode==='sitting',upright=()=>['standing up','stretching','walking','bending','holding','going back'].includes(me.mode)
const LAID={
 side:{at:[0,0,150],up:[0,1,0],lat:[.05,0,-1],upC:[0,.999,.03],latC:[.12,0,-.99],upH:[.1,.98,.1],latH:[.1,.1,-1],hands:[{to:[270,560,60],pole:[.6,-.6,-1],dir:[-.2,1,0],palm:[0,0,-1]},{to:[240,430,95],pole:[.3,-1,.4],dir:[.3,.9,-.2],palm:[0,0,-1]}],feet:[{to:[90,-690,46],pole:[1,0,0],dir:[.7,-.7,0]},{to:[190,-600,75],pole:[1,.1,-.1],dir:[.7,-.7,-.1]}]},
 back:{at:[0,0,104],up:[0,1,0],lat:[1,0,0],upC:[0,1,.05],latC:[1,0,0],upH:[0,1,.12],latH:[.8,0,-.6],hands:[{to:[330,20,52],pole:[1,-.2,.1],dir:[.1,-1,0],palm:[0,0,-1]},{to:[-40,240,215],pole:[-1,0,-.2],dir:[.95,.25,-.1],palm:[0,0,-1]}],feet:[{to:[130,-800,60],pole:[.3,0,1],dir:[.3,-.4,.85]},{to:[-110,-805,60],pole:[-.2,0,1],dir:[-.25,-.4,.87]}]},
 front:{at:[0,0,104],up:[0,1,0],lat:[-1,0,0],upC:[0,1,.0],latC:[-1,0,0],upH:[.02,1,.1],latH:[-.35,0,-.94],hands:[{to:[-330,600,50],pole:[-1,-.4,0],dir:[.4,.9,0],palm:[0,0,-1]},{to:[320,590,50],pole:[1,-.3,0],dir:[-.3,1,0],palm:[0,0,-1]}],feet:[{to:[-125,-800,58],pole:[-.2,0,-1],dir:[-.1,-1,-.1]},{to:[230,-660,56],pole:[1,.2,0],dir:[.3,-1,-.1]}]},
}
const lay=P=>{const m=p=>[p[0]+me.x,p[1]+me.y,p[2]+BED.z-14];return {floor:BED.z-14,...P,at:m(P.at),sh:[[0,0,0],[0,0,0]],hands:P.hands.map(h=>({...h,to:m(h.to)})),feet:P.feet.map(f=>({...f,to:m(f.to)}))}}
/** Rolled towards the edge with one arm out. lean 0..1: how far the chest comes over the edge. */
function reachPose(lean,to){
 const P=lay(LAID.side),u=P3.norm([.16+.62*lean,.98-.3*lean,.02-.2*lean]);P.at=[me.x+50+(BED.x1-190-me.x)*.85*lean,me.y-20,BED.z+122];P.up=P3.norm([.1+.35*lean,.95,0]);P.lat=[-.55,.05,-.8];P.upC=u;P.latC=[-.8,.25,-.55];P.upH=P3.norm([.55,.8,.12]);P.latH=[-.7,.4,-.6]
 P.hands=[{to:[Math.min(P.at[0]+240,BED.x1-60),me.y+430,BED.z+40],pole:[0,-1,.2],dir:[.3,.9,0],palm:[0,0,-1]},{to:to||[me.x+420,me.y+430,BED.z+150],pole:[.1,-.7,.7],dir:null,palm:null}];P.feet=P.feet.map((f,k)=>({...f,to:[f.to[0]+60*lean,f.to[1]+60*lean,f.to[2]]}));return P
}
const SITX=BED.x1-80,FEETX=BED.x1+320
function sitPose(o={}){
 const y=me.y,s=o.slouch??.6,P={floor:0,at:[SITX,y,BED.z+88],up:P3.norm([-.05,0,1]),lat:[0,1,0],upC:P3.norm([.1+.35*s,0,1]),latC:[0,1,0],upH:P3.norm([.1+.6*s,0,1]),latH:[0,1,0],sh:[[0,0,0],[0,0,0]],feet:[1,-1].map(b=>({to:[FEETX,y+88*b,ANK],pole:[1,0,.4],dir:P3.norm([1,.12*b,-.25])}))}
 const q=me.t%9,yawn=q>2&&q<4.6&&me.mode==='sitting'
 P.hands=[1,-1].map((b,k)=>k===1&&yawn?{to:[SITX+205,y-20,BED.z+640],pole:[.2,-1,-.6],dir:P3.norm([-.45,.45,.75]),palm:[-1,0,.2]}:{to:[SITX+40,y+b*300,BED.z+42],pole:[-.6,b,0],dir:P3.norm([.75,b*.6,-.12]),palm:[0,0,-1]});if(yawn)P.upH=P3.norm([-.12,0,1]);return P
}
/** Where a stretched hand could get to at the height of the phone: x of the reach from the bed, for this lying place. */
const envs={}
function envelope(lean){const key=lean+'|'+me.x+'|'+me.y;if(envs.key!==key){envs.key=key;envs.v=envelope_(lean)}return envs.v}
function envelope_(lean){const S=FIG.solvePose(reachPose(lean)).J.shoulder1,h=S[2]-125,R=FIG.UA+FIG.FA+HANDL;return S[0]+Math.sqrt(Math.max(0,R*R-h*h))}
const HANDL=90,ear=()=>who.J.head
// ---- pillows: a soft flat thing that is thrown, bounces a little, slides, and lies on whatever it lands on
const PIL={half:[270,185,62],kg:.6}
const pillow=(x,y,a,main)=>({p:[x,y,BED.z+(main?48:62)],v:[0,0,0],a,w:0,tilt:0,main,state:'bed',on:false})
const botBox=()=>{const b=bodyPose();return [b[0],b[1]]}
const REST=140                                             // height of a pillow's middle above the floor when it lies over the robot and its phone, less its own half thickness
function pillowStep(q,dt){
 if(q.state==='bed'||q.state==='hand'||q.state==='head')return
 const [bx,by]=botBox(),dx=q.p[0]-bx,dy=q.p[1]-by,c=Math.cos(q.a*D),s=Math.sin(q.a*D),lx=c*dx+s*dy,ly=-s*dx+c*dy
 const over=Math.hypot(Math.max(0,Math.abs(lx)-PIL.half[0]*.75),Math.max(0,Math.abs(ly)-PIL.half[1]*.75))<95,centred=Math.abs(lx)<PIL.half[0]*.8&&Math.abs(ly)<PIL.half[1]*.85
 const bed=q.p[0]<BED.x1&&q.p[1]>BED.y0,stand=q.p[0]>STAND[0]&&q.p[0]<STAND[2]&&q.p[1]>STAND[1],base=bed?BED.z:stand?520:0
 let floor=base+PIL.half[2]*.8;q.on=false
 if(!base&&over&&q.p[2]>95&&q.p[2]<205){
  if(!q.hit&&q.state==='air'){                             // it hits: the robot and the pillow go on together for a moment, the robot slides on its feet
   q.hit=true;st.hits++;const k=PIL.kg/(PIL.kg+.9)*1.15,push=centred?1:.55;st.shove=[q.v[0]*k*push,q.v[1]*k*push];q.v[0]*=.35;q.v[1]*=.35;speak('robot','Oof.',1.6)
  }
  if(centred){floor=REST+PIL.half[2]*.6;q.on=true}
 }
 if(!base&&q.state==='down'&&!inBed()&&who.J.ankle0)for(const j of [who.J.ankle0,who.J.ankle1,who.J.toe0,who.J.toe1]){const d=gap2(j,q.p);if(d<250&&j[2]<170){const u=d>20?[(q.p[0]-j[0])/d,(q.p[1]-j[1])/d]:[0,1];q.v[0]=u[0]*420;q.v[1]=u[1]*420+(sitting()?120:0)}}      // feet push it aside
 q.v[2]-=9810*dt;for(let k=0;k<3;k++)q.p[k]+=q.v[k]*dt
 if(q.p[2]<=floor){
  q.p[2]+=(floor-q.p[2])*Math.min(1,dt*30);if(q.v[2]<0)q.v[2]*=-.12;if(Math.abs(q.v[2])<60)q.v[2]=0;if(q.state==='air')q.state='down'
  const vx=q.v[0]-(q.on?sim.v[0]*0:0),l=Math.hypot(q.v[0],q.v[1]),f=5200*dt;if(l>f){q.v[0]-=q.v[0]/l*f;q.v[1]-=q.v[1]/l*f}else q.v[0]=q.v[1]=0;q.w*=1-Math.min(1,dt*6)
  if(q.on&&wantAway()){const c2=Math.cos(sim.pose[2]*D),s2=Math.sin(sim.pose[2]*D);q.p[0]+=(c2*sim.v[0]-s2*sim.v[1])*.4*dt;q.p[1]+=(s2*sim.v[0]+c2*sim.v[1])*.4*dt}      // it drags along a little as the robot walks out from under it
 }
 q.a+=q.w*dt
 for(const [k,lo,hi] of [[0,X0+200,-300],[1,Y0+200,Y1-200]])if(q.p[k]<lo||q.p[k]>hi){q.p[k]=clamp(q.p[k],lo,hi);q.v[k]*=-.2}
 const edge=!base&&over&&!centred&&q.state==='down';q.tilt+=((edge?22:0)-q.tilt)*Math.min(1,dt*8);q.tdir=[dx,dy]
}
const wantAway=()=>!!st.covered
// ---- what the sleeper does next: chance, and how awake they are. A: 0 fast asleep, 1 wide awake.
const go_=(mode)=>{me.mode=mode;me.t=0}
const mutter=()=>speak('you',pick(['Mmmh.','Nooo.','What day is it?','Shhh.','Not yet.','Mum?','It is Sunday.','Ngh.']))
function choose(){
 const f=me.force;me.force=null;if(f)return f
 const A=me.A,k=me.kind,w=A<.18?{mutter:1}:A<.5?{reach:.38,snooze:st.snoozed<snoozes?.3:.08,hide:.2,mutter:.25,throw:.12*k.temper}:A<.8?{reach:.34,throw:.4*k.temper,snooze:st.snoozed<snoozes?.2:.05,hide:.08,'sit':.22}:{sit:.85,throw:.1*k.temper,reach:.08}
 let s=0;for(const v of Object.values(w))s+=v;let r=rnd()*s;for(const [n,v] of Object.entries(w)){r-=v;if(r<=0)return n}return 'mutter'
}
function begin(act){
 me.hide=false
 if(act==='mutter'){mutter();me.next=between(3,7);if(me.mode==='hide')go_('asleep')}
 else if(act==='reach'){go_('reach');me.want=chance(.35+me.A*.7)?1:between(.1,.5);me.hand=null;me.dur=between(2.6,4.5);st.grabs++;if(chance(.5))speak('you',pick(['Where is it...','Come here.','Got you.','Off.']))}
 else if(act==='throw'){const q=me.pillows.find(p=>p.state==='bed'&&!p.main);if(!q){begin('reach');return}go_('throw');me.pil=q;me.hand=null;st.thrown++;speak('you',pick(['Go away!','Take that.','Enough!']))}
 else if(act==='snooze'){go_('snooze');speak('you','Five more minutes...',3)}
 else if(act==='hide'){go_('hide');me.hide=true;speak('you','La la la.',2);me.dur=between(7,14)}
 else if(act==='sit'){go_('sitting up');speak('you',pick(['All right, all right.','Fine.','I am up. I am up.']),2.4)}
}
/** The way to where the phone is, ending an arm's length from it. */
function wayTo(q,stand=470){
 const a=[wk.x,wk.y],w=[a],hall=y=>-960
 if(q[0]>-60){if(a[0]<-420)w.push([-420,-955]);if(a[0]<150)w.push([150,-985]);if(q[1]>-800&&q[0]<2650)w.push([Math.max(a[0],q[0]-190),-960]);else if(q[0]>2700)w.push([2500,-960],[Math.max(2900,q[0]-420),Math.min(-700,q[1]-250)])}
 else if(a[0]>-60){w.push([150,-985],[-420,-955])}
 const l=w[w.length-1],d=gap2(l,q)||1;w.push([q[0]+(l[0]-q[0])/d*stand,q[1]+(l[1]-q[1])/d*stand]);return w.filter((p,k)=>!k||gap2(p,w[k-1])>5)
}
function personStep(dt){
 me.t+=dt;const k=me.kind,L=st.ear=st.ringing?loudAt():0
 // how the sound wakes: more above 42 dB, less for a deep sleeper; without it sleep comes back
 let dA=L>LOUD.hear?(L-LOUD.hear)*.00125*k.light:-.011*(st.rate>1?.35*st.rate/10:1);if(sitting())dA+=.012;if(upright())dA+=.03;if(me.mode==='reach'||me.mode==='throw')dA+=.008
 me.A=clamp(me.A+dA*dt,0,1);const moving=['reach','throw','sitting up'].includes(me.mode);me.calm=moving?0:me.calm+dt
 let P,tau=.4,th=.25
 if(me.mode==='asleep'){P=lay(LAID[me.lie]);if(st.busy&&st.ringing||me.force){me.next-=dt;if(me.next<=0||me.force)begin(choose())}}
 else if(me.mode==='reach'){
  const lunge=me.t<me.dur;me.lean+=clamp((lunge?me.want:0)-me.lean,-dt*.9,dt*k.quick/850);P=reachPose(me.lean)
  const aimAt=st.taken&&phone.by==='you'?[me.x+300,me.y+420,BED.z+120]:lunge?phone.p:P.hands[1].to;moveHand(aimAt,k.quick*(me.t<.35?.3:1)*dt);P.hands[1].to=me.hand;P.hands[1].palm=[0,0,-1];P.hands[1].dir=lunge&&me.hand[0]>BED.x1?P3.norm([.5,-.1,-.85]):null;tau=.22;th=.02
  if(lunge&&!st.taken&&P3.len(P3.sub(who.J.hand1,phone.p))<78)take('bed')
  if(me.t>me.dur+1&&me.lean<.02){me.next=between(2.5,5.5);go_('asleep');me.lie='side'}
 }
 else if(me.mode==='throw'){
  const q=me.pil,t=me.t,y=me.y;P=lay(LAID.side);P.at=[me.x+20,y,BED.z+120];const r=clamp((t-.7)/.5,0,1)-clamp((t-2.3)/.8,0,1);P.upC=P3.norm([.25*r,1-.45*r,.75*r]);P.latC=P3.norm([-.1-.5*r,.5*r,-1+.3*r]);P.upH=P3.norm([.3*r,1-.5*r,.9*r+.1]);P.latH=P.latC
  const grab=q.state==='bed'?[q.p[0]+120,q.p[1]-60,q.p[2]+40]:null
  const to=t<.75?grab||q.hold:t<1.45?[me.x-230,y+640,BED.z+560]:[me.x+430,y+360,BED.z+520]
  moveHand(to||me.hand,(t<1.45?1500:4300)*dt,true);P.hands[1]={to:me.hand,pole:[-.5,.2,.8],dir:null,palm:null};tau=.16;th=.02
  if(t>.62&&q.state==='bed')q.state='hand'
  if(q.state==='hand'){const h=who.J.hand1;q.p=[h[0]-60,h[1]+20,h[2]+30];q.a+=dt*90
   if(t>1.62){                                             // let go: a throw that would land on the phone, less the thrower's aim
    const a=who.J.hand1,b=phone.p,d=gap2(a,b)*(1+bell()*.12*k.aim),an=Math.atan2(b[1]-a[1],b[0]-a[0])+bell()*9*k.aim*D,T=clamp(d/2600,.38,.8);q.state='air';q.hit=false;q.v=[Math.cos(an)*d/T,Math.sin(an)*d/T,(b[2]-a[2]+.5*9810*T*T)/T];q.w=bell()*160
   }}
  if(t>3.3){me.next=between(3,6);me.lie='side';go_('asleep')}
 }
 else if(me.mode==='hide'){P=lay(LAID.front);P.hands=[-1,1].map((b,n)=>({to:[me.x+b*150,me.y+770,BED.z+190],pole:[b,-.5,0],dir:P3.norm([-b*.8,.5,0]),palm:[0,0,-1]}));const q=me.pillows.find(p=>p.state==='bed'&&!p.main)||me.pillows.find(p=>p.main&&p.state==='bed');if(q&&me.t>.5&&q.state==='bed'){q.state='head'}
  me.lie='front';if(me.t>me.dur||me.force){uncover();if(me.force)begin(choose());else{me.next=between(1,3);go_('asleep')}}}
 else if(me.mode==='snooze'){P=lay(LAID[me.lie]);if(me.t>3.2){me.next=between(2,4);go_('asleep')}}
 else if(me.mode==='lying back'){P=lay(LAID.side);me.lie='side';tau=.5;if(me.t>2.4){me.next=between(3,7);go_('asleep');me.next=between(3,8)}}
 else if(me.mode==='sitting up'){uncover();P=sitPose();tau=me.t<1?.45:.3;if(me.t>2.6){go_('sitting');me.dur=between(5,12)*k.slow}}
 else if(me.mode==='sitting'){P=sitPose();const f=me.force;if(f==='reach'){me.force=null;speak('you','I am sitting. It is too far.',2)}else if(f==='sleep'){me.force=null;me.A=Math.min(me.A,.5);speak('you','No.',1.5);go_('lying back')}
  else if(me.t>me.dur||f==='sit'){me.force=null;if(f!=='sit'&&!st.taken&&chance(k.stubborn*(1.5-me.A))){me.A*=.6;speak('you',pick(['No. Too early.','Just one minute.']));go_('lying back')}else if(me.A>.7||f==='sit'||st.taken){go_('standing up');standAt(FEETX,me.y,0)}else{me.t=0;me.dur=between(3,6)}}}
 else if(me.mode==='standing up'){const u=clamp(me.t/1.1,0,1);P=uprightPose({slouch:1-u*.5});if(u<.6){P.upC=P3.norm([.8,0,1]);P.at=[SITX+(FEETX-SITX)*u/.6,me.y,BED.z+110+u*250]}tau=.22;if(me.t>1.6){go_(chance(.6)?'stretching':'walking')}}
 else if(me.mode==='stretching'){P=uprightPose({slouch:0,hands:[1,-1].map(b=>({to:[wk.x-40,wk.y+b*190,1880+30*Math.sin(me.t*3)],pole:[0,b,0],dir:[0,b*.25,1],palm:[1,0,0]}))});P.upC=P3.norm([-.1,0,1]);tau=.3;if(me.t<.1)speak('you','Aaaah.',1.6);if(me.t>1.8)go_('walking')}
 else if(me.mode==='walking'){
  if(st.taken){go_('holding')}else{
   const q=phone.p;if(!wk.way||me.aimed&&gap2(me.aimed,q)>140&&me.t-me.replan>.5){wk.way=wayTo(q);wk.done=0;me.aimed=q.slice();me.replan=me.t}
   // someone walking stops for a thing in front of the feet
   const c=Math.cos(wk.a*D),s=Math.sin(wk.a*D),b=botBox(),fx=c*(b[0]-wk.x)+s*(b[1]-wk.y),fy=-s*(b[0]-wk.x)+c*(b[1]-wk.y),near=fx>0&&fx<430&&Math.abs(fy)<230;if(near&&!me.blocked)st.stops++;me.blocked=near
   me.pause=(me.pause||0)-dt;if(me.pause<-between(7,14)){me.pause=between(1,2.4);speak('you',pick(['Yaaawn.','Come back here.','Coffee.','I can hear you.']),2)}
   const d=gap2([wk.x,wk.y],q),there=walkStep(dt,near||me.pause>0?0:k.pace,Math.atan2(q[1]-wk.y,q[0]-wk.x)/D)
   P=uprightPose({slouch:.8*(1-me.A*.6),down:d<900});tau=.12;th=.05
   if((there||d<520)&&d<640&&wk.v<30&&P3.still())go_('bending')
   if(me.force==='sleep'){me.force=null;me.mode='going back';me.t=0;wk.way=null}else if(me.force&&me.force!=='sleep')me.force=null
  }}
 else if(me.mode==='bending'){walkStep(dt,0,Math.atan2(phone.p[1]-wk.y,phone.p[0]-wk.x)/D);P=stoopPose(phone.p,1);tau=.3;th=.2;if(!st.taken&&me.t>.8&&(P3.len(P3.sub(who.J.hand1,phone.p))<95||me.t>2.2))take(wk.x>2650?'kitchen':wk.x>-50?'hall':'bedroom');if(!st.taken&&gap2([wk.x,wk.y],phone.p)>760){go_('walking');wk.way=null}if(st.taken&&me.t>1.9)go_('holding')}
 else if(me.mode==='holding'){walkStep(dt,0);const c=Math.cos(wk.a*D),s=Math.sin(wk.a*D);P=uprightPose({slouch:.2,down:true,hands:[null,{to:[wk.x+c*300+s*60,wk.y+s*300-c*60,HIP+290],pole:[-c+s*.4,-s-c*.4,-.8],dir:P3.norm([c*.7-s*.45,s*.7+c*.45,.6]),palm:[-c*.6,-s*.6,.6]}]});tau=.35;if(me.t>4&&me.back){me.back=false;speak('you','Back to bed.',2.4);go_('going back');wk.way=null}}
 else if(me.mode==='going back'){
  if(!wk.way){wk.way=[[wk.x,wk.y],...(wk.x>-60?[[150,-985],[-420,-955]]:[]),[FEETX+20,me.y]];wk.done=0}
  const there=walkStep(dt,k.pace,0);P=uprightPose({slouch:1});tau=.12;th=.05
  if(there){P=sitPose({slouch:1});tau=.45;me.sat=(me.sat||0)+dt;if(me.sat>1.8){me.sat=0;go_('lying back')}}
 }
 aimPose=P;if(!body)body=P
 const a=1-Math.exp(-dt/tau),h=1-Math.exp(-dt/th),f=upright()&&me.mode!=='standing up'?1-Math.exp(-dt/.04):a,feet=smoothTo(body.feet,P.feet,f),hands=smoothTo(body.hands.map(clean),P.hands.map(clean),Math.max(a,h));body=smoothTo(body,{...P,hands:P.hands.map(clean)},a);body.feet=feet;body.hands=hands;body.floor=P.floor;body.asleep=inBed()&&me.A<.55&&me.mode!=='throw'&&me.mode!=='reach'
}
const clean=h=>{const o={to:h.to,pole:h.pole};if(h.dir)o.dir=h.dir;if(h.palm)o.palm=h.palm;return o}
/** The hand travels at a limited speed; on the way out it first goes over the edge of the mattress, then down. */
function moveHand(to,step,free){
 if(!me.hand)me.hand=who.J.hand1?P3.sub(who.J.hand1,[0,0,0]).slice():to.slice();const over=!free&&to[2]<BED.z&&me.hand[0]<BED.x1+45,back_=!free&&to[0]<BED.x1&&me.hand[0]>BED.x1+45&&me.hand[2]<BED.z+60,g=over||back_?[BED.x1+(over?85:60),to[1]*.5+me.hand[1]*.5,BED.z+95]:to,d=P3.sub(g,me.hand),l=P3.len(d);me.hand=l<=step?g.slice():P3.add(me.hand,P3.mulS(d,step/l))
}
function uncover(){me.hide=false;for(const q of me.pillows)if(q.state==='head'){q.state='bed';q.p=[q.main?me.x:me.x-420,1255,BED.z+(q.main?48:62)];q.a=q.main?0:12}}
const crossed=(a,b)=>walls.filter(w=>w[4]==='inner').filter(w=>{let t0=0,t1=1;for(const k of [0,1]){const d=b[k]-a[k],i=1/(d||1e-9);let u=(w[k]-a[k])*i,v=(w[k+2]-a[k])*i;if(u>v)[u,v]=[v,u];t0=Math.max(t0,u);t1=Math.min(t1,v)}return t0<t1}).length
const loudAt=()=>{const e=ear(),r=Math.max(200,P3.len(P3.sub(e,phone.p)));return LOUD.at1m+st.vol-20*Math.log10(r/1000)-Math.min(2,crossed(phone.p,e))*LOUD.wall-(me.hide&&me.t>.8?LOUD.pillow:0)-(st.covered?LOUD.under:0)}
function take(where){
 st.taken=true;phone.by='you';const d=Math.max(0,phone.p[0]-BED.x1)/1000;st.wins={where,far:phoneWay()};me.took=st.now
 if(where==='bed')speak('you','Ha.',2.5);else speak('you',where==='kitchen'?'All right. I am up.':'Got you.',3.4)
 if(where!=='bed'){const p=where==='bedroom'?.25:where==='hall'?.2:.04;me.back=chance(p*(.4+me.kind.stubborn)*(1.6-me.A))}
}
const phoneWay=()=>Math.max(0,phone.p[0]<-60?gap2(phone.p,[FEETX,me.y]):gap2([FEETX,me.y],[-50,-960])+Math.abs(phone.p[0]+50))/1000
// ================= the robot =================
const clutter=[];let shut=null
const E0=[-325,-330],E1=[280,-405],HALLY=-405,GOAL=[3560,-120]
const pace=on=>{Object.assign(set,on?QUICK:{gait:'Trot',rate:1.7,step:12,height:34});set.stance=0}
/** Seconds before you could stand in the doorway, if you set off now as fast as it expects. */
function youToDoor(){const wait_=inBed()?5:me.mode==='sitting up'?3.4:sitting()?2.4:me.mode==='standing up'?.9:0,p=upright()?[wk.x,wk.y]:[FEETX,me.y];return wait_+Math.max(0,gap2(p,[-60,-930])-250)/HOPE}
const botSpeed=200
function meToClear(){const p=sim.pose;return p[0]>200?0:(p[0]<-150?gap2(p,[-150,-640])+gap2([-150,-640],[110,-560]):gap2(p,[110,-560]))/botSpeed+.3}
/** The floor plan with the pillows that lie on it. */
let plan_=null,planKey=''
function open_(){
 const l=me.pillows.filter(q=>q.state==='down'&&q!==st.covered&&q.p[2]<130),key=st.seed+l.map(q=>Math.round(q.p[0]/40)+','+Math.round(q.p[1]/40)).join()
 if(key!==planKey){planKey=key;plan_=shut.slice();for(const q of l)for(let k=0;k<plan_.length;k++){const m=midOf(k),c=Math.cos(q.a*D),s=Math.sin(q.a*D),x=m[0]-q.p[0],y=m[1]-q.p[1];if(Math.hypot(Math.max(0,Math.abs(c*x+s*y)-PIL.half[0]*.85),Math.max(0,Math.abs(-s*x+c*y)-PIL.half[1]*.85))<150)plan_[k]=1}}
 return plan_
}
/** What to do now, from what it can see. Returns a goal; a new key means: change course. */
function decide(){
 const p=sim.pose,seen=me.t>REACT||me.calm===0&&me.t>REACT,q=st.covered
 if(q){const d=[p[0]-q.p[0],p[1]-q.p[1]],l=Math.hypot(...d);const u=l>30?[d[0]/l,d[1]/l]:[1,0];const ux=Math.abs(u[0])>.3?u:[.7,Math.sign(u[1])*.7||.7];if(!st.away||gap2(st.away,p)<60)st.away=spare([p[0]+Math.max(.2,ux[0])*430,p[1]+ux[1]*380]);return {key:'under',x:st.away[0],y:st.away[1],face:p[2],slide:true,what:'Under a pillow',say:'A pillow, half its own weight and more. It walks out from under it.'}}
 st.away=null
 if(inBed()&&!(me.mode==='lying back'&&me.t<.8)){
  const y=spotY(),far=envelope(1)+150,close=closest()
  if(p[0]>-60){return {key:'back',x:Math.max(close,-1200),y,face:180,what:'Coming back',say:'You lay down again. It comes back.'}}
  const air=me.pillows.find(k=>k.state==='air');
  if(me.mode==='throw'&&me.t>REACT+.3&&me.t<2.2||air){st.side=st.side||(p[1]>me.y-150?-1:1);if(me.t<2.3)return {key:'dodge',x:Math.max(p[0],close+60),y:clamp(y+st.side*430,-700,880),face:180,slide:true,what:'Stepping aside',say:'It sees you swing the pillow and steps aside. That does not always work: it is slower than a pillow.'}}else st.side=0
  if(me.mode==='reach'&&seen||me.calm<2.2&&p[0]>close+60)return {key:'off',x:far,y,face:180,slide:true,what:'Just out of reach',say:'Your arm comes out. It steps back to just beyond the point your fingers could get to.'}
  if(me.mode==='snooze')return {key:'listen',x:p[0],y:p[1],face:p[2],what:'Listening',say:'It hears “five more minutes”.'}
  return {key:'ring',x:close,y,face:180,what:'Ringing',say:me.calm>9?'You lie still. It stands close, and the ringing slowly gets louder.':'It rings beside the bed, about where a hand from under the cover cannot reach.'}
 }
 // someone is sitting up or on their feet: keep clear of the feet and lead the way
 const feet=upright()?gap2(p,[wk.x,wk.y]):1e9
 if(feet<820)return {key:'still',x:p[0],y:p[1],face:p[2],hold:true,what:'Standing still',say:'Your feet are close now. It does not run about between them. It stands still beside your way and lets you win.'}
 if(p[0]<-60||p[0]<100&&p[1]<-560){
  if(meToClear()+.4<youToDoor()||p[0]>-330&&p[1]<-560)return {key:'door',via:[[-150,-650],[80,-600]],x:E1[0],y:E1[1],face:180,what:'Leading the way',say:'You sit up, so it goes. It has worked out that it is through the door before you could get there.'}
  return {key:'aside',x:E0[0],y:E0[1],face:200,what:'Waiting aside',say:'You could be at the door before it is through. It waits beside your way, not in it.'}
 }
 if(!upright())return {key:'call',x:E1[0],y:E1[1],face:180,what:'Calling from the hall',say:'It waits in the hall by the wall and keeps ringing. You are sitting. That is not up yet.'}
 return {key:'kitchen',via:p[0]<2300?[[Math.max(p[0]+100,500),HALLY],[2350,HALLY-30],[2900,HALLY-20]]:[],x:GOAL[0],y:GOAL[1],face:215,what:'Leading the way',say:p[0]>3400?'In the kitchen. It waits by the counter and rings until you pick up the phone.':'You are up. It goes ahead along the wall, beside your way and not on it, to the kitchen.'}
}
const spare=p=>{const shut=open_(),k=cellOf(...p);if(!shut[k])return p;let b=1e9,o=p;for(let n=0;n<shut.length;n++)if(!shut[n]){const m=midOf(n),d=gap2(m,p);if(d<b){b=d;o=m}}return o}
/** How near it dares to stand: from where it can still be gone before a quick arm arrives. It creeps in while you lie still, less so once it has seen your arm. */
const closest=()=>envelope(1)-10-150/(1+.6*st.grabs)*clamp((me.calm-3)/14,0,1)
const spotY=()=>clamp(me.y+140,-100,900)
const STEPS=['Goes to your bed with the phone, quietly','Rings where your hand cannot reach, louder with time','Steps back when you grab, comes closer when you lie still','Leads the way when you sit up, never in front of your feet','Waits in the kitchen until you take the phone','Phone off']
const phase=n=>{if(st.stage===n)return;st.stage=n;document.querySelectorAll('#steps li').forEach((li,k)=>{li.className=k<n?'done':k===n?'now':''})}
function* toGoal(g,stop){
 const p=sim.pose,to=spare([g.x,g.y]);if(gap2(p,to)<45&&Math.abs(wrap(g.face-p[2]))<12){sim.order=[0,0,0];return true}
 let pts=null;if(g.slide)pts=[[p[0],p[1]],to];else{pts=[[p[0],p[1]]];for(const v of [...(g.via||[]).filter(v=>v[0]>p[0]+40),to]){const w=route(open_(),pts[pts.length-1],v);if(w)pts.push(...w.slice(1))}}
 return yield* follow(pts,g.face,g.key==='approach'?130:TOP,stop,!g.slide)
}
function* job(){
 st.busy=true;yield* settle();pace(true);const again=()=>{let n=0,k0=null;return g=>()=>{if(++n%24)return false;const d=decide();return st.taken||d.key!==g.key||gap2([d.x,d.y],[g.x,g.y])>110}}
 if(!st.taken&&!st.ringing&&st.stage<1){
  phase(0);st.what='Going to your bed';say('Two minutes to seven. It carries your phone to the bed, upright in a holder on its back.')
  yield* toGoal({key:'approach',x:closest(),y:spotY(),face:180});while(st.clock<7*3600)yield
 }
 if(!st.taken){st.ringing=true;phase(1)}
 let t0=st.time
 while(!st.taken){
  const g=decide();st.what=g.what;say(g.say);phase(['off','dodge','under','back','listen'].includes(g.key)?2:['door','aside','call','still'].includes(g.key)?3:g.key==='kitchen'?(sim.pose[0]>3000?4:3):g.key==='ring'?(st.grabs?2:1):st.stage)
  if(g.key==='listen'&&me.t>1.4){
   if(st.snoozed<snoozes){st.snoozed++;st.ringing=false;st.what='Snoozing';speak('robot','Five minutes. Then I am back.',3);say('You allowed yourself '+(snoozes===1?'one snooze':snoozes+' snoozes')+' yesterday evening. It keeps quiet for five minutes, shown fast here.');yield* P3.wait(3);st.rate=45;const end=st.clock+300-30;while(st.clock<end&&!st.taken)yield;st.rate=1;me.force=null;st.vol=Math.max(st.vol-3,-4);st.ringing=true;speak('robot','Good morning again.',2.5);continue}
   if(!me.told){me.told=true;speak('robot',snoozes?'That was your last snooze.':'You said no snoozing.',3)}
  }
  if(yield* toGoal(g,again()(g)))yield* P3.wait(.1)
  if(st.time>st.limit){st.ringing=false;st.ended='gave up';st.why='Fifteen minutes and you are still in bed. It stops, so that the neighbours can sleep.';break}
 }
 sim.order=[0,0,0]
 if(st.taken){
  const w=st.wins;yield* P3.wait(1.1);st.ringing=false;phase(5);st.what='Phone off';pace(false)
  say(w.where==='bed'?'You got it, from the bed. The phone is off, and it has no other bell.':w.where==='kitchen'?'You are in the kitchen, and up. Phone off.':'You caught it in the '+w.where+', on your own two feet. That counts as up.')
  if(w.where!=='bed')speak('robot','Good morning.',4);yield* P3.wait(6)
  if(me.mode==='going back'||me.mode==='lying back'||inBed()&&w.where!=='bed'){st.what='Watching you go';say('You take the phone back to bed with you. It can wake you. It cannot make you stay up.');while(!inBed()||me.mode==='lying back')yield;st.ended='back to bed'}
  else st.ended=w.where==='bed'?'caught from the bed':'up';if(st.ended==='caught from the bed')while(me.mode!=='asleep')yield
 }
 st.busy=false;phase(st.ended==='up'?6:-1);st.what=st.ended==='up'?'Done':st.ended==='gave up'?'Gave up':'You win';pace(false);results()
}
function* settle(){sim.order=[0,0,0];if(sim.arm)yield* P3.plantLeg();while(!P3.still())yield}
function* halt(){st.what='Stopping';st.ringing=false;st.rate=1;yield* settle();pace(false);st.busy=false;st.what='Stopped';say('Stopped. The phone is quiet. Press Ring the alarm to go on from here.')}
/** What is said at the end. */
function results(){
 const el=$('#result');if(!el)return;el.hidden=!st.ended;if(!st.ended)return
 const m=Math.round((st.clock-7*3600)/60*10)/10,w=st.wins,T=st.ended==='up'?'Up at '+clockText(st.clock)+'.':st.ended==='back to bed'?'Up at '+clockText(me.upAt||st.clock)+', and back to bed.':st.ended==='gave up'?'Still in bed.':'Still in bed, with the phone.'
 el.innerHTML='<div class="tag">THIS MORNING</div><p><strong>'+T+'</strong> '+(st.why||(w&&w.where!=='bed'?'Phone taken '+w.far.toFixed(1)+' m from the bed. ':'Your arm was faster than its legs. '))+'</p><p>Grabs: '+st.grabs+'. Pillows thrown: '+st.thrown+', of which '+st.hits+' hit. Snoozes: '+st.snoozed+'.'+(st.near<9e8?' Nearest it came to your feet while you walked: '+Math.round(st.near/10)+' cm.':'')+'</p>'
}
const clockText=s=>{const q=Math.floor(s);return String(Math.floor(q/3600)).padStart(2,'0')+':'+String(Math.floor(q/60)%60).padStart(2,'0')}
// ================= a new morning =================
function deal(s){
 seed=s??(Math.random()*2**31)|0;st.seed=seed;for(let k=0;k<4;k++)rnd()
 Object.assign(st,{busy:false,what:'Charging',stage:-1,time:0,clock:7*3600-between(18,28),rate:1,ringing:false,vol:LOUD.start,taken:false,ended:'',why:'',near:1e9,joints:0,snoozed:0,hits:0,thrown:0,grabs:0,stops:0,shove:[0,0],covered:null,wins:null,away:null,side:0});phone.by='robot'
 Object.assign(me,{mode:'asleep',t:0,A:between(0,.08),lie:pick(['side','back','front']),x:between(-2420,-2160),y:between(395,500),lean:0,hand:null,next:between(5,12),force:null,calm:9,hide:false,back:false,told:false,upAt:0,sat:0,pause:0,blocked:false,aimed:null,
  kind:{light:between(.55,1.5),temper:between(0,1.5),quick:between(520,1250),stubborn:between(.05,.75),pace:between(380,820),slow:between(.7,1.4),aim:between(.5,1.6)}})
 me.pillows=[pillow(me.x+between(-20,30),1255,between(-6,6),true)];const n=1+(chance(.55)?1:0);for(let k=0;k<n;k++)me.pillows.push(pillow(clamp(me.x-430-k*20,-2790,-2500),1245-k*70,between(-15,25)))
 if(n>1)me.pillows[2].p[2]+=95
 wk.way=null;body=null;for(const w of ['you','robot'])talk[w]={text:'',until:0}
 // things dropped on the bedroom floor the evening before, clear of where the feet go
 clutter.length=0;const lines=[[[FEETX,me.y],[-420,-955]],[[FEETX,me.y],E0],[[-420,-955],[150,-985]]]
 for(const [kind,r] of [['clothes',190],['slipper',150],['book',130],['shoes',170],['bag',170]]){if(kind!=='slipper'&&chance(.35))continue
  for(let t=0;t<40;t++){const p=[between(-1550,-350),between(-1250,1200)],far=(a,b)=>{const u=clamp(((p[0]-a[0])*(b[0]-a[0])+(p[1]-a[1])*(b[1]-a[1]))/(gap2(a,b)**2||1),0,1);return gap2(p,[a[0]+(b[0]-a[0])*u,a[1]+(b[1]-a[1])*u])}
   if(lines.some(l=>far(...l)<r+190)||furniture.some(f=>roomTo(f,...p)<r)||gap2(p,E0)<r+230||clutter.some(c=>gap2(c.p,p)<c.r+r+20)||p[0]<-700&&Math.abs(p[1]-me.y-70)<560||p[1]<-450&&p[0]>-700||gap2(p,DOCK)<r+230)continue
   clutter.push({kind,r,p,a:between(0,360)});break}}
 for(;;){                                                  // it must be able to get to the bed and to the door: what blocks that is taken away
  shut=floorMap([...walls,...furniture,...clutter.map(c=>[c.p[0]-c.r*.6,c.p[1]-c.r*.6,c.p[0]+c.r*.6,c.p[1]+c.r*.6])]);const spot=[closest(),spotY()]
  if(!clutter.length||[[DOCK,spot],[spot,E0],[E0,E1]].every(([a,b])=>route(shut,a,b)))break;clutter.pop()
 }
 pace(false);P3.teleport(...DOCK);who.J=null;body=lay(LAID[me.lie]);body.asleep=true;who.pose(body);place_();phase(-1);app.job=null
 say('Two minutes to seven. Somebody is fast asleep. Press Ring the alarm.');results()
}
const DOCK=[-2050,-1230,0]
function place_(){                                         // where the phone is now
 const m=P3.robotBase()
 if(phone.by!=='you'){const j=st.ringing&&Math.sin(st.now*2)>-.3?Math.sin(st.now*190)*1.1:0;phone.m=mul(m,mul(move(SEAT[0]+j,0,SEAT[2]),lift(-18)));phone.p=at(phone.m,[0,0,0])}
 else{const h=who.J.hand1,u=clamp((st.now-me.took)/.4,0,1);phone.p=u<1?mix(phone.p,h,u):h.slice();phone.m=mul(move(...phone.p),mul(turnZ(upright()?wk.a:0),mul(lift(-40),move(20,0,28))))}
}
app.tick=dt=>{
 st.now+=dt;if(st.busy){st.time+=dt;st.clock+=dt*st.rate}else if(!st.ended&&st.stage<0);
 if(++st.n%4===0&&body){personStep(4*dt);who.pose_(body)}
 for(const q of me.pillows)pillowStep(q,dt)
 st.covered=me.pillows.find(q=>q.on&&q.state==='down')||null
 const v=Math.hypot(...st.shove);if(v>1){const f=Math.min(1,5900*dt/v),d=st.shove.map(x=>x*dt);if(!shut[cellOf(sim.pose[0]+d[0]*4,sim.pose[1]+d[1]*4)]){sim.pose[0]+=d[0];sim.pose[1]+=d[1];for(const f2 of [...sim.feet,...sim.from]){f2[0]+=d[0];f2[1]+=d[1]}}st.shove=st.shove.map(x=>x*(1-f))}
 if(st.ringing)st.vol=Math.min(LOUD.most,st.vol+LOUD.rise*dt)
 place_();if(upright()&&!me.upAt)me.upAt=st.clock
 if(st.n%16===0){if(sim.bad.some(b=>b)||sim.q.some((q,i)=>!allowed(i,q)))st.joints++
  if(upright()&&who.J.toe0)for(const k of [0,1])for(const f of sim.feet)st.near=Math.min(st.near,segGap(f,who.J['ankle'+k],who.J['toe'+k])-52)}
}
const segGap=(p,a,b)=>{const d=[b[0]-a[0],b[1]-a[1]],u=clamp(((p[0]-a[0])*d[0]+(p[1]-a[1])*d[1])/(d[0]*d[0]+d[1]*d[1]||1),0,1);return Math.hypot(p[0]-a[0]-d[0]*u,p[1]-a[1]-d[1]*u)}
/** Without drawing, only the joints are worked out; the skin follows in the picture. */
who.pose_=P=>{const {T,J}=FIG.solvePose(P);who.J=J;who.caps=FIG.CAPS(J);who.T=T}
// ================= the picture =================
let cover,pillowMesh=[],phoneMesh,screenMesh,holder,clutterMesh={}
const cam={follow:true,shown:0,view:'Bedroom'},DB=DECOR_BED
function drawHome(){
 DB.flat({floor:'#b98a58',wall:'#e8d9bd',wall2:'#dfe6e0',wall3:'#ece2cc',wood:'#a9774a',wm:'oak',bed:'wood',front:'#8ea394',accent:'#c4683f',accent2:'#5f8a8b',curtain:'#f0dcb4',kitchen:'#8ea394',
  rug:{style:'diamonds',c:['#7fa1a3','#f0e6d0','#c4683f','#e2b45c']},gown:'#d9b48a',art:['#e2a65a','#c4683f','#5f8a8b','#f0e6d0'],pictures:[[-1180,1560,420,540,'abstract'],[-2450,1560,620,460,'hills']]})
 DB.dock({at:[-2050,-1230,0]});put(box([-2181.2,-1250,80],[-2180,-1210,86]),{color:'#9ad3b4',emit:2,cast:false})
 DB.compact()
}
function drawThings(){
 cover=DB.duvet({nx:CW,ny:CH,w:1500,l:2000,sub:2,thick:15,box:250,swell:.5,colors:['#d98f5f','#f6ead2','#c4683f'],face:DB.PRINT.border?DB.PRINT.stripes(250,60):()=>0,back:()=>1,rim:2})
 const cases=[{color:'#f8f3e8',trim:'#d98f5f',seed:3},{color:'#ecd9b4',seed:9},{color:'#cbd9da',trim:'#5f8a8b',seed:14}]
 for(let k=0;k<3;k++)pillowMesh.push(DB.putParts(DB.pillowParts(...PIL.half,cases[k])))
 phoneMesh=DB.putParts([[{color:'#22262b',mat:'gloss',rough:.18},merge([roundBox([-5,-76,-37],[4,76,37],4,3),roundBox([-6.6,44,8],[-4,70,34],2,1)])],[{color:'#0d1113',mat:'glass'},merge([[50,14],[64,14],[57,28]].map(([y,z])=>cylinder([-7.4,y,z],[-6,y,z],4.4,14)))],[{color:'#aeb4b8',mat:'steel'},roundBox([-2,20,36.6],[2,40,37.8],.5,1)]])
 screenMesh=put(box([4,-71,-33],[4.6,71,33]),{color:'#ffb45e',emit:1,cast:false})
 holder=DB.putParts([[{color:'#e2b27f',mat:'plastic'},merge([roundBox([-26,-34,52],[28,34,58],2,1),roundBox([-16,-34,56],[-10,34,96],2,1),roundBox([12,-34,56],[17,34,66],2,1)])],[{color:'#23272a',mat:'rubber'},merge([box([-10,-30,58],[12,30,59]),...[-1,1].map(s=>box([-10,s*24-4,60],[-9.4,s*24+4,94]))])]])
 const L={slipper:DB.pairParts({style:'mule',l:250,w:92,color:'#b5573f'},[0,-75,8],[20,75,-10]),shoes:DB.pairParts({l:280,w:94,color:'#40566e'},[-10,-70,0],[20,75,20]),
  book:[...DB.bookParts({w:210,h:150,t:26,color:'#7a5a86',mark:'moon'}),...DB.bookParts({w:180,h:130,t:21,color:'#d9b45c',ink:'#6b4a2f'}).map(([m,g])=>[m,P3.moved(g,mul(move(0,0,26),turnZ(18)))])],bag:DB.toteParts({w:320,d:164,h:190,color:'#c8b48f'})}
 for(const [k,l] of Object.entries(L))clutterMesh[k]=DB.putParts(l)
 clutterMesh.clothes=DB.dropped({r:180,h:74,color:'#6f8f7f',second:'#d9c7a4'})
}
// ---- the cover: a cloth that sinks on to whatever lies under it, over the edge of the mattress, thrown to the far side by whoever gets up
const CW=46,CH=52,heights=new Float32Array(CW*CH).fill(BED.z)
let flung=0,topY=0,fresh=true
/** How far the cover has to go sideways, row by row, before it can hang down: a knee may stick out past the mattress. */
function coverEdge(caps,Y){const E=new Float32Array(CH).fill(BED.x1);for(let b=0;b<CH;b++){const y=Y[b*CW];for(const [p,q,ra,rb] of caps)for(let i=0;i<=6;i++){const t=i/6,r=ra+(rb-ra)*t+16,d=y-p[1]-(q[1]-p[1])*t;if(d*d<r*r&&p[2]+(q[2]-p[2])*t>BED.z-30)E[b]=Math.max(E[b],Math.min(BED.x1+170,p[0]+(q[0]-p[0])*t+Math.sqrt(r*r-d*d)))}}
 for(let b=1;b<CH;b++)E[b]=Math.max(E[b],E[b-1]-22);for(let b=CH-2;b>=0;b--)E[b]=Math.max(E[b],E[b+1]-22);return E}
function coverStep(dt){
 const up_=!inBed(),wantF=up_?1:0,out=['reach','throw'].includes(me.mode),wantT=me.mode==='hide'?me.y+470:out?me.y+215:me.y+330;flung+=clamp(wantF-flung,-dt*.8,dt*1.1);topY=topY||wantT;topY+=clamp(wantT-topY,-700*dt,500*dt)
 const f=flung*flung*(3-2*flung),caps=who.caps.filter(c=>!['head'].includes(c[4])&&!(/^(ua|fa|hand)/.test(c[4])&&(out||up_||me.lie==='front'))),P=new Float32Array(3*CW*CH)
 const xa=BED.x0-130,xb=mix([BED.x1+210],[BED.x0+560],f)[0],ya=BED.y0+25-0,yb=mix([topY],[me.y+240],f)[0],T=BED.z+14
 const X=new Float32Array(CW*CH),Y=new Float32Array(CW*CH),lowest_=new Float32Array(CW*CH)
 for(let b=0;b<CH;b++)for(let a=0;a<CW;a++){
  const k=b*CW+a,u=a/(CW-1),v=b/(CH-1);let x=xa+(xb-xa)*u,y=ya+(yb-ya)*v+Math.sin(u*9+1)*9*(v>.9?1:0)
  let h=T+f*(38+34*Math.sin(u*17+v*5)+26*Math.sin(v*21-u*8))*Math.sin(Math.PI*clamp(u*1.02,0,1))+(Math.sin(x*.017+y*.006)+Math.sin(y*.02-x*.008))*4
  for(const [p,q,ra,rb,part] of caps){const more=/^(ua|fa|hand)/.test(part)?44:/foot|toe/.test(part)?40:36,dx=q[0]-p[0],dy=q[1]-p[1],l=dx*dx+dy*dy||1;let t=((x-p[0])*dx+(y-p[1])*dy)/l;t=t<0?0:t>1?1:t;const ex=x-p[0]-dx*t,ey=y-p[1]-dy*t,r=ra+(rb-ra)*t+more,d2=ex*ex+ey*ey;if(d2<r*r){const z=p[2]+(q[2]-p[2])*t+Math.sqrt(r*r-d2);if(z>h&&z<BED.z+420)h=z}if(q[2]>p[2]+60){const c=Math.hypot(x-q[0],y-q[1]),g=rb+18;if(c<g)h=Math.max(h,Math.min(BED.z+420,q[2]+Math.sqrt(g*g-c*c)))}}
  X[k]=x;Y[k]=y;lowest_[k]=h
 }
 const H=heights,ease_=fresh?1:1-Math.exp(-dt*9);fresh=false
 for(let k=0;k<H.length;k++)H[k]+=(Math.max(lowest_[k],H[k]-60)-H[k])*ease_
 for(let n=0;n<10;n++)for(let b=0;b<CH;b++)for(let a=0;a<CW;a++){const k=b*CW+a,m=(H[a?k-1:k]+H[a<CW-1?k+1:k]+H[b?k-CW:k]+H[b<CH-1?k+CW:k])/4-1.1;H[k]=Math.max(lowest_[k],H[k]+(m-H[k])*.8)}
 const E=coverEdge(caps,Y);for(let k=0;k<H.length;k++){                              // what sticks out past the mattress hangs down
  let x=X[k],y=Y[k],z=H[k];const x1=E[k/CW|0],e=x-(x1+6),w=BED.x0-6-x;if(e>0){x=x1+6+Math.min(e,22)+Math.sin(y*.02)*7*Math.min(1,e/80);z-=Math.max(0,e-10)}else if(w>0){x=BED.x0-6-Math.min(w,22);z-=Math.max(0,w-10)}
  P[3*k]=x;P[3*k+1]=y;P[3*k+2]=z
 }
 cover.update(P)
}
function show(dt){
 if(cam.seed!==st.seed){cam.seed=st.seed;fresh=true;flung=topY=0;heights.fill(BED.z)}
 who.pose({...body,grip:[0,phone.by==='you'?1:0]});coverStep(Math.min(.05,dt*app.speed+.001))
 pillowMesh.forEach((o,k)=>{const q=me.pillows[k];for(const e of o)e.visible=!!q;if(!q)return;let m
  if(q.state==='head'){const c=who.J.crown,h=who.J.head;m=mul(move((c[0]+h[0])/2,(c[1]+h[1])/2+20,Math.max(c[2],h[2])+92),turnZ(8))}
  else{const an=q.tdir?Math.atan2(q.tdir[1],q.tdir[0])/D:0;m=mul(mul(move(...q.p),mul(turnZ(an),mul(lift(q.tilt),turnZ(-an)))),turnZ(q.a))}
  for(const e of o)e.model=m})
 for(const o of [...phoneMesh,screenMesh])o.model=phone.m;const on=st.ringing&&Math.sin(st.now*7)>-.2;screenMesh.emit=st.ringing?(on?1.5:.6):.05;screenMesh.rgb=P3.lin(st.ringing?'#ffb45e':'#3b444c');{const m=P3.robotBase();for(const o of holder)o.model=m}
 for(const [k,o] of Object.entries(clutterMesh)){const c=clutter.find(q=>q.kind===k);const m=c&&mul(move(c.p[0],c.p[1],/slipper|book|clothes/.test(k)&&c.p[0]>-1560&&c.p[0]<-820?3:0),turnZ(c.a));for(const e of o){e.visible=!!c;if(c)e.model=m}}
}
bot.ground=(x,y)=>x>-1560&&x<-820&&y>-560&&y<900?3:0
// ---- the page
const VIEWS={Bedroom:{az:-52,el:27,dist:5000,at:[-1650,50,330]},'By the bed':{az:-24,el:15,dist:2700,at:[-1650,650,330]},'Whole home':{az:-84,el:37,dist:11400,at:[900,150,620]},Hall:{az:-58,el:26,dist:4300,at:[900,-700,300]},Kitchen:{az:-104,el:22,dist:4700,at:[3600,-150,480]},'From above':{az:-90,el:86,dist:9500,at:[800,0,0]}}
function setView(n){const v=VIEWS[n];Object.assign(view,v,{at:v.at.slice()});if(innerWidth<700)view.dist*=1.25;cam.view=n;cam.follow=false;marks()}
function marks(){
 $('#pause').textContent=app.paused?'Play':'Pause';$('#follow').setAttribute('aria-pressed',cam.follow);$('#labels').setAttribute('aria-pressed',scene.showLabels);$('#sound').setAttribute('aria-pressed',sound.on)
 document.querySelectorAll('#speeds button').forEach(b=>b.setAttribute('aria-pressed',b.textContent==='×'+app.speed));document.querySelectorAll('#colors button').forEach((b,k)=>b.setAttribute('aria-pressed',k===P3.finish))
 document.querySelectorAll('#snoozes button').forEach((b,k)=>b.setAttribute('aria-pressed',k===snoozes))
}
// ---- a real ring, for those who switch it on
const sound={on:false,ctx:null,next:0}
function ring_(){
 if(!sound.on||!st.ringing||app.paused||!sound.ctx)return;const c=sound.ctx,t=c.currentTime;if(t<sound.next)return;sound.next=t+1.1
 const vol=clamp(Math.pow(10,(st.ear-62)/20)*.12,.004,.12);[0,.13,.26].forEach((d,k)=>{const o=c.createOscillator(),g=c.createGain();o.type='triangle';o.frequency.value=[880,1108,1318][k];g.gain.setValueAtTime(0,t+d);g.gain.linearRampToValueAtTime(vol,t+d+.01);g.gain.exponentialRampToValueAtTime(.0004,t+d+.22);o.connect(g).connect(c.destination);o.start(t+d);o.stop(t+d+.25)})
}
function page(){
 P3.buttons('#views',Object.keys(VIEWS),setView);P3.buttons('#speeds',['×1','×2','×4'],n=>{app.speed=+n.slice(1);marks()});P3.buttons('#colors',['Clay','Sage','Graphite'],n=>{P3.finish=['Clay','Sage','Graphite'].indexOf(n);marks()})
 P3.buttons('#snoozes',['None','One','Two'],n=>{snoozes=['None','One','Two'].indexOf(n);marks()})
 $('#steps').innerHTML=STEPS.map(s=>'<li>'+s+'</li>').join('')
 $('#pause').onclick=()=>{app.paused=!app.paused;marks()};$('#follow').onclick=()=>{cam.follow=!cam.follow;if(cam.follow)view.dist=Math.min(view.dist,innerWidth<700?4600:4000);marks()};$('#labels').onclick=()=>{scene.showLabels=!scene.showLabels;marks()}
 $('#sound').onclick=()=>{sound.on=!sound.on;if(sound.on&&!sound.ctx&&window.AudioContext)sound.ctx=new AudioContext();if(sound.ctx)sound.ctx.resume();marks()}
 $('#plus').onclick=()=>P3.zoom(1/1.2);$('#minus').onclick=()=>P3.zoom(1.2)
 $('#go').onclick=()=>{if(app.paused)app.paused=false;if(st.ended||st.taken)deal();marks();P3.run(job)};$('#stop').onclick=()=>P3.run(halt);$('#another').onclick=()=>deal()
 for(const [id,f] of [['#grab','reach'],['#throw','throw'],['#five','snooze'],['#sleep','sleep'],['#up','sit']])$(id).onclick=()=>{if(!st.busy)say('Press Ring the alarm first.');else if(!st.taken){if(f==='sleep'&&inBed()){me.A=Math.min(me.A,.2);speak('you','Zzz.',1.5)}else me.force=f}}
 const l=(p,text,dx,dy)=>({p,text,dx,dy})
 scene.labels=[l(()=>phone.p,'Your phone',30,-70),l(()=>who.J&&who.J.head,'You',-60,-60),l([-60,-925,0],'The way to the door',-90,70),l([E1[0],E1[1],0],'It waits here, beside your way',20,-60),l([GOAL[0],GOAL[1],0],'Where it wants you: the kitchen',30,-60),l([DOCK[0],DOCK[1],20],'Its charger',-60,50),
  l(()=>inBed()?[envelope(1),me.y+140,0]:null,'As far as your fingers get',40,60)]
}
app.frame=dt=>{
 show(dt);ring_()
 if(cam.follow){const b=bodyPose(),h=who.J.pelvis,near=clamp(1-(gap2(b,h)-1500)/3500,.12,.5),to=[b[0]+(h[0]-b[0])*near,b[1]+(h[1]-b[1])*near,upright()?640:330],e=1-Math.exp(-dt/.5);view.at=view.at.map((x,k)=>x+(to[k]-x)*e)}
 if(performance.now()-cam.shown>150){cam.shown=performance.now()
  P3.stats([['Morning',clockText(st.clock)],['How awake (assumed)',Math.round(me.A*100)+' %'],['Loud at your ear',st.ringing?Math.round(st.ear)+' dB':'quiet'],['Hand to phone',st.taken?'0':(Math.max(0,P3.len(P3.sub(who.J.hand1,phone.p))-60)/1000).toFixed(2)+' m'],['Robot to your feet',upright()&&!st.taken?(Math.max(0,Math.min(...sim.feet.flatMap(f=>[0,1].map(k=>segGap(f,who.J['ankle'+k],who.J['toe'+k])-52))))/1000).toFixed(2)+' m':'-'],['Now',st.what]])}
}
function bubble(fg,text,p,colour,W,H){
 fg.font='600 14px system-ui';fg.textBaseline='middle';fg.textAlign='left';const lines=[''],max=Math.min(230,W-40);for(const w of text.split(' ')){const l=lines[lines.length-1];if(l&&fg.measureText(l+' '+w).width>max)lines.push(w);else lines[lines.length-1]=l?l+' '+w:w}
 const w=Math.max(...lines.map(l=>fg.measureText(l).width))+22,h=lines.length*19+13,x=clamp(p[0]-w/2,6,W-w-6),y=clamp(p[1]-h-22,46,H-h-20)
 fg.fillStyle=colour;fg.strokeStyle='#10261c';fg.lineWidth=1.5;fg.beginPath();fg.roundRect(x,y,w,h,10);fg.fill();fg.stroke();fg.beginPath();fg.moveTo(clamp(p[0]-7,x+10,x+w-24),y+h-.8);fg.lineTo(p[0],y+h+13);fg.lineTo(clamp(p[0]+7,x+24,x+w-10),y+h-.8);fg.fill();fg.stroke();fg.fillStyle='#10261c';lines.forEach((l,k)=>fg.fillText(l,x+11,y+16+k*19))
}
app.overlay=fg=>{
 const W=stage.clientWidth,H=stage.clientHeight
 if(st.ringing){const p=P3.project(phone.p);if(p){const s=clamp(3200/p[2],.6,1.6);for(let k=0;k<3;k++){const u=(st.now*1.1+k/3)%1,r=(24+u*62)*s*(1+st.vol/25);fg.strokeStyle='rgba(196,84,30,'+(.75*(1-u)).toFixed(2)+')';fg.lineWidth=3.5*s;for(const a of [-.5,2.64]){fg.beginPath();fg.arc(p[0],p[1],r,a,a+1);fg.stroke()}}}}
 const h=who.J&&P3.project(P3.add(who.J.head,[0,0,130]));if(h){
  if(body.asleep&&!(talk.you.until>st.now)){fg.fillStyle='#10261c';fg.textAlign='center';for(let k=0;k<3;k++){const u=(st.now*.35+k/3)%1;fg.globalAlpha=Math.sin(u*Math.PI);fg.font='700 '+Math.round(11+u*13)+'px system-ui';fg.fillText('z',h[0]+u*26+Math.sin(u*6)*5,h[1]-u*52)}fg.globalAlpha=1}
 }
 fg.textAlign='left';fg.textBaseline='middle';fg.font='600 15px system-ui';const t=clockText(st.clock)+':'+String(Math.floor(st.clock)%60).padStart(2,'0')+(st.rate>1?'  five minutes pass, shown fast':'');fg.fillStyle='#0b100fd0';fg.fillRect(10,10,fg.measureText(t).width+20,28);fg.fillStyle=st.rate>1?'#ffd257':'#eef5f2';fg.fillText(t,20,25)
 {const w=112,x=W-w-14,y=12;fg.fillStyle='#0b100fd0';fg.fillRect(x-8,y-2,w+16,30);fg.font='600 11px system-ui';fg.fillStyle='#eef5f2';fg.fillText(me.A<.18?'fast asleep':me.A<.5?'half asleep':me.A<.8?'cross':'awake',x,y+7);fg.fillStyle='#35473f';fg.fillRect(x,y+16,w,6);fg.fillStyle=me.A<.5?'#ffb45e':'#9ad3b4';fg.fillRect(x,y+16,w*me.A,6)}
 if(talk.robot.until>st.now){const b=bodyPose(),p=P3.project([b[0],b[1],190]);if(p)bubble(fg,talk.robot.text,p,'#9ad3b4',W,H)}
 if(talk.you.until>st.now&&who.J){const p=P3.project(P3.add(who.J.head,[0,0,120]));if(p)bubble(fg,talk.you.text,p,'#ffffff',W,H)}
}
if(live){who.build();drawHome();drawThings();scene.centre=[900,0,200];scene.radius=4700;scene.sky='#e9d9bf';scene.sun=P3.norm([-.74,-.34,.70]);DECOR.sunbeam({u:0,z:885,w:1000,h:1035,far:4300,k:.2});scene.sunlight=[1.32,1.16,.93];scene.skylight=[.56,.57,.58];scene.floorlight=[.36,.32,.27];scene.exposure=1.1;Object.assign(view,{min:350,max:14000});page()}
const wants=typeof location!=='undefined'&&new URLSearchParams(location.search).get('seed')
deal(wants?+wants:undefined)
if(live){app.speed=2;setView('Bedroom');cam.follow=true;marks();P3.start()}
return {st,me,wk,who,phone,clutter,deal,job,halt,setView,decide,envelope,cam,get body(){return body},snooze:n=>{snoozes=n},
 report:()=>({seed:st.seed,t:Math.round(st.time),what:st.what,ended:st.ended,mode:me.mode,A:+me.A.toFixed(2),grabs:st.grabs,thrown:st.thrown,hits:st.hits,snoozed:st.snoozed,near:Math.round(st.near),stops:st.stops,joints:st.joints,wins:st.wins,pose:sim.pose.map(Math.round),wk:[Math.round(wk.x),Math.round(wk.y)]})}
})()
if(typeof module!=='undefined')module.exports=ALARM
