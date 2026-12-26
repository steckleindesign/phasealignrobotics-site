'use strict'
// Walking preview. The playground (things to pick up, rev-f-play.js) and the hand-posing mode (rev-f-move.js) are loaded after this file and use it.
// Walking: the gait places the feet, every joint is solved from the foot positions and kept inside the design's limits.
// Kinematics only. Geometry, joint frames and limit tables are the same data the pose page uses (img/revf/poses/geometry.js).
const $=s=>document.querySelector(s),stage=$('#stage'),canvas=$('#robot'),gl=canvas.getContext('webgl2',{antialias:true,alpha:true})
const D=Math.PI/180,C=robot.k,L=robot.limits,clamp=(v,a,b)=>Math.min(b,Math.max(a,v))
const legs=['Front left','Front right','Rear left','Rear right'],short=['FL','FR','RL','RR'],hues=['#d0501f','#0a7fae','#9b57b4','#2f8a5c']
const views={Angle:[-35,28],Side:[-90,4],Front:[0,6],Rear:[180,6],Top:[-90,90]}
const SERVO=618                                                               // deg/s: XL330-M288 with no load at 5 V (103 rev/min)
// phase offsets FL, FR, RL, RR and the share of each cycle a foot spends on the floor
const GAITS={
 Crawl:{off:[.25,.75,0,.5],duty:.85,lean:22,lead:.1,rate:.8,text:'One foot moves at a time, three stay down. Slowest and steadiest.'},
 Amble:{off:[.25,.75,0,.5],duty:.62,lean:8,lead:.1,rate:1.2,text:'Same order as the crawl with shorter floor time, so two or three feet are down.'},
 Trot:{off:[0,.5,.5,0],duty:.52,lean:0,rate:1.5,text:'Diagonal pairs move together. The usual fast gait for a robot this size.'},
 Pace:{off:[0,.5,0,.5],duty:.54,lean:0,rate:1.5,text:'Both legs of one side move together. Rocks from side to side.'}
}
const bytes=s=>Uint8Array.from(atob(s),c=>c.charCodeAt(0))

// ---- matrices, column-major
const mul=(a,b)=>{const o=new Array(16);for(let c=0;c<4;c++)for(let r=0;r<4;r++)o[c*4+r]=a[r]*b[c*4]+a[4+r]*b[c*4+1]+a[8+r]*b[c*4+2]+a[12+r]*b[c*4+3];return o}
const move=(x,y,z)=>[1,0,0,0,0,1,0,0,0,0,1,0,x,y,z,1]
const turnZ=a=>{const c=Math.cos(a*D),s=Math.sin(a*D);return [c,s,0,0,-s,c,0,0,0,0,1,0,0,0,0,1]}
const lift=a=>{const c=Math.cos(a*D),s=Math.sin(a*D);return [c,0,s,0,0,1,0,0,-s,0,c,0,0,0,0,1]}
const turnX=a=>{const c=Math.cos(a*D),s=Math.sin(a*D);return [1,0,0,0,0,c,s,0,0,-s,c,0,0,0,0,1]}
const at=(m,p)=>[0,1,2].map(r=>m[r]*p[0]+m[4+r]*p[1]+m[8+r]*p[2]+m[12+r])
const back=(m,p)=>{const d=[p[0]-m[12],p[1]-m[13],p[2]-m[14]];return [0,1,2].map(c=>m[c*4]*d[0]+m[c*4+1]*d[1]+m[c*4+2]*d[2])}   // inverse of a rigid transform
const SX=[1,1,-1,-1],SY=[1,-1,1,-1]
function frames(i,q){
 const root=move(SX[i]*C.HX,SY[i]*C.HY,C.HB)
 const a=mul(root,turnZ([q[0],-q[0],180-q[0],180+q[0]][i])),b=mul(mul(a,move(C.XK,0,C.KZ)),lift(q[1])),c=mul(mul(b,move(C.FEM,0,0)),lift(-q[2]))
 const p=[C.PIV[0],0,-C.PIV[1]]
 return [a,b,c,mul(mul(mul(c,move(...p)),lift(q[3])),move(-p[0],0,-p[2])),mul(root,turnZ(i>1?180:0))]
}
const cpu=robot.meshes.map(m=>{
 const v=new Int16Array(bytes(m[3]).buffer),f=new Uint16Array(bytes(m[4]).buffer),lo=[1e9,1e9,1e9],hi=[-1e9,-1e9,-1e9]
 for(let i=0;i<v.length;i++){const k=i%3,x=v[i]*.01;if(x<lo[k])lo[k]=x;if(x>hi[k])hi[k]=x}
 const keep=new Set(),n=200
 for(let j=0;j<n;j++){
  const z=1-2*(j+.5)/n,r=Math.sqrt(1-z*z),t=j*2.399963,x=r*Math.cos(t),y=r*Math.sin(t);let best=-1e9,w=0
  for(let i=0;i<v.length;i+=3){const d=v[i]*x+v[i+1]*y+v[i+2]*z;if(d>best){best=d;w=i}}
  keep.add(w)
 }
 return {v,f,hull:[...keep].map(i=>[v[i]*.01,v[i+1]*.01,v[i+2]*.01]),mid:lo.map((a,k)=>(a+hi[k])/2),half:lo.map((a,k)=>(hi[k]-a)/2)}
})

// ---- limits from the CAD parts
const table={front:bytes(L.front),rear:bytes(L.rear),claws:bytes(L.claws)}
const bit=(t,i)=>t[i>>3]>>(i&7)&1
const near=(k,v,step)=>{const x=(v-k[0])/step;return Math.abs(x-Math.round(x))<.01?[Math.round(x)]:[Math.floor(x),Math.ceil(x)]}
function hitsBody(i,q){
 const t=i<2?table.front:table.rear,cs=i<2?near([0],q[3],L.claw[0]):[]
 for(const h of near(L.hip,q[0],L.step))for(const k of near(L.knee,q[1],L.step))for(const a of near(L.ankle,q[2],L.step)){
  if(h<0||k<0||a<0||h>=L.hip[1]||k>=L.knee[1]||a>=L.ankle[1])return true
  const n=(h*L.knee[1]+k)*L.ankle[1]+a;if(bit(t,n)||cs.some(c=>bit(table.claws,n*L.claw[1]+c)))return true
 }
 return false
}
const range=(i,j)=>j===0?[-72,95]:j===1?[-40,118]:i<2?[-102,102]:[-116,116]
const legParts=legs.map((_,i)=>robot.rig.filter(p=>p[1]===i&&p[2]!==4)),footParts=legs.map((_,i)=>robot.rig.filter(p=>p[1]===i&&(p[2]===2||p[2]===3)))
const boxes=(i,q)=>{const f=frames(i,q);return legParts[i].map(([id,,g])=>{const m=f[g];return {c:at(m,cpu[id].mid),u:[0,1,2].map(k=>[m[k*4],m[k*4+1],m[k*4+2]]),e:cpu[id].half}})}
function boxHit(a,b){
 const d=b.c.map((v,k)=>v-a.c[k]),axes=[...a.u,...b.u],dt=(p,q)=>p[0]*q[0]+p[1]*q[1]+p[2]*q[2]
 if(Math.hypot(...d)>Math.hypot(...a.e)+Math.hypot(...b.e))return false
 for(const p of a.u)for(const q of b.u){const c=[p[1]*q[2]-p[2]*q[1],p[2]*q[0]-p[0]*q[2],p[0]*q[1]-p[1]*q[0]];if(Math.hypot(...c)>1e-3)axes.push(c)}
 return axes.every(x=>Math.abs(dt(d,x))<a.u.reduce((s,u,k)=>s+a.e[k]*Math.abs(dt(u,x)),0)+b.u.reduce((s,u,k)=>s+b.e[k]*Math.abs(dt(u,x)),0))
}
const tangled=qs=>{const b=qs.map((q,i)=>boxes(i,q));for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)if(b[i].some(x=>b[j].some(y=>boxHit(x,y))))return true;return false}

// ---- feet: the point of each leg that rests on the floor when standing, fixed to the shin
const CLAW=24,stand=robot.poses[0].joints
const foot=legs.map((_,i)=>{
 const f=frames(i,stand[i]);let low=[0,0,1e9]
 for(const [id,,g] of footParts[i])for(const p of cpu[id].hull){const w=at(f[g],p);if(w[2]<low[2])low=w}
 return {p:back(f[2],low),home:[low[0],low[1]]}
})
/** Joint angles that put a leg's foot at a point given in the body's frame, or null if it cannot reach. P: another point of the shin to place instead; bend: which way the ankle folds. */
function solve(i,p,P=foot[i].p,bend0=-1,claw=CLAW){
 const tx=p[0]-SX[i]*C.HX,ty=p[1]-SY[i]*C.HY,r2=tx*tx+ty*ty-P[1]*P[1];if(r2<=1)return null
 const r=Math.sqrt(r2),yaw=(Math.atan2(ty,tx)-Math.atan2(P[1],r))/D
 let h=[yaw,-yaw,180-yaw,yaw-180][i];h-=360*Math.round(h/360)
 const X=r-C.XK,Z=p[2]-C.HB-C.KZ,a=C.FEM,b=Math.hypot(P[0],P[2]),tip=Math.atan2(P[2],P[0]),c=(X*X+Z*Z-a*a-b*b)/(2*a*b);if(Math.abs(c)>1)return null
 const bend=bend0*Math.acos(c),knee=Math.atan2(Z,X)-Math.atan2(b*Math.sin(bend),a+b*Math.cos(bend))
 return [h,knee/D,(tip-bend)/D,claw]
}
const allowed=(i,q)=>q&&q.every((v,j)=>j>2||(v>=range(i,j)[0]&&v<=range(i,j)[1]))&&!hitsBody(i,q)
const lowest=(i,q)=>{const f=frames(i,q);let z=1e9;for(const [id,,g] of footParts[i])for(const p of cpu[id].hull){const w=f[g][2]*p[0]+f[g][6]*p[1]+f[g][10]*p[2]+f[g][14];if(w<z)z=w};return z}
/** As solve, then lowered or raised so the lowest point of the real foot shape is at the wanted height. */
function place(i,p){
 let q=solve(i,p);if(!q)return null
 for(let n=0;n<2;n++){const again=solve(i,[p[0],p[1],p[2]+(p[2]-lowest(i,q))]);if(!again)break;q=again}
 return q
}

// ---- the commanded motion and the steady gait it leads to
const set={gait:'Trot',speed:0,dir:0,turn:0,rate:1.5,step:14,height:34,stance:0}         // mm/s, deg, deg/s, cycles/s, mm, mm, mm
const ride=(p,v,t)=>{let [x,y,a]=p;const n=8,h=t/n;for(let k=0;k<n;k++){const m=(a+v[2]*h/2)*D;x+=(v[0]*Math.cos(m)-v[1]*Math.sin(m))*h;y+=(v[0]*Math.sin(m)+v[1]*Math.cos(m))*h;a+=v[2]*h};return [x,y,a]}
const toWorld=(p,n)=>{const c=Math.cos(p[2]*D),s=Math.sin(p[2]*D);return [p[0]+c*n[0]-s*n[1],p[1]+s*n[0]+c*n[1]]}
const toBody=(p,w)=>{const c=Math.cos(p[2]*D),s=Math.sin(p[2]*D),x=w[0]-p[0],y=w[1]-p[1];return [c*x+s*y,-s*x+c*y]}
const ease=s=>s-Math.sin(2*Math.PI*s)/(2*Math.PI),arc=s=>(1-Math.cos(2*Math.PI*s))/2
function home(i){const [x,y]=foot[i].home,hx=SX[i]*C.HX,hy=SY[i]*C.HY,d=Math.hypot(x-hx,y-hy),k=(d+set.stance)/d;return [hx+(x-hx)*k,hy+(y-hy)*k]}
/** Where a foot is in the body's frame at a point of the steady cycle. u: 0..duty on the floor, then in the air. */
function cycleFoot(i,u,v,g){
 const T=1/set.rate,ts=g.duty*T,n=home(i),mid=ride([0,0,0],v,ts/2),on=t=>toBody(ride([0,0,0],v,t),toWorld(mid,n))
 if(u<g.duty)return [...on(u/g.duty*ts),-set.height]
 const s=(u-g.duty)/(1-g.duty),a=on(ts),b=on(0),e=ease(s);return [a[0]+(b[0]-a[0])*e,a[1]+(b[1]-a[1])*e,-set.height+set.step*arc(s)]
}
const twist=k=>{const a=set.dir*D;return [set.speed*Math.cos(a)*k,set.speed*Math.sin(a)*k,set.turn*k]}
/** Can the robot hold this motion? Checks reach, joint limits, parts touching and how fast the joints must turn. */
function check(k,v=twist(k)){
 const g=GAITS[set.gait],N=48,q=[];let peak=0
 for(let i=0;i<4;i++){
  q.push([])
  for(let n=0;n<N;n++){const a=place(i,cycleFoot(i,n/N,v,g));if(!allowed(i,a))return {ok:false,why:'reach'};q[i].push(a)}
  for(let n=0;n<N;n++)for(let j=0;j<3;j++)peak=Math.max(peak,Math.abs(q[i][(n+1)%N][j]-q[i][n][j])*N*set.rate)
 }
 if(peak>SERVO)return {ok:false,why:'speed',peak}
 for(let n=0;n<N;n+=3)if(tangled(q.map((c,i)=>c[Math.floor(((n/N+1-g.off[i])%1)*N)%N])))return {ok:false,why:'touch'}
 return {ok:true,peak}
}
let limit={k:1,why:'',peak:0}
function plan(){
 let r=check(1);if(r.ok){limit={k:1,why:'',peak:r.peak};return}
 const still=check(0);if(!still.ok){limit={k:0,why:still.why==='speed'?'quick':'stand',peak:0};return}
 let lo=0,hi=1,peak=0;const why=r.why
 for(let n=0;n<7;n++){const m=(lo+hi)/2;r=check(m);if(r.ok){lo=m;peak=r.peak}else hi=m}
 limit={k:lo*.96,why,peak}                       // a little in hand for the moments when the motion changes
}

// ---- the walk itself, in the room
const sim={pose:[0,0,0],v:[0,0,0],t:0,phase:0,feet:[],air:[false,false,false,false],from:[],lean:[0,0],q:stand.map(q=>q.slice()),marks:[],trail:[],bad:[false,false,false,false],moving:false,arm:null,drawer:0,order:null,leanAim:null,tilt:[0,0],manual:null,blend:null}      // tilt: nose up, left side up (deg); manual: joints set by hand (rev-f-move.js)
function reset(){
 sim.pose=[0,0,0];sim.v=[0,0,0];sim.phase=0;sim.lean=[0,0];sim.marks=[];sim.trail=[];sim.air=[false,false,false,false]
 sim.h=set.height;sim.feet=legs.map((_,i)=>[...home(i),0]);sim.from=sim.feet.map(f=>f.slice());cam.at=[0,0];sim.arm=null;sim.drawer=0;sim.order=null;sim.leanAim=null;sim.q=stand.map(q=>q.slice());sim.tilt=[0,0];sim.manual=null;sim.blend=null
}
const bodyPose=()=>{const o=toWorld(sim.pose,sim.lean);return [o[0],o[1],sim.pose[2]]}
/** The body's frame in the world: place, heading, then tilt. */
const baseOf=b=>mul(mul(move(b[0],b[1],sim.h),turnZ(b[2])),mul(lift(sim.tilt[0]),turnX(sim.tilt[1])))
const jointOf=(i,g)=>i<0||g===4?-1:g===3?3:g              // which joint a part shows: the thigh the knee, the shin the ankle, the finger the claw
function advance(dt){
 if(sim.manual){manualStep(dt);return}
 for(const k of [0,1])sim.tilt[k]-=clamp(sim.tilt[k],-25*dt,25*dt)                   // level again after posing by hand
 const g=GAITS[set.gait],want=sim.order||twist(limit.k),T=1/set.rate,blend=1-Math.exp(-dt/.25)
 {const o=toWorld(sim.pose,[0,0]),c=Math.cos(sim.pose[2]*D),s=Math.sin(sim.pose[2]*D),w=[c*want[0]-s*want[1],s*want[0]+c*want[1]]   // stay on the mat
  for(const k of [0,1])if(!sim.order&&Math.abs(o[k])>ROOM[k]&&w[k]*o[k]>0)w[k]=0
  want[0]=c*w[0]+s*w[1];want[1]=-s*w[0]+c*w[1]}
 for(let k=0;k<3;k++)sim.v[k]+=(want[k]-sim.v[k])*blend
 sim.h+=clamp(set.height-sim.h,-25*dt,25*dt)                                    // the body rises and sinks at 25 mm/s
 const going=Math.hypot(sim.v[0],sim.v[1])>1.5||Math.abs(sim.v[2])>1.5||Math.hypot(want[0],want[1])>.5||Math.abs(want[2])>.5
 sim.moving=going||sim.air.some(a=>a)
 sim.pose=ride(sim.pose,sim.v,dt)
 if(sim.moving)sim.phase=(sim.phase+dt/T)%1
 for(let i=0;i<4;i++){
  if(sim.arm&&sim.arm.leg===i)continue
  const u=(sim.phase+g.off[i])%1,up=u>=g.duty&&sim.moving
  if(up){
   if(!sim.air[i]){sim.air[i]=true;sim.from[i]=sim.feet[i].slice()}
   const s=(u-g.duty)/(1-g.duty),ahead=ride(sim.pose,sim.v,(1-s)*(1-g.duty)*T+g.duty*T/2),to=toWorld(ahead,home(i)),e=ease(s)
   sim.feet[i]=[sim.from[i][0]+(to[0]-sim.from[i][0])*e,sim.from[i][1]+(to[1]-sim.from[i][1])*e,set.step*arc(s)]
  }else if(sim.air[i]){sim.air[i]=false;sim.feet[i][2]=0;sim.marks.push([sim.feet[i][0],sim.feet[i][1],i,sim.t]);if(sim.marks.length>60)sim.marks.shift()}
 }
 // a slow walker shifts its weight away from the foot it is about to lift, and back once that foot is down
 let aim=[0,0]
 if(g.lean&&sim.moving)for(let i=0;i<4;i++){
  const u=(sim.phase+g.off[i])%1,lead=g.lead,w=u>=g.duty?1:u>g.duty-lead?(u-g.duty+lead)/lead:u<lead?1-u/lead:0,n=home(i),d=Math.hypot(n[0],n[1])
  aim[0]-=w*g.lean*n[0]/d;aim[1]-=w*g.lean*n[1]/d
 }
 if(sim.leanAim)aim=sim.leanAim
 const soft=1-Math.exp(-dt/.03);sim.lean=[sim.lean[0]+(aim[0]-sim.lean[0])*soft,sim.lean[1]+(aim[1]-sim.lean[1])*soft]
 const full=sim.lean;let b,qs
 for(const part of [1,.5,0]){sim.lean=[full[0]*part,full[1]*part];b=bodyPose();qs=sim.feet.map((f,i)=>sim.arm&&sim.arm.leg===i?sim.arm.q:place(i,[...toBody(b,f),f[2]-sim.h]));if(qs.every((q,i)=>(sim.arm&&sim.arm.leg===i)||allowed(i,q)))break}
 qs.forEach((q,i)=>{
  if(sim.arm&&sim.arm.leg===i){sim.q[i]=sim.arm.q;sim.bad[i]=false;return}
  if(!allowed(i,q)){                                   // out of reach while the motion is changing: bring that foot in towards its resting place until it fits
   const f=sim.feet[i],p=toBody(b,f),n=home(i)
   find:for(const z of [f[2],f[2]/2,0])for(let k=1;k<=10;k++){const c=[p[0]+(n[0]-p[0])*k/10,p[1]+(n[1]-p[1])*k/10],t=place(i,[...c,z-sim.h]);if(allowed(i,t)){q=t;const w=toWorld(b,c);f[0]=w[0];f[1]=w[1];f[2]=z;break find}}
  }
  sim.bad[i]=!allowed(i,q);if(!sim.bad[i])sim.q[i]=q
 })
 if(sim.blend){const s=sim.blend;s.t+=dt;const u=Math.min(1,s.t/.5),e=u*u*(3-2*u);sim.q=sim.q.map((q,i)=>q.map((v,j)=>s.q[i][j]+(v-s.q[i][j])*e));if(u>=1)sim.blend=null}   // ease out of a hand-made pose
 sim.t+=dt
 const o=toWorld(b,[0,0]),last=sim.trail[sim.trail.length-1];if(!last||Math.hypot(o[0]-last[0],o[1]-last[1])>4){sim.trail.push(o);if(sim.trail.length>400)sim.trail.shift()}
}

// ---- balance: where the middle of the body is against the feet on the floor
function balance(){
 const pts=sim.feet.filter((_,i)=>!sim.air[i]&&!(sim.arm&&sim.arm.leg===i)).map(f=>[f[0],f[1]]),b=bodyPose(),c=toWorld(b,[0,0])
 if(pts.length<2)return {pts,c,margin:null}
 if(pts.length===2){const [p,q]=pts,l=Math.hypot(q[0]-p[0],q[1]-p[1]);return {pts,c,margin:null,line:Math.abs((q[0]-p[0])*(c[1]-p[1])-(q[1]-p[1])*(c[0]-p[0]))/l}}
 const m=[pts.reduce((s,p)=>s+p[0],0)/pts.length,pts.reduce((s,p)=>s+p[1],0)/pts.length];pts.sort((p,q)=>Math.atan2(p[1]-m[1],p[0]-m[0])-Math.atan2(q[1]-m[1],q[0]-m[0]))
 let margin=1e9;pts.forEach((p,n)=>{const q=pts[(n+1)%pts.length],l=Math.hypot(q[0]-p[0],q[1]-p[1]);margin=Math.min(margin,((q[0]-p[0])*(c[1]-p[1])-(q[1]-p[1])*(c[0]-p[0]))/l)})
 return {pts,c,margin}
}

// ---- drawing
const cam={az:-35,el:28,zoom:.8,at:[0,0],follow:true}
let W,H,scale,right,up,eye,program,assets,finish=0,paused=false,slow=1,showFeet=true,look=false
function init(){
 program=gl.createProgram()
 function shader(type,src){const s=gl.createShader(type);gl.shaderSource(s,'#version 300 es\n'+src);gl.compileShader(s);if(!gl.getShaderParameter(s,gl.COMPILE_STATUS))throw Error(gl.getShaderInfoLog(s));gl.attachShader(program,s)}
 shader(gl.VERTEX_SHADER,`layout(location=0) in vec3 vertex;
 uniform mat4 model; uniform vec3 right,up,eye,middle; uniform vec2 scale;
 out vec3 p;
 void main(){p=(model*vec4(vertex*.01,1.)).xyz;vec3 q=p-middle;
 gl_Position=vec4(vec2(dot(q,right),dot(q,up))*scale,-dot(q,eye)/900.,1.);}`)
 shader(gl.FRAGMENT_SHADER,`precision highp float; in vec3 p; uniform vec3 color,eye,tint; uniform float glow,plain; out vec4 pixel;
 void main(){
 if(plain>.5){pixel=vec4(color,1.);return;}
 vec3 n=normalize(cross(dFdx(p),dFdy(p)));
 vec3 l=normalize(vec3(.45,-.55,1.));
 float key=max(dot(n,l),0.);
 float highlight=pow(max(dot(n,normalize(l+eye)),0.),30.);
 float k=.60+.35*key+.13*n.z+.16*max(dot(n,eye),0.)+.12*max(dot(n,vec3(-.5,.7,.5)),0.);
 vec3 c=color*k+.18*highlight+.025*pow(1.-abs(dot(n,eye)),2.);
 pixel=vec4(mix(c,tint*(.55+.5*k),glow),1.);}`)
 gl.linkProgram(program);if(!gl.getProgramParameter(program,gl.LINK_STATUS))throw Error(gl.getProgramInfoLog(program))
 gl.useProgram(program);gl.enable(gl.DEPTH_TEST)
 const graphite={"#bd7558":"#41464b","#484644":"#303439","#e6cfaf":"#595f65","#b04a29":"#697077"}
 assets=robot.meshes.map(([name,c,s],i)=>{
  const vao=gl.createVertexArray();gl.bindVertexArray(vao)
  const buf=(type,data)=>{gl.bindBuffer(type,gl.createBuffer());gl.bufferData(type,data,gl.STATIC_DRAW)}
  buf(gl.ARRAY_BUFFER,cpu[i].v);gl.enableVertexAttribArray(0);gl.vertexAttribPointer(0,3,gl.SHORT,false,0,0);buf(gl.ELEMENT_ARRAY_BUFFER,cpu[i].f)
  return {name,vao,count:cpu[i].f.length,colors:[c,s,graphite[c] ?? c].map(rgb)}
 })
}
const rgb=s=>s.slice(1).match(/../g).map(n=>parseInt(n,16)/255)
const MID=45
const dot=(p,v)=>(p[0]-cam.at[0])*v[0]+(p[1]-cam.at[1])*v[1]+(p[2]-MID)*v[2]
const project=p=>[W/2+dot(p,right)*scale,H/2-dot(p,up)*scale]
const loc=n=>gl.getUniformLocation(program,n)
function camera(){
 const a=cam.az*D,e=cam.el*D;W=stage.clientWidth;H=stage.clientHeight
 right=[-Math.sin(a),Math.cos(a),0];up=[-Math.sin(e)*Math.cos(a),-Math.sin(e)*Math.sin(a),Math.cos(e)];eye=[Math.cos(e)*Math.cos(a),Math.cos(e)*Math.sin(a),Math.sin(e)]
 scale=Math.min(W/540,H/(210+300*Math.abs(Math.sin(e))))*cam.zoom
}
function draw(){
 camera()
 const d=Math.min(devicePixelRatio||1,2)
 for(const c of stage.querySelectorAll('canvas'))if(c.width!==Math.round(W*d)||c.height!==Math.round(H*d)){c.width=Math.round(W*d);c.height=Math.round(H*d)}
 const bg=$('#ground').getContext('2d'),fg=$('#overlay').getContext('2d')
 for(const c of [bg,fg]){c.setTransform(d,0,0,d,0,0);c.clearRect(0,0,W,H)}
 const b=bodyPose(),bal=balance(),path=(pts,close)=>{bg.beginPath();pts.forEach((p,n)=>{const s=project([p[0],p[1],0]);n?bg.lineTo(...s):bg.moveTo(...s)});if(close)bg.closePath()}
 if(cam.el>3){
  bg.fillStyle='#f3f1e9';path([[-MAT[0],-MAT[1]],[MAT[0],-MAT[1]],[MAT[0],MAT[1]],[-MAT[0],MAT[1]]],true);bg.fill()
  for(let x=-Math.floor(MAT[0]/25)*25;x<=MAT[0];x+=25){bg.strokeStyle=x%250===0?'#475c4c50':'#475c4c20';path([[x,-MAT[1]],[x,MAT[1]]]);bg.stroke()}
  for(let y=-Math.floor(MAT[1]/25)*25;y<=MAT[1];y+=25){bg.strokeStyle=y%250===0?'#475c4c50':'#475c4c20';path([[-MAT[0],y],[MAT[0],y]]);bg.stroke()}
  shadows(bg)
  bg.save();bg.translate(...project([b[0],b[1],0]));bg.scale(scale,scale*Math.sin(cam.el*D));const g=bg.createRadialGradient(0,0,8,0,0,150);g.addColorStop(0,'#18291f38');g.addColorStop(1,'#18291f00');bg.fillStyle=g;bg.fillRect(-150,-150,300,300);bg.restore()
  if(sim.trail.length>1){bg.strokeStyle='#2c6b4d90';bg.lineWidth=2;bg.setLineDash([6,5]);path(sim.trail);bg.stroke();bg.setLineDash([])}
  if(showFeet){
   for(const [x,y,i,t] of sim.marks){const age=sim.t-t;if(age>8)continue;bg.globalAlpha=.5*(1-age/8);bg.fillStyle=hues[i];const s=project([x,y,0]);bg.beginPath();bg.ellipse(s[0],s[1],5*scale,5*scale*Math.sin(cam.el*D),0,0,7);bg.fill()}
   bg.globalAlpha=1
   if(bal.pts.length>2){bg.fillStyle=bal.margin>=0?'#2f9d6a30':'#d0501f30';bg.strokeStyle=bal.margin>=0?'#2f9d6ab0':'#d0501fb0';bg.lineWidth=2;path(bal.pts,true);bg.fill();bg.stroke()}
   else if(bal.pts.length===2){bg.strokeStyle='#b7791fb0';bg.lineWidth=3;path(bal.pts);bg.stroke()}
   const s=project([bal.c[0],bal.c[1],0]);bg.fillStyle='#10261c';bg.beginPath();bg.arc(s[0],s[1],5,0,7);bg.fill();bg.strokeStyle='white';bg.lineWidth=2;bg.stroke()
  }
 }else{bg.fillStyle='#435148';bg.fillRect(0,project([cam.at[0],cam.at[1],0])[1],W,1)}
 gl.viewport(0,0,canvas.width,canvas.height);gl.clearColor(0,0,0,0);gl.clear(gl.COLOR_BUFFER_BIT|gl.DEPTH_BUFFER_BIT)
 for(const [key,val] of Object.entries({right,up,eye}))gl.uniform3fv(loc(key),val)
 gl.uniform3f(loc('middle'),cam.at[0],cam.at[1],MID);gl.uniform2f(loc('scale'),2*scale/W,2*scale/H)
 gl.uniform1f(loc('plain'),0)
 const base=baseOf(b),f=sim.q.map((q,i)=>frames(i,q)),show=sim.manual&&sim.manual.show,model=loc('model'),color=loc('color'),glow=loc('glow'),tint=loc('tint')
 for(const [id,i,g] of robot.rig){
  if(look&&/^(tray|lid)$/.test(assets[id].name))continue
  const hot=i>=0&&sim.bad[i],on=show&&i===show.leg&&jointOf(i,g)===show.joint
  gl.uniformMatrix4fv(model,false,i<0?(id===DRAWER?mul(base,move(sim.drawer,0,0)):base):mul(base,f[i][g]));gl.uniform3fv(color,assets[id].colors[finish]);gl.uniform1f(glow,hot?.55:on?.5:0);if(hot||on)gl.uniform3fv(tint,rgb(hot?'#d0501f':hues[i]))
  gl.bindVertexArray(assets[id].vao);gl.drawElements(gl.TRIANGLES,assets[id].count,gl.UNSIGNED_SHORT,0)
 }
 drawThings(model,color,glow,tint)
 if(sim.manual)drawMove(fg)
 chart();readout(bal)
}
// which feet are on the floor through one cycle, with a line at now
function chart(){
 const c=$('#chart'),d=Math.min(devicePixelRatio||1,2),w=c.clientWidth,h=c.clientHeight;if(c.width!==Math.round(w*d)){c.width=Math.round(w*d);c.height=Math.round(h*d)}
 const x=c.getContext('2d'),g=GAITS[set.gait],left=30,row=(h-4)/4;x.setTransform(d,0,0,d,0,0);x.clearRect(0,0,w,h);x.font='12px monospace';x.textBaseline='middle'
 for(let i=0;i<4;i++){
  const y=2+i*row;x.fillStyle='#aebeb7';x.fillText(short[i],0,y+row/2);x.fillStyle='#1c2925';x.fillRect(left,y+3,w-left,row-6);x.fillStyle=hues[i]
  const a=(1-g.off[i])%1,bar=(s,e)=>x.fillRect(left+s*(w-left),y+3,(e-s)*(w-left),row-6)
  if(a+g.duty<=1)bar(a,a+g.duty);else{bar(a,1);bar(0,a+g.duty-1)}
 }
 x.fillStyle='#f2faf7';x.fillRect(left+sim.phase*(w-left)-1,0,2,h)
}
let shown=0
function readout(bal){
 if(performance.now()-shown<120)return;shown=performance.now()
 const g=GAITS[set.gait],v=Math.hypot(sim.v[0],sim.v[1]),down=4-sim.air.filter(a=>a).length-(sim.arm?1:0),stride=Math.hypot(set.speed*limit.k,set.turn*limit.k*D*100)*g.duty/set.rate
 const steady=bal.margin!==null?(bal.margin>=0?Math.round(bal.margin)+' mm inside':Math.round(-bal.margin)+' mm outside'):bal.line!==undefined?'on two feet':'in the air'
 $('.stats').innerHTML=(sim.manual?[...moveStats(),...tally()]:[['Speed',Math.round(v)+' mm/s'],['Turning',Math.round(sim.v[2])+' °/s'],['Step length',Math.round(stride)+' mm'],['Feet on the floor',down+' / 4'],['Body centre vs feet',steady],['Fastest joint',(set.speed||set.turn?Math.round(limit.peak):0)+' °/s'],...tally()]).map(([l,n])=>'<div><small>'+l+'</small><b>'+n+'</b></div>').join('')
}
function note(){
 const s=Math.round(set.speed*limit.k),t=Math.round(set.turn*limit.k),what=(set.speed?s+' mm/s':'')+(set.speed&&set.turn?' and ':'')+(set.turn?t+' °/s':'')
 $('#why').textContent=limit.why==='stand'?'The legs cannot stand like this. Change the body height or stance.':limit.why==='quick'?'Steps this quick and this high need the joints to turn faster than the servos can ('+SERVO+' °/s). Lower Steps or Foot lift.':limit.k>.995?'':'Held to '+what+': '+({reach:'a longer step is out of the legs’ reach at this height.',speed:'the joints would have to turn faster than the servos can ('+SERVO+' °/s).',touch:'the legs would touch each other.'})[limit.why]
 $('#gaittext').textContent=GAITS[set.gait].text
}

// ---- controls
const sliders=[['speed','Speed',0,240,5,'mm/s'],['dir','Direction',-180,180,5,'°'],['turn','Turn',-90,90,5,'°/s'],['rate','Steps',.5,3.5,.1,'cycles/s'],['step','Foot lift',4,30,1,'mm'],['height','Body height',28,46,1,'mm'],['stance','Stance',-15,25,1,'mm']]
function build(){
 const buttons=(id,names,click)=>names.forEach(name=>{const b=document.createElement('button');b.textContent=name;b.onclick=()=>click(name);$(id).append(b)})
 buttons('#gaits',Object.keys(GAITS),n=>{set.gait=n;set.rate=GAITS[n].rate;changed()})
 buttons('#moves',['Forward','Backward','Sideways left','Sideways right','Diagonal','Spin left','Spin right','Curve','Stop'],n=>{
  const m={Forward:[60,0,0],Backward:[45,180,0],'Sideways left':[40,90,0],'Sideways right':[40,-90,0],Diagonal:[50,45,0],'Spin left':[0,0,40],'Spin right':[0,0,-40],Curve:[55,0,22],Stop:[0,set.dir,0]}[n]
  set.speed=m[0];set.dir=m[1];set.turn=m[2];mine();changed()
 })
 buttons('#views',Object.keys(views),n=>{[cam.az,cam.el]=views[n];cam.zoom=1})
 buttons('#colors',['Clay','Sage','Graphite'],n=>{finish=['Clay','Sage','Graphite'].indexOf(n);marks()})
 for(const [key,label,min,max,step,unit] of sliders){
  const row=document.createElement('div');row.className='joint';row.innerHTML=`<label for="s-${key}">${label}</label><input id="s-${key}" type="range" min="${min}" max="${max}" step="${step}"><output id="o-${key}"></output>`
  $('#sliders').append(row);row.querySelector('input').oninput=e=>{set[key]=+e.target.value;if(key==='speed'||key==='dir'||key==='turn')mine();changed()}
 }
 $('#pause').onclick=()=>{paused=!paused;marks()}
 $('#slow').onclick=()=>{slow=slow===1?.25:1;marks()}
 $('#again').onclick=()=>{reset();scatter();plan();note()}
 $('#follow').onclick=()=>{cam.follow=!cam.follow;marks()}
 $('#feet').onclick=()=>{showFeet=!showFeet;marks()}
 $('#plus').onclick=()=>{cam.zoom=clamp(cam.zoom*1.2,.4,4)};$('#minus').onclick=()=>{cam.zoom=clamp(cam.zoom/1.2,.4,4)}
 // direction pad: push the dot where the robot should go; up is forward
 const pad=$('#pad');let steering=false
 const steer=e=>{const r=pad.getBoundingClientRect(),x=(e.clientX-r.left)/r.width*2-1,y=(e.clientY-r.top)/r.height*2-1,m=Math.min(1,Math.hypot(x,y));set.speed=m<.12?0:Math.round(m*200/5)*5;if(m>=.12)set.dir=Math.round(Math.atan2(-x,-y)/D/5)*5;mine();changed()}
 pad.onpointerdown=e=>{steering=true;pad.setPointerCapture(e.pointerId);steer(e)};pad.onpointermove=e=>{if(steering)steer(e)};pad.onpointerup=pad.onpointercancel=()=>{steering=false}
 let grab=null
 const spot=e=>{const r=stage.getBoundingClientRect();return [e.clientX-r.left,e.clientY-r.top]}
 stage.onpointerdown=e=>{grab=[e.clientX,e.clientY,cam.az,cam.el,false];stage.setPointerCapture(e.pointerId)}
 stage.onpointermove=e=>{
  if(grab){if(Math.hypot(e.clientX-grab[0],e.clientY-grab[1])>5)grab[4]=true;if(grab[4]){cam.az=grab[2]-(e.clientX-grab[0])*.4;cam.el=clamp(grab[3]+(e.clientY-grab[1])*.3,0,90)}}
  else hover(spot(e))
 }
 stage.onpointerup=e=>{if(grab&&!grab[4])tap(spot(e));grab=null};stage.onpointercancel=()=>{grab=null}
 stage.onpointerleave=()=>hover(null)
 stage.addEventListener('wheel',e=>{e.preventDefault();cam.zoom=clamp(cam.zoom*Math.exp(-e.deltaY*.0012),.4,4)},{passive:false})
 addEventListener('keydown',e=>{
  if(e.target.tagName==='INPUT'||e.metaKey||e.ctrlKey||e.altKey)return
  const k=e.key.toLowerCase(),go=(d)=>{set.dir=d;if(!set.speed)set.speed=60}
  if(k==='w'||k==='arrowup')go(0);else if(k==='s'||k==='arrowdown')go(180);else if(k==='a'||k==='arrowleft')go(90);else if(k==='d'||k==='arrowright')go(-90)
  else if(k==='q')set.turn=clamp(set.turn+10,-90,90);else if(k==='e')set.turn=clamp(set.turn-10,-90,90);else if(k===' '){set.speed=0;set.turn=0}else return
  e.preventDefault();mine();changed()
 })
}
function marks(){
 const press=(sel,test)=>document.querySelectorAll(sel).forEach(b=>b.setAttribute('aria-pressed',test(b.textContent)))
 press('#gaits button',t=>t===set.gait);press('#colors button',t=>t===['Clay','Sage','Graphite'][finish])
 $('#pause').textContent=paused?'Play':'Pause';$('#slow').setAttribute('aria-pressed',slow!==1);$('#follow').setAttribute('aria-pressed',cam.follow);$('#feet').setAttribute('aria-pressed',showFeet)
 for(const [key,,,,,unit] of sliders){$('#s-'+key).value=set[key];$('#o-'+key).textContent=set[key]+' '+unit}
 const a=set.dir*D,m=Math.min(1,set.speed/200);$('#knob').style.left=50-Math.sin(a)*m*50+'%';$('#knob').style.top=50-Math.cos(a)*m*50+'%'
}
function changed(){plan();note();marks()}

let before=0,owed=0
const TICK=1/360
function frame(now){
 const dt=Math.min(.05,(now-before)/1000||0);before=now
 if(!paused){owed+=dt*slow;while(owed>=TICK){owed-=TICK;pilot(TICK);advance(TICK);world(TICK)}}
 if(cam.follow){const b=bodyPose(),e=1-Math.exp(-dt/.35);cam.at=[cam.at[0]+(b[0]-cam.at[0])*e,cam.at[1]+(b[1]-cam.at[1])*e]}
 draw();requestAnimationFrame(frame)
}
