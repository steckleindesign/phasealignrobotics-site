'use strict'
const $=s=>document.querySelector(s),stage=$('#stage'),canvas=$('#robot'),gl=canvas.getContext('webgl2',{antialias:true,alpha:true,preserveDrawingBuffer:true})
const D=Math.PI/180,views={Angle:[-29,30],Front:[0,0],Side:[-90,0],Rear:[180,0],Top:[-90,90],Underside:[-90,-90]}
const legs=['Front left','Front right','Rear left','Rear right'],hues=['#d0501f','#0a7fae','#9b57b4','#2f8a5c'],joints=['Hip','Knee','Ankle','Claw']
const C=robot.k,L=robot.limits,clamp=(v,a,b)=>Math.min(b,Math.max(a,v))
// state: joints[leg] = [hip, knee, ankle, claw opening] in degrees
const state={joints:[],pitch:0,roll:0,h:0,brick:0}
let pose=0,edited=false,leg=0,finish=0,az=-29,el=30,zoom=1,centers=false,hidden=false,grid=true,mirror=false,hover=null,held=null
let W,H,scale,right,up,eye,program,assets,mats=[],pick,pickStale=true,anim=0
const buttons=(id,names,click)=>names.forEach((name,i)=>{const b=document.createElement('button');b.textContent=name;b.onclick=()=>click(i,name);$(id).append(b)})
const pressed=(id,on)=>$(id).setAttribute('aria-pressed',on)
const press=(sel,test)=>document.querySelectorAll(sel).forEach((b,i)=>b.setAttribute('aria-pressed',test(i)))
const bytes=s=>Uint8Array.from(atob(s),c=>c.charCodeAt(0))

// ---- matrices, column-major as WebGL wants them
const mul=(a,b)=>{const o=new Array(16);for(let c=0;c<4;c++)for(let r=0;r<4;r++)o[c*4+r]=a[r]*b[c*4]+a[4+r]*b[c*4+1]+a[8+r]*b[c*4+2]+a[12+r]*b[c*4+3];return o}
const move=(x,y,z)=>[1,0,0,0,0,1,0,0,0,0,1,0,x,y,z,1]
const turnZ=a=>{const c=Math.cos(a*D),s=Math.sin(a*D);return [c,s,0,0,-s,c,0,0,0,0,1,0,0,0,0,1]}
const lift=a=>{const c=Math.cos(a*D),s=Math.sin(a*D);return [c,0,s,0,0,1,0,0,-s,0,c,0,0,0,0,1]}      // + raises the outer end
const turnX=a=>{const c=Math.cos(a*D),s=Math.sin(a*D);return [1,0,0,0,0,c,s,0,0,-s,c,0,0,0,0,1]}
const at=(m,p)=>[0,1,2].map(r=>m[r]*p[0]+m[4+r]*p[1]+m[8+r]*p[2]+m[12+r])
const SX=[1,1,-1,-1],SY=[1,-1,1,-1]
/** Frames of one leg on the body: [bracket, thigh, shin, finger, hip servo]. */
function frames(i,q){
 const root=move(SX[i]*C.HX,SY[i]*C.HY,C.HB)
 const a=mul(root,turnZ([q[0],-q[0],180-q[0],180+q[0]][i])),b=mul(mul(a,move(C.XK,0,C.KZ)),lift(q[1])),c=mul(mul(b,move(C.FEM,0,0)),lift(-q[2]))
 const p=[C.PIV[0],0,-C.PIV[1]]
 return [a,b,c,mul(mul(mul(c,move(...p)),lift(q[3])),move(-p[0],0,-p[2])),mul(root,turnZ(i>1?180:0))]
}

// ---- meshes on the CPU: outlines for contact with the floor, boxes for legs against legs, triangles for grabbing
const cpu=robot.meshes.map(m=>{
 const v=new Int16Array(bytes(m[3]).buffer),f=new Uint16Array(bytes(m[4]).buffer),lo=[1e9,1e9,1e9],hi=[-1e9,-1e9,-1e9]
 for(let i=0;i<v.length;i++){const k=i%3,x=v[i]*.01;if(x<lo[k])lo[k]=x;if(x>hi[k])hi[k]=x}
 const keep=new Set(),n=200                                                   // extreme points in many directions
 for(let j=0;j<n;j++){
  const z=1-2*(j+.5)/n,r=Math.sqrt(1-z*z),t=j*2.399963,x=r*Math.cos(t),y=r*Math.sin(t);let best=-1e9,w=0
  for(let i=0;i<v.length;i+=3){const d=v[i]*x+v[i+1]*y+v[i+2]*z;if(d>best){best=d;w=i}}
  keep.add(w)
 }
 return {v,f,hull:[...keep].map(i=>[v[i]*.01,v[i+1]*.01,v[i+2]*.01]),mid:lo.map((a,k)=>(a+hi[k])/2),half:lo.map((a,k)=>(hi[k]-a)/2)}
})

// ---- limits: tables worked out from the full CAD parts, one bit per grid position
const table={front:bytes(L.front),rear:bytes(L.rear),claws:bytes(L.claws)}
const bit=(t,i)=>t[i>>3]>>(i&7)&1
const near=(k,v,step)=>{const x=(v-k[0])/step;return Math.abs(x-Math.round(x))<.01?[Math.round(x)]:[Math.floor(x),Math.ceil(x)]}
/** Blocked if any grid position around this one is blocked, so parts stop just before they touch. */
function hitsBody(i,q){
 const t=i<2?table.front:table.rear,cs=i<2?near([0],q[3],L.claw[0]):[]
 for(const h of near(L.hip,q[0],L.step))for(const k of near(L.knee,q[1],L.step))for(const a of near(L.ankle,q[2],L.step)){
  if(h<0||k<0||a<0||h>=L.hip[1]||k>=L.knee[1]||a>=L.ankle[1])return true
  const n=(h*L.knee[1]+k)*L.ankle[1]+a;if(bit(t,n)||cs.some(c=>bit(table.claws,n*L.claw[1]+c)))return true
 }
 return false
}
const legParts=legs.map((_,i)=>robot.rig.filter(p=>p[1]===i&&p[2]!==4))
const boxes=(i,q)=>{const f=frames(i,q);return legParts[i].map(([id,,g])=>{const m=f[g];return {c:at(m,cpu[id].mid),u:[0,1,2].map(k=>[m[k*4],m[k*4+1],m[k*4+2]]),e:cpu[id].half}})}
function boxHit(a,b){
 const d=b.c.map((v,k)=>v-a.c[k]),axes=[...a.u,...b.u],dt=(p,q)=>p[0]*q[0]+p[1]*q[1]+p[2]*q[2]
 if(Math.hypot(...d)>Math.hypot(...a.e)+Math.hypot(...b.e))return false
 for(const p of a.u)for(const q of b.u){const c=[p[1]*q[2]-p[2]*q[1],p[2]*q[0]-p[0]*q[2],p[0]*q[1]-p[1]*q[0]];if(Math.hypot(...c)>1e-3)axes.push(c)}
 return axes.every(x=>Math.abs(dt(d,x))<a.u.reduce((s,u,k)=>s+a.e[k]*Math.abs(dt(u,x)),0)+b.u.reduce((s,u,k)=>s+b.e[k]*Math.abs(dt(u,x)),0))
}
function hitsLeg(i,q){const mine=boxes(i,q);return legs.findIndex((_,j)=>j!==i&&boxes(j,state.joints[j]).some(b=>mine.some(a=>boxHit(a,b))))}
const range=(i,j)=>j===3?[0,150]:j===0?[i<2?-72:-72,95]:j===1?[-40,118]:i<2?[-102,102]:[-116,116]
/** Turn one joint towards a value and stop where the parts would touch. Returns '' or what stopped it. */
function turn(i,j,to){
 const q=state.joints[i],[a,b]=range(i,j);let why=to<a||to>b?'That is as far as this joint goes.':''
 to=clamp(to,a,b);const stuck=hitsBody(i,q),tangled=hitsLeg(i,q)>=0
 while(Math.abs(to-q[j])>1e-6){
  const next=q.slice();next[j]+=clamp(to-q[j],-1,1)
  if(!stuck&&hitsBody(i,next)){why='Stopped: the leg would hit the robot here.';break}
  const other=tangled?-1:hitsLeg(i,next)
  if(other>=0){why='Stopped: it would hit the '+legs[other].toLowerCase()+' leg.';break}
  q[j]=next[j]
 }
 return why
}
function setJoint(i,j,to){
 leaveReach()

 let why=turn(i,j,to)
 if(mirror)why=turn(i^1,j,state.joints[i][j])||why
 edited=true;settle();sync(why);draw()
}

// ---- the body keeps its tilt; its height follows whatever touches the floor
function settle(){
 const tilt=mul(lift(state.pitch),turnX(state.roll)),f=state.joints.map((q,i)=>frames(i,q)),lo=[1e9,1e9,1e9],hi=[-1e9,-1e9,-1e9],feet=[1e9,1e9,1e9,1e9]
 mats=robot.rig.map(([id,i,g])=>{
  const m=i<0?tilt.slice():mul(tilt,f[i][g])
  for(const p of cpu[id].hull){const x=at(m,p);for(let k=0;k<3;k++){if(x[k]<lo[k])lo[k]=x[k];if(x[k]>hi[k])hi[k]=x[k]};if(i>=0&&(g===2||g===3)&&x[2]<feet[i])feet[i]=x[2]}
  return m
 })
 state.h=-lo[2];mats.forEach(m=>{m[14]+=state.h})
 state.feet=feet.map(z=>Math.max(0,Math.round(z+state.h)));state.dims=hi.map((v,k)=>Math.round(v-lo[k]))
 const lifted=mul(move(0,0,state.h),tilt)
 state.marks=f.map(m=>[at(mul(lifted,m[0]),[0,0,23]),at(mul(lifted,m[1]),[0,0,0]),at(mul(lifted,m[2]),[0,0,0])])
 state.brickAt=mul(lifted,robot.brick[1]);pickStale=true
}

// ---- drawing
function init(){
 program=gl.createProgram()
 function shader(type,src){
  const s=gl.createShader(type);gl.shaderSource(s,'#version 300 es\n'+src);gl.compileShader(s)
  if(!gl.getShaderParameter(s,gl.COMPILE_STATUS))throw Error(gl.getShaderInfoLog(s));gl.attachShader(program,s)
 }
 shader(gl.VERTEX_SHADER,`layout(location=0) in vec3 vertex;
 uniform mat4 model; uniform vec3 right,up,eye; uniform vec2 scale;
 out vec3 p;
 void main(){p=(model*vec4(vertex*.01,1.)).xyz;vec3 q=p-vec3(0.,0.,51.);
 gl_Position=vec4(vec2(dot(q,right),dot(q,up))*scale,-dot(q,eye)/600.,1.);}`)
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
 const tex=gl.createTexture(),depth=gl.createRenderbuffer();pick={w:320,h:240,fb:gl.createFramebuffer(),px:new Uint8Array(4)}
 gl.bindTexture(gl.TEXTURE_2D,tex);gl.texImage2D(gl.TEXTURE_2D,0,gl.RGBA8,pick.w,pick.h,0,gl.RGBA,gl.UNSIGNED_BYTE,null);gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MIN_FILTER,gl.NEAREST)
 gl.bindRenderbuffer(gl.RENDERBUFFER,depth);gl.renderbufferStorage(gl.RENDERBUFFER,gl.DEPTH_COMPONENT16,pick.w,pick.h)
 gl.bindFramebuffer(gl.FRAMEBUFFER,pick.fb);gl.framebufferTexture2D(gl.FRAMEBUFFER,gl.COLOR_ATTACHMENT0,gl.TEXTURE_2D,tex,0);gl.framebufferRenderbuffer(gl.FRAMEBUFFER,gl.DEPTH_ATTACHMENT,gl.RENDERBUFFER,depth);gl.bindFramebuffer(gl.FRAMEBUFFER,null)
}
const rgb=s=>s.slice(1).match(/../g).map(n=>parseInt(n,16)/255)
const dot=(p,v)=>p[0]*v[0]+p[1]*v[1]+(p[2]-51)*v[2]
const project=p=>[W/2+dot(p,right)*scale,H/2-dot(p,up)*scale]
function line(ctx,a,b){ctx.beginPath();ctx.moveTo(...project(a));ctx.lineTo(...project(b));ctx.stroke()}
const loc=n=>gl.getUniformLocation(program,n)
function paintParts(plain){
 for(const [key,val] of Object.entries({right,up,eye}))gl.uniform3fv(loc(key),val)
 gl.uniform2f(loc('scale'),2*scale/W,2*scale/H);gl.uniform1f(loc('plain'),plain?1:0)
 const model=loc('model'),color=loc('color'),glow=loc('glow'),tint=loc('tint'),target=held||hover
 const one=(id,m,col,g,hue)=>{gl.uniformMatrix4fv(model,false,m);gl.uniform3fv(color,col);gl.uniform1f(glow,g);if(g)gl.uniform3fv(tint,rgb(hue));gl.bindVertexArray(assets[id].vao);gl.drawElements(gl.TRIANGLES,assets[id].count,gl.UNSIGNED_SHORT,0)}
 robot.rig.forEach(([id,i,g],n)=>{
  if(hidden&&/^(tray|lid)$/.test(assets[id].name))return
  const on=target&&i===target.leg&&jointOf(i,g)===target.joint
  one(id,mats[n],plain?[(n+1)/255,0,0]:assets[id].colors[finish],on&&!plain?.5:0,hues[Math.max(i,0)])
 })
 if(state.brick&&!hidden)one(robot.brick[0],state.brickAt,plain?[0,0,0]:assets[robot.brick[0]].colors[0],0)
}
/** Which joint a part shows: grabbing the thigh turns the knee, the shin the ankle, the finger the claw. */
const jointOf=(i,g)=>i<0||g===4?-1:g===3?3:g
// Empty claw, sampled on the hybrid XL330 rig. Time is illustrative.
const reach=$('#reach-controls'),scrub=$('#scrub'),play=$('#play')
let reaching=false,playing=false
function pauseReach(){
 if(playing)cancelAnimationFrame(anim)
 playing=false
 play.textContent=+scrub.value===240?'Replay reach':'Play reach'
}
function leaveReach(){
 if(!reaching)return
 pauseReach();reaching=false;scrub.value=0;play.textContent='Play reach'
 $('#phase').textContent='Front left claw'
}
function reachFrame(step){
 const t=step/240
 if(!reaching){
  cancelAnimationFrame(anim);leg=0;pose=9;edited=true;reaching=true
  hidden=false;pressed('#tray',false);$('#tray').textContent='Look inside'
  state.pitch=state.roll=state.brick=0
  state.joints=robot.poses[pose].joints.map(q=>q.slice())
  az=-34;el=35;zoom=1.04
 }
 state.joints[0]=[Math.max(36,45-step/8),-23.307+139.307*t,66.693-142.693*t,Math.min(45,24+.35*step)]
 settle();sync();scrub.value=step
 const phase=step===0?'Start':step<90?'Lift':step<175?'Swing up':step<230?'Fold over rim':'At tray'
 const id=robot.rig.findIndex(([mesh,i])=>i===0&&robot.meshes[mesh][0]==='fpad')
 const pad=cpu[robot.rig[id][0]].hull
 const height=Math.min(...pad.map(v=>at(mats[id],v)[2]))-state.h-58.8
 $('#phase').textContent=phase+' · Pad '+Math.abs(height).toFixed(1)+' mm '+(height<0?'below':'above')+' rim height'
 $('.stamp').textContent=height<0&&step>200?'Into tray':phase
 $('#label').textContent='Claw reach'
 $('#desc').textContent='The empty front claw folds inward. The moving pad ends about 10 mm below the rim.'
 draw()
}
play.onclick=()=>{
 if(playing){pauseReach();return}
 const from=+scrub.value===240?0:+scrub.value
 reachFrame(from);playing=true;play.textContent='Pause'
 const started=performance.now()
 function tick(now){
  const step=Math.min(240,from+Math.floor((now-started)/28))
  reachFrame(step)
  if(step===240)pauseReach()
  else anim=requestAnimationFrame(tick)
 }
 anim=requestAnimationFrame(tick)
}
scrub.oninput=()=>{pauseReach();reachFrame(+scrub.value)}
$('#dip').onclick=()=>{pauseReach();reachFrame(240);pauseReach()}
reach.hidden=!gl

function camera(){
 const a=az*D,e=el*D;W=stage.clientWidth;H=stage.clientHeight
 right=[-Math.sin(a),Math.cos(a),0];up=[-Math.sin(e)*Math.cos(a),-Math.sin(e)*Math.sin(a),Math.cos(e)];eye=[Math.cos(e)*Math.cos(a),Math.cos(e)*Math.sin(a),Math.sin(e)]
 scale=Math.min(W/460,H/(174+300*Math.abs(Math.sin(e))),reaching?H/370:Infinity)*zoom
}
function draw(){
 if(!gl)return
 camera();pickStale=true
 const d=Math.min(devicePixelRatio||1,2)
 for(let c of stage.querySelectorAll('canvas'))if(c.width!==Math.round(W*d)||c.height!==Math.round(H*d)){c.width=Math.round(W*d);c.height=Math.round(H*d)}
 const e=el*D,bg=$('#ground').getContext('2d'),fg=$('#overlay').getContext('2d')
 for(const ctx of [bg,fg]){ctx.setTransform(d,0,0,d,0,0);ctx.clearRect(0,0,W,H)}
 if(grid&&el>=0){
 bg.strokeStyle='#475c4c22';bg.lineWidth=1
 if(el>3)for(let i=-650;i<=650;i+=25){line(bg,[i,-650,0],[i,650,0]);line(bg,[-650,i,0],[650,i,0])}
 else{bg.fillStyle='#435148';bg.fillRect(0,project([0,0,0])[1],W,1)}
 }
 if(el>0){
 bg.save();bg.translate(...project([0,0,0]));bg.scale(scale,scale*Math.sin(e));let g=bg.createRadialGradient(0,0,8,0,0,165);g.addColorStop(0,'#18291f40');g.addColorStop(1,'#18291f00');bg.fillStyle=g;bg.fillRect(-165,-165,330,330);bg.restore()
 }
 gl.viewport(0,0,canvas.width,canvas.height);gl.clearColor(0,0,0,0);gl.clear(gl.COLOR_BUFFER_BIT|gl.DEPTH_BUFFER_BIT);paintParts(false)
 if(centers)state.marks.forEach((chain,i)=>{
 fg.strokeStyle=hues[i];fg.lineWidth=3;line(fg,chain[0],chain[1]);line(fg,chain[1],chain[2])
 chain.forEach((point,j)=>{const [x,y]=project(point);fg.beginPath();fg.arc(x,y,9,0,7);fg.fillStyle=hues[i];fg.fill();fg.strokeStyle='white';fg.lineWidth=1;fg.stroke();fg.fillStyle='white';fg.textAlign='center';fg.font='bold 11px system-ui';fg.fillText('HKA'[j],x,y+4)})
 })
 press('#views button',i=>az===Object.values(views)[i][0]&&el===Object.values(views)[i][1])
}

// ---- grabbing a part
function partAt(x,y){
 if(pickStale){gl.bindFramebuffer(gl.FRAMEBUFFER,pick.fb);gl.viewport(0,0,pick.w,pick.h);gl.clearColor(0,0,0,0);gl.clear(gl.COLOR_BUFFER_BIT|gl.DEPTH_BUFFER_BIT);paintParts(true);pickStale=false}
 else gl.bindFramebuffer(gl.FRAMEBUFFER,pick.fb)
 gl.readPixels(clamp(Math.floor(x/W*pick.w),0,pick.w-1),clamp(Math.floor((1-y/H)*pick.h),0,pick.h-1),1,1,gl.RGBA,gl.UNSIGNED_BYTE,pick.px);gl.bindFramebuffer(gl.FRAMEBUFFER,null)
 const n=pick.px[0]-1;if(n<0)return null
 const [,i,g]=robot.rig[n],j=jointOf(i,g);return j<0?null:{n,leg:i,joint:j,group:g}
}
function grabPoint(hit,x,y){                                                    // nearest corner of the part to the pointer, on the side facing us
 const [id]=robot.rig[hit.n],m=mats[hit.n],{v}=cpu[id];let best=1e9,out=[0,0,0]
 for(let i=0;i<v.length;i+=3){const p=[v[i]*.01,v[i+1]*.01,v[i+2]*.01],w=at(m,p),s=project(w),d=Math.hypot(s[0]-x,s[1]-y)-dot(w,eye)*.02;if(d<best){best=d;out=p}}
 return out
}
const bodyAt=()=>mul(move(0,0,state.h),mul(lift(state.pitch),turnX(state.roll)))
function pull(x,y){
 if(held.straight){const [x0,y0,q0]=held.straight,j=held.joint;setJoint(held.leg,j,q0+(j===0?x-x0:j===2?y-y0:y0-y)*.6);return}
 const {leg:i,joint:j,group:g,point,off}=held,q=state.joints[i],base=bodyAt();let best=1e9,to=q[j]
 for(let d=-40;d<=40;d+=1){
  const t=q.slice();t[j]+=d;const s=project(at(mul(base,frames(i,t)[g]),point)),e=Math.hypot(s[0]-x-off[0],s[1]-y-off[1])+Math.abs(d)*.05
  if(e<best){best=e;to=t[j]}
 }
 if(to!==q[j])setJoint(i,j,to)
}

// ---- panel
const rows=joints.map((name,j)=>{
 const row=document.createElement('div');row.className='joint'
 row.innerHTML='<label for="j'+j+'">'+name+'</label><input type="range" id="j'+j+'" step="1"><input type="number" step="1" aria-label="'+name+' angle in degrees"><span>°</span>'
 const [slide,num]=row.querySelectorAll('input')
 slide.oninput=()=>setJoint(leg,j,+slide.value);num.onchange=()=>{if(num.value!=='')setJoint(leg,j,+num.value);else sync()}
 $('#joints').append(row);return {row,slide,num}
})
function sync(why=''){
 const p=robot.poses[pose]
 $('#label').textContent=edited?'Your pose':p.label
 $('#desc').textContent=edited?'Started from “'+p.label+'”.':p.desc
 $('.stamp').textContent=edited?'Your pose':String(pose+1).padStart(2,'0')+' / '+p.label
 press('#legs button',i=>i===leg);press('#buttons button',i=>i===pose&&!edited)
 rows.forEach(({row,slide,num},j)=>{
  row.hidden=j===3&&leg>1;const [a,b]=range(leg,j),v=Math.round(state.joints[leg][j])
  slide.min=num.min=a;slide.max=num.max=b;slide.value=v;if(document.activeElement!==num||why||+num.value!==v)num.value=v
  slide.style.accentColor=hues[leg]
 })
 $('#clawbar').hidden=leg>1;$('#why').textContent=why
 $('.stats').innerHTML=[['L × W × H (mm)',state.dims.join(' × ')],['Belly height',state.h.toFixed(1)+' mm'],['Feet on the floor',state.feet.filter(z=>z<1).length+' / 4'],[legs[leg]+' foot',state.feet[leg]?state.feet[leg]+' mm up':'on the floor']].map(([label,n])=>'<div><small>'+label+'</small><b>'+n+'</b></div>').join('')
}
function choose(i){pauseReach();leg=i;sync();draw()}
function show(i){
 leaveReach()

 cancelAnimationFrame(anim);const p=robot.poses[i];pose=i;edited=false
 state.joints=p.joints.map(q=>q.slice());state.pitch=p.pitch;state.roll=p.roll;state.brick=p.brick;settle();sync()
 if(!gl)stage.style.background='center/contain no-repeat #e8eae5 url(img/revf/poses/'+i+'.webp)'
 draw()
}
function claws(which,to){
 leaveReach()
                                                       // swing smoothly, stop if something is in the way
 cancelAnimationFrame(anim);let last=performance.now(),active=which.slice()
 const step=now=>{
  const d=Math.min(60,now-last)*.16;last=now;let why=''
  active=active.filter(i=>{const v=state.joints[i][3],next=v+clamp(to-v,-d,d);const w=turn(i,3,next);why=w||why;return !w&&Math.abs(state.joints[i][3]-to)>.01})
  edited=true;settle();sync(why);draw();if(active.length)anim=requestAnimationFrame(step)
 }
 anim=requestAnimationFrame(step)
}
const OPEN=75
$('#open').onclick=()=>claws(mirror?[0,1]:[leg],OPEN);$('#close').onclick=()=>claws(mirror?[0,1]:[leg],0)
$('#both').onclick=()=>claws([0,1],state.joints[0][3]+state.joints[1][3]>OPEN?0:OPEN)
$('#mirror').onclick=()=>pressed('#mirror',mirror=!mirror)
$('#restart').onclick=()=>show(pose)
function view(name){[az,el]=views[name];zoom=1;draw()}
function paint(i){
 finish=i
 press('#colors button',j=>i===j)
 const color=['clay','sage','graphite'][i]
 document.querySelectorAll('#gridpics img').forEach((img,j)=>{
  img.src='img/revf/poses/'+color+'-'+j+'.webp'
 })
 draw()
}
buttons('#buttons',robot.poses.map(p=>p.label),show)
buttons('#legs',legs,choose);document.querySelectorAll('#legs button').forEach((b,i)=>{b.style.borderLeft='5px solid '+hues[i]})
buttons('#views',Object.keys(views),(i,n)=>view(n))
buttons('#colors',['Clay','Pale Sage','Graphite'],paint)
$('#grid').onclick=()=>{pressed('#grid',grid=!grid);draw()}
$('#axes').onclick=()=>{pressed('#axes',centers=!centers);draw()}
$('#tray').onclick=()=>{pressed('#tray',hidden=!hidden);$('#tray').textContent=hidden?'Close it up':'Look inside';draw()}
$('#reset').onclick=()=>view('Angle')
function magnify(k){zoom=clamp(zoom*k,.58,3.2);draw()}
$('#plus').onclick=()=>magnify(1.17);$('#minus').onclick=()=>magnify(1/1.17)

// ---- pointer: a leg part turns its joint, anywhere else turns the view
const pointers=new Map(),local=e=>{const r=stage.getBoundingClientRect();return [e.clientX-r.left,e.clientY-r.top]}
const span=()=>{let [a,b]=pointers.values();return Math.hypot(a.x-b.x,a.y-b.y)}
stage.onpointerdown=e=>{
 if(e.button)return
 stage.setPointerCapture(e.pointerId);pointers.set(e.pointerId,e);hover=null
 if(pointers.size>1){held=null;draw();return}
 const [x,y]=local(e),hit=partAt(x,y);if(!hit)return
 cancelAnimationFrame(anim);held=hit;
 leaveReach()
held.point=grabPoint(hit,x,y);const s=project(at(mats[hit.n],held.point));held.off=[s[0]-x,s[1]-y]
 const ends=[-5,5].map(d=>{const t=state.joints[hit.leg].slice();t[hit.joint]+=d;return project(at(mul(bodyAt(),frames(hit.leg,t)[hit.group]),held.point))})
 if(Math.hypot(ends[0][0]-ends[1][0],ends[0][1]-ends[1][1])<5)held.straight=[x,y,state.joints[hit.leg][hit.joint]]   // seen end-on: up and down turns the joint
 stage.style.cursor='grabbing';choose(hit.leg)
}
stage.onpointerup=stage.onpointercancel=stage.onlostpointercapture=e=>{pointers.delete(e.pointerId);if(held){held=null;draw()}stage.style.cursor=''}
stage.onpointermove=e=>{
 const last=pointers.get(e.pointerId)
 if(!last){
  if(e.pointerType!=='mouse')return
  const hit=partAt(...local(e));if((hit&&hit.leg+'/'+hit.joint)!==(hover&&hover.leg+'/'+hover.joint)){hover=hit;stage.style.cursor=hit?'pointer':'';stage.title=hit?legs[hit.leg]+' · '+joints[hit.joint]:'';draw()}
  return
 }
 const before=pointers.size===2?span():0;pointers.set(e.pointerId,e)
 if(before){magnify(span()/before);return}
 if(held){pull(...local(e));return}
 az-=(e.clientX-last.clientX)*.45;el=clamp(el+(e.clientY-last.clientY)*.45,-90,90);draw()
}
stage.onpointerleave=()=>{if(hover&&!held){hover=null;draw()}}
stage.addEventListener('wheel',e=>{e.preventDefault();magnify(Math.exp(-.001*e.deltaY))},{passive:false})
robot.poses.forEach((p,i)=>{
 const b=document.createElement('button')
 b.innerHTML='<img loading="lazy" alt=""><span>'+p.label+'</span>'
 b.onclick=()=>{show(i);view(p.view);$('#views').scrollIntoView()}
 $('#gridpics').append(b)
})
if(gl)init()
else{
 for(const id of ['#views','#colors','#tools','#control'])$(id).hidden=true
 $('#hint').textContent='Still pictures only: this browser has 3D graphics (WebGL 2) turned off.'
 stage.style.touchAction='auto'
}
pressed('#grid',true);pressed('#mirror',false);show(0);paint(0)
new ResizeObserver(draw).observe(stage)
if(gl&&location.hash==='#reach'){reachFrame(240);pauseReach();window.scrollTo(0,0)}
