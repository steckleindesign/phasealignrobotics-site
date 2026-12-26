'use strict'
// "Move it yourself": the playground's second mode. The robot stops walking and every joint is set by hand, with the sliders,
// by dragging a leg in the picture, or from one of the stored poses. The things on the mat stay simulated, so legs push them
// and a claw closed on one picks it up. Loaded last; uses rev-f-walk.js and rev-f-play.js. Angles in degrees.
const joints=['Hip','Knee','Ankle','Claw'],OPEN=75,TURN=240                 // TURN: how fast a joint follows its slider, deg/s
const man={mode:'jobs',pose:0,edited:false,leg:0,mirror:false,centers:false,want:null,tilt:[0,0],hAim:34,dirty:true,grip:[null,null],closing:[-9,-9],dims:[0,0,0],feet:[0,0,0,0],held:null}
const rangeM=(i,j)=>j===3?[0,150]:range(i,j)
function hitsLeg(i,q){const mine=boxes(i,q);return legs.findIndex((_,j)=>j!==i&&boxes(j,man.want[j]).some(b=>mine.some(a=>boxHit(a,b))))}
/** Turn one joint towards a value and stop where the parts would touch. Returns '' or what stopped it. */
function turn(i,j,to){
 const q=man.want[i],[a,b]=rangeM(i,j);let why=to<a||to>b?'That is as far as this joint goes.':''
 to=clamp(to,a,b)
 if(j===3&&man.grip[i]!==null&&to<man.grip[i]){to=man.grip[i];why='The claw is holding something. Open it to let go.'}
 const stuck=hitsBody(i,q),tangled=hitsLeg(i,q)>=0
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
 let why=turn(i,j,to)
 if(man.mirror)why=turn(i^1,j,man.want[i][j])||why
 man.edited=true;syncMove(why)
}
/** Height the body rests at, overall size and which feet are down, for the joints and tilt as they are now. */
function measure(){
 const tilt=mul(lift(sim.tilt[0]),turnX(sim.tilt[1])),f=sim.q.map((q,i)=>frames(i,q)),lo=[1e9,1e9,1e9],hi=[-1e9,-1e9,-1e9],low=[0,1,2,3].map(()=>[0,0,1e9])
 for(const [id,i,g] of robot.rig){
  const m=i<0?tilt:mul(tilt,f[i][g])
  for(const p of cpu[id].hull){const x=at(m,p);for(let k=0;k<3;k++){if(x[k]<lo[k])lo[k]=x[k];if(x[k]>hi[k])hi[k]=x[k]};if(i>=0&&(g===2||g===3)&&x[2]<low[i][2])low[i]=x}
 }
 man.hAim=-lo[2];man.dims=hi.map((v,k)=>Math.round(v-lo[k]));man.feet=low.map(p=>Math.max(0,Math.round(p[2]+man.hAim)))
 const b=bodyPose();sim.feet=low.map(p=>[...toWorld(b,p),0]);sim.air=man.feet.map(z=>z>=1)
}
/** One tick in this mode: the joints follow what was asked for, the body settles on whatever is lowest. Called from advance(). */
function manualStep(dt){
 const q=sim.manual.q;let moved=man.dirty
 for(let i=0;i<4;i++)for(let j=0;j<4;j++){const d=man.want[i][j]-q[i][j];if(d){const s=clamp(d,-TURN*dt,TURN*dt);q[i][j]+=s;moved=true;if(j===3&&i<2&&s<0)man.closing[i]=sim.t}}
 for(const k of [0,1]){const d=man.tilt[k]-sim.tilt[k];if(d){sim.tilt[k]+=clamp(d,-20*dt,20*dt);moved=true}}
 sim.q=q;sim.v=[0,0,0];sim.moving=false;sim.lean=[0,0];sim.bad=[false,false,false,false];sim.t+=dt
 if(moved){measure();man.dirty=false}
 sim.h+=clamp(man.hAim-sim.h,-150*dt,150*dt)
 for(const i of [0,1]){                                                    // a claw that closes on a thing holds it until it opens again
  if(man.grip[i]===null){
   const t=sim.t-man.closing[i]<.05&&caught(i)
   if(t&&!t.bodies.some(b=>b.held)){hold(t,i);t.by=i;man.grip[i]=q[i][3];man.want[i][3]=q[i][3];syncMove('Holding '+t.name+'. Open the claw to let go.')}
  }else if(q[i][3]>man.grip[i]+6)drop_(i)
 }
}
function drop_(i){for(const t of things)if(t.by===i){for(const b of t.bodies)b.held=null;t.by=null};man.grip[i]=null}

// ---- in and out of the mode
function enterMove(){
 if(sim.manual)return
 let_go();auto.job=null;auto.steps=null;auto.queue=[];auto.all=false;sim.arm=null;sim.order=null;sim.leanAim=null;say('')
 Object.assign(set,{speed:0,turn:0});if(set.height<28){set.height=34;set.stance=0}
 man.want=sim.q.map(q=>[q[0],q[1],q[2],q[3]??0]);man.tilt=[0,0];man.grip=[null,null];man.pose=0;man.edited=true;man.dirty=true
 sim.manual={q:man.want.map(q=>q.slice()),show:null};sim.blend=null
}
function leaveMove(){
 if(!sim.manual)return
 drop_(0);drop_(1)
 const from=sim.q.map(q=>q.slice());sim.manual=null;man.held=null
 sim.v=[0,0,0];sim.phase=0;sim.lean=[0,0];sim.air=[false,false,false,false];sim.feet=legs.map((_,i)=>[...toWorld(sim.pose,home(i)),0]);sim.from=sim.feet.map(f=>f.slice());sim.blend={q:from,t:0}
 Object.assign(set,{speed:0,turn:0})
}
function show(i){
 const p=robot.poses[i];man.pose=i;man.edited=false;drop_(0);drop_(1)
 man.want=p.joints.map(q=>q.slice());man.tilt=[p.pitch,p.roll];man.dirty=true
 if(p.brick&&things.length<40&&!things.some(t=>t.at==='tray')){const w=toWorld(bodyPose(),[18,22]);addBrick(w[0],w[1],sim.h+62,sim.pose[2]+35,0)}
 syncMove()
}
function claws(which,to){let why='';for(const i of which)why=turn(i,3,to)||why;man.edited=true;syncMove(why)}
function setMode(m){
 man.mode=m;const move=m==='move'
 if(move)enterMove();else leaveMove()
 for(const [id,on] of [['#jobs',!move],['#movep',move],['#movebar',move],['#jobtext',!move],['#movetext',move],['#why',!move]])$(id).hidden=!on
 document.querySelectorAll('#mode button').forEach((b,i)=>b.setAttribute('aria-pressed',(i===1)===move))
 if(location.hash!==(move?'#move':''))history.replaceState(null,'',move?'#move':location.pathname+location.search)
 changed();if(move)syncMove()
}

// ---- drawing: joint centres on the overlay; picking a part under the pointer
function drawMove(fg){
 if(!man.centers)return
 const base=baseOf(bodyPose())
 sim.q.forEach((q,i)=>{
  const f=frames(i,q),chain=[at(mul(base,f[0]),[0,0,23]),at(mul(base,f[1]),[0,0,0]),at(mul(base,f[2]),[0,0,0])],line=(a,b)=>{fg.beginPath();fg.moveTo(...project(a));fg.lineTo(...project(b));fg.stroke()}
  fg.strokeStyle=hues[i];fg.lineWidth=3;line(chain[0],chain[1]);line(chain[1],chain[2])
  chain.forEach((point,j)=>{const [x,y]=project(point);fg.beginPath();fg.arc(x,y,9,0,7);fg.fillStyle=hues[i];fg.fill();fg.strokeStyle='white';fg.lineWidth=1;fg.stroke();fg.fillStyle='white';fg.textAlign='center';fg.font='bold 11px system-ui';fg.fillText('HKA'[j],x,y+4)})
 })
}
const moveStats=()=>[['L × W × H (mm)',man.dims.join(' × ')],['Belly height',sim.h.toFixed(1)+' mm'],['Feet on the floor',man.feet.filter(z=>z<1).length+' / 4'],[legs[man.leg]+' foot',man.feet[man.leg]?man.feet[man.leg]+' mm up':'on the floor']]
let pick=null
function partAt(x,y){
 if(!pick){
  const tex=gl.createTexture(),depth=gl.createRenderbuffer();pick={w:320,h:240,fb:gl.createFramebuffer(),px:new Uint8Array(4)}
  gl.bindTexture(gl.TEXTURE_2D,tex);gl.texImage2D(gl.TEXTURE_2D,0,gl.RGBA8,pick.w,pick.h,0,gl.RGBA,gl.UNSIGNED_BYTE,null);gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MIN_FILTER,gl.NEAREST)
  gl.bindRenderbuffer(gl.RENDERBUFFER,depth);gl.renderbufferStorage(gl.RENDERBUFFER,gl.DEPTH_COMPONENT16,pick.w,pick.h)
  gl.bindFramebuffer(gl.FRAMEBUFFER,pick.fb);gl.framebufferTexture2D(gl.FRAMEBUFFER,gl.COLOR_ATTACHMENT0,gl.TEXTURE_2D,tex,0);gl.framebufferRenderbuffer(gl.FRAMEBUFFER,gl.DEPTH_ATTACHMENT,gl.RENDERBUFFER,depth)
 }
 gl.bindFramebuffer(gl.FRAMEBUFFER,pick.fb);gl.viewport(0,0,pick.w,pick.h);gl.clearColor(0,0,0,0);gl.clear(gl.COLOR_BUFFER_BIT|gl.DEPTH_BUFFER_BIT);gl.uniform1f(loc('plain'),1);gl.uniform1f(loc('glow'),0)
 const base=baseOf(bodyPose()),f=sim.q.map((q,i)=>frames(i,q)),model=loc('model'),color=loc('color')
 robot.rig.forEach(([id,i,g],n)=>{
  if(look&&/^(tray|lid)$/.test(assets[id].name))return
  gl.uniformMatrix4fv(model,false,i<0?base:mul(base,f[i][g]));gl.uniform3fv(color,[(n+1)/255,0,0]);gl.bindVertexArray(assets[id].vao);gl.drawElements(gl.TRIANGLES,assets[id].count,gl.UNSIGNED_SHORT,0)
 })
 gl.readPixels(clamp(Math.floor(x/W*pick.w),0,pick.w-1),clamp(Math.floor((1-y/H)*pick.h),0,pick.h-1),1,1,gl.RGBA,gl.UNSIGNED_BYTE,pick.px);gl.bindFramebuffer(gl.FRAMEBUFFER,null);gl.uniform1f(loc('plain'),0)
 const n=pick.px[0]-1;if(n<0)return null
 const [,i,g]=robot.rig[n],j=jointOf(i,g);return j<0?null:{n,leg:i,joint:j,group:g}
}
const partMat=(i,g,q)=>mul(baseOf(bodyPose()),frames(i,q)[g])
function grabPoint(hit,x,y){                                                // nearest corner of the part to the pointer, on the side facing us
 const [id]=robot.rig[hit.n],m=partMat(hit.leg,hit.group,sim.q[hit.leg]),{v}=cpu[id];let best=1e9,out=[0,0,0]
 for(let i=0;i<v.length;i+=3){const p=[v[i]*.01,v[i+1]*.01,v[i+2]*.01],w=at(m,p),s=project(w),d=Math.hypot(s[0]-x,s[1]-y)-dot(w,eye)*.02;if(d<best){best=d;out=p}}
 return out
}
function pull(x,y){
 const h=man.held
 if(h.straight){const [x0,y0,q0]=h.straight,j=h.joint;setJoint(h.leg,j,q0+(j===0?x-x0:j===2?y-y0:y0-y)*.6);return}
 const {leg:i,joint:j,group:g,point,off}=h,q=man.want[i];let best=1e9,to=q[j]
 for(let d=-40;d<=40;d+=1){
  const t=q.slice();t[j]+=d;const s=project(at(partMat(i,g,t),point)),e=Math.hypot(s[0]-x-off[0],s[1]-y-off[1])+Math.abs(d)*.05
  if(e<best){best=e;to=t[j]}
 }
 if(to!==q[j])setJoint(i,j,to)
}

// ---- panel
let rows=[]
function syncMove(why=''){
 if(!sim.manual)return
 const p=robot.poses[man.pose],leg=man.leg
 $('#label').textContent=man.edited?'Your pose':p.label
 $('#desc').textContent=man.edited?'Started from “'+p.label+'”.':p.desc
 document.querySelectorAll('#legs button').forEach((b,i)=>b.setAttribute('aria-pressed',i===leg))
 document.querySelectorAll('#poses button').forEach((b,i)=>b.setAttribute('aria-pressed',i===man.pose&&!man.edited))
 rows.forEach(({row,slide,num},j)=>{
  row.hidden=j===3&&leg>1;const [a,b]=rangeM(leg,j),v=Math.round(man.want[leg][j])
  slide.min=num.min=a;slide.max=num.max=b;slide.value=v;if(document.activeElement!==num||why||+num.value!==v)num.value=v
  slide.style.accentColor=hues[leg]
 })
 $('#clawbar').hidden=leg>1;$('#mwhy').textContent=why
}
function buildMove(){
 const buttons=(id,names,click)=>names.forEach((name,i)=>{const b=document.createElement('button');b.textContent=name;b.onclick=()=>click(i,name);$(id).append(b)})
 buttons('#mode',['Give it jobs','Move it yourself'],i=>setMode(i?'move':'jobs'))
 buttons('#legs',legs,i=>{man.leg=i;syncMove()});document.querySelectorAll('#legs button').forEach((b,i)=>{b.style.borderLeft='5px solid '+hues[i]})
 buttons('#poses',robot.poses.map(p=>p.label),i=>show(i))
 rows=joints.map((name,j)=>{
  const row=document.createElement('div');row.className='joint hand'
  row.innerHTML='<label for="j'+j+'">'+name+'</label><input type="range" id="j'+j+'" step="1"><input type="number" step="1" aria-label="'+name+' angle in degrees"><span>°</span>'
  const [slide,num]=row.querySelectorAll('input')
  slide.oninput=()=>setJoint(man.leg,j,+slide.value);num.onchange=()=>{if(num.value!=='')setJoint(man.leg,j,+num.value);else syncMove()}
  $('#joints').append(row);return {row,slide,num}
 })
 const pressed=(id,on)=>$(id).setAttribute('aria-pressed',on)
 $('#open').onclick=()=>claws(man.mirror?[0,1]:[man.leg],OPEN);$('#close').onclick=()=>claws(man.mirror?[0,1]:[man.leg],0)
 $('#both').onclick=()=>claws([0,1],man.want[0][3]+man.want[1][3]>OPEN?0:OPEN)
 $('#mirror').onclick=()=>pressed('#mirror',man.mirror=!man.mirror);$('#restart').onclick=()=>show(man.pose)
 $('#axes').onclick=()=>pressed('#axes',man.centers=!man.centers)
 $('#inside').onclick=()=>{pressed('#inside',look=!look);$('#inside').textContent=look?'Close it up':'Look inside'}
 pressed('#mirror',false);pressed('#axes',false);pressed('#inside',false)
 robot.poses.forEach((p,i)=>{
  const b=document.createElement('button');b.innerHTML='<img loading="lazy" alt="" width="480" height="340"><span>'+p.label+'</span>'
  b.onclick=()=>{setMode('move');show(i);[cam.az,cam.el]=views[p.view]||views.Angle;cam.zoom=1;$('#mode').scrollIntoView()}
  $('#gridpics').append(b)
 })
 const old=marks;let shownFinish=-1
 marks=()=>{old();if(shownFinish!==finish){shownFinish=finish;const c=['clay','sage','graphite'][finish];document.querySelectorAll('#gridpics img').forEach((img,j)=>{img.src='img/revf/poses/'+c+'-'+j+'.webp'})}}
 const again=$('#again').onclick;$('#again').onclick=()=>{again();if(man.mode==='move'){enterMove();show(0)}}
 // pointer: in this mode a leg part turns its joint; anywhere else still turns the view
 const down=stage.onpointerdown,drag=stage.onpointermove,up=stage.onpointerup,gone=stage.onpointercancel,out=stage.onpointerleave
 const local=e=>{const r=stage.getBoundingClientRect();return [e.clientX-r.left,e.clientY-r.top]}
 stage.onpointerdown=e=>{
  const hit=sim.manual&&!e.button&&partAt(...local(e));if(!hit){down(e);return}
  const [x,y]=local(e),h=man.held=hit;stage.setPointerCapture(e.pointerId)
  h.point=grabPoint(hit,x,y);const s=project(at(partMat(hit.leg,hit.group,sim.q[hit.leg]),h.point));h.off=[s[0]-x,s[1]-y]
  const ends=[-5,5].map(d=>{const t=man.want[hit.leg].slice();t[hit.joint]+=d;return project(at(partMat(hit.leg,hit.group,t),h.point))})
  if(Math.hypot(ends[0][0]-ends[1][0],ends[0][1]-ends[1][1])<5)h.straight=[x,y,man.want[hit.leg][hit.joint]]      // seen end-on: up and down turns the joint
  sim.manual.show=hit;stage.style.cursor='grabbing';man.leg=hit.leg;syncMove()
 }
 stage.onpointermove=e=>{
  if(man.held){pull(...local(e));return}
  drag(e)
  if(sim.manual&&e.pointerType==='mouse'&&!e.buttons){const hit=partAt(...local(e));sim.manual.show=hit;stage.style.cursor=hit?'pointer':'';stage.title=hit?legs[hit.leg]+' · '+joints[hit.joint]:''}
  else if(!sim.manual)stage.title=''
 }
 const end=(e,then)=>{if(man.held){man.held=null;if(sim.manual)sim.manual.show=null;stage.style.cursor=''}else then(e)}
 stage.onpointerup=e=>end(e,up);stage.onpointercancel=e=>end(e,gone)
 stage.onpointerleave=e=>{if(sim.manual&&!man.held)sim.manual.show=null;out(e)}
}

if(gl){
 init();build();buildSolids();buildPlay();buildMove();reset();scatter();changed()
 setMode(location.hash==='#move'?'move':'jobs')
 if(matchMedia('(prefers-reduced-motion: reduce)').matches){paused=true;marks()}
 requestAnimationFrame(frame)
}else{stage.innerHTML='<p style="padding:20px;color:#213a30">This page needs WebGL 2, which this browser does not offer.</p>';buildSolids()}
