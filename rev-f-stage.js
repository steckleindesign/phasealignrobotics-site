'use strict'
// The playground's picture: a play mat on the floor of a children's room, with the renderer of play3d.js. Loaded only by rev-f-walk.html, after rev-f-move.js.
// Nothing here moves the robot or the things. It replaces the plain drawing of rev-f-walk.js (draw) and of the things (drawThings) and leaves everything else as it was:
// the camera's numbers, project() for the pointer and the joint centres, and the state of the graphics program that finds the part under the pointer.
if(gl&&typeof P3!=='undefined'&&typeof DECOR_TABLE!=='undefined')(()=>{
const {put,upload,refresh,scene,view,lin,box,roundBox,cylinder,cushion,moved,merge,norm,sub,add,mulS,cross}=P3,T=DECOR_TABLE,K=DECOR,{X,Y,Z,M,wood,shade}=K,LOW=[]
const FOV=3,FL=-12                                          // a long lens, so that the picture agrees with project(); the floor lies this far below the top of the mat
const MATC='#eee6d4'
P3.app.paused=true;P3.bot.visible=false
// ---- borrow the drawing of play3d.js without its clock and its pointer
const own={},names=['onpointerdown','onpointermove','onpointerup','onpointercancel','onpointerleave','oncontextmenu'];for(const n of names)own[n]=stage[n]
let paint=null;const raf=window.requestAnimationFrame;window.requestAnimationFrame=f=>{paint=f;return 0};P3.start();window.requestAnimationFrame=raf;for(const n of names)stage[n]=own[n]
P3.app.paused=true
function picture(){const r=window.requestAnimationFrame;window.requestAnimationFrame=()=>0;try{paint(performance.now())}finally{window.requestAnimationFrame=r}}

// ---- the room
function room(){
 const E=1500,N=1250,WALL='#b4c4bd',low=(x,y,l)=>LOW.push([l.filter(Boolean),x,y])   // what stands on the camera's side of the mat steps aside, with its shadow, when the camera is low
 K.planks({x0:-6500,x1:6500,y0:-6500,y1:6500,z:FL,w:125,l:1700,color:'#c9a57a',vary:.09})
 K.rug({x0:-1010,x1:1010,y0:-860,y1:860,z:FL,t:1,style:'border',c:['#a9b8ae','#e9e0cb','#7f9a90','#d9c08a']})
 for(const [a,b] of [[[E,N],[-E,N]],[[-E,N],[-E,-N]],[[-E,-N],[E,-N]],[[E,-N],[E,N]]])K.wall({from:a,to:b,z:FL,h:1500,color:WALL,crown:false,panel:0})
 // the mat: quilted cloth with a printed grid, in a low frame of beech
 const [mx,my]=MAT;put(box([-mx,-my,-11],[mx,my,0]),{color:MATC,mat:'cotton',cast:false})
 {const a=[];for(let i=-2;i<2;i++)for(let j=-2;j<2;j++)if((i+j)&1){const x0=Math.max(-mx,i*250),x1=Math.min(mx,(i+1)*250),y0=Math.max(-my,j*250),y1=Math.min(my,(j+1)*250);a.push({p:[x0,y0,.06,x1,y0,.06,x1,y1,.06,x0,y1,.06],i:[0,1,2,0,2,3]})}put(merge(a),{color:'#e3dcc6',mat:'cotton',cast:false})
  const f=[],g=[];for(let x=-Math.floor(mx/25)*25;x<=mx;x+=25)(x%250===0?g:f).push([[x,-my],[x,my]]);for(let y=-Math.floor(my/25)*25;y<=my;y+=25)(y%250===0?g:f).push([[-mx,y],[mx,y]]);put(T.ribbon(f,.8,.20),{color:'#c4c3ae',mat:'flat',cast:false});put(T.ribbon(g,2,.26),{color:'#8b9c89',mat:'flat',cast:false})}
 put(T.rim(2*mx+16,2*my+16,9,8,FL,16,1.8),{...wood('#d6ae7a',X)});put(merge([[1,1],[-1,1],[1,-1],[-1,-1]].flatMap(([a,b])=>[K.lathe(a*(mx+4),b*(my-26),[[2.6,15.9],[2.4,16.5],[0,16.7]],14),K.lathe(a*(mx-26),b*(my+4),[[2.6,15.9],[2.4,16.5],[0,16.7]],14)])),{...M.brass,cast:false})
 // round the mat: toys that somebody has been playing with
 low(0,1,T.together({},()=>{T.toyTrain({at:[250,520,FL],turn:7,wagons:2});T.drawing({at:[-190,500,FL+5.5],turn:-9})}));low(0,1,K.bookStack({at:[-430,540,FL],turn:18,n:3,seed:2,colors:['#c8694a','#e0b04a','#4f7f93']}))
 low(-1,0,T.together({},()=>{T.ringTower({at:[-690,-160,FL]});T.brickCrate({at:[-760,170,FL],turn:78})}));low(0,-1,T.together({},()=>{T.blocks({at:[-300,-600,FL],turn:-14});T.piece({at:[-560,-470,FL]},to=>{for(const [x,y,a,c] of [[0,0,20,'#4f7f93'],[70,-30,-15,'#e0b04a'],[36,46,50,'#c8694a']])to({color:c,mat:'gloss',rough:.36},moved(roundBox([-19,-19,0],[19,19,38],2.4,1),T.place(x,y,0,a)))})}))
 low(1,0,T.together({},()=>{T.piece({at:[690,-230,FL]},to=>{const ball=(r,c,d)=>{to({color:c,mat:'gloss',rough:.3},cushion([0,0,r],[r,r,r],1,1,28));to({color:d,mat:'gloss',rough:.3},...[-.34,0,.34].map(k=>moved(K.lathe(0,0,[[r*Math.cos(k-.09)+.5,r*Math.sin(k-.09)],[r*Math.cos(k)+.7,r*Math.sin(k)],[r*Math.cos(k+.09)+.5,r*Math.sin(k+.09)]],48),mul(move(0,0,r),mul(turnZ(35),turnX(38))))))};ball(74,'#c8694a','#f1e6cf')});T.piece({at:[640,190,FL]},to=>{for(const [x,y,a,c] of [[0,0,12,'#3f7d6a'],[8,6,-22,'#d9785a']])to({color:c,mat:'print'},moved(roundBox([-74,-98,x?7:0],[74,98,x?13:7],2,1),T.place(x,y,0,a)));to(M.paper,moved(box([-46,20,12.6],[46,62,13.3]),T.place(8,6,0,-22)))})}))
 // by the walls
 const s=(o,f)=>f(o),N_={cast:false,hide:e=>e[1]>N-4},W_={cast:false,hide:e=>e[0]<-E+4},E_={cast:false,hide:e=>e[0]>E-4},S_={cast:false,hide:e=>e[1]<-N+4}
 T.together({near:.16,...N_},()=>{T.ringTower({at:[-150,N-180,FL+308]});T.blocks({at:[90,N-170,FL+308]});T.piece({at:[0,N-170,FL]},to=>{const w=1500,h=520,d=300,c='#d0a873',W=wood(c,X),U=wood(c,Z);to(W,roundBox([-w/2,-d/2,h-22],[w/2,d/2,h],4,2),roundBox([-w/2+18,-d/2+4,60],[w/2-18,d/2,80],2,1),roundBox([-w/2+18,-d/2+4,290],[w/2-18,d/2,308],2,1));to(U,...[-w/2,-w/6-9,w/6-9,w/2-18].map(x=>roundBox([x,-d/2+2,0],[x+18,d/2,h-20],2,1)));to({color:shade(WALL,.25),mat:'paint'},box([-w/2+10,d/2-8,60],[w/2-10,d/2-2,h-10]))
  const crate=(x,z,c)=>{to({color:c,mat:'gloss',rough:.5},roundBox([x-108,-d/2+16,z],[x+108,d/2-20,z+150],12,2));to({color:shade(c,-.4),mat:'flat'},roundBox([x-34,-d/2+13,z+104],[x+34,-d/2+18,z+124],9,2));to(M.paper,box([x-34,-d/2+14.4,z+40],[x+34,-d/2+16.4,z+78]))};[['#c8694a',-612,80],['#e0b04a',-376,80],['#4f7f93',-118,80],['#dcd6c4',118,80],['#3f7d6a',376,80],['#c8694a',612,80],['#4f7f93',376,308],['#e0b04a',612,308]].forEach(([c,x,z])=>crate(x,z,c))
  K.books(to,-720,-20,308,440,{h:180,d:170,seed:5,colors:['#c8694a','#4f7f93','#e0b04a','#3f7d6a','#f1e6cf','#8c5a7a']})})})
 K.plant({at:[560,N-170,FL+520],kind:'trailing',h:260,r:62,color:'#f1e6cf',potMat:'ceramic',seed:3,...N_});K.picture({at:[-300,N,FL+930],w:360,h:460,art:'leaf',frame:'#d0a873',...N_});K.picture({at:[160,N,FL+930],w:360,h:460,art:'fruit',frame:'#d0a873',seed:4,...N_})
 K.cabinet({at:[-E+215,0,FL],turn:90,w:1200,h:620,d:400,color:'#d0a873',front:'#e9e3d3',rows:[['d','d','d'],['d','d','d']],legs:70,...W_});K.basket({at:[-E+240,880,FL],r:170,h:260,...W_});K.picture({at:[-E,100,FL+1000],turn:90,w:560,h:400,art:'hills',frame:'#d0a873',...W_})
 K.bookshelf({at:[E-160,60,FL],turn:-90,w:1100,h:1000,n:3,color:'#d0a873',seed:9,...E_});K.plant({at:[E-230,-800,FL],kind:'fig',h:1100,r:130,color:'#c8694a',seed:2,...E_});K.basket({at:[E-260,860,FL],r:180,h:240,color:'#b98a56',...E_})
 K.radiator({at:[-500,-N,FL],turn:180,w:1000,h:520,...S_});T.armchair({at:[620,-N+430,FL],turn:180,fabric:'#d9a94f',pillow:'#4f7f93',w:760,d:760,legs:'#8a6242',...S_})
}
// ---- the robot's parts and the things as objects of the scene
const parts=[],shapes_=new Map(),MOT=[[4,.2,.12,.40],[0,0,1,0]],NYL=[[4,.28,.55,.72],[0,.10,1,0]],SURF=n=>/^(hip|knee|foot|micro|cam_tool|chip)$/.test(n)?MOT:/^(rim|horn)/.test(n)?[[0,1,0,.30],[1,0,1,0]]:n==='lens'?[[0,1,0,.06],[0,0,1,0]]:/^(shoe|boot|fpad)$/.test(n)?[[4,.3,.6,.92],[0,0,1,0]]:/^(ribbon|board|pi)$/.test(n)?[[0,1,0,.35],[0,0,1,0]]:NYL
const twin=(mesh,o)=>{const q={mesh,model:P3.ONE,cast:true,visible:true,grain:[0,0,0],quilt:0,shine:.1,emit:0,glow:0,tint:'#ffffff',rgb:[.5,.5,.5],surface:NYL,byuv:false,...o};scene.objects.push(q);return q}
function robotParts(){
 for(const [id,i,g] of robot.rig){let m=shapes_.get(id);if(!m){m=upload(T.creased(cpu[id].v,cpu[id].f));m.tones=assets[id].colors.map(c=>c.map(v=>Math.pow(v,2.2)));shapes_.set(id,m)}parts.push({id,i,g,name:assets[id].name,o:twin(m,{surface:SURF(assets[id].name)})})}
}
let brickM;const shown_=new Map()
const SK=20,SR=4*(RUNGS-1)+1                               // points round a sock and rings along it
function sockForm(t){
 const B=t.bodies,cr=(a,b,c,d,s)=>[0,1,2].map(j=>.5*(2*b[j]+(c[j]-a[j])*s+(2*a[j]-5*b[j]+4*c[j]-d[j])*s*s+(3*b[j]-a[j]-3*c[j]+d[j])*s*s*s)),rail=e=>{const x=k=>B[2*clamp(k,0,RUNGS-1)+e].x,p=[];for(let k=0;k<RUNGS-1;k++)for(let j=0;j<4;j++)p.push(cr(x(k-1),x(k),x(k+1),x(k+2),j/4));p.push(x(RUNGS-1).slice());return p},l=rail(0),r=rail(1),out=[]
 const mid=l.map((p,k)=>mulS(add(p,r[k]),.5)),ring_=(c,a,up,hw,th,rib)=>{for(let k=0;k<SK;k++){const ph=k/SK*2*Math.PI,cs=Math.cos(ph),sn=Math.sin(ph),u=(hw-th)*Math.sign(Math.abs(cs)<1e-9?0:cs)*Math.min(1,Math.abs(cs)*2.2)+th*cs,w=th*sn*(rib?1+(k%2?.10:-.06):1);out.push(c[0]+a[0]*u+up[0]*w,c[1]+a[1]*u+up[1]*w,c[2]+a[2]*u+up[2]*w)}}
 for(let k=0;k<SR;k++){const tan=norm(sub(mid[Math.min(SR-1,k+1)],mid[Math.max(0,k-1)])),a0=norm(sub(r[k],l[k])),up=norm(cross(tan,a0)),a=cross(up,tan),hw=Math.hypot(...sub(r[k],l[k]))/2+FAT;if(k===0){ring_(add(mid[0],mulS(tan,5)),a,up,hw*.72,FAT*.35);ring_(mid[0],a,up,hw-.8,FAT*.72)}ring_(mid[k],a,up,hw,FAT,k<8);if(k===SR-1)for(const [off,s] of [[2.4,.95],[4.4,.80],[6,.56],[7.1,.26],[7.3,.03]])ring_(add(mid[k],mulS(tan,off)),a,up,hw*s,FAT*s)}
 return out
}
const RN=SR+7,sockI=(a,b)=>{const f=[];for(let r=a;r<b;r++)for(let k=0;k<SK;k++){const p=r*SK+k,q=r*SK+(k+1)%SK;f.push(p,q,q+SK,p,q+SK,p+SK)}return f},SA=sockI(0,RN-1),SPL=[[0,10],[10,RN-10],[RN-10,RN-1]]
function thing(t){
 if(t.kind==='brick'){brickM=brickM||upload(T.toyBrick());return {l:[twin(brickM,{rgb:t.colors[0].map(v=>Math.pow(v,2.2)),surface:[[0,1,0,.22],[0,0,1,0]]})],draw(){this.l[0].model=physics.toMatrix(t.bodies[0].x,t.bodies[0].q)}}}
 const uv=[];for(let r=0;r<RN;r++)for(let k=0;k<SK;k++)uv.push(r*3.3,k*2.6);const p0=sockForm(t),n0=P3.normals(p0,SA),l=SPL.map(([a,b],k)=>put({p:new Float32Array(p0),n:new Float32Array(n0),uv,i:sockI(a,b)},{color:'#888888',mat:'knit',scale:.42,dynamic:true}));l.forEach((o,k)=>{o.rgb=t.colors[k===1?0:1].map(v=>Math.pow(v,2.2))})
 let was='';return {l,draw(){let key='';for(const b of t.bodies)key+=(b.x[0]*20|0)+','+(b.x[1]*20|0)+','+(b.x[2]*20|0)+';';if(key===was)return;was=key;const p=sockForm(t),n=P3.normals(p,SA);for(const o of l)refresh(o.mesh,{p:new Float32Array(p),n:new Float32Array(n)})}}
}
drawThings=()=>{
 for(const [t,q] of shown_)if(!things.includes(t)){for(const o of q.l){const k=scene.objects.indexOf(o);if(k>=0)scene.objects.splice(k,1);if(o.mesh!==brickM){for(const b of ['pb','nb','ub','ib'])if(o.mesh[b])gl.deleteBuffer(o.mesh[b]);gl.deleteVertexArray(o.mesh.vao)}}shown_.delete(t)}
 for(const t of things){let q=shown_.get(t);if(!q)shown_.set(t,q=thing(t));q.draw();const on=t===auto.hot||(auto.job&&auto.job.thing===t);for(const o of q.l)o.glow=on?.3:0}
}
// ---- what is drawn on the mat: the trail, the footprints, the shape between the feet that stand, the middle of the body
const mixC=(a,b,k)=>K.blend(a,b,k),flatOn=(n,color)=>{const p=new Float32Array(9*n),u=new Float32Array(9*n);for(let k=2;k<9*n;k+=3)u[k]=1;const o=put({p,n:u,i:Array.from({length:3*n},(_,k)=>k)},{color,mat:'flat',cast:false,dynamic:true});o.fill=l=>{o.visible=l.length>0;if(!l.length)return;p.fill(0);p.set(l.length>9*n?l.slice(0,9*n):l);refresh(o.mesh,{p,n:u})};o.visible=false;return o}
const tri=(l,z,...q)=>{for(const [x,y] of q)l.push(x,y,z)},round=(l,x,y,z,r,n=14)=>{for(let k=0;k<n;k++){const a=k/n*2*Math.PI,b=(k+1)/n*2*Math.PI;tri(l,z,[x,y],[x+r*Math.cos(a),y+r*Math.sin(a)],[x+r*Math.cos(b),y+r*Math.sin(b)])}},line=(l,z,a,b,w)=>{const d=Math.hypot(b[0]-a[0],b[1]-a[1])||1,u=(b[0]-a[0])/d*w/2,v=(b[1]-a[1])/d*w/2;tri(l,z,[a[0]+v,a[1]-u],[b[0]+v,b[1]-u],[b[0]-v,b[1]+u]);tri(l,z,[a[0]+v,a[1]-u],[b[0]-v,b[1]+u],[a[0]-v,a[1]+u])}
const G={}
function onMat(bal){
 const px=1/scale,on=cam.el>3,l=[]
 if(on&&sim.trail.length>1){let run=0;const tr=sim.trail;for(let k=1;k<tr.length;k++){const a=tr[k-1],b=tr[k],d=Math.hypot(b[0]-a[0],b[1]-a[1]);if(run%11<6)line(l,.34,a,b,2*px);run+=d*scale;if(d===0)continue}}G.trail.fill(l)
 const F=G.feet.map(()=>[]);if(on&&showFeet)for(const [x,y,i,t] of sim.marks){const age=sim.t-t;if(age<8&&age>=0)round(F[i*4+Math.min(3,Math.floor(age/2))],x,y,.38+age*.004,5)}G.feet.forEach((o,k)=>o.fill(F[k]))
 const f=[],e=[],d1=[],d2=[];if(on&&showFeet){const p=bal.pts;if(p.length>2){for(let k=1;k<p.length-1;k++)tri(f,.13,p[0],p[k],p[k+1]);p.forEach((a,k)=>line(e,.46,a,p[(k+1)%p.length],2.4*px));const c=bal.margin>=0?'#2f9d6a':'#d0501f';G.area.paint(mixC(MATC,c,.26));G.edge.paint(mixC(MATC,c,.80))}else if(p.length===2){line(e,.46,p[0],p[1],3*px);G.edge.paint(mixC(MATC,'#b7791f',.8))}
  round(d1,bal.c[0],bal.c[1],.62,7*px,24);round(d2,bal.c[0],bal.c[1],.72,5*px,24)}
 G.area.fill(f);G.edge.fill(e);G.ring.fill(d1);G.dot.fill(d2)
}
const camera0=camera;camera=()=>{const e=cam.el;cam.el=clamp(e,2,88);camera0();cam.el=e}   // the picture never goes quite level or quite overhead; the pointer uses the same angle
draw=()=>{
 camera();const d=Math.min(devicePixelRatio||1,2),b=bodyPose(),bal=balance(),base=baseOf(b),f=sim.q.map((q,i)=>frames(i,q)),show=sim.manual&&sim.manual.show
 for(const p of parts){const o=p.o,hot=p.i>=0&&sim.bad[p.i],on=show&&p.i===show.leg&&jointOf(p.i,p.g)===show.joint;o.visible=!(look&&/^(tray|lid)$/.test(p.name));o.model=p.i<0?(p.id===DRAWER?mul(base,move(sim.drawer,0,0)):base):mul(base,f[p.i][p.g]);o.rgb=o.mesh.tones[finish];o.glow=hot?.55:on?.5:0;if(hot||on)o.tint=hot?'#d0501f':hues[p.i]}
 drawThings();onMat(bal);for(const [l,x,y] of LOW){const v=cam.el>21||x*Math.cos(cam.az*D)+y*Math.sin(cam.az*D)<.25;for(const o of l)o.visible=v}
 Object.assign(view,{az:cam.az,el:cam.el,fov:FOV,dist:H/2/scale/Math.tan(FOV*D/2),at:[cam.at[0],cam.at[1],MID]});scene.contact=clamp(110/cam.zoom*.5,16,80)
 picture()
 // the joint centres on top, and the state that partAt() of rev-f-move.js counts on
 const fg=$('#overlay').getContext('2d'),k=$('#overlay').width/W;fg.setTransform(k,0,0,k,0,0);fg.clearRect(0,0,W,H);if(sim.manual)drawMove(fg)
 gl.useProgram(program);for(const [key,val] of Object.entries({right,up,eye}))gl.uniform3fv(loc(key),val);gl.uniform3f(loc('middle'),cam.at[0],cam.at[1],MID);gl.uniform2f(loc('scale'),2*scale/W,2*scale/H);gl.uniform1f(loc('plain'),0)
 chart();readout(bal)
}
// the thing under the pointer, as the long lens sees it
under=pt=>{let best=null,d=Math.max(18,22*scale);for(const t of things){const s=P3.project(centre(t));if(!s)continue;const r=Math.hypot(s[0]-pt[0],s[1]-pt[1]);if(r<d){d=r;best=t}}return best}
camera();room();robotParts()
G.area=flatOn(6,'#cfe0cf');G.trail=flatOn(3000,mixC(MATC,'#2c6b4d',.62));G.feet=[0,1,2,3].flatMap(i=>[.62,.44,.27,.12].map(k=>flatOn(14*40,mixC(MATC,hues[i],k))));G.edge=flatOn(12,'#2f9d6a');G.ring=flatOn(24,'#ffffff');G.dot=flatOn(24,'#10261c')
Object.assign(scene,{centre:[0,0,40],radius:800,sun:norm([.50,-.42,.98]),sky:'#c6d0cb',sunlight:[1.10,1.0,.86],skylight:[.45,.47,.49]})
})()
