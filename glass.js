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
const FIG=(()=>{
const {add,sub,mulS,dot,cross,len,norm}=P3
const SDS=[1,-1],A0=norm([.62,0,-.78]),UA=280,FA=245,HN=78,TH=420,SH=400
const RJ={belly:[0,0,190],neck:[0,-4,560],head:[0,-14,676],crown:[0,-10,742]}
const rs=s=>{const S=[s*165,0,480],d=[A0[0]*s,0,A0[2]],E=add(S,mulS(d,UA)),W=add(E,mulS(d,FA));return {S,E,W,H:add(W,mulS(d,HN)),d,hip:[s*88,0,-10],K:[s*88,0,-10-TH],A:[s*88,0,-10-TH-SH],T:[s*94,-135,-10-TH-SH-34]}}
const RS=SDS.map(rs)
const smin=(a,b,k)=>{const h=Math.max(k-Math.abs(a-b),0)/k;return Math.min(a,b)-h*h*k*.25}
const seg=(p,a,b)=>{const dx=b[0]-a[0],dy=b[1]-a[1],dz=b[2]-a[2],ex=p[0]-a[0],ey=p[1]-a[1],ez=p[2]-a[2],l=dx*dx+dy*dy+dz*dz||1;let t=(ex*dx+ey*dy+ez*dz)/l;t=t<0?0:t>1?1:t;return [Math.hypot(ex-dx*t,ey-dy*t,ez-dz*t),t]}
const bone=(a,b,ra,rb)=>p=>{const [d,t]=seg(p,a,b);return d-ra-(rb-ra)*t}
const grad=(f,p)=>norm([0,1,2].map(k=>{const a=p.slice(),b=p.slice();a[k]+=1.5;b[k]-=1.5;return f(a)-f(b)}))
/** A smooth surface where f(p)=0 inside the box lo..hi (surface nets). */
function skin(f,lo,hi,c){
 const n=[0,1,2].map(k=>Math.ceil((hi[k]-lo[k])/c)+1),[nx,ny,nz]=n,id=(x,y,z)=>(z*ny+y)*nx+x,F=new Float32Array(nx*ny*nz),V=new Int32Array(nx*ny*nz).fill(-1),P=[],N=[],I=[]
 for(let z=0;z<nz;z++)for(let y=0;y<ny;y++)for(let x=0;x<nx;){const v=f([lo[0]+x*c,lo[1]+y*c,lo[2]+z*c]),skip=Math.max(1,Math.floor(v/c*.6));for(let k=0;k<skip&&x<nx;k++)F[id(x++,y,z)]=v}
 const E=[[0,1],[2,3],[4,5],[6,7],[0,2],[1,3],[4,6],[5,7],[0,4],[1,5],[2,6],[3,7]]
 for(let z=0;z<nz-1;z++)for(let y=0;y<ny-1;y++)for(let x=0;x<nx-1;x++){
  const v=[];let m=0;for(let k=0;k<8;k++){v[k]=F[id(x+(k&1),y+(k>>1&1),z+(k>>2))];if(v[k]<0)m|=1<<k}
  if(!m||m===255)continue
  const s=[0,0,0];let q=0;for(const [a,b] of E)if((v[a]<0)!==(v[b]<0)){const t=v[a]/(v[a]-v[b]);for(let r=0;r<3;r++)s[r]+=(a>>r&1)+((b>>r&1)-(a>>r&1))*t;q++}
  const p=[lo[0]+(x+s[0]/q)*c,lo[1]+(y+s[1]/q)*c,lo[2]+(z+s[2]/q)*c];V[id(x,y,z)]=P.length/3;P.push(...p);N.push(...grad(f,p))
 }
 const quad=(a,b,d,e,flip)=>{if(a<0||b<0||d<0||e<0)return;flip?I.push(a,b,d,a,d,e):I.push(a,d,b,a,e,d)}
 for(let z=1;z<nz-1;z++)for(let y=1;y<ny-1;y++)for(let x=1;x<nx-1;x++){
  const a=F[id(x,y,z)]<0
  if(a!==F[id(x+1,y,z)]<0)quad(V[id(x,y-1,z-1)],V[id(x,y,z-1)],V[id(x,y,z)],V[id(x,y-1,z)],a)
  if(a!==F[id(x,y+1,z)]<0)quad(V[id(x-1,y,z-1)],V[id(x-1,y,z)],V[id(x,y,z)],V[id(x,y,z-1)],a)
  if(a!==F[id(x,y,z+1)]<0)quad(V[id(x-1,y-1,z)],V[id(x,y-1,z)],V[id(x,y,z)],V[id(x-1,y,z)],a)
 }
 return {p:P,n:N,i:I}
}
// ---- bones: name, ends in the rest pose, thickness at both ends (also used to ask how far a point is from the person)
const X=(a,b)=>[a,b]
const BONES=[['pelvis',[0,0,0],RJ.belly,140,120],['chest',RJ.belly,[0,0,500],122,120],['head',RJ.neck,RJ.crown,62,84],
 ...SDS.flatMap((s,k)=>{const j=RS[k];return [['ua'+k,j.S,j.E,58,44],['fa'+k,j.E,j.W,42,32],['hand'+k,j.W,j.H,28,38],['th'+k,j.hip,j.K,90,60],['sh'+k,j.K,j.A,57,43],['ft'+k,j.A,j.T,42,34]]})]
const BI=Object.fromEntries(BONES.map((b,k)=>[b[0],k]))
const SOLE=-912
const both=g=>[g(RS[0],1),g(RS[1],-1)].flat(),up=(p,x)=>[p[0]+x,p[1],p[2]],blend=(list,k)=>p=>{let d=1e9;for(const b of list){const v=b(p);d=smin(d,v,k)}return d}
const mid=(a,b,t)=>add(a,mulS(sub(b,a),t))
function shapes(o){
 const pel=[0,0,0],bel=RJ.belly,ch=[0,0,390],hem=o.skirt?0:0
 const shirt=blend([...both((j,s)=>[bone(up(pel,s*50),up(bel,s*46),97,88),bone(up(bel,s*46),up(ch,s*70),88,95),bone(up(ch,s*70),[s*18,0,556],95,56),bone(ch,j.S,90,60),bone(j.S,j.E,58,46),bone(j.E,mid(j.E,j.W,.9),45,35)]),bone(pel,ch,97,100)],42)
 const trousers=blend(both((j,s)=>[bone([-s*50,0,-8],[s*50,0,-8],95,95),bone(j.hip,j.K,88,60),bone(j.K,mid(j.K,j.A,.96),59,45)]),38)
 const collar=blend([bone([0,2,545],[0,-3,575],62,58)],10)
 const head=blend([bone([0,0,545],RJ.head,50,54),p=>(len([p[0]/.92,p[1],p[2]/1.12].map((v,k)=>v-[0,-10,712/1.12][k]))-82)*.95,bone([0,-40,652],[0,-46,662],40,42),bone([0,-92,692],[0,-98,680],8,12),...both((j,s)=>[bone([s*78,2,700],[s*80,4,682],13,10)])],16)
 const hc=[0,14,734],hair=o.bun?blend([p=>len(sub(p,hc))-90,p=>len(sub(p,[0,96,742]))-36,...both((j,s)=>[bone([s*66,20,716],[s*62,34,672],26,18)])],24):blend([p=>len(sub(p,hc))-88,...both((j,s)=>[bone([s*70,14,712],[s*70,22,690],20,14)])],18)
 const feet=blend(both(j=>[bone(mid(j.K,j.A,.86),j.A,38,40),bone(add(j.A,[0,22,-22]),j.T,38,33)]),20)
 return {
  shirt:{f:shirt,color:o.shirt||'#8c9db0',bones:['pelvis','chest','ua0','ua1','fa0','fa1'],lo:[-640,-150,-130],hi:[640,150,640],c:12.5},
  trousers:{f:trousers,color:o.trousers||'#4f5562',bones:['pelvis','th0','th1','sh0','sh1'],lo:[-230,-130,-860],hi:[230,130,120],c:12.5},
  collar:{f:collar,color:o.collar||'#efe9dd',bones:['chest'],lo:[-80,-80,480],hi:[80,80,650],c:9},
  head:{f:head,color:o.skin||'#d3a183',bones:['chest','head'],lo:[-110,-130,490],hi:[110,100,830],c:8.5},
  hair:{f:p=>Math.max(hair(p),-(p[1]+30+Math.max(0,(p[2]-742))*1.15)),color:o.hair||'#d9d6cf',bones:['head'],lo:[-130,-130,620],hi:[130,150,850],c:9},
  // shoes: the socked foot a little larger, open round the ankle, on a light sole
  shoes:{f:p=>Math.max(blend(both(j=>[bone(add(j.A,[0,26,-34]),add(j.T,[0,-6,2]),46,40),bone(add(j.A,[0,20,-34]),add(j.A,[0,14,6]),46,47)]),16)(p),SOLE+12-p[2],p[2]+816),color:o.shoes||'#c2562f',bones:['ft0','ft1'],lo:[-160,-210,-930],hi:[160,100,-790],c:8},
  soles:{f:p=>Math.max(blend(both(j=>[q=>{const [d,t]=seg([q[0],q[1],0],[j.A[0],j.A[1]+26,0],[j.T[0],j.T[1]-6,0]);return d-51+5*t}]),4)(p),SOLE-p[2],p[2]-SOLE-17),color:'#f1ece0',bones:['ft0','ft1'],lo:[-160,-210,-930],hi:[160,100,-880],c:8},
  feet:{f:feet,color:o.socks||'#7a4b40',bones:['sh0','sh1','ft0','ft1'],lo:[-150,-190,-910],hi:[150,80,-720],c:9},
 }
}
/** A hand in its own frame: wrist at the origin, fingers along +x, palm facing -z, thumb towards +y*side. */
function handShape(s){
 const f=[[-24,72,20],[-8,80,24],[9,77,23],[25,66,18]],list=[bone([0,0,0],[18,0,0],25,27),bone([28,-15,0],[62,-20,-1],15,13),bone([28,14,0],[62,19,-1],15,13),bone([28,0,1],[64,0,0],15,14)]
 for(const [y,x,l] of f)list.push(bone([x-8,y,-1],[x+l*.62,y*1.12,-5],9.5,8.6),bone([x+l*.62,y*1.12,-5],[x+l*1.35,y*1.13,-14],8.6,7.4))
 list.push(bone([20,20*s,-3],[46,43*s,-10],13,10),bone([46,43*s,-10],[70,47*s,-15],10,8.5))
 return skin(blend(list,7),[-34,-70,-40],[130,70,40],5)
}
// ---- turning things
const rot3=(R,v)=>[R[0]*v[0]+R[3]*v[1]+R[6]*v[2],R[1]*v[0]+R[4]*v[1]+R[7]*v[2],R[2]*v[0]+R[5]*v[1]+R[8]*v[2]]
const mm=(A,B)=>{const o=[];for(let c=0;c<3;c++)o.push(...rot3(A,[B[3*c],B[3*c+1],B[3*c+2]]));return o}
const frame=(lat,u)=>{const z=norm(u),x=norm(sub(lat,mulS(z,dot(lat,z)))),y=cross(z,x);return [...x,...y,...z]}
/** The smallest turn that takes direction a to direction b. */
function swing(a,b){const c=dot(a,b);let v=cross(a,b);if(c<-.9999){v=norm(cross(a,Math.abs(a[0])<.8?[1,0,0]:[0,1,0]));return [2*v[0]*v[0]-1,2*v[0]*v[1],2*v[0]*v[2],2*v[0]*v[1],2*v[1]*v[1]-1,2*v[1]*v[2],2*v[0]*v[2],2*v[1]*v[2],2*v[2]*v[2]-1]}
 const k=1/(1+c);return [1-k*(v[1]*v[1]+v[2]*v[2]),k*v[0]*v[1]+v[2],k*v[0]*v[2]-v[1],k*v[0]*v[1]-v[2],1-k*(v[0]*v[0]+v[2]*v[2]),k*v[1]*v[2]+v[0],k*v[0]*v[2]+v[1],k*v[1]*v[2]-v[0],1-k*(v[0]*v[0]+v[1]*v[1])]}
function twoBones(a,t,l1,l2,pole,low){
 let d=sub(t,a),l=len(d);const m=(l1+l2)*.995,n=norm(d);if(l>m)l=m;if(l<Math.abs(l1-l2)+8)l=Math.abs(l1-l2)+8
 const x=(l1*l1-l2*l2+l*l)/(2*l),h=Math.sqrt(Math.max(0,l1*l1-x*x)),q=add(a,mulS(n,x));let p=norm(sub(pole,mulS(n,dot(pole,n))))
 if(low!==undefined&&q[2]+p[2]*h<low&&h>1){                // the bend would go through the floor: turn it round the limb until it lies on it
  const u=norm(sub([0,0,1],mulS(n,n[2]))),c=clamp((low-q[2])/(h*u[2]||1),-1,1),w=cross(n,u),e=Math.sign(dot(w,p))||1;p=add(mulS(u,c),mulS(w,e*Math.sqrt(1-c*c)))
 }
 return [add(q,mulS(p,h)),add(a,mulS(n,l))]
}
const lerp=(a,b,u)=>typeof a==='number'?a+(b-a)*u:Array.isArray(a)?a.map((v,k)=>lerp(v,b[k],u)):a&&typeof a==='object'?Object.fromEntries(Object.keys(a).map(k=>[k,b[k]===undefined?a[k]:lerp(a[k],b[k],u)])):a
/** Where every joint is, and how every bone is turned, in a pose. */
function solvePose(P){
 const T=[],J={},set_=(n,R,rest,to)=>{T[BI[n]]={R,o:sub(to,rot3(R,rest))}}
 const Rp=frame(P.lat,P.up),pel=P.at;J.pelvis=pel;set_('pelvis',Rp,[0,0,0],pel)
 const Rc=frame(P.latC||P.lat,P.upC||P.up),bel=add(pel,rot3(Rp,RJ.belly)),inC=p=>add(bel,rot3(Rc,sub(p,RJ.belly)));J.belly=bel;set_('chest',Rc,RJ.belly,bel);J.chest=inC([0,0,390]);J.neck=inC(RJ.neck);J.top=inC([0,0,500])
 const Rh=frame(P.latH||P.latC||P.lat,P.upH||P.upC||P.up);set_('head',Rh,RJ.neck,J.neck);J.head=add(J.neck,rot3(Rh,sub(RJ.head,RJ.neck)));J.crown=add(J.neck,rot3(Rh,sub(RJ.crown,RJ.neck)))
 SDS.forEach((s,k)=>{
  const r=RS[k],h=P.hands[k],f=P.feet[k],S=add(inC(r.S),P.sh?rot3(Rc,P.sh[k]):[0,0,0]),[E,W]=twoBones(S,h.to,UA,FA,h.pole,P.floor===undefined?undefined:P.floor+46),d1=norm(sub(E,S)),d2=norm(sub(W,E))
  const R1=mm(swing(rot3(Rc,r.d),d1),Rc);let R2=mm(swing(rot3(R1,r.d),d2),R1)
  let hd=norm(h.dir||d2),pn=h.palm;const n0=[s*A0[2],0,-A0[0]]                       // which way the palm looks in the rest pose
  if(!h.palm)pn=rot3(R2,n0)
  const Rh0=frame(hd,mulS(pn,-1)),z=mulS(norm(sub(pn,mulS(hd,dot(pn,hd)))),-1),y=cross(z,hd)
  // the forearm takes half of the turn of the hand, so that the sleeve does not wring
  {const pr=rot3(R2,n0),a=norm(sub(pr,mulS(d2,dot(pr,d2)))),b=sub(mulS(z,-1),mulS(d2,-dot(z,d2)));if(len(b)>.2){const bn=norm(b),an=Math.atan2(dot(cross(a,bn),d2),dot(a,bn))/2,c=Math.cos(an),q=Math.sin(an),[u,v,w]=d2;R2=mm([c+u*u*(1-c),v*u*(1-c)+w*q,w*u*(1-c)-v*q,u*v*(1-c)-w*q,c+v*v*(1-c),w*v*(1-c)+u*q,u*w*(1-c)+v*q,v*w*(1-c)-u*q,c+w*w*(1-c)],R2)}}
  set_('ua'+k,R1,r.S,S);set_('fa'+k,R2,r.E,E);T[BI['hand'+k]]={R:[...hd,...y,...z],o:W,own:true}
  J['shoulder'+k]=S;J['elbow'+k]=E;J['wrist'+k]=W;J['hand'+k]=add(W,mulS(hd,HN));J['tip'+k]=add(W,mulS(hd,108))
  const H=add(pel,rot3(Rp,r.hip)),[Kn,An]=twoBones(H,f.to,TH,SH,f.pole,P.floor===undefined?undefined:P.floor+61),e1=norm(sub(Kn,H)),e2=norm(sub(An,Kn)),Q1=mm(swing(rot3(Rp,[0,0,-1]),e1),Rp),Q2=mm(swing(rot3(Q1,[0,0,-1]),e2),Q1),tr=norm(sub(r.T,r.A)),td=norm(f.dir||rot3(Q2,tr)),Q3=mm(swing(rot3(Q2,tr),td),Q2)
  set_('th'+k,Q1,r.hip,H);set_('sh'+k,Q2,r.K,Kn);set_('ft'+k,Q3,r.A,An);J['hip'+k]=H;J['knee'+k]=Kn;J['ankle'+k]=An;J['toe'+k]=add(An,mulS(td,len(sub(r.T,r.A))))
 })
 return {T,J}
}
const CAPS=J=>{const l=[[J.pelvis,J.belly,100,90,'pelvis'],[J.belly,J.chest,90,97,'chest'],[J.chest,J.neck,95,56,'chest'],[J.neck,J.head,52,60,'head'],[J.head,J.crown,86,92,'head'],[J.hip0,J.hip1,96,96,'pelvis']]
 for(const k of [0,1])l.push([J.chest,J['shoulder'+k],90,60,'chest'],[J['shoulder'+k],J['elbow'+k],58,46,'ua'+k],[J['elbow'+k],J['wrist'+k],45,33,'fa'+k],[J['wrist'+k],J['tip'+k],28,20,'hand'+k],[J['hip'+k],J['knee'+k],88,60,'th'+k],[J['knee'+k],J['ankle'+k],59,43,'sh'+k],[J['ankle'+k],J['toe'+k],40,33,'ft'+k]);return l}
function make(o={}){
 const parts=[],api={J:null,T:null,caps:[],parts}
 api.build=()=>{
  for(const [name,q] of Object.entries(shapes(o))){
   const g=skin(q.f,q.lo,q.hi,q.c),n=g.p.length/3,W=[]
   for(let v=0;v<n;v++){                                     // how much each bone near a point of the skin carries it along
    const p=[g.p[3*v],g.p[3*v+1],g.p[3*v+2]],w=q.bones.map(b=>{const B=BONES[BI[b]],[d,t]=seg(p,B[1],B[2]);return d/(B[3]+(B[4]-B[3])*t)}),m=Math.min(...w);let e=w.map(x=>Math.exp(-7*(x-m)));const s=e.reduce((a,b)=>a+b,0);e=e.map(x=>x/s)
    const keep=e.map((x,k)=>[BI[q.bones[k]],x]).filter(x=>x[1]>.03).sort((a,b)=>b[1]-a[1]).slice(0,4),t=keep.reduce((a,b)=>a+b[1],0);W.push(keep.map(([b,x])=>[b,x/t]))
   }
   const obj=P3.put(g,{color:q.color,dynamic:true,shine:name==='hair'?.08:.02,grain:name==='shirt'?[.12,.12,.12]:[0,0,0]});obj.name=name;parts.push({obj,p0:new Float32Array(g.p),n0:new Float32Array(g.n),p:new Float32Array(g.p.length),n:new Float32Array(g.p.length),W})
  }
  api.hands=[0,1].map(k=>P3.put(handShape(k?1:-1),{color:o.skin||'#d3a183',shine:.02}))
  const F=(g,color,shine=0)=>P3.put(g,{color,shine,cast:false}),e=[-1,1]
  api.eyes=F(P3.merge(e.map(s=>P3.cushion([s*29,-88,704],[7,5,7],1,1,8))),'#2b211c',.5);api.lids=F(P3.merge(e.map(s=>P3.tube([[s*18,-90,702],[s*29,-93,698],[s*40,-86,702]],2.2,6))),'#8d5e49')
  api.face=[F(P3.merge(e.map(s=>P3.tube([[s*17,-88,725],[s*30,-88,729],[s*43,-80,724]],2.8,6))),o.brow||'#b9b3a8'),F(P3.tube([[-16,-89,656],[0,-93,652],[16,-89,656]],2.5,6),'#a5604f'),...(o.glasses?[F(P3.merge([...e.map(s=>P3.ring([s*30,-98,702],20,1.8,[s*.12,-1,.05],22)),P3.tube([[-10,-101,704],[0,-104,707],[10,-101,704]],1.8,6),...e.map(s=>P3.tube([[s*50,-94,705],[s*82,-40,706],[s*88,6,704]],1.8,6))]),'#5b4636',.4)]:[])]
 }
 api.pose=P=>{
  const {T,J}=solvePose(P);api.T=T;api.J=J;api.P=P;api.caps=CAPS(J)
  if(!parts.length)return api
  for(const q of parts){const {p0,n0,p,n,W}=q
   for(let v=0;v<W.length;v++){let x=0,y=0,z=0,a=0,b=0,c=0;const i=3*v,px=p0[i],py=p0[i+1],pz=p0[i+2],nx=n0[i],ny=n0[i+1],nz=n0[i+2]
    for(const [k,w] of W[v]){const {R,o}=T[k];x+=w*(R[0]*px+R[3]*py+R[6]*pz+o[0]);y+=w*(R[1]*px+R[4]*py+R[7]*pz+o[1]);z+=w*(R[2]*px+R[5]*py+R[8]*pz+o[2]);a+=w*(R[0]*nx+R[3]*ny+R[6]*nz);b+=w*(R[1]*nx+R[4]*ny+R[7]*nz);c+=w*(R[2]*nx+R[5]*ny+R[8]*nz)}
    p[i]=x;p[i+1]=y;p[i+2]=z;const l=Math.sqrt(a*a+b*b+c*c)||1;n[i]=a/l;n[i+1]=b/l;n[i+2]=c/l}
   P3.refresh(q.obj.mesh,{p,n})}
  const M=t=>[...t.R.slice(0,3),0,...t.R.slice(3,6),0,...t.R.slice(6,9),0,...t.o,1];api.hands.forEach((h,k)=>{h.model=M(T[BI['hand'+k]])});for(const f of [api.eyes,api.lids,...api.face])f.model=M(T[BI.head])
  api.eyes.visible=!P.asleep;api.lids.visible=!!P.asleep;return api
 }
 /** How far a point is from the person (negative: inside). skip: names of bones to leave out. */
 api.dist=(p,skip)=>{let d=1e9;for(const [a,b,ra,rb,n] of api.caps){if(skip&&skip.includes(n))continue;const [e,t]=seg(p,a,b),v=e-ra-(rb-ra)*t;if(v<d)d=v}return d}
 api.show=(v,shod)=>{for(const q of parts)q.obj.visible=v&&(q.obj.name==='feet'?!shod:q.obj.name==='shoes'||q.obj.name==='soles'?!!shod:true);for(const h of [...api.hands,...api.face])h.visible=v;api.eyes.visible=v&&!(api.P&&api.P.asleep);api.lids.visible=v&&!!(api.P&&api.P.asleep)}
 return api
}
return {make,lerp,solvePose,CAPS,UA,FA,HN}
})()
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
const figure=FIG.make({shirt:'#d9a441',trousers:'#44566b',collar:'#d9a441',hair:'#5a4030',skin:'#c98f6d',socks:'#c4685a',shoes:'#2f6f73',brow:'#4a3428'})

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
const WOOD=['#b98f5f','#b08556','#c09868','#a97e50']
function room(){
 const hideN=e=>e[1]>30,planks=WOOD.map(()=>[]),x0=-1150,x1=DOORX,y0=-3900,y1=330
 for(let y=y0;y<y1;y+=118){let x=x0-rnd()*900;while(x<x1){const l=800+rnd()*900,a=Math.max(x,x0),b=Math.min(x+l,x1);if(b>a+2)planks[Math.floor(rnd()*4)].push(box([a+.6,y+.6,-14],[b-.6,Math.min(y+118,y1)-.6,0]));x+=l}}
 put(box([x0,y0,-18],[x1,y1,-1.5]),{color:'#5a4329',cast:false});planks.forEach((g,k)=>put(merge(g),{color:WOOD[k],grain:[.0018,.03,.5],cast:false,shine:.12}))
 put(box([x0,KICK+545,0],[x1,KICK+640,2300]),{color:'#e8e4da',cast:false,shine:0,hide:hideN});put(box([x0,330,-18],[x1,KICK+545,-2]),{color:'#5a4329',cast:false})
 // cabinets: a dark toe board set back, doors, worktop
 const D1='#dfe5e0',DK='#4a5450'
 put(merge([box([0,KICK,0],[FRX[0]-4,KICK+20,KH]),box([0,0,KH],[FRX[0]-4,590,KH+4])]),{color:DK,shine:.05})
 put(box([0,4,KH],[FRX[0]-4,595,860]),{color:'#c9d0ca',shine:.05})
 const doors=[];for(let k=0;k<3;k++){const a=k*532+3,b=a+526;if(k===1)for(const [u,v] of [[KH+3,350],[354,600],[604,857]])doors.push(roundBox([a,-16,u],[b,4,v],3,2));else doors.push(roundBox([a,-16,KH+3],[b,4,857],3,2))}
 put(merge(doors),{color:D1,shine:.12})
 const bars=[];for(const [x,z,v] of [[480,780,0],[800,320,1],[800,570,1],[800,825,1],[1120,780,0]])bars.push(v?tube([[x-70,-16,z],[x-70,-36,z],[x+70,-36,z],[x+70,-16,z]],4.5,8):tube([[x,-16,z+40],[x,-36,z+40],[x,-36,z-90],[x,-16,z-90]],4.5,8))
 put(merge(bars),{color:'#5b6163',shine:.6})
 put(roundBox([-14,-34,860],[FRX[0]-2,598,898],5,2),{color:'#6a5643',grain:[.002,.03,.1],shine:.2})
 put(roundBox([FRX[0]+4,-22,FGAP+4],[FRX[1]-4,590,1850],10,3),{color:'#d3d8da',shine:.4});put(merge([box([FRX[0]+4,-23.2,700],[FRX[1]-4,-21,706]),tube([[FRX[0]+50,-22,760],[FRX[0]+50,-50,760],[FRX[0]+50,-50,1250],[FRX[0]+50,-22,1250]],7,10),tube([[FRX[0]+50,-22,420],[FRX[0]+50,-50,420],[FRX[0]+50,-50,650],[FRX[0]+50,-22,650]],7,10)]),{color:'#7f878b',shine:.5})
 put(merge([[FRX[0]+40,30],[FRX[1]-40,30],[FRX[0]+40,540],[FRX[1]-40,540]].map(([x,y])=>cylinder([x,y,0],[x,y,FGAP+8],20,14))),{color:'#33383a'})
 // on the worktop
 put(merge([roundBox([120,120,898],[470,400,916],6,2)]),{color:'#c49a63',grain:[.003,.05,.1]});put(merge([cushion([240,260,950],[42,42,38],1,1,14),cushion([330,240,947],[39,39,36],1,1,14)]),{color:'#b5462f',shine:.3})
 put(merge([cylinder([1420,300,898],[1420,300,1080],62,28),cylinder([1420,300,1080],[1420,300,1094],50,28)]),{color:'#38484c',shine:.5});put(tube([[1360,300,1050],[1310,300,1030],[1310,300,950],[1362,300,930]],8,10),{color:'#38484c',shine:.4})
 put(merge([0,1].map(k=>{const p=[[34,0],[30,2]];const x=620+k*95,g=[];g.push(cylinder([x,330,898],[x,330,1000],33,24));return g[0]})),{color:'#cfe3e2',shine:.8})
 // the living room: a rug far off and the charging place
 put(roundBox([2560,-1130,0],[3000,-1120,3],1,1),{color:'#3b4245',cast:false});put(roundBox([2990,-1010,0],[3040,-790,120],10,3),{color:'#3f4a4d',shine:.2});put(roundBox([2740,-1010,0],[3000,-790,5],2,2),{color:'#596366',cast:false})
 const hideE=e=>e[0]>DOORX,wy=KICK+640
 put(box([x1,y0,-18],[DOORX+1300,1700,-1.5]),{color:'#8c7a64',cast:false});put(merge([box([DOORX,y0,0],[DOORX+100,DOORY[0],2300]),box([DOORX,DOORY[1],0],[DOORX+100,wy,2300]),box([DOORX,DOORY[0],2060],[DOORX+100,DOORY[1],2300])]),{color:'#e8e4da',cast:false,shine:0,hide:hideE})
 put(merge([box([DOORX-14,DOORY[0]-70,0],[DOORX,DOORY[0],2130]),box([DOORX-14,DOORY[1],0],[DOORX,DOORY[1]+70,2130]),box([DOORX-14,DOORY[0],2060],[DOORX,DOORY[1],2130])]),{color:'#f6f3ec',cast:false,hide:hideE})
 scene.centre=[1350,-900,300];scene.radius=2650;scene.sun=P3.norm([-.45,-.75,1]);scene.sky='#e6e3db'
}
function drawChair(){
 remove(groups.chair);if(!chair.on)return;const s=[],[cx,cy]=chair.c;chair.legs.forEach((l,k)=>s.push(box([l[0]-hurt/2,l[1]-hurt/2,0],[l[0]+hurt/2,l[1]+hurt/2,k<2?430:900])))
 for(const z of [560,690,820])s.push(box([chair.legs[2][0],chair.legs[2][1]-8,z],[chair.legs[3][0],chair.legs[3][1]+8,z+50]))
 groups.chair.push(put(merge(s),{color:'#7b5434',grain:[.2,.2,.006]}),put(roundBox([cx-212,cy-212,430],[cx+212,cy+212,456],10,3),{color:'#8b623d',grain:[.02,.003,.1]}))
}
const T={brush:[],pad:[],scoop:[],lamp:[]}
function tools(){
 const B=T.brush,x=BX,DARK='#2f3538'
 const tuft=[];for(let y=-HALF+4;y<=HALF-3;y+=7)for(const u of [-9,-3])tuft.push(tube([[x+u-2,y,-14],[x+u+1,y+R(-1.5,1.5),-LOW]],1.9,5))
 for(let k=0;k<9;k++)tuft.push(tube([[x-8,HALF-4+k,-16],[x-2+k,HALF+18+k*2,-22],[x+k,HALF+TUFT-9+k,-LOW+1]],1.1,5))
 B.push(put(merge([roundBox([x-13,-HALF,-15],[x+2,HALF,0],4,2),cylinder([x-6,18,2],[x-6,42,2],3.4,10),box([x-9,16,-2],[x-3,19,4]),box([x-9,41,-2],[x-3,44,4])]),{color:'#ff6a00',shine:.2}),put(merge(tuft),{color:'#5a5148',shine:0}))
 T.pad.push(put(merge([roundBox([x-34,-HALF,-20],[x,HALF,-10],3,2),cylinder([x-6,18,2],[x-6,42,2],3.4,10),box([x-9,16,-12],[x-3,19,4]),box([x-9,41,-12],[x-3,44,4])]),{color:'#2f8a8f',shine:.2}));T.pad.cloth=put(roundBox([x-36,-HALF-2,-LOW],[x+2,HALF+2,-19],5,3),{color:'#8fc6d6',grain:[.5,.5,.5],shine:0});T.pad.push(T.pad.cloth)
 // the holder on the body, with the lamp at both ends
 T.hold=put(merge([tube([[66,-30,12],[110,-34,20],[x-22,-60,10],[x-22,-60,-4]],3.4,8),tube([[66,30,12],[110,34,20],[x-22,60,10],[x-22,60,-4]],3.4,8),tube([[x-22,-122,-4],[x-22,122,-4]],3.6,8)]),{color:DARK,shine:.3})
 T.lamp.push(put(merge([roundBox([x-28,-134,-12],[x-12,-112,2],3,2),roundBox([x-28,112,-12],[x-12,134,2],3,2)]),{color:'#fff2c4',emit:.1,shine:.3}))
 T.beacon=put(cushion([-52,0,72],[13,13,12],1,1,12),{color:'#ffb02e',emit:.1,shine:.4});T.bpost=put(cylinder([-52,0,54],[-52,0,64],5,10),{color:DARK})
 // scoop: x from its mouth to its back, y across
 const w=SC.w/2,l=SC.l,P=[],I=[],quad=(a,b,c,d)=>{const o=P.length/3;P.push(...a,...b,...c,...d);I.push(o,o+1,o+2,o,o+2,o+3)};quad([0,-w,.6],[l,-w,3],[l,w,3],[0,w,.6]);quad([l,-w,3],[l+8,-w,SC.h],[l+8,w,SC.h],[l,w,3]);for(const s of [-1,1])quad([0,s*w,.6],[l,s*w,3],[l+8,s*w,SC.h],[20,s*w,SC.h*.7])
 T.scoop.push(put({p:P,i:I},{color:'#e4572e',shine:.25}),put(tube([[l+4,-26,18],[l+22,-22,24],[l+22,22,24],[l+4,26,18]],3.6,8),{color:DARK}))
 T.hook=put(merge([tube([[-66,-14,16],[-120,-14,20],[-139,-14,2]],3.2,8),tube([[-66,14,16],[-120,14,20],[-139,14,2]],3.2,8)]),{color:DARK,shine:.3})
 shardObj.o=put({p:[0,0,0,1,0,0,0,1,0],i:[0,1,2]},{color:'#a9d5cf',shine:1.6,emit:.12,dynamic:true})
 drop.obj=put(merge([{...tubeWall(33,31,108)},cylinder([0,0,0],[0,0,11],31,24)]),{color:'#b9dcd8',shine:1.2})
 if(live)figure.build()
}
function tubeWall(r,ri,h){const P=[],I=[],n=28;for(let k=0;k<=n;k++){const a=k/n*2*Math.PI;for(const [q,z] of [[r*.86,0],[r,h],[ri,h],[ri*.86,8]])P.push(Math.cos(a)*q,Math.sin(a)*q,z);if(k)for(let j=0;j<3;j++){const o=4*(k-1)+j;I.push(o,o+4,o+5,o,o+5,o+1)}}return {p:P,i:I}}
function drawShards(){
 state.moved=false;const P=[],I=[]
 for(const s of S){
  let x=s.x,y=s.y,z=s.z,tilt=0;if(s.where==='pad'||s.where==='foot'||s.where==='none')continue;if(s.where==='scoop'){x=gear.at[0]+s.sx;y=gear.at[1]+s.sy;z=s.h0}
  const c=Math.cos(s.a),q=Math.sin(s.a),o=P.length/3,n=s.p.length,fat=s.s<2?1.5:1;tilt=s.where==='fly'&&s.z>1?Math.sin(s.a*2)*.8:0
  for(const [u,v] of s.p)P.push(x+(u*c-v*q)*fat,y+(u*q+v*c)*fat,z+u*tilt);for(const [u,v] of s.p)P.push(x+(u*c-v*q)*.93*fat,y+(u*q+v*c)*.93*fat,z+s.h+u*tilt)
  for(let k=1;k<n-1;k++)I.push(o+n,o+n+k,o+n+k+1);for(let k=0;k<n;k++){const j=(k+1)%n;I.push(o+k,o+j,o+n+j,o+k,o+n+j,o+n+k)}
 }
 if(I.length)refresh(shardObj.o.mesh,{p:P,i:I});shardObj.o.visible=I.length>0
}
function showAll(){
 const base=P3.robotBase(),tip=sim.arm?at(frames(0,sim.q[0])[2],[70,0,5]):null,hang=[BX-6,30,2]
 for(const n of ['brush','pad']){let M;if(gear.lift===n&&tip)M=mul(base,move(tip[0]-hang[0],tip[1]-hang[1],tip[2]-hang[2]));else if(gear.tool===n)M=base;else M=mul(base,n==='pad'?move(-(BX-18)+22,0,60+LOW):move(-(BX-6)-22,0,60+LOW));for(const o of T[n])o.model=M}
 T.hold.model=T.bpost.model=T.beacon.model=T.hook.model=base;for(const o of T.lamp)o.model=base
 const blink=state.alarm&&Math.floor(performance.now()/260)%2===0;T.beacon.emit=blink?1.6:.05;for(const o of T.lamp)o.emit=state.lamp?1.3:.05
 const SM=gear.scoop==='on'?mul(base,move(-150-SC.l,0,-LOW)):move(gear.at[0],gear.at[1],0);for(const o of T.scoop)o.model=SM
 drop.obj.visible=!drop.done;const h=drop.done?0:(drop.h??898),k=drop.on?Math.min(1,drop.t/.55):0,fall=drop.on?Math.max(0,drop.t-.55):0,ya=drop.on?20+(drop.at[1]-20)*Math.min(1,k*.35+fall*1.6):60;drop.obj.model=mul(move(drop.at[0],ya,Math.max(40,h)),turnX(drop.on?k*50+fall*260:0))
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
const WORK={az:-98,el:29,dist:5200,at:[1250,-900,80]}
const VIEWS={Kitchen:{az:-80,el:27,dist:6400,at:[2080,-900,280],glide:true},'By the glass':{az:-72,el:24,dist:2100,at:[0,0,30],glass:true},'Under the fridge':{az:-104,el:4,dist:1500,at:[1820,-200,70]},'From above':{az:-90,el:87,dist:4600,at:[1150,-1050,0]},'Robot’s eye':{eye:true}}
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
room();tools();fresh(live?undefined:1)
Object.assign(view,{az:VIEWS.Kitchen.az,el:VIEWS.Kitchen.el,dist:VIEWS.Kitchen.dist,at:VIEWS.Kitchen.at.slice(),min:350,max:9000})
if(live){page();P3.start()}
return {leaveKitchen,comeBack,figure,personPose,state,drop,gear,chair,person,eye,fresh,job,halt,resume,estimate,known,HOOKQ,get S(){return S},step:(s,until)=>{for(let t=0;t<s;t+=TICK){if(app.job){if(app.job.next().done)app.job=null}P3.stepRobot(TICK);app.tick(TICK);if(until&&until())return true}return false}}
})()
if(typeof module!=='undefined'&&module)module.exports=GLASS
