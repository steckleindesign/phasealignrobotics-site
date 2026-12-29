'use strict'
// Cleaning up under the high chair: the dining corner, a small child who throws food, the food, the yoghurt, the tools and the routine.
// Loaded after play3d.js. x east, y north (the wall is at +y), z up; mm, seconds, grams. The child looks towards -y.
// The food is simulated: every bit is thrown, falls, bounces, rolls or slides, and is pushed by the brush. The yoghurt is a height field on a
// 5 mm grid. The robot goes through the same kinematics as the other pages: the gait places the feet, the arm is solved from where the tool must be.
const HIGHCHAIR=(()=>{
const {box,roundBox,tube,cylinder,ring,cushion,merge,view,scene,bot,app,TICK,mix,wrap}=P3
const live=!!gl,put=live?P3.put:(g,o={})=>({model:P3.ONE,visible:true,...o,paint(c){this.color=c}})
let seed=(Math.random()*2**31)|0
const rnd=()=>{seed=seed+0x6D2B79F5|0;let t=Math.imul(seed^seed>>>15,1|seed);t=t+Math.imul(t^t>>>7,61|t)^t;return ((t^t>>>14)>>>0)/4294967296}
const between=(a,b)=>a+(b-a)*rnd(),chance=p=>rnd()<p,pick=a=>a[Math.floor(rnd()*a.length)]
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
 api.show=v=>{for(const q of parts)q.obj.visible=v;for(const h of [...api.hands,...api.face])h.visible=v;api.eyes.visible=v&&!(api.P&&api.P.asleep);api.lids.visible=v&&!!(api.P&&api.P.asleep)}
 return api
}
return {make,lerp,solvePose,CAPS,UA,FA,HN,BI,skin,bone,blend}
})()
// ---- getting about: a map of how much room there is round every spot, and a search over place and heading with the robot's outline
const boxGap=(b,x,y)=>{const u=Math.max(b[0]-x,x-b[2]),v=Math.max(b[1]-y,y-b[3]);return u>0&&v>0?Math.hypot(u,v):Math.max(u,v)}
const HULL=(()=>{                                          // the robot's outline from above: legs stepping and sitting, body, drawer
 const pts=[[98,-40],[98,40],[-69,-76],[-69,76]];for(const h of [34,.3])legs.forEach((_,i)=>{for(const dx of h>1?[-12,0,12]:[0]){const n=home(i),q=place(i,[n[0]+dx,n[1],-h]);if(q)for(const b of boxes(i,q))for(const s of [-1,1])for(const t of [-1,1])for(const r of [-1,1])pts.push([0,1].map(k=>b.c[k]+s*b.e[0]*b.u[0][k]+t*b.e[1]*b.u[1][k]+r*b.e[2]*b.u[2][k]))}})
 pts.sort((a,b)=>a[0]-b[0]||a[1]-b[1]);const half=l=>{const o=[];for(const p of l){while(o.length>1&&(o[o.length-1][0]-o[o.length-2][0])*(p[1]-o[o.length-2][1])-(o[o.length-1][1]-o[o.length-2][1])*(p[0]-o[o.length-2][0])<=0)o.pop();o.push(p)}o.pop();return o}
 const h=[...half(pts),...half(pts.slice().reverse())],out=[];for(let x=-150;x<=180;x+=34)for(let y=-150;y<=150;y+=34)if(h.every((p,n)=>{const q=h[(n+1)%h.length];return (q[0]-p[0])*(y-p[1])-(q[1]-p[1])*(x-p[0])>0}))out.push([x,y]);h.forEach((p,n)=>{const q=h[(n+1)%h.length],m=Math.ceil(Math.hypot(q[0]-p[0],q[1]-p[1])/30);for(let k=0;k<m;k++)out.push([p[0]+(q[0]-p[0])*k/m,p[1]+(q[1]-p[1])*k/m])});return out
})()
/** area: [x0,y0,x1,y1]. still(): list of boxes [x0,y0,x1,y1] and circles [x,y,r] that do not move. people(): figures. extra(x,y): room to things that do. */
function makeNav({area:[X0,Y0,X1,Y1],still,people,keep=60,spots=()=>[],carried=()=>null}){
 const G=45,NX=Math.floor((X1-X0)/G)+1,NY=Math.floor((Y1-Y0)/G)+1,NA=16,g=22.5,nx=Math.ceil((X1-X0)/g)+1,ny=Math.ceil((Y1-Y0)/g)+1,fixed=new Float32Array(nx*ny),free=new Float32Array(nx*ny),N={moved:false}
 /** Call when furniture or people have moved. */
 N.build=()=>{
  const S=still(),B=S.filter(s=>s.length===4),C=S.filter(s=>s.length===3)
  for(let j=0;j<ny;j++)for(let i=0;i<nx;i++){const x=X0+i*g,y=Y0+j*g;let d=Math.min(x-X0,X1-x,y-Y0,Y1-y);for(const b of B)d=Math.min(d,boxGap(b,x,y)-14);for(const c of C)d=Math.min(d,Math.hypot(x-c[0],y-c[1])-c[2]-14);fixed[j*nx+i]=d}
  for(const P of people())for(const [a,b,ra,rb] of P.caps){   // only spots near a part of the body; heights up to where the robot's back is
   const R=Math.max(ra,rb),m=R+keep+150,i0=Math.max(0,Math.floor((Math.min(a[0],b[0])-m-X0)/g)),i1=Math.min(nx-1,Math.ceil((Math.max(a[0],b[0])+m-X0)/g)),j0=Math.max(0,Math.floor((Math.min(a[1],b[1])-m-Y0)/g)),j1=Math.min(ny-1,Math.ceil((Math.max(a[1],b[1])+m-Y0)/g)),dx=b[0]-a[0],dy=b[1]-a[1],dz=b[2]-a[2],ll=dx*dx+dy*dy+dz*dz||1
   for(let j=j0;j<=j1;j++)for(let i=i0;i<=i1;i++){const x=X0+i*g-a[0],y=Y0+j*g-a[1];let d=1e9;for(let z=15;z<=130;z+=38){const e=z-a[2];let t=(x*dx+y*dy+e*dz)/ll;t=t<0?0:t>1?1:t;d=Math.min(d,Math.hypot(x-dx*t,y-dy*t,e-dz*t)-ra-(rb-ra)*t)}const k=j*nx+i;if(d-keep<fixed[k])fixed[k]=d-keep}
  }
  N.survey()
 }
 N.survey=()=>{free.set(fixed);for(const [x,y,r] of spots()){const n=Math.ceil((r+130)/g),a=Math.round((x-X0)/g),b=Math.round((y-Y0)/g);for(let j=Math.max(0,b-n);j<=Math.min(ny-1,b+n);j++)for(let i=Math.max(0,a-n);i<=Math.min(nx-1,a+n);i++){const k=j*nx+i,d=Math.hypot(X0+i*g-x,Y0+j*g-y)-r;if(d<free[k])free[k]=d}}}
 const room=N.room=(x,y)=>{const u=(x-X0)/g,v=(y-Y0)/g;if(u<0||v<0||u>=nx-1||v>=ny-1)return -99;const i=Math.floor(u),j=Math.floor(v),a=u-i,b=v-j,F=free,k=j*nx+i;return (F[k]*(1-a)+F[k+1]*a)*(1-b)+(F[k+nx]*(1-a)+F[k+nx+1]*a)*b}
 // for the search: the outline at each heading as steps on the same map
 const turned_=Array.from({length:NA},(_,a)=>{const c=Math.cos(a*2*Math.PI/NA),s=Math.sin(a*2*Math.PI/NA),o=new Map();for(const [x,y] of [...HULL,...(carried()||[])]){const u=Math.round((c*x-s*y)/g),v=Math.round((s*x+c*y)/g);o.set(u+','+v,[u,v])}return [...o.values()]})
 const fitNode=n=>{const a=n%NA,k=(n-a)/NA,i=2*(k%NX),j=2*Math.floor(k/NX);for(const [u,v] of turned_[a]){const x=i+u,y=j+v;if(x<0||y<0||x>=nx||y>=ny||free[y*nx+x]<0)return false}return true}
 const fits=N.fits=(p,more=0)=>{if(room(p[0],p[1])<20)return false;const c=Math.cos(p[2]*D),s=Math.sin(p[2]*D),e=carried();for(const [x,y] of HULL)if(room(p[0]+c*x-s*y,p[1]+s*x+c*y)<more)return false;if(e)for(const [x,y] of e)if(room(p[0]+c*x-s*y,p[1]+s*x+c*y)<more-30)return false;return true}
 const nodeOf=(i,j,a)=>(j*NX+i)*NA+a,poseOf=n=>{const a=n%NA,k=(n-a)/NA;return [X0+k%NX*G,Y0+Math.floor(k/NX)*G,P3.wrap(a*360/NA)]}
 N.flood=function*(from){
  const M=NX*NY*NA,cost=new Float32Array(M).fill(1e9),prev=new Int32Array(M).fill(-1),ok=new Int8Array(M),fit=n=>{if(!ok[n])ok[n]=fitNode(n)?1:-1;return ok[n]>0}
  const i0=Math.round((from[0]-X0)/G),j0=Math.round((from[1]-Y0)/G),a0=Math.round(from[2]*NA/360);let s=-1,best=1e9
  for(let di=-4;di<=4;di++)for(let dj=-4;dj<=4;dj++)for(let da=-1;da<=1;da++){const i=i0+di,j=j0+dj;if(i<0||j<0||i>=NX||j>=NY)continue;const n=nodeOf(i,j,((a0+da)%NA+NA)%NA),q=poseOf(n),d=Math.hypot(q[0]-from[0],q[1]-from[1])+Math.abs(P3.wrap(q[2]-from[2]));if(d<best&&fit(n)){best=d;s=n}}
  if(s<0)return {cost,prev}
  const line=[[s]];cost[s]=0;let count=0
  for(let c=0;c<line.length;c++)if(line[c])for(const n of line[c]){
   if(cost[n]!==c)continue;if(++count%2500===0)yield
   const a=n%NA,k=(n-a)/NA,i=k%NX,j=(k-i)/NX,go=(m,w)=>{const t=c+Math.round(w);if(t<cost[m]&&fit(m)){cost[m]=t;prev[m]=n;(line[t]||(line[t]=[])).push(m)}}
   go(nodeOf(i,j,(a+1)%NA),24);go(nodeOf(i,j,(a+NA-1)%NA),24)
   for(let di=-1;di<=1;di++)for(let dj=-1;dj<=1;dj++){if(!di&&!dj||i+di<0||j+dj<0||i+di>=NX||j+dj>=NY)continue;const off=Math.abs(P3.wrap(Math.atan2(dj,di)/D-a*360/NA));go(nodeOf(i+di,j+dj,a),G*Math.hypot(di,dj)*(1+.6*off/180))}
  }
  return {cost,prev}
 }
 /** The reachable node nearest to a pose, close enough to step from it straight into the pose. */
 N.nodeBy=(F,p)=>{
  const i0=Math.round((p[0]-X0)/G),j0=Math.round((p[1]-Y0)/G),a0=Math.round(p[2]*NA/360);let best=null
  for(let di=-1;di<=1;di++)for(let dj=-1;dj<=1;dj++)for(let da=-1;da<=1;da++){const i=i0+di,j=j0+dj;if(i<0||j<0||i>=NX||j>=NY)continue;const n=nodeOf(i,j,((a0+da)%NA+NA)%NA);if(F.cost[n]>1e8)continue;const q=poseOf(n),c=F.cost[n]+2*Math.hypot(q[0]-p[0],q[1]-p[1])+2*Math.abs(P3.wrap(q[2]-p[2]));if(!best||c<best.c)best={n,c}}
  return best
 }
 N.wayTo=(F,n,last)=>{
  const all=[];for(let k=n;k>=0;k=F.prev[k])all.unshift(poseOf(k));if(last)all.push(last)
  const ok=(a,b)=>{const da=P3.wrap(b[2]-a[2]);if(Math.abs(da)>50)return false;const m=Math.ceil(Math.hypot(b[0]-a[0],b[1]-a[1])/16)+3;for(let k=0;k<=m;k++)for(const t of [k/m,Math.min(1,k/m*2)])if(!fits([a[0]+(b[0]-a[0])*k/m,a[1]+(b[1]-a[1])*k/m,a[2]+da*t],2))return false;return true}
  const out=[];let k=0;while(k<all.length-1){let j=Math.min(all.length-1,k+45);while(j>k+1&&!ok(all[k],all[j]))j--;out.push(all[j]);k=j}return out
 }
 N.along=function*(way,top=115){
  yield* standUp()
  for(let k=0;k<way.length;k++){const last=k===way.length-1;let n=0;while(!P3.drive(way[k],last?Math.min(75,top):top,last?4:12,last?1.5:7)){if(N.moved){sim.order=[0,0,0];while(!P3.still())yield;return false}if(++n>240*45)break;yield}}
  while(!P3.still())yield;return true
 }
 /** Walk to a pose. False if there is no way. */
 N.goTo=function*(p,top){for(let n=0;n<6;n++){N.moved=false;N.survey();const F=yield* N.flood(sim.pose),e=N.nodeBy(F,p);if(!e)return false;if(yield* N.along(N.wayTo(F,e.n,p),top))return true}return false}
 return N
}
/** A short walk into a pose. What counts as there grows slowly, so that it never dithers for the last millimetre. */
function* stepTo(p,top,close,angle){for(let n=0;!P3.drive(p,top,close*(1+n/1200),angle*(1+n/1200));n++)yield;while(!P3.still())yield}
function* sitDown(){set.height=.3;set.stance=20;sim.order=[0,0,0];while(Math.abs(sim.h-.3)>.05||!P3.still())yield;yield* P3.wait(.15)}
function* standUp(){if(set.height>5&&Math.abs(sim.h-34)<.1)return;set.height=34;set.stance=0;while(Math.abs(sim.h-34)>.05)yield;yield* P3.wait(.15)}
const sitting=()=>set.height<5
const hyp=Math.hypot,bell=()=>(rnd()+rnd()+rnd()+rnd()-2)*1.73,ringPts=(c,r,n)=>Array.from({length:n},(_,k)=>[c[0]+r*Math.cos(k/n*6.2832),c[1]+r*Math.sin(k/n*6.2832)])
const undo=m=>{const t=[m[12],m[13],m[14]],d=k=>-(m[k*4]*t[0]+m[k*4+1]*t[1]+m[k*4+2]*t[2]);return [m[0],m[4],m[8],0,m[1],m[5],m[9],0,m[2],m[6],m[10],0,d(0),d(1),d(2),1]}
// ================= the room =================
const AREA=[-1620,-1360,1560,880],TABLE={x0:330,x1:1450,y0:430,y1:870,z:740},BOARD=[-1330,610,-560,900],SEAT=[940,50],SEATH=450
const tableLegs=[[TABLE.x0+40,TABLE.y0+40],[TABLE.x1-40,TABLE.y0+40],[TABLE.x0+40,TABLE.y1-40],[TABLE.x1-40,TABLE.y1-40]],seatLegs=[[-185,-185],[185,-185],[185,185],[-185,185]].map(([x,y])=>[SEAT[0]+x,SEAT[1]+y])
// the high chair: four legs that lean inwards; TOPZ: height of the seat board, TRAYZ: of the food tray
const HC={foot:[255,245],top:[165,150],r:15,seat:535,tray:728,rest:330},chair={x:0,y:0,a:0,go:null,vx:0,vy:0,moving:false}
const legAt=(k,z)=>{const u=k&1?1:-1,v=k&2?1:-1,f=clamp(z/HC.seat,0,1),x=u*(HC.foot[0]+(HC.top[0]-HC.foot[0])*f),y=v*(HC.foot[1]+(HC.top[1]-HC.foot[1])*f);return toWorld([chair.x,chair.y,chair.a],[x,y])}
const chairLegs=z=>[0,1,2,3].map(k=>[...legAt(k,z),HC.r])
// ---- the tool mat by the sideboard, laid out round the place where the robot sits: [angle, distance] seen from its left shoulder
const HIP=[C.HX,C.HY],KS=[-870,238,90],KPRE=[-870,90,90],spot=(a,r)=>{const p=[HIP[0]+r*Math.cos(a*D),HIP[1]+r*Math.sin(a*D)];return {a,r,p,w:toWorld(KS,p)}}
const KIT={brush:spot(72,121),wiper:spot(37,121),used:spot(3,121),fresh:spot(-32,121)}
const kitItems=Object.values(KIT).map(s=>[...s.w,36])

// ================= the grown-up on the chair =================
const who=FIG.make({shirt:'#5f8f8b',trousers:'#46566b',socks:'#e8e4da',hair:'#4a3226',skin:'#d9a583',brow:'#4a3226'})
who.pose_=P=>{const {T,J}=FIG.solvePose(P);who.T=T;who.J=J;who.P=P;who.caps=FIG.CAPS(J);return who}
const SX0=SEAT[0]-10,SY0=SEAT[1],SIT_={at:[SX0,SY0,SEATH+92],up:[.12,0,.99],lat:[0,-1,0],upC:[-.05,0,1],latC:[0,-1,0],upH:[-.3,0,.95],latH:[0,-1,0],
 hands:[{to:[SX0-330,SY0-105,SEATH+168],pole:[.3,-1,-.6],dir:[-.8,.5,-.2],palm:[0,0,-1]},{to:[SX0-330,SY0+95,SEATH+168],pole:[.3,1,-.6],dir:[-.8,-.5,-.2],palm:[0,0,-1]}],
 feet:[{to:[SX0-440,SY0-95,52],pole:[-1,-.1,.4],dir:[-1,-.12,-.28]},{to:[SX0-455,SY0+90,52],pole:[-1,.1,.4],dir:[-1,.1,-.28]}]}
const copy=o=>JSON.parse(JSON.stringify(o))
let pose=copy(SIT_),poseFrom=null,poseTo=null,poseT=0,poseL=1,poseDirty=true
const posing=(to,s)=>{poseFrom=pose;poseTo=to;poseT=0;poseL=s},feetFixed=[who.pose_(pose)][0]
function moveBody(dt){if(!poseTo)return;poseT+=dt;const u=clamp(poseT/poseL,0,1);pose=FIG.lerp(poseFrom,poseTo,u*u*(3-2*u));who.pose_(pose);poseDirty=true;if(u>=1)poseTo=null}
const shoes=[0,1].flatMap(k=>{const a=who.J['ankle'+k],t=who.J['toe'+k];return [0,.35,.7,1].map(u=>[a[0]+(t[0]-a[0])*u,a[1]+(t[1]-a[1])*u,38-5*u])})

// ================= getting about =================
const PAN={x0:3,x1:132,y:46},PAN_HULL=[[132,-46],[132,-15],[132,15],[132,46]]
const nav=makeNav({area:AREA,keep:45,people:()=>[who],still:()=>[BOARD,...tableLegs.map(([x,y])=>[x-27,y-27,x+27,y+27]),...seatLegs.map(([x,y])=>[x-17,y-17,x+17,y+17]),...chairLegs(0),...chairLegs(120),...kitItems],
 spots:()=>nav.wade?[]:wet.spots,carried:()=>PAN_HULL})
const posts=()=>[...chairLegs(40),...tableLegs.map(p=>[...p,28]),...seatLegs.map(p=>[...p,17]),...shoes]
const solidGap=(P,x,y)=>{let d=Math.min(boxGap(BOARD,x,y),895-y);for(const p of P)d=Math.min(d,hyp(x-p[0],y-p[1])-p[2]);return d}

// ================= the food =================
// r: half its height, R: how wide it is for a push, len: long things; mu: sliding, roll: rolling, rest: bounce, g: grams, w: how much it matters. All assumed.
const KIND={
 pea:{r:4.2,R:4.2,mu:.35,roll:.05,rest:.35,g:.35,w:1,name:'pea'},pasta:{r:5,R:6,len:38,mu:.5,roll:.09,rest:.25,g:2,w:1.3,name:'piece of pasta'},crumb:{r:2,R:2.2,mu:.5,rest:.2,g:.02,w:.34,name:'crumb'},
 toast:{r:6,R:10,len:48,mu:.45,rest:.15,g:5,w:2.2,name:'toast crust',big:true},banana:{r:4.5,R:13,mu:.85,rest:.03,g:5,w:2.2,name:'slice of banana',big:true},
 spoon:{r:4,R:9,len:128,mu:.32,rest:.3,g:14,w:3,name:'spoon',big:true},mush:{r:.7,R:6,mu:3,rest:0,g:.35,w:1,name:'squashed pea'}}
let bits=[],bitsDirty=true
const dry=b=>b.where==='floor'&&!b.stuck&&b.k!=='mush'
function addBit(k,p,v){const q=KIND[k],s=k==='crumb'?.55+rnd()*.95:k==='pea'?.88+rnd()*.24:1,b={k,q,s,r:q.r*s,R:q.R*s,p:p.slice(),v:v.slice(),yaw:rnd()*360,tip:rnd()*360,w:(rnd()-.5)*1400,where:'air',awake:true,stuck:false,fail:0,leak:0,hue:rnd()};bits.push(b);bitsDirty=true;return b}
const ext=(b,ang)=>b.R+(b.q.len?(b.q.len/2-b.R)*Math.abs(Math.cos((b.yaw-ang)*D)):0)       // how far it sticks out in a direction
function kitHits(x,y){for(const p of kitItems)if(hyp(x-p[0],y-p[1])<p[2]+4)return p;return null}
let rolling=[]                                            // the round posts a bit can run into, refreshed every tick
function stepBit(b,dt){
 const p=b.p,v=b.v,q=b.q
 if(b.leak>0)b.leak-=dt
 if(b.where==='air'){
  v[2]-=9810*dt;if(b.k==='crumb'){const f=Math.exp(-dt*3.2);v[0]*=f;v[1]*=f;v[2]*=Math.exp(-dt*1.6)}
  for(let c=0;c<3;c++)p[c]+=v[c]*dt;b.yaw+=b.w*dt;b.tip+=b.w*1.7*dt
  // the seat, the footrest and the robot are in the way
  const l=toBody([chair.x,chair.y,chair.a],p)
  for(const [x0,y0,x1,y1,z] of [[-165,-150,165,150,HC.seat+20],[-150,-265,150,-150,HC.rest+8],[-190,-345,190,-100,HC.tray]])if(l[0]>x0&&l[0]<x1&&l[1]>y0&&l[1]<y1&&p[2]<z+b.r&&p[2]>z-40&&v[2]<0){
   p[2]=z+b.r;v[2]=Math.max(60,-v[2]*q.rest);const o=toWorld([0,0,chair.a],[l[0]*.6+(rnd()-.5)*200,l[1]-(y0+y1)/2+(z===HC.rest+8?-160:-60)]),k=260/(hyp(...o)||1);v[0]=v[0]*.5+o[0]*k;v[1]=v[1]*.5+o[1]*k}
  if(bot.visible){const u=toBody(bodyPose(),p),top=sim.h+58;if(Math.abs(u[0])<70&&Math.abs(u[1])<76&&p[2]<top+b.r&&p[2]>sim.h&&v[2]<0){
   if(Math.abs(u[0])<55&&Math.abs(u[1])<49&&b.k!=='spoon'){b.where='tray';b.rel=[u[0],u[1],46+b.r];b.lucky=true;st.lucky++;bitsDirty=true;return}
   p[2]=top+b.r;v[2]=-v[2]*q.rest+40;const o=toWorld([0,0,sim.pose[2]],u),k=220/(hyp(...o)||1);v[0]+=o[0]*k;v[1]+=o[1]*k}}
  collide(b,dt)
  if(p[2]<b.r&&v[2]<0){
   p[2]=b.r;const w=wet.at(p[0],p[1]);if(w>.4&&b.k!=='spoon'){b.where='floor';b.stuck=true;b.awake=false;v.fill(0);return}
   if(-v[2]*q.rest>90){v[2]*=-q.rest;v[0]=v[0]*.72+bell()*20;v[1]=v[1]*.72+bell()*20;b.w=(rnd()-.5)*900}else{v[2]=0;b.where='floor';v[0]*=.8;v[1]*=.8}
  }
  return
 }
 const s=hyp(v[0],v[1]);if(s>0){
  let mu=q.mu;if(q.roll){if(b.k==='pea')mu=q.roll;else{const a=Math.atan2(v[1],v[0]),c=Math.abs(Math.sin(a-b.yaw*D));mu=q.mu*(1-c)+q.roll*c}}
  if(b.inPan)mu=Math.min(mu,.25)
  const n=Math.max(0,s-mu*9810*dt);v[0]*=n/s;v[1]*=n/s;p[0]+=v[0]*dt;p[1]+=v[1]*dt;b.tip+=s*dt/b.r/D;if(n===0)b.quiet=0
 }else if((b.quiet=(b.quiet||0)+dt)>.1)b.awake=false
 collide(b,dt);if(!b.stuck&&b.k!=='spoon'&&s>0&&wet.at(p[0],p[1])>.5){b.stuck=true;v[0]=v[1]=0}
}
/** Furniture, feet of the chair, walls, and the robot when it sits. */
function collide(b,dt){
 const p=b.p,v=b.v,hit=(nx,ny,d,k=.3)=>{p[0]+=nx*d;p[1]+=ny*d;const vn=v[0]*nx+v[1]*ny;if(vn<0){v[0]-=(1+k)*vn*nx;v[1]-=(1+k)*vn*ny}}
 for(const c of rolling){const dx=p[0]-c[0],dy=p[1]-c[1],m=c[2]+b.R;if(dx*dx+dy*dy<m*m&&p[2]<c[3]){const d=hyp(dx,dy)||1;hit(dx/d,dy/d,m-d);if(c[4]&&chair.moving){v[0]+=chair.vx*.5;v[1]+=chair.vy*.5}}}
 if(p[1]>895-b.R)hit(0,-1,p[1]-895+b.R);if(p[0]<-1700)hit(1,0,-1700-p[0]);if(p[0]>1700)hit(-1,0,p[0]-1700)
 {const g=boxGap(BOARD,p[0],p[1]);if(g<b.R&&p[2]<700){const a=[p[1]-BOARD[1],BOARD[2]-p[0]];if(a[0]<a[1])hit(0,-1,a[0]+b.R);else hit(1,0,a[1]+b.R)}}
 if(p[2]<14){const k=kitHits(p[0],p[1]);if(k){const d=hyp(p[0]-k[0],p[1]-k[1])||1;hit((p[0]-k[0])/d,(p[1]-k[1])/d,k[2]+4-d)}}
 b.inPan=false
 if(seated.on&&b.where==='floor'){
  const u=toBody(seated.p,p),R=Math.min(b.R,6),out=(x,y)=>{const w=toWorld(seated.p,[x,y]);p[0]=w[0];p[1]=w[1]}
  if(u[0]>PAN.x0-20&&u[0]<PAN.x1&&Math.abs(u[1])<PAN.y){b.inPan=u[0]<PAN.x1-2;if(Math.abs(u[1])>PAN.y-1-R)out(u[0],Math.sign(u[1])*(PAN.y-1-R));if(u[0]<PAN.x0+R){out(PAN.x0+R,u[1]);v[0]*=.2;v[1]*=.2}}
  else if(u[0]>67&&u[0]<PAN.x1&&Math.abs(u[1])<PAN.y+1+R)out(u[0],Math.sign(u[1])*(PAN.y+1+R))
  else if(u[0]>-69&&u[0]<67+R&&Math.abs(u[1])<76+R)out(...(67+R-u[0]<76+R-Math.abs(u[1])?[67+R,u[1]]:[u[0],Math.sign(u[1]||1)*(76+R)]))
 }
}
const seated={on:false,p:[0,0,0]}
/** The robot sat down here: what lies under its body or under the scoop is stuck there until it gets up. */
function seatHere(on){
 if(on){seated.on=true;seated.p=bodyPose();for(const b of bits)if(b.where==='floor'){const u=toBody(seated.p,b.p);if(u[0]>-69&&u[0]<67&&Math.abs(u[1])<76||u[0]>=67&&u[0]<PAN.x1&&Math.abs(u[1])<PAN.y){b.where='under';b.awake=false;st.satOn++;if(b.k==='pea'&&!b.stuck)squash(b)}}}
 else{seated.on=false;for(const b of bits){if(b.where==='under'){b.where='floor'}else if(b.inPan&&b.where==='floor'){const u=toBody(seated.p,b.p);b.where='pan';b.rel=[u[0],u[1],b.r+1.2];b.ry=b.yaw-seated.p[2];b.inPan=false;b.awake=false}}}
 bitsDirty=true
}
function squash(b){b.k='mush';b.q=KIND.mush;b.r=.7;b.R=6;b.s=1;b.awake=false;b.v=[0,0,0];b.p[2]=.7;st.squashed++;bitsDirty=true}
/** The brush: bits in front of it are carried along, some slip off its ends, a crumb now and then gets through the bristles. */
const head={on:false,x:0,y:0,z:99,a:0,vx:0,vy:0}
const BW=32,BT=6
function brushPush(dt){
 if(!head.on||head.z>9)return
 const a=head.a*D,nx=Math.cos(a),ny=Math.sin(a),sp=hyp(head.vx,head.vy)
 for(const b of bits){
  if(b.where!=='floor'||b.stuck||b.k==='mush'||b.leak>0||head.z>b.r*1.7)continue
  const dx=b.p[0]-head.x,dy=b.p[1]-head.y;if(dx*dx+dy*dy>7000)continue
  const n=dx*nx+dy*ny,t=-dx*ny+dy*nx,en=ext(b,head.a),et=ext(b,head.a+90);if(Math.abs(n)>BT+en||Math.abs(t)>BW+et*.6)continue
  if(b.k==='crumb'&&sp>40&&rnd()<sp*dt*.0011){b.leak=.35;continue}
  const s=n<0?-1:1,m=BT+en-Math.abs(n),vn=head.vx*nx+head.vy*ny,vt=-head.vx*ny+head.vy*nx
  b.p[0]+=nx*s*m;b.p[1]+=ny*s*m;let bn=b.v[0]*nx+b.v[1]*ny,bt=-b.v[0]*ny+b.v[1]*nx;if(s*(vn-bn)>0)bn=vn;const g=1-Math.exp(-dt*9);bt+=(vt-bt)*g
  b.v[0]=nx*bn-ny*bt;b.v[1]=ny*bn+nx*bt;b.awake=true;b.quiet=0
  if(b.q.len){let e=wrap(2*(head.a+90-b.yaw))/2;b.yaw+=e*(1-Math.exp(-dt*sp*.05))}
 }
}
/** Bits do not lie inside each other (crumbs excepted). */
function apart(){const l=bits.filter(b=>b.where==='floor'&&b.k!=='crumb'&&b.k!=='mush'&&!b.stuck);for(let i=0;i<l.length;i++)for(let j=i+1;j<l.length;j++){const a=l[i],b=l[j];if(!a.awake&&!b.awake)continue;const dx=b.p[0]-a.p[0],dy=b.p[1]-a.p[1],m=(a.R+b.R)*.95,d2=dx*dx+dy*dy;if(d2>m*m||d2<1e-6)continue;const d=Math.sqrt(d2),k=(m-d)/2/d*.5;a.p[0]-=dx*k;a.p[1]-=dy*k;b.p[0]+=dx*k;b.p[1]+=dy*k;a.awake=b.awake=true;a.quiet=b.quiet=0}}

// ================= the yoghurt: a height field =================
const GX0=-1300,GY0=-1200,CELL=5,NI=520,NJ=400,wetH=new Float32Array(NI*NJ)
const wet={spots:[],ml:0,area:0,dirty:true,thrown:0,at:(x,y)=>{const i=Math.floor((x-GX0)/CELL),j=Math.floor((y-GY0)/CELL);return i<0||j<0||i>=NI||j>=NJ?0:wetH[j*NI+i]}}
const SEEN=.012                                           // mm: a thinner trace than this counts as clean
/** A blob of so many ml lands at (x,y), coming from direction (dx,dy): a puddle with fingers and a few drops ahead of it. */
function splat(x,y,dx,dy,ml){
 const s=hyp(dx,dy)||1,ux=dx/s,uy=dy/s,run=clamp(s/900,0,.7),put_=(cx,cy,vol,wild)=>{
  const h0=wild?2.6:1.5,R=Math.sqrt(vol*1000/Math.PI/h0/.62),f=Array.from({length:6},(_,k)=>[(rnd()*.5+.1)/(1+k*.55)*wild,rnd()*6.28]),cells=[];let sum=0
  const r=Math.ceil(R*2.3/CELL),i0=Math.round((cx-GX0)/CELL),j0=Math.round((cy-GY0)/CELL)
  for(let j=-r;j<=r;j++)for(let i=-r;i<=r;i++){const a=(i0+i)*CELL+GX0+2.5-cx,b=(j0+j)*CELL+GY0+2.5-cy;if(i0+i<0||j0+j<0||i0+i>=NI||j0+j>=NJ)continue
   let u=a*ux+b*uy,v=-a*uy+b*ux;u=u>0?u/(1+run):u*(1+run*.5);v*=1+run*.25;const t=Math.atan2(v,u);let R1=R;f.forEach(([m,p],k)=>{R1*=1+m*.42*Math.cos((k+2)*t+p)});const q=hyp(u,v)/R1;if(q<1){const h=Math.pow(1-q*q,.42);cells.push([(j0+j)*NI+i0+i,h]);sum+=h}}
  for(const [k,h] of cells)wetH[k]+=h/sum*vol*1000/(CELL*CELL)}
 const n=4+Math.floor(rnd()*6);let left=ml;for(let k=0;k<n;k++){const v=ml*(.004+rnd()*.022),d=Math.sqrt(ml)*(17+rnd()*30),a=bell()*.6;left-=v;put_(x+(ux*Math.cos(a)-uy*Math.sin(a))*d,y+(uy*Math.cos(a)+ux*Math.sin(a))*d,v,0)}
 put_(x,y,left,1);wet.thrown+=ml;wet.dirty=true;for(const b of bits)if(b.where==='floor'&&b.k!=='spoon'&&wet.at(b.p[0],b.p[1])>.5)b.stuck=true;survey()
}
/** Where it is wet: patches of 20 mm, as circles, the amount left, and the number of separate places. */
function survey(){
 const S=4,ni=NI/S,nj=NJ/S,on=new Uint8Array(ni*nj);let sum=0,area=0;wet.cells=[]
 for(let j=0;j<nj;j++)for(let i=0;i<ni;i++){let m=0,v=0,n=0;for(let b=0;b<S;b++)for(let a=0;a<S;a++){const h=wetH[(j*S+b)*NI+i*S+a];v+=h;if(h>SEEN){n++;if(h>m)m=h}}sum+=v;area+=n;if(n>0){on[j*ni+i]=1;wet.cells.push([GX0+(i+.5)*20,GY0+(j+.5)*20,n,v,m])}}
 wet.ml=sum*CELL*CELL/1000;wet.area=area*CELL*CELL/100;wet.spots=wet.cells.filter(c=>c[4]>.05).map(c=>[c[0],c[1],13]);for(const b of bits)if(b.where==='floor'&&b.k==='mush')wet.spots.push([b.p[0],b.p[1],5])
 let n=0;for(let k=0;k<on.length;k++)if(on[k]===1){n++;const l=[k];on[k]=2;while(l.length){const q=l.pop(),i=q%ni,j=(q-i)/ni;for(let b=-2;b<=2;b++)for(let a=-2;a<=2;a++){const x=i+a,y=j+b;if(x>=0&&y>=0&&x<ni&&y<nj&&on[y*ni+x]===1){on[y*ni+x]=2;l.push(y*ni+x)}}}}
 wet.places=n+bits.filter(b=>b.where==='floor'&&b.k==='mush').length
}
const PADW=31,PADR=22,PADCAP=11                           // half sizes of the pad, mm; ml it holds. Assumed.
const pads={on:{ml:0,bits:0},fresh:2,used:[],n:1}
function padWipe(dt){
 if(!head.on||tool.claw!=='wiper'||!pads.on||head.z>3.2)return
 const a=head.a*D,c=Math.cos(a),s=Math.sin(a),r=Math.ceil(40/CELL),i0=Math.floor((head.x-GX0)/CELL),j0=Math.floor((head.y-GY0)/CELL),P=pads.on,f=P.ml/PADCAP,film=.0035+.035*f*f,k=1-Math.exp(-dt*10*(1-f*.6));let got=0
 for(let j=-r;j<=r;j++)for(let i=-r;i<=r;i++){const I=i0+i,J=j0+j;if(I<0||J<0||I>=NI||J>=NJ)continue;const x=GX0+(I+.5)*CELL-head.x,y=GY0+(J+.5)*CELL-head.y,u=c*x+s*y,v=-s*x+c*y;if(Math.abs(u)>PADR||Math.abs(v)>PADW)continue
  const q=J*NI+I,h=wetH[q];if(h>film&&P.ml<PADCAP){const g=(h-film)*k;wetH[q]-=g;got+=g}else if(h>SEEN*.3&&h<film)wetH[q]+=(film-h)*k*.3,got-=(film-h)*k*.3}
 if(got){P.ml+=got*CELL*CELL/1000;wet.dirty=true}
 for(const b of bits)if(b.where==='floor'&&(b.stuck||b.k==='mush'||b.k==='crumb')){const x=b.p[0]-head.x,y=b.p[1]-head.y;if(Math.abs(c*x+s*y)<PADR&&Math.abs(-s*x+c*y)<PADW&&rnd()<dt*7){b.where='pad';P.bits++;bitsDirty=true}}
}

// ================= the child =================
// Local frame: origin in the middle of the seat board, looking to -y. The arms are two bones each, solved from where the hand is.
const kid={hands:[[95,-205,205],[-95,-205,205]],to:null,throw_:null,queue:[],t:0,nod:0,turn:0,rest:[[92,-195,212],[-92,-195,212]]},SH0=[70,-4,205],KU=92,KF=88
const chairWorld=(x,y,z)=>[...toWorld([chair.x,chair.y,chair.a],[x,y]),z]
/** What one throw consists of. a: direction (0 = straight ahead, + = to its left, our right). */
function plan_(kind){
 const a=clamp(bell()*48,-125,125),far=.25+rnd()*rnd()*1.35,side=a>0?0:1;return {kind,a,far,side}
}
/** Lets go of a handful. The hand is just outside the edge of the food tray. */
function release(T){
 const a=(T.a-90)*D,dir=[Math.cos(a),Math.sin(a)],e=Math.min(200/Math.max(.05,Math.abs(dir[0])),dir[1]<0?130/Math.max(.05,-dir[1]):60/Math.max(.05,dir[1])),x0=dir[0]*e,y0=-220+dir[1]*e
 const go=(k,n,sp,sv,up=0)=>{for(let i=0;i<n;i++){const j=toWorld([0,0,chair.a],[dir[0]*1000*T.far*(1+bell()*sv)+bell()*sp,dir[1]*1000*T.far*(1+bell()*sv)+bell()*sp]);addBit(k,chairWorld(x0+bell()*13,y0+bell()*13,HC.tray+45+rnd()*35),[j[0],j[1],up+150+rnd()*320])}}
 st.throws++
 if(T.kind==='peas')go('pea',6+Math.floor(rnd()*7),120,.22);if(T.kind==='pasta')go('pasta',3+Math.floor(rnd()*4),110,.2);if(T.kind==='crumbs')go('crumb',26+Math.floor(rnd()*26),170,.35)
 if(T.kind==='toast'){go('toast',1+(rnd()<.35?1:0),60,.1);go('crumb',7+Math.floor(rnd()*9),130,.3)}if(T.kind==='banana')go('banana',1+Math.floor(rnd()*2.4),70,.2)
 if(T.kind==='yoghurt'||T.kind==='spoon'){const n=T.kind==='spoon'?1:1+(rnd()<.35?1:0);for(let i=0;i<n;i++){const v=toWorld([0,0,chair.a],[dir[0]*1000*T.far*(1+bell()*.2)+bell()*90,dir[1]*1000*T.far*(1+bell()*.2)+bell()*90]);blobs.push({p:chairWorld(x0,y0,HC.tray+60),v:[v[0],v[1],200+rnd()*200],ml:3+rnd()*4.5})}
  if(T.kind==='spoon'&&!bits.some(b=>b.k==='spoon'&&b.where!=='table'))go('spoon',1,30,.05,60)}
}
const blobs=[]
function stepBlobs(dt){for(let k=blobs.length-1;k>=0;k--){const b=blobs[k];b.v[2]-=9810*dt;for(let c=0;c<3;c++)b.p[c]+=b.v[c]*dt;if(b.p[2]<2){splat(b.p[0],b.p[1],b.v[0],b.v[1],b.ml);blobs.splice(k,1);nav.moved=true}}}
const FOOD=['peas','pasta','crumbs','toast','banana','yoghurt','spoon']
function kidStep(dt){
 kid.t+=dt;const T=kid.throw_
 if(T){T.t+=dt;const s=T.side?-1:1,a=(T.a-90)*D,h=kid.hands[T.side],aim=T.t<.45?[s*40,-215,205]:T.t<.85?[s*(120-Math.sin(a)*0),-70,330]:T.t<1.05?[s*70+Math.cos(a)*150,-150+Math.sin(a)*120,255]:kid.rest[T.side],k=1-Math.exp(-dt*(T.t<.85?9:22));for(let c=0;c<3;c++)h[c]+=(aim[c]-h[c])*k
  if(T.t>1&&!T.done){T.done=true;release(T);st.freshFood=true}if(T.t>1.9)kid.throw_=null}
 else{for(const k of [0,1])for(let c=0;c<3;c++)kid.hands[k][c]+=(kid.rest[k][c]+(c===2?7*Math.sin(kid.t*(1.7+k*.5)+k*2):6*Math.sin(kid.t*.9+k+c))-kid.hands[k][c])*(1-Math.exp(-dt*5));if(kid.queue.length)kid.throw_={...plan_(kid.queue.shift()),t:0,done:false}}
 const b=toBody([chair.x,chair.y,chair.a],sim.pose),w=clamp(Math.atan2(b[0],-b[1])/D,-55,55);kid.turn+=((T?clamp(T.a,-50,50):w)-kid.turn)*(1-Math.exp(-dt*1.6))
}

// ================= the tools =================
// Both have a handle that the left claw grips along its length, a neck, and a head 5 cm lower: P is the middle of the head's underside in the frame of the shin.
const P_=[78,0,-50],HOLD=10,TURNED=60                       // the brush head is turned 60 degrees, so that it is square to the scoop when it gets there
const tool={cradle:null,claw:null,at:{brush:null,wiper:null}},CRADLE=[20,112,-72,HOLD],OPENED=[20,112,-72,30],LIFTED=[20,103,-63,HOLD]
/** Joint angles that put the tool's head at a point of the robot's frame, z above the floor. */
function toolQ(x,y,z,claw=HOLD,back_=0){
 const dx=x-HIP[0],dy=y-HIP[1],r=hyp(dx,dy)||1,k=(r-back_)/r;let best=null
 for(const bend of [-1,1]){const q=solve(0,[HIP[0]+dx*k,HIP[1]+dy*k,z-sim.h],P_,bend,claw);if(!q||!allowed(0,q))continue;const p=q[1]-q[2];if(p<-90||p>38)continue;if(!best||Math.abs(p+20)<Math.abs(best[1]-best[2]+20))best=q}
 return best
}
const shinNow=i=>mul(P3.robotBase(),frames(i,sim.q[i])[2])
let headWas=null
function headStep(dt){
 if(!tool.claw){head.on=false;headWas=null;return}
 const m=shinNow(0),p=at(m,P_),az=Math.atan2(m[1],m[0])/D;head.vx=headWas?(p[0]-headWas[0])/dt:0;head.vy=headWas?(p[1]-headWas[1])/dt:0;headWas=p;head.on=true
 head.x=p[0];head.y=p[1];head.z=p[2];head.a=tool.claw==='brush'?az+TURNED:az
}
/** Move the tool's head along points [x, y, z] of the robot's frame. False if one of them is out of reach. */
function pathQ(pts,step=7){const out=[];for(let k=0;k<pts.length-1;k++){const a=pts[k],b=pts[k+1],n=Math.max(1,Math.ceil(hyp(b[0]-a[0],b[1]-a[1],b[2]-a[2])/step));for(let j=k?1:0;j<=n;j++){const p=mix(a,b,j/n),q=toolQ(...p);if(!q)return null;out.push([q,p])}}return out}
function* glide(way,speed){                                // speed: mm/s, or a function of how far along (0..1)
 let a=sim.arm.q.slice(),pa=null
 for(let k=0;k<way.length;k++){const [q,p]=way[k],v=typeof speed==='function'?speed(k/way.length):speed,T=Math.max(TICK,(pa?hyp(p[0]-pa[0],p[1]-pa[1],p[2]-pa[2]):8)/v,...[0,1,2].map(j=>Math.abs(q[j]-a[j])/480));for(let t=TICK;t<T;t+=TICK){sim.arm={...sim.arm,q:mix(a,q,t/T)};yield}sim.arm={...sim.arm,q:q.slice()};yield;a=q;pa=p}
}
const around=(a,b,z)=>{const A=[Math.atan2(a[1]-HIP[1],a[0]-HIP[0]),hyp(a[0]-HIP[0],a[1]-HIP[1])],B=[Math.atan2(b[1]-HIP[1],b[0]-HIP[0]),hyp(b[0]-HIP[0],b[1]-HIP[1])],n=5;return Array.from({length:n+1},(_,k)=>{const u=k/n,r=A[1]+(B[1]-A[1])*u,t=A[0]+(B[0]-A[0])*u;return [HIP[0]+r*Math.cos(t),HIP[1]+r*Math.sin(t),z]})}
/** The nearest place to a point from which the head can hover at height z. */
function hover_(p,z){let best=null;for(let r=0;r<=60;r+=6)for(let a=0;a<360;a+=(r?30:360)){const q=[p[0]+r*Math.cos(a*D),p[1]+r*Math.sin(a*D),z];if(toolQ(...q))return q}return best}
/** The left arm is free while the robot sits; the other three legs and the belly hold it. */
function* takeArm(i){sim.arm={leg:i,q:sim.q[i].slice(),from:sim.q[i].slice()};yield}
const clear_=(i,a,b)=>{const n=Math.ceil(Math.max(...a.map((v,k)=>Math.abs(b[k]-v)))/3)||1;for(let k=0;k<=n;k++)if(!allowed(i,mix(a,b,k/n)))return false;return true}
/** Arm poses to pass through from a to b without parts of the robot touching: the engine's own list first, then a small search. */
function wayFor(i,a,b){
 const w=P3.armPath(i,a,b);if(w)return w
 const V=[a,b];for(const h of [a[0],b[0],20,45])for(const [k,n] of [[60,0],[80,-20],[100,-60],[30,40],[60,40],[0,60],[-10,60],[0,30]])if(allowed(i,[h,k,n,a[3]]))V.push([h,k,n,a[3]])
 const from=V.map(()=>-1),line=[0];from[0]=0;for(let n=0;n<line.length;n++){const u=line[n];if(u===1)break;for(let v=1;v<V.length;v++)if(from[v]<0&&clear_(i,V[u],V[v])){from[v]=u;line.push(v)}}
 if(from[1]<0){st.forced++;st.log.push(['arm',st.what,i,a.map(Math.round),b.map(Math.round)]);return [b]}const o=[];for(let v=1;v!==0;v=from[v])o.unshift(V[v]);return o
}
function* via(q,rate=190){for(const s of wayFor(sim.arm.leg,sim.arm.q,q))yield* P3.arm(s,rate)}
function* plant(){if(!sim.arm)return;yield* via(sim.arm.from,150);sim.arm=null;yield* P3.lean(null)}
function* fromCradle(){yield* takeArm(0);yield* via(OPENED);yield* P3.arm(CRADLE,120);tool.claw=tool.cradle;tool.cradle=null;yield* P3.arm(LIFTED,120)}
function* toCradle(){yield* via(LIFTED);yield* P3.arm(CRADLE,120);tool.cradle=tool.claw;tool.claw=null;yield* P3.arm(OPENED,120);yield* legBack()}
function* legBack(){if(!sim.arm)return;yield* via(sim.arm.from);sim.arm=null}
function* sitDown_(){yield* sitDown();seatHere(true)}
function* getUp(){if(seated.on)seatHere(false);yield* standUp()}

// ================= what the robot knows and plans =================
const st={spent:{},busy:false,what:'Waiting',said:'',stage:-1,time:0,throws:0,satOn:0,squashed:0,lucky:0,wetSteps:0,sits:0,strokes:0,picks:0,misses:0,handed:0,swaps:0,padsUsed:0,forced:0,joints:0,hits:{},log:[],freshFood:false,n:0,left:[],ended:false,resume:false}
const say=t=>{st.said=t;const e=$('#task');if(e)e.textContent=t}
const STEPS=['Pick up the big bits with a claw, into the cup on its tray','Hand a dropped spoon to the grown-up','Fetch the brush, sit down, sweep the rest into the scoop','Swap the brush for the damp pad','Wipe up the yoghurt, with a clean pad when one is full','Put the tools back and say what is left']
const phase=n=>{st.stage=n;if(!live)return;document.querySelectorAll('#steps li').forEach((li,k)=>{li.className=k===n?'now':''})}
// the floor in front of the sitting robot that the brush can reach, in 6 mm squares: worked out once
const ZX=96,ZY=-44,ZN=20,ZM=30,zone=new Uint8Array(ZN*ZM)
{const h=sim.h;sim.h=.3;for(let i=0;i<ZN;i++)for(let j=0;j<ZM;j++)zone[i*ZM+j]=toolQ(ZX+(i+.5)*6,ZY+(j+.5)*6,1)?1:0;sim.h=h}
const inZone=(x,y)=>{const i=Math.floor((x-ZX)/6),j=Math.floor((y-ZY)/6);return i>=0&&j>=0&&i<ZN&&j<ZM&&zone[i*ZM+j]===1}
const END=[107,3],HEADS=16
const near_=(P,p,r)=>P.filter(c=>hyp(c[0]-p[0],c[1]-p[1])<r+c[2])
/** Is the way from the shoulder to a point (robot's frame, sitting at p) free, and the head of the tool there too? */
function armFree(p,P,x,y,m=9){
 const h=toWorld(p,HIP),e=toWorld(p,[x,y]);for(const c of P){const dx=e[0]-h[0],dy=e[1]-h[1],l=dx*dx+dy*dy,t=clamp(((c[0]-h[0])*dx+(c[1]-h[1])*dy)/l,0,1);if(hyp(h[0]+dx*t-c[0],h[1]+dy*t-c[1])<c[2]+15)return false;if(hyp(e[0]-c[0],e[1]-c[1])<c[2]+BW+m-4)return false}
 return e[1]<895-BW-6&&boxGap(BOARD,...e)>BW
}
/** The best place to sit and sweep: many bits within reach, few under the body, not far to walk. */
function* chooseSit(F,least=.6){
 const B=bits.filter(b=>dry(b)&&b.fail<3&&b.k!=='spoon');if(!B.length)return null
 const P=posts(),tryAt=B.length>46?B.filter((_,k)=>k%Math.ceil(B.length/46)===0||B[k].k!=='crumb'):B,seats=[];let n=0
 for(const b of tryAt)for(let h=0;h<HEADS;h++)for(const [x,y] of [[150,25],[172,60]]){
  if(++n%160===0)yield
  const a=h*360/HEADS+(rnd()-.5)*10,o=toWorld([0,0,a],[x,y]),p=[b.p[0]-o[0],b.p[1]-o[1],a];if(!nav.fits(p,3))continue
  let v=0,u=0;for(const c of B){const q=toBody(p,c.p);if(q[0]>-75&&q[0]<PAN.x1+2&&Math.abs(q[1])<(q[0]<67?80:PAN.y+2))u+=c.q.w*(c.k==='pea'?1.6:.7);else if(inZone(q[0],q[1]))v+=c.q.w}
  if(v<least||v<u*1.5)continue;const e=nav.nodeBy(F,p);if(!e)continue;seats.push([(v-u)/(17+e.c/75+Math.min(v,6)*1.6),p,v,e])
 }
 seats.sort((a,b)=>b[0]-a[0])
 for(const s of seats.slice(0,40)){if(++n%4===0)yield;const k=sweepsAt(s[1],P);if(k&&k.v>=Math.min(least,.6))return {p:s[1],e:s[3],v:s[2]}}
 return null
}
const SWEEPS=(()=>{const l=[];for(const x of [201,190,176,160,146])for(const y of [120,100,82,64,46,28,10,-8,-24])for(const w of [0,1]){
 const via_=w?[[Math.min(x,172),18]]:[];if(w&&y<50)continue;const pts=[[x,y,1],...via_.map(v=>[...v,1]),[...END,1]];l.push(pts)}return l})()
let sweepWays=null
/** Every sweep the arm can make, solved once: they are the same wherever the robot sits. */
function solveSweeps(){if(sweepWays)return;const h=sim.h;sim.h=.3;sweepWays=[];for(const pts of SWEEPS){const w=pathQ(pts);if(w)sweepWays.push({pts,w})}sim.h=h}
/** The sweep that takes the most along, from a seat at p. */
function sweepsAt(p,P){
 solveSweeps();const near=near_(P,p,330),B=bits.filter(b=>dry(b)&&b.k!=='spoon').map(b=>[toBody(p,b.p),b]).filter(([q])=>q[0]>PAN.x1-24&&q[0]<230&&q[1]>-70&&q[1]<150);let best=null
 for(const s of sweepWays){
  let v=0;for(const [q,b] of B){if(b.inPan||q[0]<PAN.x1&&Math.abs(q[1])<PAN.y)continue;let d=1e9;for(let k=0;k<s.pts.length-1;k++){const a=s.pts[k],c=s.pts[k+1],dx=c[0]-a[0],dy=c[1]-a[1],t=clamp(((q[0]-a[0])*dx+(q[1]-a[1])*dy)/(dx*dx+dy*dy),0,1),e=hyp(a[0]+dx*t-q[0],a[1]+dy*t-q[1]);if(t===0&&k===0&&(q[0]-a[0])*dx+(q[1]-a[1])*dy<-250)continue;d=Math.min(d,e)}if(d<24)v+=b.q.w*(b.fail?0.5:1)}
  if(v<.3)continue;v-=s.w.length*.004;if(best&&v<=best.v)continue
  if(near.length||p[1]>500||p[0]<-300){let ok=true;for(let k=0;k<s.w.length&&ok;k+=2)ok=armFree(p,near,s.w[k][1][0],s.w[k][1][1]);if(!ok)continue}
  best={v,s}
 }
 return best
}
/** Sweeps from the seat until nothing worth a sweep is left within reach. */
function* sweepHere(){
 const P=posts(),p=seated.p;yield* fromCradle();let done=0,poor=0
 for(let n=0;n<11;n++){
  const k=sweepsAt(p,P);if(!k||k.v<(n<2?.3:.6))break
  const up=k.s.w.map(([q,o])=>o).slice().reverse(),e=hover_([112,-4],26);if(!e)break
  // out over the floor along the same line, high enough to clear the bits, then down and in
  const out=[];for(let i=0;i<up.length;i+=3){const o=hover_(up[i],27);if(o&&(!out.length||hyp(o[0]-out[out.length-1][0],o[1]-out[out.length-1][1])>9))out.push(o)}
  const w0=pathQ([out[0],...out.slice(1)],14)||out.map(o=>[toolQ(...o),o]);if(n===0)yield* via(w0[0][0]);yield* glide(w0,330)
  yield* via(k.s.w[0][0],240);const before=bits.filter(b=>b.inPan).length
  yield* glide(k.s.w,u=>u<.72?165:165+(u-.72)*900);yield* P3.wait(.12)
  for(const b of bits)if(dry(b)&&!b.inPan){const q=toBody(p,b.p);let d=1e9;for(const [,o] of k.s.w)d=Math.min(d,hyp(o[0]-q[0],o[1]-q[1]));if(d<22)b.fail+=.5}
  st.strokes++;done+=bits.filter(b=>b.inPan).length-before;if(bits.filter(b=>b.inPan).length===before&&++poor>2)break
  const h=hover_([sim.arm&&END[0]+4,-4],24);if(h)yield* via(toolQ(...h),260)
 }
 yield* toCradle();return done
}
// ---- picking things up with the right claw
const GRIP=w=>[65.2,0,3.6+Math.min(w,28)/2+1.5],closed=w=>clamp(Math.asin(clamp(w/42.4,0,1))/D,3,60),thick=b=>b.k==='spoon'?9:b.k==='toast'?18:b.k==='banana'?25:b.k==='pasta'?10:8
const LEAN1=P3.leanFor(1,legs.map((_,i)=>home(i)))
function pickQ(p,w,claw){let best=null;for(const bend of [-1,1]){const q=solve(1,p,GRIP(w),bend,claw);if(!q||!allowed(1,q))continue;const c=q[1]-q[2];if(c<-128||c>-52)continue;if(!best||Math.abs(c+90)<Math.abs(best[1]-best[2]+90))best=q}return best}
const PICKR=(()=>{const h=sim.h;let best=66,e=1e9;for(let r=44;r<=88;r+=2){const q=pickQ([HIP[0]+r,-HIP[1],6-34],10,60);if(q&&Math.abs(q[1]-q[2]+90)<e){e=Math.abs(q[1]-q[2]+90);best=r}}return best})()
/** Where to stand to take hold of a thing with the right claw, square to its long side. */
function pickPlace(b,F){
 const P=near_(posts(),b.p,260);let best=null,g=b.k==='spoon'?8:0,t=[b.p[0]+Math.cos(b.yaw*D)*g,b.p[1]+Math.sin(b.yaw*D)*g]
 for(const psi of [-28,-14,0,14])for(const f of b.q.len?[b.yaw+90,b.yaw-90,b.yaw+72,b.yaw-72,b.yaw+108,b.yaw-108]:Array.from({length:12},(_,k)=>k*30)){
  const a=f-psi,o=toWorld([0,0,a],[HIP[0]+PICKR*Math.cos(psi*D)+LEAN1[0],-HIP[1]+PICKR*Math.sin(psi*D)+LEAN1[1]]),p=[t[0]-o[0],t[1]-o[1],wrap(a)];if(!nav.fits(p,2))continue
  const h=toWorld(p,[HIP[0],-HIP[1]]);if(P.some(c=>{const dx=t[0]-h[0],dy=t[1]-h[1],q=clamp(((c[0]-h[0])*dx+(c[1]-h[1])*dy)/(dx*dx+dy*dy),0,1.25);return hyp(h[0]+dx*q-c[0],h[1]+dy*q-c[1])<c[2]+19})||boxGap(BOARD,...t)<18||t[1]>875)continue
  const e=nav.nodeBy(F,p);if(e&&(!best||e.c<best.c))best={p,c:e.c,e,t}
 }
 return best
}
const spoonNow=()=>bits.find(b=>b.k==='spoon'&&b.where==='floor'),cupN=()=>bits.filter(b=>b.where==='tray'&&!b.lucky).length
/** Worth a claw: the spoon, crusts, banana, and pasta that lies on its own. */
function pickList(){const s=spoonNow();if(s&&s.fail<3)return [s];if(cupN()>=9)return [];return bits.filter(b=>b.where==='floor'&&b.fail<2&&!b.stuck&&(b.q.big||b.k==='pasta'&&bits.filter(c=>c!==b&&dry(c)&&hyp(c.p[0]-b.p[0],c.p[1]-b.p[1])<120).reduce((t,c)=>t+c.q.w,0)<1.4))}
function* pickUp(b,go){
 phase(0);st.what='Walking';say(b.k==='spoon'?'Walking to the spoon on the floor.':'Walking to a '+b.q.name+'.')
 if(!(yield* nav.goTo(go.p))||b.where!=='floor'){if(b.where==='floor')b.fail++;return false}
 st.what='Picking up';say(b.k==='spoon'?'Picking up the spoon.':'Picking up a '+b.q.name+': too big or too sticky for the brush.')
 yield* P3.freeLeg(1);const w=thick(b),g=b.k==='spoon'?8:0,t=[b.p[0]+Math.cos(b.yaw*D)*g,b.p[1]+Math.sin(b.yaw*D)*g],r=toBody(bodyPose(),t),pos=z=>[r[0],r[1],Math.max(5.6,b.r)+z-sim.h],open=Math.min(70,closed(w)+26),down=pickQ(pos(0),w,open),pre=[26,20,14,8].map(z=>pickQ(pos(z),w,open)).find(q=>q)
 if(!down||!pre){b.fail++;st.misses++;st.log.push(['reach',b.k,r.map(Math.round)]);yield* plant();return false}
 {const f=toBody(bodyPose(),sim.feet[1]),u=place(1,[f[0],f[1],18-sim.h]);if(u&&allowed(1,u))yield* P3.arm(u,170)}
 yield* via(pre);yield* P3.arm(down,95);yield* P3.arm([down[0],down[1],down[2],closed(w)],160)
 const grip=at(shinNow(1),GRIP(w));if(hyp(grip[0]-t[0],grip[1]-t[1])>9||b.where!=='floor'){b.fail++;st.misses++;yield* P3.arm(pre,150);yield* plant();return false}
 const m=undo(shinNow(1));b.hold=mul(m,thingAt(b));b.where='claw';b.awake=false;b.stuck=false;held=b
 yield* P3.arm([pre[0],pre[1],pre[2],closed(w)],120)
 const c=closed(w)
 if(b.k==='spoon'){
  st.what='Putting it on its tray';const q=[18,112,-72,c];yield* via([18,103,-63,c]);yield* P3.arm(q,110);b.where='rest';b.rest=mul(frames(1,q)[2],b.hold);b.restQ=q;held=null
  yield* P3.arm([18,112,-72,c+12],150);yield* via([18,103,-63,c+12]);yield* plant();return true
 }
 st.what='Into the cup';const wide=Math.min(c+24,42),q=[[110,-68],[107,-65],[104,-62],[100,-58],[96,-54]].map(([k,a])=>[[22,34,28,16][cupN()%4],k,a,c]).find(q=>allowed(1,q)&&[0,1,2,3,4,5,6,7,8].every(k=>allowed(1,[q[0],q[1]-k,q[2]+k,wide]))),o=[q[0],q[1],q[2],wide];yield* via(q);yield* P3.wait(.12);yield* P3.arm(o,200)
 {const base=undo(P3.robotBase()),m2=mul(base,mul(shinNow(1),b.hold)),n=cupN();b.where='tray';held=null;b.rel=[m2[12],m2[13],m2[14]];b.ry=Math.atan2(m2[1],m2[0])/D;b.fallTo=47+b.r+Math.floor(n/2)*6;b.fv=0;b.slot=[17+(n%2)*18,-20-((n>>1)%2)*16];st.picks++}
 yield* P3.wait(.2);yield* via([o[0],q[1]-8,q[2]+8,o[3]],170);yield* plant();return true
}
let held=null
/** The spoon goes to the grown-up, not to the child: it has been on the floor. */
const HANDAT=[905,-436,90]
function* handSpoon(b){
 phase(1);st.what='To the grown-up';say('The spoon has been on the floor, so it goes to the grown-up for a rinse, not back to the child.')
 let ok=false;for(const [x,y,a] of [[0,0,0],[-60,-20,0],[40,-40,0],[-20,-60,-25],[60,-20,25],[-90,-50,-20],[10,-80,0]])if(yield* nav.goTo([HANDAT[0]+x,HANDAT[1]+y,90+a])){ok=true;break}
 if(!ok){b.wait=(b.wait||0)+1;st.log.push(['no way to the grown-up']);return false}
 set.height=46;while(Math.abs(sim.h-46)>.1)yield;yield* P3.freeLeg(1);const c=b.restQ[3];yield* via([18,103,-63,c+12]);yield* P3.arm([18,112,-72,c+12],120);yield* P3.arm(b.restQ,150);b.where='claw';held=b
 yield* P3.arm([18,103,-63,c],120);let q=null,z=0;for(let h=205;h>120&&!q;h-=3)for(const r of [40,48,34,56,28])for(const bend of [-1,1]){const s=solve(1,[HIP[0]+r,-HIP[1]-4,h-sim.h],GRIP(9),bend,c);if(s&&allowed(1,s)&&s[1]-s[2]<100&&!q){q=s;z=h}}
 st.what='Holding it up';st.reach=z;say('It holds the spoon up as high as it can, '+Math.round(z/10)+' cm. That is far below the food tray, so the grown-up bends down for it.');yield* via(q,140)
 const m=mul(shinNow(1),b.hold),s=[m[12],m[13],m[14]],lean_=copy(SIT_),d=P3.norm([.1,-.3,-1]),tip=[s[0]+m[0]*-38*0,s[1],s[2]+4];lean_.upC=P3.norm([-.1,-.86,.52]);lean_.latC=P3.norm([0,-.52,-.86]);lean_.up=P3.norm([.05,-.2,.97]);lean_.upH=P3.norm([-.05,-.86,.36]);lean_.latH=P3.norm([-.25,-.36,-.86])
 lean_.hands[0]={to:[tip[0]-d[0]*92,tip[1]-d[1]*92,tip[2]-d[2]*92],pole:[.8,.3,.2],dir:d,palm:[-.95,.1,-.1]};posing(lean_,1.7);while(poseTo)yield;yield* P3.wait(.25)
 b.hand=mul(undo(handM(0)),mul(shinNow(1),b.hold));b.where='hand';held=null;yield* P3.arm([q[0],q[1],q[2],c+22],200);st.handed++;posing(copy(SIT_),1.6);yield* P3.wait(.7)
 yield* via([18,103,-63,c]);yield* plant();set.height=34;while(Math.abs(sim.h-34)>.1||poseTo)yield;b.where='table';return true
}
const handM=k=>{const {R,o}=who.T[FIG.BI['hand'+k]];return [R[0],R[1],R[2],0,R[3],R[4],R[5],0,R[6],R[7],R[8],0,...o,1]}
// ---- at the tool mat
function* toMat(){st.what='To the tool mat';let ok=yield* nav.goTo(KPRE)
 if(!ok){say('There is no dry way round to the tool mat. It has to step through the yoghurt.');nav.wade=true;nav.survey();ok=yield* nav.goTo(KPRE);nav.wade=false;nav.survey();st.log.push([ok?'waded to the mat':'no way to the mat'])}
 if(!ok)return false
 yield* stepTo(KS,45,2.5,1);yield* sitDown_();yield* takeArm(0);return true}
function* offMat(){yield* legBack();yield* getUp();yield* stepTo(KPRE,60,14,5)}
const spotP=k=>toBody(bodyPose(),KIT[k].w)
function* putDown(k){                                     // from the claw to its place on the mat: it stands on its own head
 const p=spotP(k),u=hover_(p,24);yield* via(toolQ(...u),210);yield* P3.arm(toolQ(p[0],p[1],3)||toolQ(p[0],p[1],6),130);tool.at[k]=shinNow(0);tool.claw=null
 const q=sim.arm.q;yield* P3.arm([q[0],q[1],q[2],34],160);const b=toolQ(p[0],p[1],8,34,26);if(b)yield* P3.arm(b,150);yield* via([sim.arm.q[0],70,10,34],190)
}
function* takeUp(k){
 const m=tool.at[k],p=toBody(bodyPose(),at(m,P_)),z=at(m,P_)[2],b=toolQ(p[0],p[1],z+6,34,28)||toolQ(p[0],p[1],z+10,34,18);yield* via([Math.atan2(p[1]-HIP[1],p[0]-HIP[0])/D,70,10,34],190);if(b)yield* via(b,170);const q=toolQ(p[0],p[1],z,34);if(q){yield* P3.arm(q,120);yield* P3.arm([q[0],q[1],q[2],HOLD],150)}
 tool.at[k]=null;tool.claw=k;const u=hover_(p,26);yield* P3.arm(toolQ(...u),140)
}
function* intoCradle(){yield* via(LIFTED,190);yield* P3.arm(CRADLE,120);tool.cradle=tool.claw;tool.claw=null;yield* P3.arm(OPENED,120)}
function* outOfCradle(){yield* via(OPENED,190);yield* P3.arm(CRADLE,120);tool.claw=tool.cradle;tool.cradle=null;yield* P3.arm(LIFTED,120)}
/** A used pad is pulled off in the box and the wiper pressed on to a clean one. */
function* newPad(){
 st.what='Changing the pad';say('The pad is full. It pulls the pad off in the box for used ones and presses the wiper on to a clean one.')
 let p=spotP('used');yield* via(toolQ(...hover_(p,30)),210);yield* P3.arm(toolQ(p[0],p[1],7),110);yield* P3.wait(.25);if(pads.on){pads.used.push({...pads.on});pads.on=null}yield* P3.arm(toolQ(...hover_(p,30)),90)
 if(pads.fresh>0){p=spotP('fresh');const q=hover_(p,26);yield* glide(around(at_(sim.arm.q),q,26).map(o=>[toolQ(...hover_(o,28)),o]),200);yield* P3.arm(toolQ(p[0],p[1],3+pads.fresh*4),100);yield* P3.wait(.3);pads.fresh--;pads.n++;pads.on={ml:0,bits:0};yield* P3.arm(toolQ(...q),110)}
}
const at_=q=>{const p=at(frames(0,q)[2],P_);return [p[0],p[1],p[2]+sim.h]}
/** Go to the mat and come back with this tool, or with none (null). */
function* swapTo(want,fresh){
 if(tool.cradle===want&&!fresh)return true
 phase(want==='wiper'?3:want?2:5);say(want==='brush'?'Fetching the brush from its tool mat.':want==='wiper'?(fresh?'Going back for a clean pad.':'The dry bits first, then the wet ones. It swaps the brush for the wiper with the damp pad.'):'Putting the tools back.')
 if(!(yield* toMat()))return false
 st.swaps++;st.what='Changing tools'
 if(tool.cradle&&tool.cradle!==want){yield* outOfCradle();yield* putDown(tool.claw)}
 if(want){if(tool.cradle!==want)yield* takeUp(want);else yield* outOfCradle();if(fresh)yield* newPad();yield* via(LIFTED,190);yield* intoCradle()}
 yield* offMat();return true
}
// ---- wiping
const mush=()=>bits.filter(b=>b.where==='floor'&&(b.k==='mush'||b.stuck))
function wetThings(){return [...wet.cells.filter(c=>c[2]>0).map(c=>[c[0],c[1],.3+Math.min(4,c[3]*.35)]),...mush().map(b=>[b.p[0],b.p[1],2.4]),...bits.filter(b=>b.k==='crumb'&&dry(b)).map(b=>[b.p[0],b.p[1],.5])]}
function* chooseWipe(F){
 const W=wetThings().filter(w=>!st.gaveUp.some(g=>hyp(g[0]-w[0],g[1]-w[1])<15));if(!W.length)return null;const P=posts();let best=null,n=0;const some=W.length>30?W.filter((_,k)=>k%Math.ceil(W.length/30)===0):W
 for(const t of some)for(let h=0;h<24;h++)for(const [x,y] of [[182,30],[165,62],[178,90],[150,5]]){
  if(++n%120===0)yield
  const a=h*15,o=toWorld([0,0,a],[x,y]),p=[t[0]-o[0],t[1]-o[1],a];if(!nav.fits(p,1))continue
  let v=0;for(const w of W){const q=toBody(p,w);if(inZone(q[0],q[1])&&q[0]>118)v+=w[2]}if(v<.9)continue;const e=nav.nodeBy(F,p);if(!e)continue;const s=v/(14+e.c/75);if(best&&s<=best.s)continue
  if(armFree(p,near_(P,p,330),x,y,2))best={s,p,e,v}
 }
 return best
}
let arcs=null
/** Wiping strokes: arcs round the shoulder at several distances. */
function solveArcs(){if(arcs)return;const h=sim.h;sim.h=.3;arcs=[];for(let r=74;r<=128;r+=9)for(let a=-46;a<=74;a+=10)for(const b of [22,40,62]){const w=[];let ok=true;for(let k=0;k<=b/4&&ok;k++){const t=(a+k*4)*D,p=[HIP[0]+r*Math.cos(t),HIP[1]+r*Math.sin(t),1.5],q=p[0]>118&&toolQ(...p);if(!q)ok=false;else w.push([q,p])}if(ok)arcs.push(w)}sim.h=h}
function* wipeHere(){
 solveArcs();const P=near_(posts(),seated.p,330),p=seated.p;yield* fromCradle();let first=true
 for(let n=0;n<16;n++){
  const W=wetThings().map(w=>[toBody(p,w),w[2]]).filter(([q])=>q[0]>95&&q[0]<235);let best=null
  for(const w of arcs){let v=0;for(const [q,m] of W)if(w.some(([,o])=>hyp(o[0]-q[0],o[1]-q[1])<24))v+=m;v-=w.length*.02;if(v<=.25||best&&v<=best.v)continue;if(P.length&&!w.every(([,o])=>armFree(p,P,o[0],o[1],2)))continue;best={v,w}}
  if(!best||pads.on.ml>PADCAP*.62)break
  let w=best.w;const here=first?null:at_(sim.arm.q);if(here&&hyp(here[0]-w[0][1][0],here[1]-w[0][1][1])>hyp(here[0]-w[w.length-1][1][0],here[1]-w[w.length-1][1][1]))w=w.slice().reverse()
  const s=w[0][1],u=hover_(s,20);if(first)yield* via(toolQ(...u),200);else yield* glide(around(here,u,20).map(o=>hover_(o,20)).filter(o=>o).map(o=>[toolQ(...o),o]),300);first=false
  yield* via(w[0][0],160);yield* glide(w,105);yield* glide(w.slice().reverse(),130);yield* glide(w,130);survey();const e=hover_(w[w.length-1][1],20);yield* P3.arm(toolQ(...e),200);st.strokes+=3
 }
 yield* toCradle()
}

// ================= the job. It looks again before every move, so it can be stopped, bombarded and started again at any point =================
const settled=()=>!kid.throw_&&!kid.queue.length&&!blobs.length&&!bits.some(b=>b.where==='air')
function* flood(){nav.survey();return yield* nav.flood(sim.pose)}
function* job(again=false){
 st.busy=true;st.ended=false;let idle=0;st.gaveUp=[]
 if(!again){st.second=false;for(const b of bits)b.fail=0}
 for(let round=0;round<90;round++){
  if(!settled()){st.what='Waiting';say('More food is coming down. It keeps still until things have landed.');while(!settled())yield;yield* P3.wait(.6)}
  survey();if(kid.nudge){kid.nudge=false;nav.build()}
  const got=bits.find(b=>b.where==='rest');if(got&&(got.wait||0)<2){if(yield* handSpoon(got))continue}
  let F=yield* flood();nav.wade=false
  {const l=pickList().map(b=>[b,pickPlace(b,F)]).filter(([b,p])=>{if(!p)b.fail+=1;return p}).sort((a,b)=>a[1].c-b[1].c);if(l.length){yield* pickUp(...l[0]);continue}if(pickList().length)continue}
  const s=yield* chooseSit(F,tool.cradle==='wiper'&&!st.second?2.6:.6)
  if(s){
   if(tool.cradle!=='brush'){if(yield* swapTo('brush'))continue;if(++idle>3)break;continue}
   phase(2);st.what='Walking';say('Walking to the next patch of crumbs.');if(!(yield* nav.goTo(s.p))){if(++idle>5)break;continue}
   if(!settled())continue
   st.what='Sweeping';say('It sits down, which puts the lip of its scoop flat on the floor, and sweeps the bits in with the brush.');yield* sitDown_();st.sits++;const n=yield* sweepHere();yield* getUp();if(!n)for(const b of bits)if(dry(b)&&inZone(...toBody(s.p,b.p)))b.fail++
   continue
  }
  if(wet.cells.length||mush().length){
   if(!pads.on&&!pads.fresh)break
   const w=yield* chooseWipe(F);if(!w)break
   if(tool.cradle!=='wiper'||!pads.on||pads.on.ml>PADCAP*.62){const full=!pads.on||pads.on.ml>PADCAP*.62;if(full&&!pads.fresh&&(!pads.on||pads.on.ml>PADCAP*.9))break;if(yield* swapTo('wiper',full&&pads.fresh>0))continue;if(++idle>3)break;continue}
   phase(4);st.what='Walking';say('Walking to the yoghurt, round the outside, so that no foot steps in it.');if(!(yield* nav.goTo(w.p))){if(++idle>5)break;continue}
   st.what='Wiping';say('Wiping with the damp pad. The first passes take most of it, the next ones the smear.');yield* sitDown_();st.sits++;const was=wetThings().length,ml=wet.ml;yield* wipeHere();yield* getUp();survey();if(wetThings().length>=was&&wet.ml>ml-.05)st.gaveUp.push(...wetThings().filter(c=>inZone(...toBody(w.p,c))))
   continue
  }
  break
 }
 // a second look: what was out of reach before may be free now that the floor round it is clean
 if(!st.second){st.second=true;const l=bits.filter(b=>b.where==='floor'&&(b.fail>0||dry(b)&&b.k!=='crumb'));if(l.length||st.gaveUp.length){for(const b of l){b.fail=Math.max(0,b.fail-2);if(b.k==='spoon'||b.q.big)b.fail=0}return yield* job(true)}}
 if(tool.cradle)yield* swapTo(null)
 st.what='Stepping away';yield* nav.goTo(KPRE);survey();phase(-1);st.busy=false;st.ended=true;st.what='Done';report_()
}
const LEFT=()=>{const o={};for(const b of bits)if(b.where==='floor'){const k=b.k;o[k]=(o[k]||0)+1}return o}
const plural=(n,w)=>n+' '+(n===1?w:w==='piece of pasta'?'pieces of pasta':w==='slice of banana'?'slices of banana':w==='toast crust'?'toast crusts':w+'s')
function report_(){
 const l=LEFT(),t=Object.entries(l).map(([k,n])=>plural(n,KIND[k].name)),w=wet.area;st.left=t
 say('Done in '+clock(st.time)+'. '+(t.length||w>1?'Still there: '+[...t,...(w>1?[w.toFixed(0)+' cm² of yoghurt'+(!pads.fresh&&(!pads.on||pads.on.ml>6)?' (the clean pads have run out)':', where it could not get to')]:[])].join(', ')+'.':'Nothing left that it can see.')+(bits.some(b=>b.where==='rest')?' The spoon is still on its tray.':'')+' The scoop and the cup are for a person to empty, and the pads go in the wash.')
}
/** Stop: whatever it holds is put down, the tool goes back into its cradle, and it stands on four feet. */
function* recover(){
 sim.order=[0,0,0]
 if(held){held.where='air';held.p=(m=>[m[12],m[13],m[14]])(mul(shinNow(1),held.hold));held.v=[0,0,0];held.w=0;held.awake=true;held.yaw=(m=>Math.atan2(m[1],m[0])/D)(mul(shinNow(1),held.hold));held.tip=0;held=null;if(sim.arm)yield* P3.arm([...sim.arm.q.slice(0,3),Math.min(sim.arm.q[3]+22,60)],200)}
 if(poseTo&&poseTo.upC[1]<-.5||pose.upC[1]<-.5)posing(copy(SIT_),1.2)
 for(const b of bits)if(b.where==='hand')b.where='table'
 if(sim.arm){if(tool.claw){if(tool.cradle){st.forced++;tool.claw=null}else{yield* via(LIFTED,200);yield* P3.arm(CRADLE,130);tool.cradle=tool.claw;tool.claw=null;yield* P3.arm(OPENED,130)}}if(set.height<5)yield* legBack();else yield* plant()}
 while(!P3.still())yield;if(seated.on)seatHere(false);yield* standUp();yield* P3.lean(null);sim.leanAim=null
}
function* halt(){st.what='Stopping';yield* recover();survey();st.busy=false;phase(-1);st.what='Stopped';say('Stopped. It stands on four feet. Press Clean up to go on from here.')}

// ================= moving the chair =================
const ASIDE=[[-870,90,90],[-640,-820,40],[0,-1080,90],[620,-900,120],[-1100,-500,0]]
function newChairPlace(){for(let k=0;k<200;k++){const x=-190+rnd()*270,y=-170+rnd()*330,a=chair.a+(rnd()-.5)*34;if(hyp(x-chair.x,y-chair.y)<120||Math.abs(a)>24)continue;const s=[chair.x,chair.y,chair.a];Object.assign(chair,{x,y,a});const ok=chairLegs(0).every(l=>shoes.every(q=>hyp(l[0]-q[0],l[1]-q[1])>q[2]+45)&&l[1]<360&&hyp(l[0]-KS[0],l[1]-KS[1])>420);[chair.x,chair.y,chair.a]=s;if(ok)return [x,y,a]}return null}
function* clearOut(again){
 const go=newChairPlace();st.what='Getting out';say('Someone wants to move the chair. The robot stops work and comes out first, and the grown-up waits until it is clear.');yield* recover()
 if(!go){say('There is no room to move the chair to.');st.busy=again;if(again)yield* job();return}
 const F=yield* flood();let best=null
 for(const p of ASIDE){const e=nav.nodeBy(F,p);if(!e)continue;if(hyp(p[0]-go[0],p[1]-go[1])<560)continue;if(!best||e.c<best.c)best={p,c:e.c}}
 if(!best||!(yield* nav.goTo(best.p))){nav.wade=true;for(const p of ASIDE)if(yield* nav.goTo(p))break;nav.wade=false}
 st.what='Waiting';say('It is out. The chair can move now. The robot stays away until the chair has stood still for three seconds.')
 const P=copy(SIT_);P.upC=P3.norm([-.62,.05,.78]);P.upH=P3.norm([-.6,.05,.8]);P.latC=[0,-1,0];posing(P,1);while(poseTo)yield
 chair.go={from:[chair.x,chair.y,chair.a],to:go,t:0,T:Math.max(1.2,hyp(go[0]-chair.x,go[1]-chair.y)/150)};while(chair.go)yield;posing(copy(SIT_),1.1);nav.build();yield* P3.wait(3);survey()
 if(again)yield* job();else{st.busy=false;st.what='Waiting';say('The chair stands in a new place. Press Clean up.')}
}
function chairStep(dt){const g=chair.go;if(!g){chair.moving=false;return}
 g.t+=dt;const u=clamp(g.t/g.T,0,1),e=u*u*(3-2*u),x=chair.x,y=chair.y;chair.x=g.from[0]+(g.to[0]-g.from[0])*e;chair.y=g.from[1]+(g.to[1]-g.from[1])*e;chair.a=g.from[2]+(g.to[2]-g.from[2])*e;chair.vx=(chair.x-x)/dt;chair.vy=(chair.y-y)/dt;chair.moving=true
 const L=chairLegs(0);for(const b of bits)if(b.where==='floor'&&!b.awake&&L.some(l=>hyp(b.p[0]-l[0],b.p[1]-l[1])<l[2]+b.R+3)){b.awake=true;b.stuck=false}if(u>=1)chair.go=null}

// ================= a new start =================
function deal(){
 P3.run(null);bits=[];blobs.length=0;kid.throw_=null;kid.queue=[];wetH.fill(0);Object.assign(wet,{thrown:0,dirty:true});Object.assign(pads,{on:{ml:0,bits:0},fresh:2,used:[],n:1});held=null;seated.on=false
 Object.assign(st,{busy:false,ended:false,time:0,throws:0,satOn:0,squashed:0,lucky:0,wetSteps:0,sits:0,strokes:0,picks:0,misses:0,handed:0,swaps:0,spent:{},forced:0,joints:0,hits:{},log:[],gaveUp:[],what:'Waiting',reach:0})
 Object.assign(chair,{x:-60+(rnd()-.5)*160,y:(rnd()-.5)*140,a:(rnd()-.5)*26,go:null,moving:false});pose=copy(SIT_);poseTo=null;who.pose_(pose);poseDirty=true
 set.gait='Trot';set.rate=GAITS.Trot.rate;set.step=14;set.height=34;set.stance=0;P3.teleport(...KPRE)
 tool.cradle=tool.claw=null;const h=sim.h,p0=sim.pose.slice();sim.h=.3;for(const k of ['brush','wiper']){const q=toolQ(...KIT[k].p,k==='brush'?1:3);tool.at[k]=mul(mul(move(KS[0],KS[1],.3),turnZ(KS[2])),frames(0,q)[2])}sim.h=h
 bot.visible=false;const l=['peas','crumbs',...(rnd()<.8?['spoon']:['yoghurt']),...FOOD.filter(()=>rnd()<.62)];if(l.length<6)l.push('peas','toast','pasta');for(const k of l){release(plan_(k));for(let t=0;t<.7;t+=TICK)world_(TICK)}for(let t=0;t<4;t+=TICK)world_(TICK);bot.visible=true
 // nothing lands on the robot or on its tools while the scene is being set
 bits=bits.filter(b=>{const u=toBody(KPRE,b.p);return !(b.where==='floor'&&Math.abs(u[0])<150&&Math.abs(u[1])<140)&&hyp(b.p[0]-KS[0],b.p[1]-KS[1])>210})
 for(let j=0;j<NJ;j++)for(let i=0;i<NI;i++){const k=j*NI+i;if(wetH[k]){const x=GX0+i*CELL,y=GY0+j*CELL;if(hyp(x-KS[0],y-KS[1]-60)<340)wetH[k]=0}}
 st.throws=l.length;survey();nav.build();phase(-1);bitsDirty=true;st.total=bits.length
 const c=k=>bits.filter(b=>b.k===k).length;say(st.throws+' throws so far: '+[['pea',c('pea')],['piece of pasta',c('pasta')],['crumb',c('crumb')]].filter(x=>x[1]).map(([n,k])=>plural(k,n)).join(', ')+(c('toast')+c('banana')?', '+[['toast crust',c('toast')],['slice of banana',c('banana')]].filter(x=>x[1]).map(([n,k])=>plural(k,n)).join(', '):'')+', '+wet.ml.toFixed(0)+' ml of yoghurt'+(c('spoon')?' and a spoon':'')+'. Press Clean up.')
}
const clock=t=>Math.floor(t/60)+':'+String(Math.floor(t%60)).padStart(2,'0')
// ---- every tick
const wasUp=[false,false,false,false]
function world_(dt){
 rolling=[...chairLegs(6).map(c=>[...c,HC.seat,1]),...tableLegs.map(p=>[...p,25,700]),...seatLegs.map(p=>[...p,14,430]),...shoes.map(s=>[...s,70])]
 let any=false;for(const b of bits)if(b.awake&&(b.where==='floor'||b.where==='air')){stepBit(b,dt);any=true}if(any){apart();bitsDirty=true}stepBlobs(dt)
}
app.tick=dt=>{
 if(st.busy){st.time+=dt;st.spent[st.what]=(st.spent[st.what]||0)+dt}chairStep(dt);moveBody(dt);kidStep(dt);headStep(dt);if(tool.claw==='brush')brushPush(dt);else if(tool.claw==='wiper')padWipe(dt);world_(dt)
 for(const b of bits)if(b.where==='tray'&&b.fallTo!==undefined){b.fv+=9810*dt;b.rel[2]-=b.fv*dt;const k=1-Math.exp(-dt*14);b.rel[0]+=(b.slot[0]-b.rel[0])*k;b.rel[1]+=(b.slot[1]-b.rel[1])*k;if(b.rel[2]<=b.fallTo){b.rel[2]=b.fallTo;b.fv=0}bitsDirty=true}
 // feet: what do they come down on
 for(let i=0;i<4;i++){const up=sim.air[i]||sim.arm&&sim.arm.leg===i;if(!up&&wasUp[i]){const f=sim.feet[i];if(wet.at(f[0],f[1])>.05)st.wetSteps++;for(const b of bits)if(b.where==='floor'&&!b.stuck&&b.k!=='mush'){const d=hyp(b.p[0]-f[0],b.p[1]-f[1]);if(d<5&&b.k==='pea')squash(b);else if(d<9+b.R*.6){const u=d>.1?[(b.p[0]-f[0])/d,(b.p[1]-f[1])/d]:[1,0];b.p[0]=f[0]+u[0]*(9+b.R*.6);b.p[1]=f[1]+u[1]*(9+b.R*.6);bitsDirty=true}}}wasUp[i]=up}
 if(++st.n%12===0){                                        // for the tests: joints inside their limits, nothing of the robot inside furniture or the person
  {const w=sim.q.findIndex((q,i)=>!allowed(i,q)||sim.bad[i]);if(w>=0){st.joints++;if(st.log.length<6&&!st.log.some(l=>l[0]==='joint'&&l[1]===st.what))st.log.push(['joint',st.what,w,sim.q[w].map(Math.round),!!sim.arm])}}
  const f=P3.legFrames(),P=audit.posts||(audit.posts=[]);if(st.n%48===0||!P.length)audit.posts=[...chairLegs(40),...tableLegs.map(p=>[...p,20]),...seatLegs.map(p=>[...p,14]),...shoes.map(s=>[s[0],s[1],s[2]-3])]
  f.forEach((m,i)=>{for(const o of [at(m[2],i<2?[66,0,0]:foot[i].p),at(m[1],[C.FEM,0,0])]){if(o[2]>120)continue;for(const c of audit.posts)if(hyp(o[0]-c[0],o[1]-c[1])<c[2]+4){const k='leg '+i+' '+st.what;st.hits[k]=(st.hits[k]||0)+1}}})
  if(head.on&&head.z<40)for(const c of audit.posts)if(hyp(head.x-c[0],head.y-c[1])<c[2]+6){const k='tool '+st.what;st.hits[k]=(st.hits[k]||0)+1}
 }
}
const audit={}
const thingAt=b=>mul(move(b.p[0],b.p[1],b.p[2]),turnZ(b.yaw))
const report=()=>({what:st.what,busy:st.busy,t:Math.round(st.time),total:st.total,left:LEFT(),pan:bits.filter(b=>b.where==='pan').length,tray:cupN(),lucky:st.lucky,pad:bits.filter(b=>b.where==='pad').length,ml:+wet.ml.toFixed(2),cm2:Math.round(wet.area),places:wet.places,pads:pads.n,sits:st.sits,picks:st.picks,miss:st.misses,handed:st.handed,swaps:st.swaps,squashed:st.squashed,wetSteps:st.wetSteps,forced:st.forced,joints:st.joints,hits:st.hits,log:st.log.slice(0,6),spent:Object.entries(st.spent).map(([k,v])=>k+' '+Math.round(v)).join(', ')})
// ================= drawing =================
const look={},hideWall=e=>e[1]>890
function lathe(x,y,prof,N=30){const P=[],I=[];for(const [r,z] of prof)for(let j=0;j<=N;j++){const t=j/N*2*Math.PI;P.push(x+Math.cos(t)*r,y+Math.sin(t)*r,z)}for(let k=0;k<prof.length-1;k++)for(let j=0;j<N;j++){const a=k*(N+1)+j,b=a+N+1;I.push(a,a+1,b,a+1,b+1,b)}const g={p:P,i:I};g.n=P3.normals(P,I,true);return g}
function room(){
 const W=895,back={cast:false,hide:hideWall},WOOD='#b98552',wood={color:WOOD,grain:[.0025,.04,.04],shine:.15}
 // linoleum tiles in two quiet colours, so that food shows
 put(box([-7000,-7000,-12],[7000,7000,-.6]),{color:'#a9b5b2',cast:false,shine:.1})
 {const g=[[],[]];for(let i=-14;i<14;i++)for(let j=-14;j<4;j++)g[(i+j)&1].push(box([i*300+1,j*300-4,-6],[(i+1)*300-1,Math.min((j+1)*300-6,W),0]));put(merge(g[0]),{color:'#dfe4de',grain:[.03,.03,.03],cast:false,shine:.16});put(merge(g[1]),{color:'#c3d2cd',grain:[.03,.03,.03],cast:false,shine:.16})}
 put(box([-7000,W,0],[7000,W+14,2700]),{...back,color:'#f0e3cd',shine:0});put(box([-7000,W-10,0],[7000,W,95]),{...back,color:'#f8f4ea'});put(box([-7000,W-4,95],[7000,W,900]),{...back,color:'#e3b7a0',shine:0});put(box([-7000,W-12,900],[7000,W,926]),{...back,color:'#f8f4ea'})
 // sideboard with bowls, a plant and a row of jars
 {const [x0,y0,x1,y1]=BOARD,Z=780;put(merge([roundBox([x0,y0+8,60],[x1,y1-6,Z-26],8,2),roundBox([x0-12,y0-8,Z-26],[x1+12,y1-4,Z],8,2)]),wood);put(box([x0+20,y0+30,0],[x1-20,y1-10,62]),{color:'#4f3a28'})
  const d=[],k=[],w=(x1-x0-20)/3;for(let i=0;i<3;i++){d.push(roundBox([x0+12+i*w,y0,76],[x0+4+(i+1)*w,y0+12,Z-40],4,2));k.push(cylinder([x0+12+(i+.5)*w,y0+2,Z-120],[x0+12+(i+.5)*w,y0-18,Z-120],11,14))}put(merge(d),{color:'#e9dcc3',shine:.12});put(merge(k),{color:'#8a5a34',shine:.3})
  const cx=x0+150,cy=y0+130;put(lathe(cx,cy,[[0,Z],[58,Z],[108,Z+70],[100,Z+70],[52,Z+10],[0,Z+10]]),{color:'#4f7f8c',shine:.4});put(merge([[-34,8],[30,24],[2,-36]].map(([a,b])=>cushion([cx+a,cy+b,Z+62],[37,37,35],1,1,12))),{color:'#d9822b',shine:.25});put(cushion([cx+6,cy+36,Z+78],[34,34,32],1,1,12),{color:'#c6402f',shine:.35})
  for(const [i,c] of [[0,'#d8b46a'],[1,'#a9c08d'],[2,'#c98a7a']]){const x=x1-330+i*105;put(cylinder([x,y0+190,Z],[x,y0+190,Z+112],40,24),{color:c,shine:.45});put(cylinder([x,y0+190,Z+112],[x,y0+190,Z+132],42,24),{color:'#8a5a34'})}}
 // the dining table
 put(merge([roundBox([TABLE.x0,TABLE.y0,TABLE.z-28],[TABLE.x1,TABLE.y1,TABLE.z],7,2),...tableLegs.map(([x,y])=>roundBox([x-25,y-25,0],[x+25,y+25,TABLE.z-26],6,2)),box([TABLE.x0+50,TABLE.y0+34,TABLE.z-95],[TABLE.x1-50,TABLE.y0+52,TABLE.z-26])]),wood)
 {const z=TABLE.z,x=905,y=560;put(lathe(x,y,[[0,z],[70,z],[118,z+16],[112,z+18],[66,z+5],[0,z+5]]),{color:'#f6f2e8',shine:.4});put(merge([cushion([x-20,y,z+16],[40,34,12],1,1,10),cushion([x+34,y+18,z+14],[26,22,11],1,1,10)]),{color:'#d9a441',shine:.1});put(lathe(x+185,y+80,[[0,z],[31,z],[36,z+92],[31,z+92],[28,z+8],[0,z+8]]),{color:'#d9e6e6',shine:.6})
  put(lathe(560,640,[[0,z],[40,z],[58,z+44],[53,z+44],[36,z+6],[0,z+6]]),{color:'#e59a8a',shine:.35});put(cushion([560,640,z+32],[46,46,8],1,1,12),{color:'#e58fae',shine:.3});put(roundBox([640,500,z],[790,612,z+9],3,1),{color:'#8fae9c',grain:[.3,.3,.3],shine:0});put(lathe(1290,690,[[0,z],[44,z],[52,z+70],[34,z+150],[40,z+190],[34,z+190],[28,z+150],[0,z+80]]),{color:'#5e88a0',shine:.4})
  const g=[],f=[];for(let k=0;k<9;k++){const a=k*2.4,r=40+44*((k*.37)%1),h=z+300+90*((k*.61)%1);g.push(tube([[1290,690,z+170],[1290+Math.cos(a)*r*.4,690+Math.sin(a)*r*.4,z+250],[1290+Math.cos(a)*r,690+Math.sin(a)*r,h]],3,5));f.push(cushion([1290+Math.cos(a)*r,690+Math.sin(a)*r,h],[25,25,18],1,1,8))}put(merge(g),{color:'#4e7f4f'});put(merge(f),{color:'#f0c24b',shine:0})}
 // the grown-up's chair
 {const [x,y]=SEAT,H=SEATH;put(merge([...seatLegs.map(([a,b])=>cylinder([a,b,0],[x+(a-x)*.93,y+(b-y)*.93,H-18],14,12)),roundBox([x-212,y-212,H-24],[x+212,y+212,H],12,3),...[-1,1].map(s=>tube([[x+172,y+s*172,H-20],[x+196,y+s*176,H+220],[x+226,y+s*172,H+430]],13,10)),...[180,290,395].map(z=>roundBox([x+186+z*.06,y-172,H+z-26],[x+202+z*.06,y+172,H+z+26],8,2))]),{color:'#8a5f3a',grain:[.03,.03,.004],shine:.15})}
 // window, pictures, a clock, a lamp over the table
 const wx=[560,1330],wz=[1080,2060];put(merge([box([wx[0],W-24,wz[0]],[wx[1],W,wz[0]+38]),box([wx[0],W-24,wz[1]-38],[wx[1],W,wz[1]]),box([wx[0],W-24,wz[0]],[wx[0]+38,W,wz[1]]),box([wx[1]-38,W-24,wz[0]],[wx[1],W,wz[1]]),box([930,W-20,wz[0]],[960,W,wz[1]]),box([wx[0]-36,W-66,wz[0]-24],[wx[1]+36,W,wz[0]])]),{...back,color:'#fbf8f1'});put(box([wx[0]+38,W-6,wz[0]+38],[wx[1]-38,W-4,wz[1]-38]),{...back,color:'#cfe5ee',emit:.5,shine:0})
 for(const [x,z,w,h,c,d] of [[-1080,1500,300,380,'#f2d48c','#d98a5a'],[-740,1580,240,240,'#a9c9c4','#5f8f8b'],[-180,1520,300,300,'#f6efe0','#c9685a']]){put(roundBox([x-w/2,W-18,z-h/2],[x+w/2,W,z+h/2],5,2),{...back,color:'#f8f4ea'});put(box([x-w/2+18,W-20,z-h/2+18],[x+w/2-18,W-17,z+h/2-18]),{...back,color:c,shine:0});put(merge([cushion([x-w*.08,W-20,z-h*.08],[w*.22,2,h*.2],1,1,14),cushion([x+w*.14,W-21,z+h*.14],[w*.1,2,h*.1],1,1,12)]),{...back,color:d,shine:0})}
 // the tool mat, the box for used pads and the dish with clean ones
 {const m=mul(move(KS[0],KS[1],0),turnZ(90)),g=[];for(const s of Object.values(KIT))g.push(s.p);const xs=g.map(p=>p[0]),ys=g.map(p=>p[1]);put(roundBox([Math.min(...xs)-46,Math.min(...ys)-46,0],[Math.max(...xs)+48,Math.max(...ys)+44,1.4],.7,1),{color:'#3e5a57',model:m,shine:.05,cast:false})
  const fr=(s,w,d,h)=>{const M=mul(mul(m,move(s.p[0],s.p[1],0)),turnZ(s.a));return [M,merge([box([-w,-d,1],[w,d,3]),...[[-w,-d,-w+2.5,d],[w-2.5,-d,w,d],[-w,-d,w,-d+2.5],[-w,d-2.5,w,d]].map(([a,b,c,e])=>box([a,b,1],[c,e,h]))])]}
  let [M,b]=fr(KIT.used,29,38,13);put(b,{color:'#c9685a',model:M,shine:.2});look.usedM=M;[M,b]=fr(KIT.fresh,28,37,9);put(b,{color:'#f2f4f0',model:M,shine:.4});look.freshM=M}
}
/** The high chair and the child, in the frame of the chair. */
function highchair(){
 const parts=[],B=(g,o)=>{const p=put(g,o);parts.push(p);return p},leg=k=>[[(k&1?1:-1)*HC.foot[0],(k&2?1:-1)*HC.foot[1],0],[(k&1?1:-1)*HC.top[0],(k&2?1:-1)*HC.top[1],HC.seat]],wood={color:'#d8b27c',grain:[.02,.02,.004],shine:.16},S=HC.seat
 const on=(k,z)=>{const [a,b]=leg(k);return mix(a,b,z/S)}
 B(merge([...[0,1,2,3].map(k=>tube(leg(k),HC.r,12)),tube([on(0,265),on(2,265)],8,8),tube([on(1,265),on(3,265)],8,8),tube([on(2,300),on(3,300)],8,8),roundBox([-168,-262,HC.rest-8],[168,-150,HC.rest+8],7,2),...[-1,1].map(s=>tube([[s*150,-156,HC.rest],[s*158,-140,S-20]],8,8))]),wood)
 B(merge([0,1,2,3].map(k=>cushion([leg(k)[0][0],leg(k)[0][1],7],[17,17,9],1,.6,8))),{color:'#5b6b67'})
 B(merge([roundBox([-168,-148,S-8],[168,150,S+16],14,3)]),{color:'#f4f1e8',shine:.3})
 // the shell: a back that curves round to the arms
 {const P=[],I=[],n=22,m=7;for(let j=0;j<=m;j++)for(let i=0;i<=n;i++){const t=(-8+196*i/n)*D,z=S+10+(j/m)*(120+190*Math.pow(Math.max(0,Math.sin(t)),1.6)),f=1+.05*j/m;P.push(Math.cos(t)*158*f,Math.sin(t)*140*f-4,z)}for(let j=0;j<m;j++)for(let i=0;i<n;i++){const a=j*(n+1)+i;I.push(a,a+1,a+n+1,a+1,a+n+2,a+n+1)}const g={p:P,i:I};g.n=P3.normals(P,I);B(g,{color:'#f4f1e8',shine:.3})
  const e=[];for(let i=0;i<=n;i++){const t=(-8+196*i/n)*D;e.push([Math.cos(t)*166,Math.sin(t)*147-4,S+10+120+190*Math.pow(Math.max(0,Math.sin(t)),1.6)])}B(tube(e,8,8),{color:'#e59a8a',shine:.25})}
 B(merge([roundBox([-206,-352,HC.tray-14],[206,-104,HC.tray-2],22,3),tube([[-196,-114,HC.tray],[-196,-330,HC.tray],[-176,-346,HC.tray],[176,-346,HC.tray],[196,-330,HC.tray],[196,-114,HC.tray]],6,8)]),{color:'#f4f1e8',shine:.35})
 B(merge([-1,1].map(s=>roundBox([s*165-10,-140,HC.tray-40],[s*165+10,-90,HC.tray-6],5,2))),wood)
 B(lathe(0,-232,[[0,HC.tray],[46,HC.tray],[60,HC.tray+26],[55,HC.tray+26],[42,HC.tray+6],[0,HC.tray+6]],26),{color:'#7fb3ad',shine:.35});B(cushion([0,-232,HC.tray+17],[47,47,8],1,1,12),{color:'#e58fae',shine:.5})
 {const g=[],h=[];for(const [x,y] of [[-120,-200],[-96,-262],[118,-250],[92,-182],[-132,-288]])g.push(cushion([x,y,HC.tray+4],[4.2,4.2,4.2],1,1,6));for(const [x,y,a] of [[130,-205,30],[-90,-180,70]])h.push(cylinder([x-16*Math.cos(a*D),y-16*Math.sin(a*D),HC.tray+5],[x+16*Math.cos(a*D),y+16*Math.sin(a*D),HC.tray+5],5,9));B(merge(g),{color:'#5f9a3c'});B(merge(h),{color:'#e8b64c'})}
 // the child: one smooth surface each for the suit, the skin, the hair and the bib
 const M=move(0,14,S+14),{skin,bone,blend}=FIG,K=(g,o)=>{const p=put(g,o);p.kid=true;p.local=M;parts.push(p);return p}
 const both=f=>[f(1),f(-1)],suit=blend([bone([0,6,56],[0,8,150],78,66),bone([0,8,150],[0,4,196],66,50),...both(s=>bone([s*38,-10,42],[s*66,-138,38],46,33)),...both(s=>bone([s*66,-138,38],[s*62,-172,-78],33,25)),...both(s=>bone([s*30,2,196],[s*62,-4,202],38,33))],22)
 K(skin(suit,[-130,-215,-120],[130,110,250],8),{color:'#e2a63f',grain:[.16,.16,.16],shine:0})
 K(merge(both(s=>cushion([s*62,-192,-102],[24,40,20],.9,.9,12))),{color:'#f4f1e8',grain:[.3,.3,.3],shine:0})
 const bibF=p=>Math.max(suit(p)-7,-(suit(p)-2),p[1]+10,hyp(p[0]/64,(p[2]-150)/60)*60-60);K(skin(bibF,[-80,-110,70],[80,10,222],5),{color:'#8fc0b6',shine:.12})
 const hd=(g,o)=>{const p=K(g,o);p.head=true;return p},HZ=318,headF=blend([p=>(hyp(p[0]/.97,p[1]/.98,(p[2]-HZ)/1.02)-86)*.97,...both(s=>bone([s*34,-44,HZ-38],[s*30,-50,HZ-30],34,34)),bone([0,-84,HZ-18],[0,-90,HZ-20],7,9),...both(s=>bone([s*84,4,HZ-6],[s*88,6,HZ-22],13,11)),bone([0,4,HZ-110],[0,0,HZ-70],36,42)],14)
 hd(skin(headF,[-115,-115,190],[115,110,420],7),{color:'#e3b08f',shine:.03})
 const hairF=p=>Math.max(hyp(p[0]-0,p[1]-9,p[2]-HZ-7)-89,-(p[1]+30+Math.max(0,p[2]-HZ-30)*-1.05+Math.abs(p[0])*.12));hd(merge([skin(hairF,[-110,-110,230],[110,120,430],7),tube([[4,-6,HZ+92],[14,-16,HZ+112],[2,-30,HZ+116]],6,7),tube([[-4,0,HZ+92],[-16,-4,HZ+110],[-12,-20,HZ+120]],5,7)]),{color:'#8a5a34',shine:.08})
 hd(merge(both(s=>cushion([s*31,-81.5,HZ+4],[8.5,5,10],1,1,10))),{color:'#2b211c',shine:.7,cast:false});hd(merge(both(s=>cushion([s*28.6,-86,HZ+8],[2.4,1.6,2.6],1,1,6))),{color:'#ffffff',emit:.4,cast:false})
 hd(merge(both(s=>tube([[s*22,-83,HZ+25],[s*32,-81,HZ+29],[s*42,-75,HZ+26]],2.4,6))),{color:'#8a5a34',cast:false});hd(tube([[-19,-85,HZ-40],[-9,-89.5,HZ-46],[0,-91,HZ-48],[9,-89.5,HZ-46],[19,-85,HZ-40]],2.6,6),{color:'#b0523f',cast:false});hd(merge(both(s=>cushion([s*47,-76,HZ-26],[13,5,10],1,1,10))),{color:'#e79c86',shine:0,cast:false})
 hd(merge([cushion([24,-88,HZ-44],[7,3,5],1,1,8),cushion([-30,-85,HZ-36],[5,3,4],1,1,8)]),{color:'#eba3bb',shine:.3,cast:false})
 look.arms=[0,1].map(()=>[put(merge([tube([[0,0,0],[KU,0,0]],25,14),cushion([0,0,0],[27,27,27],1,1,12),cushion([KU,0,0],[25,25,25],1,1,12)]),{color:'#e2a63f',grain:[.16,.16,.16],shine:0}),put(merge([tube([[0,0,0],[KF*.55,0,0]],23,14),cushion([KF*.55,0,0],[23,23,23],1,1,12)]),{color:'#e2a63f',grain:[.16,.16,.16],shine:0}),put(merge([tube([[KF*.5,0,0],[KF,0,0]],16,12),cushion([KF+10,0,0],[21,17,14],.95,.95,12),cushion([KF+30,-7,-3],[13,7,7],1,1,8),cushion([KF+31,6,-3],[13,7,7],1,1,8),cushion([KF+8,17,-1],[12,7,7],1,1,8)]),{color:'#e3b08f',shine:.03})])
 look.chair=parts
}
/** Two bones from the child's shoulder to its hand. */
function showKid(){
 const base=mul(move(chair.x,chair.y,0),turnZ(chair.a)),M=mul(base,move(0,14,HC.seat+14)),nod=Math.sin(kid.t*1.3)*1.5
 for(const p of look.chair)p.model=!p.kid?base:p.head?mul(mul(mul(M,move(0,2,215)),mul(turnZ(kid.turn),turnX(8+nod))),move(0,-2,-215)):M
 for(const k of [0,1]){const s=k?-1:1,S=[SH0[0]*s,SH0[1],SH0[2]],h=kid.hands[k];let d=P3.sub(h,S),l=P3.len(d),m=Math.min(l,KU+KF-1),n=P3.norm(d);l=Math.max(m,40);const x=(KU*KU-KF*KF+l*l)/(2*l),y=Math.sqrt(Math.max(0,KU*KU-x*x)),pole=P3.norm(P3.sub([s*.8,.3,-.8],P3.mulS(n,P3.dot([s*.8,.3,-.8],n)))),E=P3.add(S,P3.add(P3.mulS(n,x),P3.mulS(pole,y))),H=P3.add(S,P3.mulS(n,l))
  const frame_=(a,b)=>{const u=P3.norm(P3.sub(b,a)),v=P3.norm(P3.cross([0,0,1],u)),w=P3.cross(u,v);return [...u,0,...v,0,...w,0,...a,1]};const A=frame_(S,E),F=frame_(E,H);look.arms[k][0].model=mul(M,A);look.arms[k][1].model=look.arms[k][2].model=mul(M,F)}
}
// ---- the food as a few meshes, each rebuilt when something in it moved
const TINT_={pea:'#5f9a3c',pasta:'#e8b64c',crumb:'#b98246',toast:'#a8692f',banana:'#f0dc92',mush:'#7fa851'}
const ball=(()=>{const g=cushion([0,0,0],[1,1,1],1,1,5);return {p:g.p,n:g.n,i:g.i}})(),stick=(()=>{const g=tube([[-1,0,0],[1,0,0]],1,8);return g})(),chip={p:box([-1,-1,-1],[1,1,1]).p,i:box([-1,-1,-1],[1,1,1]).i},slice=cylinder([0,0,-1],[0,0,1],1,14),crust=roundBox([-1,-1,-1],[1,1,1],.35,2)
function food(){
 look.food={};for(const [k,g] of [['pea',ball],['pasta',stick],['crumb',chip],['toast',crust],['banana',slice],['mush',ball]])look.food[k]={obj:put({p:g.p.slice(),i:g.i.slice(),...(k==='crumb'?{}:{n:g.n.slice()})},{color:TINT_[k],dynamic:true,shine:k==='pea'?.25:.05,cast:k!=='crumb'&&k!=='mush'}),g}
 const sp=merge([tube([[-62,0,0],[-20,0,1.5],[22,0,3]],4.2,8),cushion([44,0,2],[25,17,4.5],1,1,14)]);look.spoon=put(sp,{color:'#e2664f',shine:.35})
}
const turned=(b,yaw)=>{const m=turnZ(yaw);return b.where==='air'?mul(m,mul(lift(b.tip),turnX(b.tip*.7))):b.k==='pea'?mul(m,lift(b.tip%360)):m}
function showFood(){
 const base=P3.robotBase();const carried=b=>['tray','pan','claw'].includes(b.where)
 if(bitsDirty||bits.some(carried)){bitsDirty=false
  for(const [k,F] of Object.entries(look.food)){const P=[],N=[],I=[],G=F.g
   for(const b of bits){if(b.k!==k||b.where==='pad')continue
    let m;if(b.where==='floor'||b.where==='air'||b.where==='under')m=mul(move(b.p[0],b.p[1],b.p[2]),turned(b,b.yaw));else if(b.where==='claw')m=mul(shinNow(1),b.hold);else m=mul(base,mul(move(...b.rel),turnZ(b.ry||0)))
    const s=k==='pea'?[b.r,b.r,b.r]:k==='mush'?[8.5,7,.8]:k==='pasta'?[19,b.r,b.r]:k==='toast'?[24,9.5,6]:k==='banana'?[13,13,4]:[b.r*(1.1+b.hue*.7),b.r*1.15,b.r*(.7+b.hue*.4)],o=P.length/3
    for(let v=0;v<G.p.length;v+=3){const x=G.p[v]*s[0],y=G.p[v+1]*s[1],z=G.p[v+2]*s[2];P.push(m[0]*x+m[4]*y+m[8]*z+m[12],m[1]*x+m[5]*y+m[9]*z+m[13],m[2]*x+m[6]*y+m[10]*z+m[14]);if(G.n&&k!=='crumb'){const a=G.n[v],c=G.n[v+1],d=G.n[v+2];N.push(m[0]*a+m[4]*c+m[8]*d,m[1]*a+m[5]*c+m[9]*d,m[2]*a+m[6]*c+m[10]*d)}}
    for(const v of G.i)I.push(v+o)}
   F.obj.visible=I.length>0;if(I.length)P3.refresh(F.obj.mesh,{p:P,n:N.length?N:null,i:I})}
 }
 const s=bits.find(b=>b.k==='spoon');look.spoon.visible=!!s&&s.where!=='gone';if(s)look.spoon.model=s.where==='claw'?mul(shinNow(1),s.hold):s.where==='rest'?mul(base,s.rest):s.where==='hand'?mul(handM(0),s.hand):s.where==='table'?mul(move(720,556,TABLE.z+13),turnZ(20)):mul(move(...s.p),turned(s,s.yaw))
}
// ---- tools
function tools(){
 const grip={color:'#ff6a00',shine:.2},dark={color:'#2b2f33',shine:.2}
 look.brush=[put(merge([tube([[50,0,7.4],[74,0,7.4],[80,0,2],[80,0,-28]],3.7,10)]),grip),put(roundBox([-6.5,-BW,-34],[6.5,BW,-25],3,2),{color:'#f2f4f0',shine:.25,local:mul(move(78,0,0),turnZ(TURNED))}),put((()=>{const g=[];for(let y=-BW+2.5;y<BW;y+=4.6)for(const x of [-3.2,2.6])g.push(box([x-1.5,y-1.7,-50],[x+1.5,y+1.7,-33]));return merge(g)})(),{color:'#3f7f8a',shine:0,local:mul(move(78,0,0),turnZ(TURNED))})]
 look.wiper=[put(tube([[50,0,7.4],[74,0,7.4],[79,0,2],[78,0,-38]],3.7,10),grip),put(roundBox([-PADR+2,-PADW+2,-4],[PADR-2,PADW-2,2],2.5,2),dark)]
 const pad=roundBox([-PADR,-PADW,0],[PADR,PADW,4.4],2,3);look.pad=put(pad,{color:'#8cc4d6',grain:[.35,.35,.35],shine:0});look.fresh=[0,1].map(()=>put(pad,{color:'#8cc4d6',grain:[.35,.35,.35],shine:0}));look.used=[0,1,2].map(()=>put(pad,{color:'#8cc4d6',grain:[.35,.35,.35],shine:0}))
 // on the robot: the cradle, the cup, the rest for the spoon and the longer lip of the scoop
 const f=frames(0,CRADLE)[2],p=x=>at(f,[x,0,7.4]),post=q=>box([q[0]-3,q[1]-3,44],[q[0]+3,q[1]+3,q[2]-3.6]),r=frames(1,[18,112,-72,HOLD])[2],s=y=>at(r,[65,y,8]);look.fix=[put(merge([post(p(50)),post(p(72)),post(s(-26)),post(s(26))]),dark),
  put((()=>{const x0=6,x1=50,y0=-49,y1=-7,h=62;return merge([box([x0,y0,44],[x1,y1,45.5]),box([x0,y0,44],[x0+1.5,y1,h]),box([x1-1.5,y0,44],[x1,y1,h]),box([x0,y0,44],[x1,y0+1.5,h]),box([x0,y1-1.5,44],[x1,y1,h])])})(),{color:'#f2f4f0',shine:.3})]
 look.scoop=put(merge([box([94,-PAN.y,.1],[PAN.x1,PAN.y,.9]),...[-1,1].map(q=>box([68,q*PAN.y-.8,.1],[PAN.x1-3,q*PAN.y+.8,7]))]),{color:'#ff6a00',shine:.25})
}
const PADC=['#8cc4d6','#df93ac'],padColor=ml=>'#'+[1,3,5].map(k=>Math.round(parseInt(PADC[0].slice(k,k+2),16)*(1-ml)+parseInt(PADC[1].slice(k,k+2),16)*ml).toString(16).padStart(2,'0')).join('')
function showTools(){
 const base=P3.robotBase(),inC=mul(base,frames(0,CRADLE)[2]);for(const o of look.fix)o.model=base;look.scoop.model=mul(base,move(sim.drawer,0,0))
 const M=k=>tool.claw===k?shinNow(0):tool.cradle===k?inC:tool.at[k]
 {const m=M('brush');if(m)for(const o of look.brush)o.model=o.local?mul(m,o.local):m}
 {const m=M('wiper');if(m){look.wiper[0].model=m;const p=at(m,P_),yaw=Math.atan2(m[1],m[0])/D,flat=tool.claw==='wiper'&&p[2]<40||!!(tool.at.wiper),h=flat?mul(move(p[0],p[1],p[2]+4.4),turnZ(yaw)):mul(m,move(P_[0],0,P_[2]+4.4));look.wiper[1].model=mul(h,move(0,0,2));look.pad.visible=!!pads.on;look.pad.model=mul(h,move(0,0,-3.4));if(pads.on)tint(look.pad,pads.on.ml)}}
 look.fresh.forEach((o,k)=>{o.visible=k<pads.fresh;o.model=mul(look.freshM,move(0,0,3+k*4))});look.used.forEach((o,k)=>{const u=pads.used[k];o.visible=!!u;if(u){o.model=mul(look.usedM,move(0,0,3+k*4));tint(o,u.ml)}})
}
const tint=(o,ml)=>{const c=padColor(Math.min(1,ml/PADCAP*1.3));if(o.color!==c)o.paint(c)}
// ---- the yoghurt: outlines at two heights on the grid. The thick part is a mesh of its own; the smear is drawn see-through on top of the floor.
let film=null
function initWet(){
 look.wet=put({p:[0,0,-50,1,0,-50,0,1,-50],n:[0,0,1,0,0,1,0,0,1],i:[0,1,2]},{color:'#e58fae',dynamic:true,shine:.45,cast:false})
 if(!live)return;const p=gl.createProgram();for(const [t,s] of [[gl.VERTEX_SHADER,'layout(location=0) in vec4 v;uniform mat4 vp;out float a;void main(){a=v.w;gl_Position=vp*vec4(v.xyz,1.);}'],[gl.FRAGMENT_SHADER,'precision mediump float;in float a;out vec4 o;void main(){float k=clamp(a,0.,1.);o=vec4(vec3(.90,.62,.71)*k,k);}']]){const o=gl.createShader(t);gl.shaderSource(o,'#version 300 es\n'+s);gl.compileShader(o);if(!gl.getShaderParameter(o,gl.COMPILE_STATUS))throw Error(gl.getShaderInfoLog(o));gl.attachShader(p,o)}gl.linkProgram(p)
 film={p,vp:gl.getUniformLocation(p,'vp'),vao:gl.createVertexArray(),b:gl.createBuffer(),n:0};gl.bindVertexArray(film.vao);gl.bindBuffer(gl.ARRAY_BUFFER,film.b);gl.enableVertexAttribArray(0);gl.vertexAttribPointer(0,4,gl.FLOAT,false,0,0);gl.bindVertexArray(null)
}
function contour(iso,emit){                                // marching squares between cell centres, over the cells that are wet
 const H=wetH;let i0=NI,i1=0,j0=NJ,j1=0;for(const c of wet.cells){const i=(c[0]-GX0)/CELL,j=(c[1]-GY0)/CELL;i0=Math.min(i0,i-4);i1=Math.max(i1,i+4);j0=Math.min(j0,j-4);j1=Math.max(j1,j+4)}
 i0=Math.max(0,Math.floor(i0));j0=Math.max(0,Math.floor(j0));i1=Math.min(NI-2,Math.ceil(i1));j1=Math.min(NJ-2,Math.ceil(j1))
 for(let j=j0;j<=j1;j++)for(let i=i0,k=j*NI+i0;i<=i1;i++,k++){
  const a=H[k],b=H[k+1],c=H[k+NI+1],d=H[k+NI];if(a<iso&&b<iso&&c<iso&&d<iso)continue
  const x=GX0+(i+.5)*CELL,y=GY0+(j+.5)*CELL,Q=[[x,y,a],[x+CELL,y,b],[x+CELL,y+CELL,c],[x,y+CELL,d]],out=[];for(let q=0;q<4;q++){const s=Q[q],t=Q[(q+1)%4];if(s[2]>=iso)out.push(s);if((s[2]>=iso)!==(t[2]>=iso)){const u=(iso-s[2])/(t[2]-s[2]);out.push([s[0]+(t[0]-s[0])*u,s[1]+(t[1]-s[1])*u,iso])}}
  if(out.length>2)emit(out)
 }
}
function showWet(){
 if(!wet.dirty)return;wet.dirty=false;if(st.busy||blobs.length)survey()
 const P=[],N=[],I=[];contour(.3,o=>{const b=P.length/3;for(const [x,y,h] of o){P.push(x,y,.3+(h-.3)*1.15);const e=5,g=wet.at(x+e,y)-wet.at(x-e,y),f=wet.at(x,y+e)-wet.at(x,y-e);N.push(...P3.norm([-g*.32,-f*.32,1]))}for(let k=1;k<o.length-1;k++)I.push(b,b+k,b+k+1)})
 look.wet.visible=I.length>0;if(I.length&&P.length/3<65000)P3.refresh(look.wet.mesh,{p:P,n:N,i:I})
 const F=[];contour(SEEN*.6,o=>{const v=o.map(([x,y,h])=>[x,y,.25,h>.3?.75:.75*Math.min(1,Math.pow(h/.18,.6))]);for(let k=1;k<v.length-1;k++)F.push(...v[0],...v[k],...v[k+1])});if(film){film.n=F.length/4;gl.bindBuffer(gl.ARRAY_BUFFER,film.b);gl.bufferData(gl.ARRAY_BUFFER,new Float32Array(F),gl.DYNAMIC_DRAW)}
}
/** The see-through smear. The engine does not hand out its camera matrix, so it is worked out here once more. */
function drawFilm(){
 if(!film||!film.n)return
 const a=view.az*D,e=clamp(view.el,2,88)*D,ey=P3.add(view.at,P3.mulS([Math.cos(e)*Math.cos(a),Math.cos(e)*Math.sin(a),Math.sin(e)],view.dist)),n=Math.max(20,view.dist/40),f=view.dist*4+8000,t=1/Math.tan(view.fov*D/2),asp=stage.clientWidth/stage.clientHeight,F=P3.norm(P3.sub(view.at,ey)),s=P3.norm(P3.cross(F,[0,0,1])),u=P3.cross(s,F)
 const VP=mul([t/asp,0,0,0,0,t,0,0,0,0,(f+n)/(n-f),-1,0,0,2*f*n/(n-f),0],[s[0],u[0],-F[0],0,s[1],u[1],-F[1],0,s[2],u[2],-F[2],0,-P3.dot(s,ey),-P3.dot(u,ey),P3.dot(F,ey),1])
 gl.useProgram(film.p);gl.uniformMatrix4fv(film.vp,false,VP);gl.enable(gl.BLEND);gl.blendFunc(gl.ONE,gl.ONE_MINUS_SRC_ALPHA);gl.depthMask(false);gl.enable(gl.POLYGON_OFFSET_FILL);gl.polygonOffset(-1,-2);gl.bindVertexArray(film.vao);gl.drawArrays(gl.TRIANGLES,0,film.n);gl.bindVertexArray(null);gl.disable(gl.POLYGON_OFFSET_FILL);gl.depthMask(true);gl.disable(gl.BLEND)
}
const drops=[]
function showBlobs(){while(drops.length<4)drops.push(put(cushion([0,0,0],[12,9,9],1,1,8),{color:'#f3dfe3',shine:.4}));drops.forEach((o,k)=>{const b=blobs[k];o.visible=!!b;if(b)o.model=move(...b.p)})}
const VIEWS={Room:()=>({az:-104,el:21,dist:4300,at:[90,-60,430]}),'Under the chair':()=>({az:-98,el:15,dist:1900,at:[chair.x,chair.y-90,90]}),'At the tools':()=>({az:-68,el:30,dist:1250,at:[KS[0],KS[1]+100,40]}),'From above':()=>({az:-90,el:86,dist:4300,at:[0,-170,0]})}
const cam={follow:false,shown:0}
function setView(n){Object.assign(view,VIEWS[n]());cam.follow=false;if(stage.clientWidth<560)view.dist*=1.2;marks()}
function marks(){
 const s=(q,v)=>$(q).setAttribute('aria-pressed',v);$('#pause').textContent=app.paused?'Play':'Pause';s('#follow',cam.follow);s('#labels',scene.showLabels)
 document.querySelectorAll('#speeds button').forEach(b=>b.setAttribute('aria-pressed',b.textContent==='×'+app.speed));document.querySelectorAll('#colors button').forEach((b,k)=>b.setAttribute('aria-pressed',k===P3.finish))
}
const wake=()=>{if(app.paused){app.paused=false;marks()}}
/** The seat, the footrest and the legs of the child are left out of the picture while they hide what the robot does. */
function page(){
 P3.buttons('#views',Object.keys(VIEWS),setView);P3.buttons('#speeds',['×1','×2','×4'],n=>{app.speed=+n.slice(1);marks()});P3.buttons('#colors',['Clay','Sage','Graphite'],n=>{P3.finish=['Clay','Sage','Graphite'].indexOf(n);marks()})
 $('#steps').innerHTML=STEPS.map(s=>'<li>'+s+'</li>').join('')
 $('#pause').onclick=()=>{app.paused=!app.paused;marks()};$('#follow').onclick=()=>{cam.follow=!cam.follow;if(cam.follow){view.dist=Math.min(view.dist,1500);view.el=Math.max(view.el,20)}marks()};$('#labels').onclick=()=>{scene.showLabels=!scene.showLabels;marks()};$('#plus').onclick=()=>P3.zoom(1/1.2);$('#minus').onclick=()=>P3.zoom(1.2)
 $('#go').onclick=()=>{if(st.busy)return;wake();if(st.ended&&!bits.some(b=>b.where==='floor')&&wet.area<1){say('The floor is clean. Press Throw more food, or New random start.');return}if(st.ended)st.time=0;P3.run(job)}
 $('#stop').onclick=()=>{if(!st.busy){say('The robot is not working.');return}wake();P3.run(halt)}
 $('#more').onclick=()=>{wake();if(kid.queue.length<4){const l=FOOD.filter(k=>k!=='spoon'||!bits.some(b=>b.k==='spoon'&&b.where!=='table'));kid.queue.push(l[Math.floor(rnd()*l.length)]);if(!st.busy)say('More food is coming down.')}}
 $('#move').onclick=()=>{if(chair.go||st.what==='Getting out'||st.what==='Waiting'&&st.busy&&poseTo)return;wake();const again=st.busy;st.busy=true;P3.run(()=>clearOut(again))}
 $('#new').onclick=()=>{wake();deal();setView('Room')}
 scene.labels=[{text:'Scoop: a longer lip on its drawer',p:()=>at(P3.robotBase(),[PAN.x1-8,0,4]),dx:60,dy:60},{text:'Cup for big bits',p:()=>at(P3.robotBase(),[28,-28,62]),dx:50,dy:-70},{text:'Clean pads',p:()=>[...KIT.fresh.w,12],dx:30,dy:50},{text:'Used pads',p:()=>[...KIT.used.w,14],dx:-20,dy:-90},{text:'The spoon',p:()=>{const s=spoonNow();return s?s.p:null},dx:40,dy:-60},{text:'Food tray, 73 cm up',p:()=>chairWorld(180,-300,HC.tray),dx:60,dy:-40},{text:'Brush',p:()=>{const m=tool.claw==='brush'?shinNow(0):tool.cradle==='brush'?mul(P3.robotBase(),frames(0,CRADLE)[2]):tool.at.brush;return m&&at(m,[78,0,-30])},dx:-120,dy:-60}]
 app.speed=2;marks()
}
app.frame=dt=>{
 if(poseDirty){poseDirty=false;who.pose(pose)}
 showKid();showTools();showFood();showWet();showBlobs()
 if(cam.follow){const b=at(P3.robotBase(),[70,0,0]),k=1-Math.exp(-dt/.5);view.at=[view.at[0]+(b[0]-view.at[0])*k,view.at[1]+(b[1]-view.at[1])*k,view.at[2]+(60-view.at[2])*k]}
 if(performance.now()-cam.shown>200){cam.shown=performance.now()
  const n=bits.filter(b=>b.where==='floor'||b.where==='under'||b.where==='air').length,c=w=>bits.filter(b=>b.where===w).length
  P3.stats([['Bits on the floor',n],['In the scoop',c('pan')+(seated.on?bits.filter(b=>b.inPan&&b.where==='floor').length:0)],['In the cup',c('tray')],['Wet places',wet.places],['Yoghurt on the floor',wet.ml.toFixed(1)+' ml'],['Pads used',pads.n],['Bits stepped or sat on',st.satOn+st.squashed],['Steps in the wet',st.wetSteps],['Time',clock(st.time)],['Now',st.what]])}
}
app.overlay=()=>drawFilm()
bot.ground=()=>0
if(live){room();highchair();who.build();food();tools();initWet();scene.centre=[0,0,250];scene.radius=1900;scene.sky='#f0e3cd';scene.sun=P3.norm([-.5,-.7,1.1]);page();deal();Object.assign(view,{min:350,max:8000});setView('Room')}
P3.start()
return {st,bits:()=>bits,wet,pads,tool,kid,chair,head,job,halt,clearOut,deal,report,nav,survey,pose:()=>pose,who,sweepsAt,posts,set seed(v){seed=v|0}}
})()
if(typeof module!=='undefined'&&module)module.exports=HIGHCHAIR
