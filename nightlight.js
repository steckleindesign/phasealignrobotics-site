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
return {make,lerp,solvePose,CAPS,UA,FA,HN}
})()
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
/** Every shape that stays where it is, handed one by one to add(shape, colour, options). */
function homeShapes(add){
 const from={north:e=>e[1]>Y1,south:e=>e[1]<Y0,west:e=>e[0]<X0,east:e=>e[0]>X1},quad=(x0,y0,x1,y1,z=0)=>({p:[x0,y0,z,x1,y0,z,x1,y1,z,x0,y1,z],i:[0,1,2,0,2,3]})
 let r=7;const dice=()=>{r=(r*16807)%2147483647;return r/2147483647}
 add(quad(X0,Y0,X1,Y1,-1.6),'#6d5a43',{floor:true,fine:240})
 // boards in the bedroom and the hall, tiles in the bathroom and the kitchen
 for(let y=Y0;y<Y1;y+=125){let x=X0-dice()*700;const end=y+62>HALLN+50?-50:2650;while(x<end){const l=650+dice()*750,a=Math.max(x,X0),b=Math.min(x+l,end);if(b>a+4)add(quad(a+1,y+1,b-1,Math.min(Y1,y+125)-1),['#c49a67','#ba8f5c','#cda474'][Math.floor(dice()*3)],{floor:true,fine:95,grain:[.002,.04,.5]});x+=l}}
 const tiles=(x0,y0,x1,y1,s,c)=>{for(let x=x0;x<x1;x+=s)for(let y=y0;y<y1;y+=s)add(quad(x+2,y+2,Math.min(x1,x+s)-2,Math.min(y1,y+s)-2),c[Math.floor(dice()*c.length)],{floor:true,fine:95,shine:.12})}
 tiles(0,HALLN+50,2650,Y1,200,['#c8d2d2','#c1cccc','#cfd8d7']);tiles(2650,Y0,X1,Y1,300,['#d5cfc0','#cec7b7','#dad5c8'])
 for(const [x0,y0,x1,y1,w] of walls){
  const h=from[w];if(h)add(box([x0,y0,0],[x1,y1,WALL_H]),'#e9e3d6',{hide:h,key:w,shine:0,fine:170})
  add(box([x0,y0,0],[x1,y1,110]),'#d9d2c3',{hide:h?e=>!h(e):null,key:'low'+w,shine:0,fine:120})
 }
 const N={hide:from.north,key:'n'},W={hide:from.west,key:'w'},E={hide:from.east,key:'e'}
 for(const [a,b] of [[X0,-100],[0,2600],[2700,X1]])add(box([a,Y1-14,0],[b,Y1,90]),'#f3efe6',{...N,shine:.05})
 // bed: base, mattress, headboard; bedside table; a chest of drawers
 add(roundBox([BED.x0,BED.y0,40],[BED.x1,BED.y1,300],14,2),'#a77b4e',{grain:[.004,.05,.05],shine:.1});add(roundBox([BED.x0-20,BED.y1-20,0],[BED.x1+20,BED.y1+15,980],14,2),'#9b6f44',{grain:[.004,.05,.05],shine:.1})
 add(roundBox([BED.x0+10,BED.y0+10,300],[BED.x1-10,BED.y1-25,BED.z],50,4),'#f1ece1',{shine:0,fine:90})
 add(merge([roundBox([STAND[0],STAND[1],120],[STAND[2],STAND[3],520],8,2),...[[STAND[0]+30,STAND[1]+30],[STAND[2]-30,STAND[1]+30],[STAND[0]+30,STAND[3]-30],[STAND[2]-30,STAND[3]-30]].map(([x,y])=>box([x-14,y-14,0],[x+14,y+14,125]))]),'#b9864f',{grain:[.004,.05,.05],shine:.1});add(box([STAND[0]+20,STAND[1]-6,330],[STAND[2]-20,STAND[1]-1,500]),'#a87843')
 add(merge([roundBox([-3390,-1490,60],[-2310,-1060,760],8,2),box([-3370,-1470,0],[-2330,-1080,62])]),'#8a9a8c',{shine:.08});for(let k=0;k<3;k++)add(box([-3370,-1062,90+k*222],[-2330,-1052,290+k*222]),'#94a596',{shine:.08})
 // the bedroom door, open against the wall
 add(box([-146,DOOR1[1]+5,8],[-106,DOOR1[1]+815,2000]),'#ece7da',{hide:()=>true,key:'d'});add(box([-146,DOOR1[1]+5,8],[-106,DOOR1[1]+815,112]),'#ece7da',{key:'dl'})
 for(const y of DOOR1)add(box([-112,y===DOOR1[0]?y-45:y,0],[12,y===DOOR1[0]?y:y+45,116]),'#f3efe6',{key:'f'});for(const x of DOOR2)add(box([x===DOOR2[0]?x-45:x,HALLN-12,0],[x===DOOR2[0]?x:x+45,HALLN+112,116]),'#f3efe6',{key:'f'})
 // bathroom
 add(merge([roundBox([TUB[0],TUB[1],0],[TUB[2],TUB[1]+70,540],20,2),roundBox([TUB[0],TUB[3]-70,0],[TUB[2],TUB[3],540],20,2),roundBox([TUB[0],TUB[1],0],[TUB[0]+70,TUB[3],540],20,2),roundBox([TUB[2]-90,TUB[1],0],[TUB[2],TUB[3],540],20,2),box([TUB[0]+40,TUB[1]+40,100],[TUB[2]-40,TUB[3]-40,130])]),'#f4f5f3',{shine:.3,fine:120})
 add(merge([roundBox([BASIN[0],BASIN[1],560],[BASIN[2],BASIN[3],830],30,3)]),'#f4f5f3',{shine:.3});add(roundBox([BASIN[0]+40,BASIN[1]+30,60],[BASIN[2]-40,BASIN[3],560],8,2),'#8fa39b',{shine:.08});add(tube([[1690,1470,830],[1690,1470,960],[1690,1400,985],[1690,1340,960]],12,8),'#b9c0c4',{shine:.6})
 const lx=(LOO[0]+LOO[2])/2;add(merge([cushion([lx,1130,300],[185,250,115],.85,.8,18),roundBox([lx-100,1010,0],[lx+100,1400,260],50,3),roundBox([lx-190,1330,380],[lx+190,1495,800],24,3)]),'#f4f5f3',{shine:.3,fine:90});add(cushion([lx,1110,418],[180,225,14],.85,.7,18),'#e3e4e0',{shine:.2})
 // kitchen
 add(box([COUNTER[0],COUNTER[1]+50,0],[COUNTER[2],COUNTER[3],100]),'#4c544f');add(box([COUNTER[0],COUNTER[1]+22,100],[COUNTER[2],COUNTER[3]-2,860]),'#7d9084');for(let k=0;k<4;k++){const a=COUNTER[0]+k*475;add(roundBox([a+4,COUNTER[1]+4,105],[a+471,COUNTER[1]+22,855],4,1),'#93a89a',{shine:.08});add(box([a+410,COUNTER[1]-12,640],[a+418,COUNTER[1]-3,780]),'#d8d2c0')}
 add(roundBox([COUNTER[0]-6,COUNTER[1]-20,862],[COUNTER[2],COUNTER[3]-1,900],4,1),'#c9b08a',{shine:.15,grain:[.004,.05,.05]})
 add(merge([cylinder([3640,1180,902],[3640,1180,1050],78,22),cylinder([3640,1180,1050],[3640,1180,1070],60,20),tube([[3706,1180,1000],[3745,1180,1050]],13,8),tube([[3575,1180,1060],[3530,1180,1050],[3530,1180,940],[3570,1180,930]],9,8)]),'#c94f3d',{shine:.5});for(const [x,c] of [[3880,'#e8c15a'],[3980,'#5d7d8c']])add(merge([cylinder([x,1130,902],[x,1130,995],38,18),ring([x+44,1130,950],24,6,[0,1,0],16)]),c,{shine:.3})
 add(roundBox([DINER[0],DINER[1],715],[DINER[2],DINER[3],745],8,2),'#b98d5a',{grain:[.004,.05,.05],shine:.12});for(const [x,y] of [[DINER[0]+30,DINER[1]+30],[DINER[2]-30,DINER[1]+30],[DINER[0]+30,DINER[3]-30],[DINER[2]-30,DINER[3]-30]])add(box([x-22,y-22,0],[x+22,y+22,716]),'#a77b4e')
 // window over the bed's far side, pictures
 add(merge([box([-3400,-560,880],[-3386,-500,1980]),box([-3400,500,880],[-3386,560,1980]),box([-3400,-560,1920],[-3386,560,1980]),box([-3400,-590,850],[-3340,590,885]),box([-3400,-12,880],[-3390,12,1980])]),'#f3efe6',{...W,shine:.05})
 add(box([-1500,Y1-16,1200],[-950,Y1-1,1600]),'#3a332c',N);add(box([-1470,Y1-18,1230],[-980,Y1-16,1570]),'#d9b48a',N);add(box([-1400,Y1-19,1230],[-1200,Y1-18,1440]),'#7d9aa0',N)
 add(box([4100,Y1-330,1450],[5190,Y1-1,2100]),'#93a89a',N)
}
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
const who=FIG.make({shirt:'#c7b9d6',trousers:'#c7b9d6',collar:'#f0ebe0',hair:'#8d8a88',skin:'#d3a183',socks:'#d3a183',bun:true});who.vis=true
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
let pMain,pDepth,bodyParts,moonBlock,moonAge=0
function prog(vs,fs){const p=gl.createProgram();for(const [type,src] of [[gl.VERTEX_SHADER,vs],[gl.FRAGMENT_SHADER,fs]]){const s=gl.createShader(type);gl.shaderSource(s,'#version 300 es\n'+src);gl.compileShader(s);if(!gl.getShaderParameter(s,gl.COMPILE_STATUS))throw Error(gl.getShaderInfoLog(s));gl.attachShader(p,s)}gl.linkProgram(p);if(!gl.getProgramParameter(p,gl.LINK_STATUS))throw Error(gl.getProgramInfoLog(p));const u={};return {p,u:n=>u[n]??(u[n]=gl.getUniformLocation(p,n))}}
function initLight(){
 pMain=prog(`layout(location=0) in vec3 vertex; layout(location=1) in vec3 normal;
 uniform mat4 model,vp; uniform float unit; out vec3 p,n,o;
 void main(){o=vertex*unit;vec4 w=model*vec4(o,1.);p=w.xyz;n=mat3(model)*normal;gl_Position=vp*w;}`,`precision highp float; precision highp sampler2DShadow;
 in vec3 p,n,o; out vec4 pixel;
 uniform vec3 color,eyepos,moon,grain; uniform float smoothed,emit,shine,on; uniform mat4 moonM,lampM[2]; uniform vec3 lampP[2],lampA[2]; uniform float cd;
 uniform sampler2DShadow moonS,lampS0,lampS1;
 float hash(vec3 q){return fract(sin(dot(q,vec3(127.1,311.7,74.7)))*43758.5453);}
 float noise(vec3 q){vec3 i=floor(q),f=fract(q);f=f*f*(3.-2.*f);
  return mix(mix(mix(hash(i),hash(i+vec3(1,0,0)),f.x),mix(hash(i+vec3(0,1,0)),hash(i+vec3(1,1,0)),f.x),f.y),mix(mix(hash(i+vec3(0,0,1)),hash(i+vec3(1,0,1)),f.x),mix(hash(i+vec3(0,1,1)),hash(i+vec3(1,1,1)),f.x),f.y),f.z);}
 float seen(sampler2DShadow s,mat4 m,vec3 q,vec2 e,float b){vec4 l=m*vec4(q,1.);if(l.w<=0.)return 0.;vec3 c=l.xyz/l.w*.5+.5;if(c.x<0.||c.x>1.||c.y<0.||c.y>1.||c.z>1.)return 1.;float v=0.;for(int x=-1;x<=1;x++)for(int y=-1;y<=1;y++)v+=texture(s,vec3(c.xy+vec2(x,y)*e,c.z-b));return v/9.;}
 vec3 lamp(int k,sampler2DShadow s,vec3 N,vec3 V){
  vec3 d=p-lampP[k];float r=length(d);d/=r;float c=-dot(d,N);if(c<=0.||r>4000.||cd*on<.001)return vec3(0.);
  float el=degrees(asin(clamp(d.z,-1.,1.))),az=degrees(acos(clamp(dot(normalize(d.xy),lampA[k].xy),-1.,1.)));
  float I=cd*on*(1.-smoothstep(${CUT[1].toFixed(1)},${CUT[0].toFixed(1)},el))*(1.-smoothstep(${WIDE[0].toFixed(1)},${WIDE[1].toFixed(1)},az))*min(1.,pow(.1564/max(.02,-d.z),2.));
  if(I<.001)return vec3(0.);
  float E=I*c/(r*r)*1e6*seen(s,lampM[k],p+N*5.,vec2(1./1024.,1./512.),.00004);
  return vec3(1.25,.80,.42)*(E*.30+shine*E*.5*pow(max(dot(N,normalize(V-d)),0.),30.));}
 void main(){
  vec3 V=normalize(eyepos-p),N=smoothed>.5?normalize(n):normalize(cross(dFdx(p),dFdy(p)));if(dot(N,V)<0.)N=-N;
  vec3 c=color;if(grain.x+grain.y+grain.z>0.)c*=.84+.22*(noise(o*grain)*.65+noise(o*grain*2.7)*.35);
  float m=max(dot(N,moon),0.);if(m>0.)m*=seen(moonS,moonM,p+N*8.,vec2(1./2048.),.0012);
  vec3 l=mix(vec3(.034,.039,.060),vec3(.060,.080,.132),.5+.5*N.z)*(1.+.25*dot(N,normalize(vec3(.4,-.7,.3))))+vec3(.20,.27,.43)*m;
  l+=lamp(0,lampS0,N,V)+lamp(1,lampS1,N,V);
  l=c*l+c*emit;l=l/(1.+l*.28);pixel=vec4(pow(l,vec3(1./2.2)),1.);}`)
 pDepth=prog(`layout(location=0) in vec3 vertex; uniform mat4 model,vp; uniform float unit; void main(){gl_Position=vp*model*vec4(vertex*unit,1.);}`,`precision highp float; void main(){}`)
 for(const [k,[w,h]] of Object.entries(MAPS)){
  const t=gl.createTexture();gl.bindTexture(gl.TEXTURE_2D,t);gl.texStorage2D(gl.TEXTURE_2D,1,gl.DEPTH_COMPONENT24,w,h);for(const [a,b] of [[gl.TEXTURE_MIN_FILTER,gl.LINEAR],[gl.TEXTURE_MAG_FILTER,gl.LINEAR],[gl.TEXTURE_WRAP_S,gl.CLAMP_TO_EDGE],[gl.TEXTURE_WRAP_T,gl.CLAMP_TO_EDGE],[gl.TEXTURE_COMPARE_MODE,gl.COMPARE_REF_TO_TEXTURE],[gl.TEXTURE_COMPARE_FUNC,gl.LEQUAL]])gl.texParameteri(gl.TEXTURE_2D,a,b)
  const f=gl.createFramebuffer();gl.bindFramebuffer(gl.FRAMEBUFFER,f);gl.framebufferTexture2D(gl.FRAMEBUFFER,gl.DEPTH_ATTACHMENT,gl.TEXTURE_2D,t,0);gl.drawBuffers([gl.NONE]);gl.readBuffer(gl.NONE);maps[k]={t,f,w,h}
 }
 gl.bindFramebuffer(gl.FRAMEBUFFER,null)
 const graphite={'#bd7558':'#41464b','#484644':'#303439','#e6cfaf':'#595f65','#b04a29':'#697077'}
 bodyParts=robot.meshes.map(([name,c,s],i)=>{const m=P3.upload({p:cpu[i].v,i:cpu[i].f});m.colors=[c,s,graphite[c]??c].map(P3.lin);m.name=name;return m})
}
const NO=[0,0,0],brick=robot.meshes.findIndex(m=>m[0]==='brick'),drawer_=robot.meshes.findIndex(m=>m[0]==='drawer')
function passN(q,list,moonPass,eye_){
 const one=(m,model,o,rgb_)=>{gl.uniformMatrix4fv(q.u('model'),false,model);gl.uniform1f(q.u('unit'),m.unit);if(q===pMain){gl.uniform3fv(q.u('color'),rgb_);gl.uniform1f(q.u('smoothed'),m.smooth?1:0);gl.uniform3fv(q.u('grain'),o?o.grain:NO);gl.uniform1f(q.u('emit'),o?o.emit:0);gl.uniform1f(q.u('shine'),o?o.shine:.16)}gl.bindVertexArray(m.vao);gl.drawElements(gl.TRIANGLES,m.count,m.type,0)}
 for(const o of list){if(!o.visible)continue;if(q===pDepth?!o.cast||moonPass&&o.wall||!moonPass&&o.lampPart:o.hide&&o.hide(eye_))continue;one(o.mesh,o.model,o,o.rgb)}
 if(moonPass){one(moonBlock,P3.ONE);return}
 const base=P3.robotBase(),f=sim.q.map((j,i)=>frames(i,j));for(const [id,i,g] of robot.rig)if(id!==brick)one(bodyParts[id],i<0?base:mul(base,f[i][g]),null,bodyParts[id].colors[P3.finish])
}
function render(){
 const W=stage.clientWidth,H=stage.clientHeight,a=view.az*D,e=clamp(view.el,2,88)*D,eye_=P3.add(view.at,P3.mulS([Math.cos(e)*Math.cos(a),Math.cos(e)*Math.sin(a),Math.sin(e)],view.dist)),t=Math.tan(view.fov*D/2)
 const VP=mul(persp_(t*W/H,t,Math.max(20,view.dist/40),view.dist*4+8000),look_(eye_,view.at,[0,0,1])),mid=[-1000,0,300],MM=mul(ortho_(3300,2600,10,9000),look_(P3.add(mid,P3.mulS(MOON,4500)),mid,[0,0,1]))
 gl.disable(gl.BLEND);gl.enable(gl.DEPTH_TEST);gl.useProgram(pDepth.p);gl.enable(gl.POLYGON_OFFSET_FILL)
 const LM=[0,1].map(k=>{const p=lampPos(k),an=(sim.pose[2]+LAMPS[k].a)*D,dn=30*D;return mul(persp_(Math.tan(74*D),Math.tan(34*D),14,4200),look_(p,P3.add(p,[Math.cos(an)*Math.cos(dn),Math.sin(an)*Math.cos(dn),-Math.sin(dn)]),[0,0,1]))})
 const shadow=(m,M,moonPass)=>{gl.bindFramebuffer(gl.FRAMEBUFFER,m.f);gl.viewport(0,0,m.w,m.h);gl.clear(gl.DEPTH_BUFFER_BIT);gl.uniformMatrix4fv(pDepth.u('vp'),false,M);passN(pDepth,mine,moonPass)}
 gl.polygonOffset(1.5,3);if(moonAge--<=0){shadow(maps.moon,MM,true);moonAge=8}
 gl.polygonOffset(1,2);if(st.on>.005)for(const k of [0,1])shadow(maps['lamp'+k],LM[k],false)
 gl.disable(gl.POLYGON_OFFSET_FILL);gl.bindFramebuffer(gl.FRAMEBUFFER,null);gl.viewport(0,0,canvas.width,canvas.height);gl.clearColor(.05,.075,.115,1);gl.clear(gl.COLOR_BUFFER_BIT|gl.DEPTH_BUFFER_BIT)
 gl.useProgram(pMain.p);gl.uniformMatrix4fv(pMain.u('vp'),false,VP);gl.uniformMatrix4fv(pMain.u('moonM'),false,MM);gl.uniform3fv(pMain.u('eyepos'),eye_);gl.uniform3fv(pMain.u('moon'),MOON);gl.uniform1f(pMain.u('on'),st.on);gl.uniform1f(pMain.u('cd'),CD[level])
 gl.uniformMatrix4fv(pMain.u('lampM[0]'),false,new Float32Array([...LM[0],...LM[1]]));gl.uniform3fv(pMain.u('lampP[0]'),new Float32Array([...lampPos(0),...lampPos(1)]));gl.uniform3fv(pMain.u('lampA[0]'),new Float32Array([0,1].flatMap(k=>{const an=(sim.pose[2]+LAMPS[k].a)*D;return [Math.cos(an),Math.sin(an),0]})))
 ;[['moonS','moon'],['lampS0','lamp0'],['lampS1','lamp1']].forEach(([u,k],n)=>{gl.activeTexture(gl.TEXTURE0+n);gl.bindTexture(gl.TEXTURE_2D,maps[k].t);gl.uniform1i(pMain.u(u),n)});passN(pMain,mine,false,eye_);gl.activeTexture(gl.TEXTURE0);gl.bindVertexArray(null)
}
// ---- what there is to draw
let cover,hood=[],glow=[],mesh={},bathDoor,tail
const cam={follow:true,shown:0,view:'Bedroom'}
function drawHome(){
 const groups=new Map();homeShapes((g,c,o={})=>{const k=[c,o.key||'',o.shine??'',(o.grain||[]).join()].join('|');if(!groups.has(k))groups.set(k,{c,o,l:[]});groups.get(k).l.push(g)})
 for(const {c,o,l} of groups.values()){const wallish=/^(n|w|e|north|south|west|east|d)$/.test(o.key||'');putN(merge(l),{color:c,shine:o.shine??.03,grain:o.grain||[0,0,0],hide:o.hide,cast:!o.floor&&!wallish,wall:/^low/.test(o.key||'')})}
 putN({p:[-3398,-500,885,-3398,500,885,-3398,500,1920,-3398,-500,1920],i:[0,1,2,0,2,3]},{color:'#5f7fc0',emit:.75,cast:false,shine:0,hide:e=>e[0]<X0})
 putN(roundBox([-1560,-560,0],[-820,900,3],1.5,1),{color:'#8fb0b5',shine:0,grain:[.09,.09,.09],cast:false})
 putN(merge([roundBox([-2180,-1330,0],[-1920,-1130,4],2,1),roundBox([-2200,-1330,0],[-2182,-1130,120],8,2)]),{color:'#e9e6dc'});putN(box([-2181.5,-1240,80],[-2180,-1220,84]),{color:'#94edbd',emit:.8,cast:false})
 putN(cushion([-2300,1255,BED.z+48],[270,185,62],.55,1.15,18),{color:'#f7f3ea',shine:0});putN(roundBox([DOOR2[0],HALLN+10,0],[DOOR2[1],HALLN+90,14],5,2),{color:'#caa06c',shine:.15})
 bathDoor=putN(box([DOOR2[0]+4,HALLN+30,14],[DOOR2[1]-4,HALLN+70,112]),{color:'#ece7da'})
 // what throws the moon's shadows: full walls, a ceiling, and a window left open
 const full=walls.filter(w=>w[4]!=='west').map(w=>box([w[0],w[1],0],[w[2],w[3],WALL_H])),W=[X0-100,X0];moonBlock=P3.upload(merge([...full,box([X0-100,Y0-100,WALL_H],[X1+100,Y1+100,WALL_H+50]),box([W[0],Y0,0],[W[1],Y1,885]),box([W[0],Y0,1920],[W[1],Y1,WALL_H]),box([W[0],Y0,885],[W[1],-500,1920]),box([W[0],500,885],[W[1],Y1,1920]),box([X0-40,-14,885],[X0,14,1920]),box([X0-40,-500,1390],[X0,500,1415])]))
}
function drawThings(){
 cover=putN({p:new Float32Array(3*CW*CH),n:new Float32Array(3*CW*CH),i:coverIdx},{color:'#7e93b8',dynamic:true,shine:0,grain:[.05,.05,.05]})
 hood=[0,1].map(k=>{const f=k?-1:1,[x,,z]=LAMPS[k].at;return putN(merge([roundBox([Math.min(x-f*10,x+f*9),-17,z+7],[Math.max(x-f*10,x+f*9),17,z+12],2,2),roundBox([Math.min(x-f*10,x-f*6),-17,z-9],[Math.max(x-f*10,x-f*6),17,z+9],1.5,1),k?roundBox([-68,-6,56],[-60,6,100],2,1):roundBox([64,-6,62],[78,6,70],2,1)]),{color:'#30353a',shine:.3,lampPart:true})})
 glow=[0,1].map(k=>{const f=k?-1:1,[x,,z]=LAMPS[k].at;return putN(box([Math.min(x-f*5,x+f*1),-13,z-5],[Math.max(x-f*5,x+f*1),13,z+6]),{color:'#ffd08a',cast:false,shine:0})})
 const slip=g=>merge([roundBox([-115,-44,0],[115,44,18],8,2),tube([[10,-42,12],[28,-33,48],[34,0,58],[28,33,48],[10,42,12]],16,8),tube([[45,-42,12],[64,-30,42],[68,0,50],[64,30,42],[45,42,12]],15,8)])
 mesh={car:[putN(merge([roundBox([-55,-30,14],[55,30,42],8,2),roundBox([-28,-26,38],[30,26,62],8,2)]),{color:'#c8452f',shine:.4}),putN(merge([[-34,-32],[34,-32],[-34,24],[34,24]].map(([x,y])=>cylinder([x,y,14],[x,y+8,14],14,14))),{color:'#23262a'})],
  ball:[putN(cushion([0,0,0],[55,55,55],1,1,16),{color:'#e2b13c',shine:.3}),putN(P3.ring([0,0,0],54,4,[.3,1,.2],30),{color:'#3a6ea5'})],bricks:[putN(merge([roundBox([-60,-30,0],[4,2,22],2,1),roundBox([10,-10,0],[58,40,22],2,1)]),{color:'#3f7fbf',shine:.3}),putN(merge([P3.moved(roundBox([-32,-16,0],[32,16,22],2,1),mul(move(-14,34,0),turnZ(25))),P3.moved(roundBox([-32,-16,22],[32,16,44],2,1),mul(move(-20,-12,0),turnZ(12)))]),{color:'#d6a92b',shine:.3})],
  slipper:[putN(slip(),{color:'#b5573f',shine:0})],shoe:[putN(merge([roundBox([-125,-44,0],[125,44,24],12,2),roundBox([-123,-42,18],[-10,42,84],20,3),roundBox([-50,-41,16],[121,41,56],20,3)]),{color:'#51708a',shine:.1})],book:[putN(roundBox([-100,-72,0],[100,72,32],3,1),{color:'#8a5a96',shine:.1}),putN(box([-97,-74,5],[102,69,27]),{color:'#efe8d6'})],
  basket:[putN(merge([...[0,1,2,3,4,5].map(k=>{const r=175+k*9,z=20+k*60;return P3.ring([0,0,z],r,9,[0,0,1],30)}),...Array.from({length:18},(_,k)=>{const a=k/18*2*Math.PI;return tube([[175*Math.cos(a),175*Math.sin(a),0],[222*Math.cos(a),222*Math.sin(a),322]],6,5)}),cylinder([0,0,2],[0,0,14],175,26)]),{color:'#c79a5f',shine:.05}),putN(cushion([0,0,250],[190,190,95],.85,.8,14),{color:'#d8d4ea',shine:0})],
  dog:[putN(merge([cushion([-30,0,95],[250,150,105],.95,.95,18),cushion([-190,70,72],[120,95,78],1,1,12),tube([[120,60,90],[205,95,95],[262,70,78]],72,12),cushion([262,40,74],[78,58,56],1,1,12),tube([[290,20,62],[345,0,48]],32,9),tube([[60,-120,34],[160,-150,28],[235,-120,26]],30,8),tube([[-120,-130,34],[-30,-165,28],[40,-150,26]],30,8)]),{color:'#a9794a',shine:.02,grain:[.05,.05,.05]}),putN(merge([cushion([240,92,78],[42,18,52],1,1,10),cushion([228,-14,82],[40,18,48],1,1,10),cushion([372,-8,48],[13,16,12],1,1,8)]),{color:'#5b3d28',shine:.1})]}
 tail=putN(tube([[0,0,0],[-70,20,-8],[-130,70,-20],[-150,130,-28]],20,8),{color:'#a9794a',shine:.02})
}
const CW=46,CH=52,heights=new Float32Array(CW*CH).fill(BED.z);let flung=0,fresh=true
const coverIdx=(()=>{const i=[];for(let b=0;b<CH-1;b++)for(let a=0;a<CW-1;a++){const k=b*CW+a;i.push(k,k+1,k+CW+1,k,k+CW+1,k+CW)}return i})()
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
 refresh(cover.mesh,{p:P,n:P3.normals(P,coverIdx)})
}
const people=[]
function show(dt){
 if(cam.seed!==st.seed+(st.alone?.5:0)){cam.seed=st.seed+(st.alone?.5:0);fresh=true;flung=0;heights.fill(BED.z);moonAge=0}
 who.pose(body);who.show(who.vis);const still=me.mode==='asleep'&&flung<.01&&cam.stillFor>1;cam.stillFor=me.mode==='asleep'?(cam.stillFor||0)+dt:0;if(!still)coverStep(Math.min(.05,dt*app.speed+.001))
 const B=P3.robotBase();for(const o of [...hood,...glow]){o.model=B;o.visible=!st.alone}for(const o of glow)o.emit=st.on*2.2+.02;bathDoor.visible=!!me.shut
 for(const [k,l] of Object.entries(mesh)){const t=things.find(q=>q.kind===k);for(const o of l){o.visible=!!t;if(t)o.model=k==='ball'?mul(move(t.p[0],t.p[1],55),mul(turnZ(t.a),lift(t.roll||0))):mul(move(t.p[0],t.p[1],0),turnZ(t.a))}}
 const d=things.find(q=>q.kind==='dog');tail.visible=!!d;if(d)tail.model=mul(mul(move(d.p[0],d.p[1],0),turnZ(d.a)),mul(move(-285,60,62),turnZ(d.seen&&st.busy?Math.sin(st.now*9)*16*Math.max(0,Math.sin(st.now*.9)):0)))
}
// ---- the page
const VIEWS={Bedroom:{az:-52,el:27,dist:5000,at:[-1500,0,300]},'At floor level':{az:-28,el:8,dist:2600,at:[-1100,150,250]},'Whole home':{az:-74,el:46,dist:9000,at:[-200,-100,100]},Hall:{az:-62,el:30,dist:4200,at:[900,-600,250]},'From above':{az:-90,el:86,dist:8000,at:[-300,0,0]}}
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
 if(cam.lux&&st.on>.1){fg.textAlign='center';fg.textBaseline='middle';fg.font='600 10.5px monospace';const c=sim.pose;for(let i=-6;i<=6;i++)for(let j=-6;j<=6;j++){const p=[Math.round(c[0]/250)*250+i*250,Math.round(c[1]/250)*250+j*250,2];if(shutP[cellOf(p[0],p[1])]&&furniture.concat(walls).some(f=>roomTo(f,p[0],p[1])<30))continue;const v=luxAt(p);if(v<.05)continue;const s=P3.project(p);if(!s)continue;fg.fillStyle=v>=SEE?'#fff3d8':'#8fb0e0';fg.fillText(v>=10?Math.round(v):v.toFixed(1),s[0],s[1])}}
 const h=who.J&&who.vis&&P3.project(P3.add(who.J.head,[0,0,130]));if(h&&body.asleep){fg.fillStyle='#c9d8f0';fg.textAlign='center';for(let k=0;k<3;k++){const u=(st.now*.35+k/3)%1;fg.globalAlpha=Math.sin(u*Math.PI);fg.font='700 '+Math.round(11+u*13)+'px system-ui';fg.fillText('z',h[0]+u*26+Math.sin(u*6)*5,h[1]-u*52)}fg.globalAlpha=1}
 fg.textAlign='left';fg.textBaseline='middle';fg.font='600 15px system-ui';const t=clockText(st.clock)+(st.rate>1?'  a few minutes pass, shown fast':'')+(st.alone?'  without the robot':'');fg.fillStyle='#0b100fd0';fg.fillRect(10,10,fg.measureText(t).width+20,28);fg.fillStyle=st.rate>1||st.alone?'#ffd257':'#eef5f2';fg.fillText(t,20,25)
 if(me.shut){const p=P3.project([DOORX,HALLN+50,110]);if(p)bubble(fg,'Occupied',p,'#ffe9d6',W,H)}
 if(talk.robot.until>st.now&&!st.alone){const b=bodyPose(),p=P3.project([b[0],b[1],170]);if(p)bubble(fg,talk.robot.text,p,'#94edbd',W,H)}
 if(talk.you.until>st.now&&who.J&&who.vis){const p=P3.project(P3.add(who.J.head,[0,0,120]));if(p)bubble(fg,talk.you.text,p,'#ffffff',W,H)}
}
if(live){initLight();who.build();mine.push(...scene.objects.splice(0));drawHome();drawThings();bot.visible=false;scene.sky='#0d141f';Object.assign(view,{min:350,max:14000});page()}
const wants=typeof location!=='undefined'&&new URLSearchParams(location.search).get('seed')
deal(wants?+wants:undefined)
if(live){app.speed=2;setView('Bedroom');cam.follow=true;marks();P3.start()}
return {st,me,wk,who,things,deal,job,halt,setView,luxAt,cam,setLevel:n=>{level=n},get line(){return line},get body(){return body},
 report:()=>({seed:st.seed,t:Math.round(st.time),what:st.what,ended:st.ended,alone:st.alone,mode:me.mode,leg:me.leg,pace:Math.round(me.kind.pace),pass:me.pass,trod:st.trod.join(),moved:st.moved,things:things.map(t=>t.kind+(t.seen?'*':'')+(t.left?'!':'')).join(),near:Math.round(st.near),joints:st.joints,steps:st.lux.length,lit:st.lux.filter(v=>v>=SEE).length,glare:+st.glare.toFixed(3),force:+st.force.toFixed(2),pose:sim.pose.map(Math.round),wk:[Math.round(wk.x),Math.round(wk.y)]})}
})()
if(typeof module!=='undefined')module.exports=NIGHTLIGHT
