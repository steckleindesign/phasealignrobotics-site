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
const who=FIG.make({shirt:'#7f94b8',trousers:'#7f94b8',collar:'#e8e3d6',hair:'#5a4030',skin:'#cf9a78',socks:'#cf9a78',brow:'#4a3428'})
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
const cam={follow:true,shown:0,view:'Bedroom'}
function drawHome(){
 const groups=new Map();homeShapes((g,c,o={})=>{const k=[c,o.key||'',o.shine??'',(o.grain||[]).join()].join('|');if(!groups.has(k))groups.set(k,{c,o,l:[]});groups.get(k).l.push(g)})
 for(const {c,o,l} of groups.values())put(merge(l),{color:c,shine:o.shine??.03,grain:o.grain||[0,0,0],hide:o.hide,cast:!o.floor&&!/^(n|w|e|north|south|west|east|d)$/.test(o.key||'')})
 put({p:[-3398,-500,885,-3398,500,885,-3398,500,1920,-3398,-500,1920],i:[0,1,2,0,2,3]},{color:'#ffe9bd',emit:.7,cast:false,shine:0,hide:e=>e[0]<X0})      // the morning in the window
 for(const [x0,y0,x1,y1] of [[-1560,-560,-820,900]])put(roundBox([x0,y0,0],[x1,y1,3],1.5,1),{color:'#8fb0b5',shine:0,grain:[.09,.09,.09]})
 put(merge([roundBox([-2180,-1330,0],[-1920,-1130,4],2,1),roundBox([-2200,-1330,0],[-2182,-1130,120],8,2)]),{color:'#e9e6dc'});put(box([-2181.5,-1250,80],[-2180,-1210,86]),{color:'#94edbd',emit:2,cast:false})
}
function drawThings(){
 cover=put({p:new Float32Array(3*CW*CH),n:new Float32Array(3*CW*CH),i:coverFaces()},{color:'#d98f5f',dynamic:true,shine:0,quilt:0,grain:[.05,.05,.05]})
 for(let k=0;k<3;k++)pillowMesh.push(put(cushion([0,0,0],PIL.half,.55,1.15,20),{color:['#f7f3ea','#e9d9bd','#c7d4d8'][k],shine:0,grain:[.03,.03,.03]}))
 phoneMesh=put(roundBox([-5,-76,-37],[4,76,37],4,3),{color:'#22262b',shine:.5});screenMesh=put(box([4,-71,-33],[4.6,71,33]),{color:'#ffb45e',emit:1,cast:false})
 holder=put(merge([roundBox([-26,-34,52],[28,34,58],2,1),roundBox([-16,-34,56],[-10,34,96],2,1),roundBox([12,-34,56],[17,34,66],2,1)]),{color:'#e2b27f'})
 const shoe=(x,a)=>P3.moved(merge([roundBox([-140,-46,0],[140,46,24],14,2),roundBox([-138,-44,18],[-10,44,88],22,3),roundBox([-60,-43,16],[136,43,58],22,3)]),mul(move(...x,0),turnZ(a)))
 const slip=(x,a)=>P3.moved(merge([roundBox([-125,-45,0],[125,45,18],8,2),tube([[10,-44,12],[30,-34,52],[36,0,64],[30,34,52],[10,44,12]],16,8),tube([[50,-44,12],[70,-30,46],[74,0,54],[70,30,46],[50,44,12]],15,8)]),mul(move(...x,0),turnZ(a)))
 clutterMesh={slipper:put(merge([slip([0,-75],8),slip([20,75],-10)]),{color:'#b5573f',shine:0}),shoes:put(merge([shoe([-10,-70],0),shoe([20,75],20)]),{color:'#40566e',shine:.1}),book:put(merge([roundBox([-105,-75,0],[105,75,26],3,1),P3.moved(roundBox([-90,-65,26],[90,65,48],3,1),turnZ(18))]),{color:'#7a5a86',shine:.1}),
  clothes:put(P3.merge([cushion([0,0,22],[170,120,34],.7,1,14),cushion([70,60,38],[110,80,34],.7,1,14),cushion([-80,-40,40],[100,85,30],.8,1,14)]),{color:'#6f8f7f',shine:0,grain:[.03,.03,.03]}),bag:put(merge([roundBox([-160,-82,0],[160,82,190],22,3),tube([[-70,-60,185],[-60,-50,250],[60,-50,250],[70,-60,185]],5,6)]),{color:'#a0784c',shine:.05})}
}
// ---- the cover: a cloth that sinks on to whatever lies under it, over the edge of the mattress, thrown to the far side by whoever gets up
const CW=46,CH=52,heights=new Float32Array(CW*CH).fill(BED.z)
let flung=0,topY=0,fresh=true
const coverFaces=()=>{const i=[];for(let b=0;b<CH-1;b++)for(let a=0;a<CW-1;a++){const k=b*CW+a;i.push(k,k+1,k+CW+1,k,k+CW+1,k+CW)}return i}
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
 refresh(cover.mesh,{p:P,n:P3.normals(P,coverIdx)})
}
const coverIdx=coverFaces()
function show(dt){
 if(cam.seed!==st.seed){cam.seed=st.seed;fresh=true;flung=topY=0;heights.fill(BED.z)}
 who.pose(body);coverStep(Math.min(.05,dt*app.speed+.001))
 pillowMesh.forEach((o,k)=>{const q=me.pillows[k];o.visible=!!q;if(!q)return
  if(q.state==='head'){const c=who.J.crown,h=who.J.head;o.model=mul(move((c[0]+h[0])/2,(c[1]+h[1])/2+20,Math.max(c[2],h[2])+92),turnZ(8))}
  else{const an=q.tdir?Math.atan2(q.tdir[1],q.tdir[0])/D:0;o.model=mul(mul(move(...q.p),mul(turnZ(an),mul(lift(q.tilt),turnZ(-an)))),turnZ(q.a))}})
 phoneMesh.model=screenMesh.model=phone.m;const on=st.ringing&&Math.sin(st.now*7)>-.2;screenMesh.emit=st.ringing?(on?1.5:.6):.05;screenMesh.rgb=P3.lin(st.ringing?'#ffb45e':'#3b444c');holder.model=P3.robotBase()
 for(const [k,o] of Object.entries(clutterMesh)){const c=clutter.find(q=>q.kind===k);o.visible=!!c;if(c)o.model=mul(move(c.p[0],c.p[1],/slipper|book|clothes/.test(k)&&c.p[0]>-1560&&c.p[0]<-820?3:0),turnZ(c.a))}
}
bot.ground=(x,y)=>x>-1560&&x<-820&&y>-560&&y<900?3:0
// ---- the page
const VIEWS={Bedroom:{az:-52,el:27,dist:5000,at:[-1650,50,330]},'By the bed':{az:-24,el:15,dist:2700,at:[-1650,650,330]},'Whole home':{az:-84,el:42,dist:11800,at:[900,-150,250]},Hall:{az:-58,el:26,dist:4300,at:[900,-700,300]},Kitchen:{az:-104,el:22,dist:4700,at:[3600,-150,480]},'From above':{az:-90,el:86,dist:9500,at:[800,0,0]}}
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
 {const w=112,x=W-w-14,y=12;fg.fillStyle='#0b100fd0';fg.fillRect(x-8,y-2,w+16,30);fg.font='600 11px system-ui';fg.fillStyle='#eef5f2';fg.fillText(me.A<.18?'fast asleep':me.A<.5?'half asleep':me.A<.8?'cross':'awake',x,y+7);fg.fillStyle='#35473f';fg.fillRect(x,y+16,w,6);fg.fillStyle=me.A<.5?'#ffb45e':'#94edbd';fg.fillRect(x,y+16,w*me.A,6)}
 if(talk.robot.until>st.now){const b=bodyPose(),p=P3.project([b[0],b[1],190]);if(p)bubble(fg,talk.robot.text,p,'#94edbd',W,H)}
 if(talk.you.until>st.now&&who.J){const p=P3.project(P3.add(who.J.head,[0,0,120]));if(p)bubble(fg,talk.you.text,p,'#ffffff',W,H)}
}
if(live){who.build();drawHome();drawThings();scene.centre=[900,0,200];scene.radius=4700;scene.sky='#e9d9bf';scene.sun=P3.norm([-.62,-.55,.78]);Object.assign(view,{min:350,max:14000});page()}
const wants=typeof location!=='undefined'&&new URLSearchParams(location.search).get('seed')
deal(wants?+wants:undefined)
if(live){app.speed=2;setView('Bedroom');cam.follow=true;marks();P3.start()}
return {st,me,wk,who,phone,clutter,deal,job,halt,setView,decide,envelope,cam,get body(){return body},snooze:n=>{snoozes=n},
 report:()=>({seed:st.seed,t:Math.round(st.time),what:st.what,ended:st.ended,mode:me.mode,A:+me.A.toFixed(2),grabs:st.grabs,thrown:st.thrown,hits:st.hits,snoozed:st.snoozed,near:Math.round(st.near),stops:st.stops,joints:st.joints,wins:st.wins,pose:sim.pose.map(Math.round),wk:[Math.round(wk.x),Math.round(wk.y)]})}
})()
if(typeof module!=='undefined')module.exports=ALARM
