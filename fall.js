'use strict'
// "Your phone, when you have fallen": a living room, a person lying on the floor who cannot get up, a phone somewhere. Loaded after
// play3d.js. mm, degrees, newtons, z up; the back wall is at +y. Different every time.
// Worked out here, not drawn by hand: how the person lies and what the free hand can reach, the way through whatever is lying about,
// the paw strokes that move the phone (friction against friction), the felt strip that is pulled off the table and the phone's fall,
// and where the robot can sit so that the phone ends up by the hand while it keeps its distance from the person.
const FALL=(()=>{
const {box,roundBox,cushion,cylinder,ring,tube,merge,refresh,view,scene,bot,app,TICK,mix,wrap}=P3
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
return {BI,make,lerp,solvePose,CAPS,UA,FA,HN}
})()
// ---- lying on the floor, head towards +y. free: which hand can take the phone.
const LIE={
 side:{name:'on your side',p:{at:[0,0,176],up:[0,1,0],lat:[.05,0,-1],upC:[0,.999,.03],latC:[.3,0,-.95],upH:[.12,.85,-.55],latH:[.15,0,-1],sh:[[-45,-30,10],[-20,0,0]],
  hands:[{to:[430,640,34],pole:[.2,.5,-1],dir:[.8,.6,-.04],palm:[0,0,-1]},{to:[290,330,42],pole:[.2,-.5,1],dir:[.9,.3,-.1],palm:[0,0,-1]}],feet:[{to:[150,-570,46],pole:[1,0,0],dir:[.85,-.5,0]},{to:[330,-430,62],pole:[1,.1,-.2],dir:[.85,-.5,-.1]}]}},
 side2:{name:'on your side',p:{at:[0,0,176],up:[0,1,0],lat:[.05,0,-1],upC:[0,.999,.03],latC:[.3,0,-.95],upH:[.12,.85,-.55],latH:[.15,0,-1],sh:[[-45,-30,10],[-20,0,0]],
  hands:[{to:[215,650,36],pole:[1,-.6,-.3],dir:[-.25,1,.05],palm:[0,0,-1]},{to:[320,380,42],pole:[.2,-.5,1],dir:[.9,.3,-.1],palm:[0,0,-1]}],feet:[{to:[60,-690,46],pole:[1,0,0],dir:[.85,-.5,0]},{to:[210,-560,62],pole:[1,.1,-.2],dir:[.85,-.5,-.1]}]}},
 front:{name:'face down',p:{at:[0,0,106],up:[0,1,0],lat:[-1,0,0],upC:[0,1,.0],latC:[-1,0,0],upH:[.02,1,-.02],latH:[-.4,0,-.92],sh:[[0,0,0],[0,0,0]],
  hands:[{to:[-290,20,38],pole:[-1,0,.3],dir:[-.1,-1,-.05],palm:[0,0,1]},{to:[380,640,36],pole:[1,-.3,0],dir:[-.1,1,-.04],palm:[0,0,-1]}],feet:[{to:[-125,-815,56],pole:[-.2,0,-1],dir:[-.1,-1,-.12]},{to:[250,-640,54],pole:[1,.2,0],dir:[.3,-1,-.12]}]}},
 back:{name:'on your back',p:{at:[0,0,106],up:[0,1,0],lat:[1,0,0],upC:[0,1,.03],latC:[1,0,0],upH:[0,1,-.03],latH:[.95,0,-.3],sh:[[0,0,0],[0,0,0]],
  hands:[{to:[540,380,36],pole:[.4,-1,0],dir:[.9,-.25,-.04],palm:[0,0,-1]},{to:[-60,150,222],pole:[-1,0,-.3],dir:[.95,.2,-.12],palm:[0,0,-1]}],feet:[{to:[140,-480,56],pole:[.1,0,1],dir:[.1,-1,-.1]},{to:[-115,-815,58],pole:[0,0,1],dir:[-.2,-.35,.93]}]}},
}
// ---- getting about: a map of how much room there is round every spot, and a search over place and heading with the robot's outline
const boxGap=(b,x,y)=>{const u=Math.max(b[0]-x,x-b[2]),v=Math.max(b[1]-y,y-b[3]);return u>0&&v>0?Math.hypot(u,v):Math.max(u,v)}
const HULL=(()=>{                                          // the robot's outline from above: legs stepping and sitting, body, drawer
 const pts=[[98,-40],[98,40],[-69,-76],[-69,76]];for(const h of [34,.3])legs.forEach((_,i)=>{for(const dx of h>1?[-12,0,12]:[0]){const n=home(i),q=place(i,[n[0]+dx,n[1],-h]);if(q)for(const b of boxes(i,q))for(const s of [-1,1])for(const t of [-1,1])for(const r of [-1,1])pts.push([0,1].map(k=>b.c[k]+s*b.e[0]*b.u[0][k]+t*b.e[1]*b.u[1][k]+r*b.e[2]*b.u[2][k]))}})
 pts.sort((a,b)=>a[0]-b[0]||a[1]-b[1]);const half=l=>{const o=[];for(const p of l){while(o.length>1&&(o[o.length-1][0]-o[o.length-2][0])*(p[1]-o[o.length-2][1])-(o[o.length-1][1]-o[o.length-2][1])*(p[0]-o[o.length-2][0])<=0)o.pop();o.push(p)}o.pop();return o}
 const h=[...half(pts),...half(pts.slice().reverse())],out=[[60,0],[-60,0]];h.forEach((p,n)=>{const q=h[(n+1)%h.length],m=Math.ceil(Math.hypot(q[0]-p[0],q[1]-p[1])/30);for(let k=0;k<m;k++)out.push([p[0]+(q[0]-p[0])*k/m,p[1]+(q[1]-p[1])*k/m])});return out
})()
/** area: [x0,y0,x1,y1]. still(): list of boxes [x0,y0,x1,y1] and circles [x,y,r] that do not move. people(): figures. extra(x,y): room to things that do. */
function makeNav({area:[X0,Y0,X1,Y1],still,people,keep=60,extra=()=>1e9,carried=()=>null}){
 const G=45,NX=Math.floor((X1-X0)/G)+1,NY=Math.floor((Y1-Y0)/G)+1,NA=16,g=22,nx=Math.ceil((X1-X0)/g)+1,ny=Math.ceil((Y1-Y0)/g)+1,fixed=new Float32Array(nx*ny),free=new Float32Array(nx*ny),N={moved:false}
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
 N.survey=()=>{for(let j=0;j<ny;j++)for(let i=0;i<nx;i++){const k=j*nx+i;let d=fixed[k];if(d>0)d=Math.min(d,extra(X0+i*g,Y0+j*g));free[k]=d}}
 const room=N.room=(x,y)=>{const u=(x-X0)/g,v=(y-Y0)/g;if(u<0||v<0||u>=nx-1||v>=ny-1)return -99;const i=Math.floor(u),j=Math.floor(v),a=u-i,b=v-j,F=free,k=j*nx+i;return (F[k]*(1-a)+F[k+1]*a)*(1-b)+(F[k+nx]*(1-a)+F[k+nx+1]*a)*b}
 const fits=N.fits=(p,more=0)=>{if(room(p[0],p[1])<100+more)return false;const c=Math.cos(p[2]*D),s=Math.sin(p[2]*D),e=carried();for(const [x,y] of HULL)if(room(p[0]+c*x-s*y,p[1]+s*x+c*y)<more)return false;if(e)for(const [x,y] of e)if(room(p[0]+c*x-s*y,p[1]+s*x+c*y)<more-30)return false;return true}
 const nodeOf=(i,j,a)=>(j*NX+i)*NA+a,poseOf=n=>{const a=n%NA,k=(n-a)/NA;return [X0+k%NX*G,Y0+Math.floor(k/NX)*G,P3.wrap(a*360/NA)]}
 N.flood=function*(from){
  const M=NX*NY*NA,cost=new Float32Array(M).fill(1e9),prev=new Int32Array(M).fill(-1),ok=new Int8Array(M),fit=n=>{if(!ok[n])ok[n]=fits(poseOf(n))?1:-1;return ok[n]>0}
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
 N.along=function*(way,top=85){
  yield* standUp()
  for(let k=0;k<way.length;k++){const last=k===way.length-1;let n=0;while(!P3.drive(way[k],last?Math.min(70,top):top,last?4:12,last?1.5:7)){if(N.moved){sim.order=[0,0,0];while(!P3.still())yield;return false}if(++n>240*45)break;yield}}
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
// ================= the room =================
const AREA=[-1900,-1500,1900,960],RUG={x0:-1150,x1:650,y0:-1150,y1:150,h:8}
const TABLE={x0:930,x1:1610,y0:300,y1:740,z:400},CHAIR=[-1780,170,-960,960],BOARD=[-420,690,760,960],LAMP=[-700,830,115],POT=[1745,830,120]
const tableLegs=[[TABLE.x0+35,TABLE.y0+35],[TABLE.x1-35,TABLE.y0+35],[TABLE.x0+35,TABLE.y1-35],[TABLE.x1-35,TABLE.y1-35]]
const PLATE={x:560,y:575,h:2},HOME=[120,555,-90]
const solids=[CHAIR,BOARD,...tableLegs.map(([x,y])=>[x-20,y-20,x+20,y+20])],rounds=[LAMP,POT]
const onRug=(x,y)=>x>RUG.x0&&x<RUG.x1&&y>RUG.y0&&y<RUG.y1
const plateAt=(x,y)=>Math.abs(x-PLATE.x)<62&&Math.abs(y-PLATE.y)<100
bot.ground=(x,y)=>onRug(x,y)?RUG.h:0

// ================= what lies about =================
// each thing is a set of bars [a, b, radius] in its own frame, put somewhere; those near the floor are in the robot's way
const clutter=[]
const WALKER=(()=>{const w=270,l=[],T=(...p)=>{for(let k=0;k<p.length-1;k++)l.push([p[k],p[k+1],13])};for(const s of [-1,1])T([s*w,-230,13],[s*w*.93,-120,800],[s*w*.93,60,835],[s*w,210,13]),T([s*w*.97,-190,300],[s*w*.97,160,300]);T([-w*.94,-125,760],[w*.94,-125,760]);T([-w*.97,-172,420],[w*.97,-172,420]);return l})()
const tipped=(bars,m)=>bars.map(([a,b,r])=>[at(m,a),at(m,b),r])
function lowPoints(bars){const o=[];for(const [a,b,r] of bars){const n=Math.ceil(P3.len(P3.sub(b,a))/40);for(let k=0;k<=n;k++){const p=mix(a,b,k/n);if(p[2]-r<118)o.push([p[0],p[1],r+3])}}return o}
const mats=(x,y,a)=>mul(move(x,y,0),turnZ(a))

// ================= the phone =================
// L x W x H (mm), kg; c: how far from its middle friction acts when it is turned on the spot
const phone={L:150,W:74,H:10,kg:.2,c:46,the:'the phone',x:0,y:0,z:0,a:0,th:0,where:'floor',rel:[0,0,0],mu:.3,lit:0}
const PAW={mu:.8,press:2.5,most:4},DRAWER_MU=.25           // rubber on the paw; how hard it presses first and at most (N); the drawer's floor. All assumed.
const strip={on:false,x:0,H:0,ph:0,held:-1,free:0,pull:0,X:null,V:null}      // the felt strip under the phone on the table: see below
const st={busy:false,time:0,what:'Resting',said:'',stage:-1,strokes:0,slips:0,forced:0,ended:'',tries:0,log:[],call:null,mode:'voice',hand:0,pose:'',gap:1e9,why:'',taken:false,strokesNow:0}
const LIMIT=300                                            // seconds after which it calls by itself if the phone is not in the hand
const friction=()=>onRug(phone.x,phone.y)?between(.32,.6):between(.2,.36)
const phoneZ=()=>phone.where==='drawer'||phone.where==='paws'?bot.z+sim.h+1.6:phone.where==='floor'?bot.ground(phone.x,phone.y)+(plateAt(phone.x,phone.y)?PLATE.h:0):phone.z
const phoneGap=(x,y)=>{const c=Math.cos(phone.a*D),s=Math.sin(phone.a*D),dx=x-phone.x,dy=y-phone.y;return boxGap([-phone.L/2,-phone.W/2,phone.L/2,phone.W/2],c*dx+s*dy,-s*dx+c*dy)}
const say=t=>{st.said=t;const e=$('#task');if(e)e.textContent=t}

// ================= the person =================
const who=FIG.make({bun:true,glasses:true,shirt:'#8a6f92',trousers:'#5c6470',socks:'#d9c7a8'})
let body=null,rest=null                                    // the pose now, and the pose the free arm goes back to
/** A lying pose put somewhere in the room, perhaps mirrored. */
function layDown(kind,flip,x,y,turn,z){
 const P=JSON.parse(JSON.stringify(LIE[kind].p)),c=Math.cos(turn*D),s=Math.sin(turn*D),d=v=>{const u=flip?-v[0]:v[0];return [c*u-s*v[1],s*u+c*v[1],v[2]]},p=v=>{const q=d(v);return [q[0]+x,q[1]+y,q[2]+z]}
 P.at=p(P.at);for(const k of ['up','upC','upH'])P[k]=d(P[k]);for(const k of ['lat','latC','latH']){P[k]=d(P[k]);if(flip)P[k]=P[k].map(v=>-v)}
 for(const h of P.hands){h.to=p(h.to);h.pole=d(h.pole);h.dir=d(h.dir);h.palm=d(h.palm)}for(const f of P.feet){f.to=p(f.to);f.pole=d(f.pole);f.dir=d(f.dir)}
 if(flip){P.hands.reverse();P.feet.reverse();P.sh=[P.sh[1],P.sh[0]].map(v=>[-v[0],v[1],v[2]])}
 P.floor=z;return P
}
const handAt=()=>who.J['hand'+st.hand],shoulder=()=>who.J['shoulder'+st.hand],armOf=k=>['ua'+k,'fa'+k,'hand'+k]
const REACH=230                                             // how far from where it lies the free hand can comfortably be moved: assumed
/** Could the free hand close on a phone lying here, without the person having to roll over? */
function inReach(x,y){
 const H=rest.J['hand'+st.hand],S=rest.J['shoulder'+st.hand],d=Math.hypot(x-S[0],y-S[1]);if(Math.hypot(x-H[0],y-H[1])>REACH||d<200||Math.hypot(d,S[2]-40)>FIG.UA+FIG.FA+55)return false
 return who.dist([x,y,20],armOf(st.hand))>75
}

// ================= the felt strip =================
// The phone's place on the table is a strip of felt whose narrow tail hangs over the edge, with a ring at its end. The strip cannot stretch: when the claw
// takes the tail further than it is long, the part on the table slides, and the phone on it rides along until its middle is past the edge.
const NS=46,DS=12,TAIL=325,EDGE=TABLE.y0                   // points along the strip, their spacing; how much of it is tail; the table's edge
const RINGZ=()=>TABLE.z-strip.H
function layStrip(x,hang){Object.assign(strip,{on:true,x,H:hang,held:-1,pull:0});strip.X=[];strip.V=[];strip.quiet=0;for(let k=0;k<NS;k++){const s=k*DS;strip.X.push(s<=hang?[x,EDGE-3,TABLE.z-(hang-s)]:[x,EDGE+s-hang,TABLE.z+1.5]);strip.V.push([0,0,0])}strip.was=strip.X.map(p=>p.slice())}
function stripStep(h,claw){
 const S=strip;if(!S.on)return
 if(S.held<0){if(S.quiet>.4){S.pull=0;return}}else S.quiet=0
 if(S.held>=0){const A=[S.x,EDGE-2,TABLE.z],need=P3.len(P3.sub(claw,A)),have=S.H-S.held*DS;if(need>have){const more=Math.min(need-have,NS*DS-60-S.H);S.H+=more;if(phone.where==='strip'){phone.y-=more;S.v=more/h;S.pull=.35*(phone.kg+.03)*9.81*1.6}else S.pull=.2}else S.pull=Math.max(0,S.pull-h*3)}else S.pull=0
 const X=S.X
 for(let k=0;k<NS;k++){const s=k*DS,p=X[k];if(s>S.H){p[0]+=(S.x-p[0])*.2;p[1]=EDGE+s-S.H;p[2]=TABLE.z+1.5;S.V[k]=[0,0,0];continue}
  if(k===S.held){X[k]=claw.slice();S.V[k]=[0,0,0];continue}const v=S.V[k];v[2]-=9810*h;const f=1-7*h;for(let c=0;c<3;c++){v[c]*=f;p[c]+=v[c]*h}}
 const old=X.map(p=>p.slice())
 for(let it=0;it<14;it++){
  for(let i=0;i<NS-1;i++){const k=it%2?i:NS-2-i,a=X[k],b=X[k+1],fa=k===S.held||k*DS>S.H?0:1,top=(k+1)*DS>S.H,fb=k+1===S.held||top?0:1;if(!fa&&!fb)continue
   const B=top?[S.x,EDGE-2,TABLE.z]:b,L=top?Math.max(.5,S.H-k*DS):DS,d=P3.sub(B,a),l=P3.len(d)||1,g=(l-L)/l/(fa+fb);for(let c=0;c<3;c++){if(fa)a[c]+=d[c]*g;if(fb)b[c]-=d[c]*g}}
  for(let k=1;k<NS-1;k++){if((k+1)*DS>S.H||k===S.held)continue;const a=X[k-1],b=X[k],c=X[k+1];for(let q=0;q<3;q++)b[q]+=((a[q]+c[q])/2-b[q])*.12}
  for(let k=0;k<NS;k++)if(k*DS<=S.H&&k!==S.held){const p=X[k],g=bot.ground(p[0],p[1])+2;if(p[2]<g)p[2]=g;if(p[1]>EDGE-2&&p[2]<TABLE.z)p[1]=EDGE-2}
 }
 let most=0;for(let k=0;k<NS;k++)for(let c=0;c<3;c++)most=Math.max(most,Math.abs(X[k][c]-S.was[k][c])/h);S.quiet=most<6?S.quiet+h:0;S.was=X.map(p=>p.slice())
 for(let k=0;k<NS;k++)for(let c=0;c<3;c++)S.V[k][c]=clamp(S.V[k][c]+(X[k][c]-old[k][c])/h,-3000,3000)
}
// the phone once its middle is over the edge: a thin stiff plate in the upright plane through the fall. u: out from the edge, z up.
const fall={on:false,u:0,z:0,a:0,vu:0,vz:0,w:0,t:0,yaw:0,still:0}
function tip(){Object.assign(fall,{on:true,u:EDGE-phone.y,z:TABLE.z+phone.H/2+1,a:0,vu:Math.min(200,strip.v||60),vz:0,w:between(-1.5,1.5),t:0,still:0,yaw:between(-35,35)});phone.where='air'}
function fallStep(dt){
 const F=fall,n=4,h=dt/n,m=phone.kg,I=m*(phone.L**2+phone.H**2)/12,g=bot.ground(strip.x,EDGE-60);F.t+=dt
 for(let q=0;q<n;q++){
  F.vz-=9810*h;const c=Math.cos(F.a),s=Math.sin(F.a),hits=[]
  for(let k=-5;k<=5;k++)for(const e of [-1,1]){const lx=k*phone.L/10,lz=e*phone.H/2,ru=c*lx-s*lz,rz=s*lx+c*lz,pu=F.u+ru,pz=F.z+rz;if(pz<g)hits.push([ru,rz,0,1,g-pz,.5]);else if(pu<0&&pz<TABLE.z&&pz>TABLE.z-14)hits.push([ru,rz,0,1,TABLE.z-pz,.3])}
  {const eu=-F.u,ez=TABLE.z-F.z,lx=c*eu+s*ez,lz=-s*eu+c*ez;if(Math.abs(lx)<phone.L/2&&Math.abs(lz)<phone.H/2){const up=lz<0?1:-1;hits.push([eu,ez,-s*up,c*up,phone.H/2-Math.abs(lz),.3])}}
  for(let it=0;it<4;it++)for(const [ru,rz,nu,nz,dep,mu] of hits){
   const vu=F.vu-F.w*rz,vz=F.vz+F.w*ru,vn=vu*nu+vz*nz,rn=ru*nz-rz*nu,want=Math.min(300,dep*40)-(vn<-300?.18*vn:0),j=Math.max(0,(want-vn)/(1/m+rn*rn/I));if(!j)continue
   F.vu+=j*nu/m;F.vz+=j*nz/m;F.w+=j*rn/I;const tu=nz,tz=-nu,vt=(F.vu-F.w*rz)*tu+(F.vz+F.w*ru)*tz,rt=ru*tz-rz*tu,f=clamp(-vt/(1/m+rt*rt/I),-mu*j,mu*j);F.vu+=f*tu/m;F.vz+=f*tz/m;F.w+=f*rt/I
  }
  F.u+=F.vu*h;F.z+=F.vz*h;F.a+=F.w*h;if(F.z<330)phone.a+=F.yaw*h*(F.still?0:1)
 }
 phone.x=strip.x;phone.y=EDGE-F.u;phone.z=F.z;phone.th=F.a/D
 const flat=Math.abs(Math.sin(F.a))<.06
 if(Math.abs(F.vz)<60&&Math.abs(F.vu)<25&&Math.abs(F.w)<.6&&flat&&F.z<g+12)F.still+=dt;else F.still=0
 if(F.still>.15||F.t>3){F.on=false;phone.where='floor';if(Math.cos(F.a)<0)phone.down=!phone.down;phone.th=0;phone.mu=friction();nav.moved=true;st.landed=[Math.round(F.u),phone.down?'face down':'face up']}
}

// ================= paws: a front leg used to push or pull the phone along the floor =================
// The robot sits on its belly, its open drawer facing the thing. The end of a front claw presses on the thing's top and drags it.
const TOE=[68,0,-6],IN=95,AHEAD=179                              // which point of the claw presses; where the middle of a thing lies (ahead of the robot's middle) when it sits on the station; how far in its middle must be, at least, to rest on the lip (which ends at 98)
const toe=(i,x,y,z,bend)=>{const q=solve(i,[x,y,z],TOE,bend,10);return q&&allowed(i,q)&&P3.pitch(q)<-12?q:null}
function lineOK(i,s,d,z,bend){for(const w of [0,16])for(let k=0;k<=4;k++)if(!toe(i,s[0]+d[0]*k/4,s[1]+d[1]*k/4,z+w,bend))return false;return true}
/** The best stroke to move a thing (at r in the robot's frame) by d: which paw, where on its top, how far. */
function planStroke(t,r,d,z){
 const D0=Math.hypot(d[0],d[1])||1,c=Math.cos(r[2]*D),s=Math.sin(r[2]*D),Lx=t.L/2-9,Wy=Math.min(t.W/2-10,16);let best=null
 for(let u=-Lx;u<=Lx+.1;u+=Lx/5)for(const v of [0,-Wy/2,Wy/2,-Wy,Wy]){
  const p=[r[0]+c*u-s*v,r[1]+s*u+c*v];if(p[0]<99)continue
  for(const i of [0,1])for(const bend of [-1,1])for(const k of [1,.8,.6,.45,.3,.15]){
   if(best&&k*D0<best.gain-4)break
   const e=[d[0]*k,d[1]*k];if(p[0]+e[0]<99||!lineOK(i,p,e,z,bend))continue
   const side=Math.abs((p[0]-r[0])*d[1]-(p[1]-r[1])*d[0])/D0,score=k*D0-side*.5;if(!best||score>best.score)best={i,p,e,bend,score,gain:k*D0};break
  }
 }
 return best
}
/** How a thing lying on the floor follows a paw pressed on it at p that moves by v: pulled off its middle it also turns (friction as an ellipse of force and twist). */
function follow_(t,r,p,v){const x=p[0]-r[0],y=p[1]-r[1],c2=t.c*t.c,n=c2+x*x+y*y,vx=((c2+x*x)*v[0]+x*y*v[1])/n,vy=(x*y*v[0]+(c2+y*y)*v[1])/n;return [r[0]+vx,r[1]+vy,r[2]+(x*vy-y*vx)/c2/D]}
/** Keep a thing between the drawer's sides, its back wall, and the rails of the station's places. */
function walls(t,r,station){
 const off=wrap(r[2]*1)%180,lean=off>90?off-180:off<-90?off+180:off;let [x,y,a]=r
 for(let n=0;n<3;n++){
  const c=Math.cos(a*D),s=Math.sin(a*D),P=[[1,1],[1,-1],[-1,1],[-1,-1]].map(([u,v])=>[x+c*u*t.L/2-s*v*t.W/2,y+s*u*t.L/2+c*v*t.W/2]);let hit=0
  for(const p of P){const lim=p[0]<61?49:station&&p[0]>112?42:1e9,o=Math.abs(p[1])-lim;if(o>0){hit=Math.max(hit,o);y-=Math.sign(p[1])*o*.6;a-=lean*Math.min(.5,o*.05)}}
  const back=Math.min(...P.map(p=>p[0]));if(back<3.5)x+=3.5-back;if(!hit)break
 }
 return [x,y,a]
}
/** One stroke with a paw. Returns how far the thing really moved. */
function* stroke(t,S,z,press,station){
 const i=S.i,from=sim.arm.q,up=toe(i,S.p[0],S.p[1],z+16,S.bend),down=toe(i,S.p[0],S.p[1],z-.5,S.bend)||toe(i,S.p[0],S.p[1],z,S.bend),r0=t.rel.slice()
 yield* P3.armVia(up,230);yield* P3.arm(down,120);st.strokes++
 const len=Math.hypot(...S.e),n=Math.max(2,Math.ceil(len/1.5)),creep=1-between(.01,.12);let p=S.p.slice(),slipped=0
 for(let k=1;k<=n;k++){
  const q=toe(i,S.p[0]+S.e[0]*k/n,S.p[1]+S.e[1]*k/n,z-.5,S.bend);if(q)yield* P3.arm(q,400);else st.forced++
  const w=t.kg*9.81,share=clamp((98-(t.rel[0]-t.L/2))/t.L,0,1),mu=DRAWER_MU*share+t.mu*(1-share)             // part of it already lies on the drawer's lip
  if(PAW.mu*press<mu*(press+w)){slipped+=len/n;continue}                          // the floor holds it harder than the paw does
  const v=[S.e[0]/n*creep,S.e[1]/n*creep];p=[p[0]+v[0],p[1]+v[1]];t.rel=walls(t,follow_(t,t.rel,p,v),station)
 }
 const end=toe(i,S.p[0]+S.e[0],S.p[1]+S.e[1],z+16,S.bend);if(end)yield* P3.arm(end,200)
 if(slipped>len*.5)st.slips++;return Math.hypot(t.rel[0]-r0[0],t.rel[1]-r0[1])
}
function* pawDown(){if(sim.arm){yield* P3.armVia(sim.arm.from,190);sim.arm=null}}
/** Stroke after stroke until the thing's middle is at goal (robot's frame), or no stroke helps any more. */
function* shove(t,goal,tol,station,near){
 let press=PAW.press,leg=-1,bad=0
 for(let n=0;n<9;n++){
  const d=[goal[0]-t.rel[0],near?0:clamp(goal[1]-t.rel[1],-14,14)];if(Math.hypot(...d)<tol)return true
  const z=t.H+(station?2:0)-.3,S=planStroke(t,t.rel,d,z);if(!S||S.gain<2.5)return near&&t.rel[0]<near
  if(leg!==S.i){yield* pawDown();sim.arm={leg:S.i,q:sim.q[S.i].slice(),from:sim.q[S.i].slice()};leg=S.i}
  const went=yield* stroke(t,S,z,press,station)
  if(went<S.gain*.3){if(near&&t.rel[0]<near)return true;if(press>=PAW.most&&++bad>1)return false;press=PAW.most;say('The paw slips on '+t.the+'. Pressing harder.')}
 }
 return Math.hypot(goal[0]-t.rel[0],near?0:goal[1]-t.rel[1])<tol||!!near&&t.rel[0]<near
}


/** Where the robot could sit so that the phone lies right in front of its drawer, end on. Each: {p (seat), pre (a step back)}. */
const level=(p,far)=>{const c=Math.cos(p[2]*D),s=Math.sin(p[2]*D),l=onRug(...toWorld(p,[far,0]));return ![[far,30],[far,-30],[100,45],[100,-45],[-75,75],[-75,-75],[125,115],[125,-115],[-115,125],[-115,-125]].some(([x,y])=>onRug(p[0]+c*x-s*y,p[1]+s*x+c*y)!==l)}      // all of it on the rug, or all of it off: the drawer's lip has to lie flat
function seatsFor(t){
 const out=[]
 for(const s of [0,180])for(const gap of [106,116,126])for(const da of [0,-8,8,-16,16])for(const step of [110,70]){
  const th=wrap(t.a+s+da),r=gap+t.L/2,at_=k=>[t.x-Math.cos(th*D)*k,t.y-Math.sin(th*D)*k,th],p=at_(r),pre=at_(r+step)
  if(level(p,r+t.L/2)&&nav.fits(p)&&nav.fits(pre))out.push({p,pre,s,da})
 }
 return out
}
const toRel=()=>{const b=bodyPose(),p=toBody(b,[phone.x,phone.y]);return [p[0],p[1],wrap(phone.a-b[2])]}
function fromRel(){const b=bodyPose(),p=toWorld(b,[phone.rel[0],phone.rel[1]]);phone.x=p[0];phone.y=p[1];phone.a=wrap(b[2]+phone.rel[2])}
const nav=makeNav({area:AREA,people:()=>[who],still:()=>[...solids,...rounds,...clutter.flatMap(c=>c.low)],extra:(x,y)=>Math.min(phone.where==='floor'&&!nav.skip?phoneGap(x,y)-14:1e9,strip.on&&!nav.pull?Math.hypot(x-strip.x,y-EDGE+3)-16:1e9),keep:85,carried:()=>phone.where==='drawer'&&!nav.seat?[[156,-34],[156,0],[156,34]]:null})

// ================= talking, and the call =================
const talk=[]
const speak=(by,text,s=4)=>{for(const t of talk)if(t.by===by)t.until=0;talk.push({by,text,until:st.clock+s})}
st.clock=0
const NAMES=['your first contact','your second contact']
/** The robot rings the people chosen beforehand, one after the other. It runs beside whatever else it is doing. */
function ring_(why){if(st.call)return;st.call={n:0,t:0,state:'ringing',by:'robot',why};speak('bot','Calling '+NAMES[0]+'.',4)}
function callStep(dt){
 const c=st.call;if(!c||c.state==='coming')return;c.t+=dt
 if(c.state==='ringing'&&c.t>5){if(chance(.7)||c.n===1){c.state='coming';speak('bot',c.by==='robot'?'Someone is on the way.':'',5);speak('contact','“I am on my way. Stay where you are.”',6)}else{c.n++;c.t=0;speak('bot','No answer. Calling '+NAMES[1]+'.',4)}}
}

// ================= the job =================
const STEPS=['Hears you call, or notices you did not answer','Asks what you want. No answer: it calls someone first','Goes to where the phone is','Gets the phone into its drawer','Sets it down by the hand you can use, and backs off','Stays with you. Calls by itself if the phone cannot be had']
const phase=n=>{st.stage=n;document.querySelectorAll('#steps li').forEach((li,k)=>{li.className=k===n?'now':n>k?'done':''})}
/** Walks to a place from where it can be seen and heard: near the head, not nearer than it has to be. */
function* near_(dist=430){
 st.what='Coming to you';const F=(nav.survey(),yield* nav.flood(sim.pose)),H=who.J.head;let best=null
 for(let a=0;a<360;a+=15)for(const r of [dist,dist+90,dist+200]){const p=[H[0]+Math.cos(a*D)*r,H[1]+Math.sin(a*D)*r,wrap(a+180)];if(!nav.fits(p,8))continue;const e=nav.nodeBy(F,p);if(!e)continue
  const c=e.c*.4+r*1.5;if(!best||c<best.c)best={p,c,e}}
 if(!best)return false
 return yield* nav.along(nav.wayTo(F,best.e.n,best.p))
}
const GRIPP=[65.2,0,12],LEAN=P3.leanFor(0,legs.map((_,i)=>home(i)))
const clawAt=()=>at(P3.legFrames()[0][2],GRIPP)
const reachTo=(p,claw)=>P3.reach(0,back(P3.robotBase(),p),GRIPP,claw,-90,-150,-8)
function* handLine(p,claw,speed=90){                       // arm in a straight line to a point; stops where it cannot reach further
 const a=clawAt(),T=Math.max(.1,P3.len(P3.sub(p,a))/speed),c0=sim.arm.q[3];let ok=true
 for(let t=0;t<T;t+=TICK){const u=Math.min(1,(t+TICK)/T),q=reachTo(mix(a,p,u),c0+(claw-c0)*u);if(q&&Math.max(...q.slice(0,3).map((v,k)=>Math.abs(v-sim.arm.q[k])))<9)sim.arm={...sim.arm,q};else ok=false;yield}
 return ok
}
/** Puts the arm's foot down a little further in than usual, clear of what may lie beside it. */
function* plantIn(){if(!sim.arm)return;const w=toWorld(sim.pose,[122,66]),b=toBody(bodyPose(),w),q=place(0,[b[0],b[1],-sim.h]);if(allowed(0,q)){sim.feet[0]=[...w,0];sim.arm={...sim.arm,from:q}}yield* P3.plantLeg()}
/** Pulls the strip off the table by its tail, standing beside the line of the fall. Returns '' or why not. */
const STAND={x:128,y:138,via:[122,122],to:[128,14]}                      // seen from the robot's middle: where the tail hangs, and where the claw takes it to
function* pullDown(){
 st.what='Going to the table';let p=[strip.x+STAND.y,EDGE-2-STAND.x,90];nav.pull=true;nav.survey()
 const there=nav.fits(p)&&(yield* nav.goTo(p));nav.pull=false;if(!there)return 'There is no room to stand under the ring.'
 yield* stepTo(p,45,2,.8);phase(3)
 say('The phone is on its felt strip, 40 cm up. That is out of reach, but the ring on the strip’s tail hangs low enough. It stands to one side, so that the phone does not land on it.');st.what='Pulling the strip'
 for(let n=0;n<5&&phone.where==='strip';n++){
  if(n){                                                   // the tail now hangs askew: stand where it is
   yield* plantIn();const t=strip.X.find((q,k)=>k*DS<strip.H&&q[2]>62)||strip.X[0];p=[t[0]+STAND.y,t[1]-STAND.x,90];yield* stepTo(p,35,2,.8)
  }
  yield* P3.freeLeg(0);yield* P3.lean(toBody(sim.pose,toWorld(p,LEAN)));let j=-1
  for(const z of [84,78,90,70,60,50,40,30]){let b=0;for(let k=0;k<NS;k++)if(k*DS<strip.H&&Math.abs(strip.X[k][2]-z)<Math.abs(strip.X[b][2]-z))b=k;if(Math.abs(strip.X[b][2]-z)<9&&strip.X[b][2]-bot.z>20&&reachTo(strip.X[b],10)){j=b;break}}
  if(j<0){yield* plantIn();return 'The ring hangs too high.'}
  const g=strip.X[j].slice(),pre=[[0,-26,0],[14,-24,0],[0,-20,14],[0,-14,0]].map(o=>P3.add(g,o)).find(q=>reachTo(q,45));if(pre)yield* P3.armVia(reachTo(pre,45),170)
  if(!(yield* handLine(strip.X[j],45,80))){yield* plantIn();return 'The claw does not get to the tail.'}
  yield* P3.arm([...sim.arm.q.slice(0,3),8],200);strip.held=j;yield* P3.wait(.15)
  const goal=toWorld(p,STAND.to),via=toWorld(p,STAND.via),z0=bot.z
  yield* handLine([...via,z0+24],8,70);if(phone.where==='strip')yield* handLine([goal[0],goal[1],z0+13],8,70);if(phone.where!=='strip')break
  yield* handLine([...via,z0+30],8,110)
  strip.held=-1;yield* P3.arm([...sim.arm.q.slice(0,3),45],220);yield* handLine([via[0]+26,via[1]-14,z0+45],45,110);for(let t=0;t<6&&strip.quiet<.25;t+=TICK)yield
 }
 yield* P3.wait(.5);strip.held=-1;if(sim.arm)yield* P3.arm([...sim.arm.q.slice(0,3),45],220);while(fall.on)yield
 yield* plantIn();if(phone.where!=='floor')return 'The strip did not bring the phone down.'
 say('Down. It landed '+(phone.down?'face down':'face up')+'.');yield* P3.walk([p[0]+30,p[1]-150,90],55,8,4);return ''
}
/** Gets the phone off the floor into the drawer. Returns '' or why not. */
function* load(){
 st.what='Going to the phone';nav.skip=true;nav.survey();const F=yield* nav.flood(sim.pose),list=seatsFor(phone).map(s=>({...s,e:nav.nodeBy(F,s.pre)})).filter(s=>s.e).sort((a,b)=>a.e.c+Math.abs(a.da)*6-b.e.c-Math.abs(b.da)*6);nav.skip=false
 if(!list.length)return 'There is no room to sit in front of the phone where it lies.'
 const s=list[0];nav.moved=false;nav.survey();if(!(yield* nav.goTo(s.pre))){nav.skip=true;nav.survey();const ok=yield* nav.along(nav.wayTo(F,s.e.n,s.pre));nav.skip=false;if(!ok)return 'moved'}
 yield* stepTo(s.p,45,2,1);if(phone.where!=='floor')return 'moved'
 phase(3);st.what='Sitting down';yield* sitDown();st.what='Pulling it in';say('200 g is too much for a claw to lift. It sits, so that the lip of its open drawer lies on the floor, and draws the phone in with its paws.')
 phone.rel=toRel();phone.where='paws';const ok=yield* shove(phone,[phone.L/2+6,0],3,false,IN);yield* pawDown();fromRel()
 if(!ok){phone.where='floor';yield* standUp();yield* stepTo(s.pre,45,8,4);return onRug(phone.x,phone.y)?'The phone clings to the rug more than the paw can pull.':'The phone does not follow the paw.'}
 phone.where='drawer';phone.down=phone.down||false;st.what='Standing up';yield* standUp();return ''
}
/** Places to sit from which the phone, pushed out of the drawer, ends up where the free hand can take it. */
function givingPlaces(){
 const H=rest.J['hand'+st.hand],out=[];nav.seat=true
 for(let dx=-210;dx<=210;dx+=30)for(let dy=-210;dy<=210;dy+=30){
  const x=H[0]+dx,y=H[1]+dy;if(!inReach(x,y))continue
  for(let a=0;a<360;a+=15){const p=[x-Math.cos(a*D)*AHEAD,y-Math.sin(a*D)*AHEAD,wrap(a)],q=k=>[x-Math.cos(a*D)*(AHEAD+k),y-Math.sin(a*D)*(AHEAD+k),wrap(a)]
   if(level(p,AHEAD+75)&&nav.fits(p))for(const k of [130,180,240])if(nav.fits(q(k)))out.push({p,pre:q(k),x,y,d:Math.hypot(dx,dy)})}
 }
 nav.seat=false
 return out
}
function* give(){
 phase(4);st.what='Looking for a place by the hand';yield* standUp();nav.survey();const F=yield* nav.flood(sim.pose);let best=null
 for(const s of givingPlaces()){const e=nav.nodeBy(F,s.pre);if(!e)continue;const c=e.c+s.d*3;if(!best||c<best.c)best={...s,e,c}}
 if(!best)return 'It finds no place to sit by the free hand without coming too close to you.'
 st.what='Bringing it';say('It keeps at least 6 cm away from you all the way, and goes to the hand you can move.');nav.moved=false
 if(!(yield* nav.along(nav.wayTo(F,best.e.n,best.pre))))return 'moved'
 yield* stepTo(best.p,40,2,1);yield* sitDown();phone.rel=toRel();phone.where='paws';phone.mu=friction();st.what='Setting it down';say('It pushes the phone out of its drawer, on to the floor, where the hand can reach it.')
 const ok=yield* shove(phone,[AHEAD,0],5,false);yield* pawDown();fromRel();yield* standUp()
 if(phone.rel[0]<150){phone.where='drawer';yield* stepTo(best.pre,45,8,4);return 'The phone sticks half way out of the drawer.'}
 phone.where='floor';yield* stepTo(best.pre,45,8,4)
 if(!inReach(phone.x,phone.y))return 'far'
 return ''
}
/** The free hand goes to the phone, draws it a little nearer and stays by it. This is the person, not the robot. */
function* take(){
 const k=st.hand,h=body.hands[k],z=bot.ground(phone.x,phone.y),from=JSON.parse(JSON.stringify(h)),S=shoulder(),d=P3.norm([phone.x-S[0],phone.y-S[1],0]),over=(x,y,up)=>({...from,to:[x-d[0]*82,y-d[1]*82,z+up],dir:[d[0],d[1],-.16],palm:[0,0,-1]})
 const go=function*(a,b,T,carry){for(let t=0;t<T;t+=TICK){const u=t/T,e=u*u*(3-2*u);body.hands[k]=FIG.lerp(a,b,e);st.dirty=true;if(carry)carry(e);yield}body.hands[k]=b;st.dirty=true}
 say('It steps back. You take the phone yourself.');st.what='Waiting for you';st.taking=true
 const a=over(phone.x,phone.y,105),b=over(phone.x,phone.y,50),x0=phone.x,y0=phone.y,a0=phone.a,H=rest.J['hand'+k],n=[(H[0]-x0)*.35,(H[1]-y0)*.35]
 yield* go(from,a,1.6);yield* go(a,b,.7);yield* P3.wait(.3);if(phone.down){phone.where='hand';phone.z=z;yield* go(b,{...b,to:P3.add(b.to,[0,0,45])},.6,e=>{phone.z=z+45*e;phone.th=180*e});phone.down=false;phone.th=0;yield* go(body.hands[k],b,.5,e=>{phone.z=z+45*(1-e)})}
 phone.where='hand';phone.z=z;const c=over(x0+n[0],y0+n[1],50);yield* go(b,c,1.1,e=>{phone.x=x0+n[0]*e;phone.y=y0+n[1]*e})
 phone.lit=1;st.taken=true;st.taking=false;const g=body.hands[k],side=[-d[1]*52,d[0]*52,0];yield* go(g,{...g,to:P3.add(g.to,[side[0]*.8,side[1]*.8,-8]),dir:[d[0]*.95,d[1]*.95,-.08]},1)
}
function* giveUp(why){
 st.why=why;phase(5);say(why+(st.call?' Someone has already been called.':' So it does not lose time: it calls for you.'));speak('bot','I cannot get your phone. I am calling for you.',5);ring_(why);yield* P3.wait(2);yield* near_();yield* stay()
}
function* stay(){
 phase(5);st.what='Staying with you';while(st.call&&st.call.state!=='coming')yield
 say((st.taken?'You have your phone'+(st.call&&st.call.by==='robot'?', and '+NAMES[st.call.n]+' is coming':' and are talking to '+NAMES[0])+'.':st.why+' '+cap(NAMES[st.call.n])+' is coming.')+' The robot stays where you can see it until someone is there.')
 yield* P3.wait(1);st.ended=st.taken?'phone':'called';st.busy=false;st.what='Staying with you'
}
const cap=s=>s[0].toUpperCase()+s.slice(1)
function* tidyUp(){sim.order=[0,0,0];if(st.taking){st.taking=false;if(phone.where==='hand'){phone.where='floor';phone.th=0}const a=body.hands[st.hand],b=JSON.parse(JSON.stringify(st.restHand));for(let t=0;t<1;t+=TICK){body.hands[st.hand]=FIG.lerp(a,b,t);st.dirty=true;yield}body.hands[st.hand]=b;st.dirty=true}strip.held=-1;if(sim.arm){if(set.height<5)yield* pawDown();else yield* plantIn()}if(phone.where==='paws'){fromRel();phone.where=phone.rel[0]<92?'drawer':'floor';if(phone.where==='floor')phone.mu=friction()}if(sitting())yield* standUp()}
function* job(){
 st.busy=true;st.ended='';st.why='';yield* tidyUp();while(fall.on)yield
 if(st.time===0){
  phase(0);const voice=st.mode==='voice',answers=st.answer
  if(voice){speak('you','“Nanobot! I have fallen.”',4);say('You call out. It hears you.');yield* P3.wait(2.2)}
  else{say('It is ten past nine. You usually say good morning by nine, and have not. It goes to look.');yield* near_();}
  phase(1);speak('bot','Are you all right? Shall I bring your phone?',4);say('It asks once, clearly, and waits.');st.what='Asking';yield* P3.wait(3.5)
  if(answers){speak('you',pick(['“Yes, please. My phone.”','“I cannot get up. Bring me my phone.”','“My phone, please.”']),4);say('It goes for the phone. If the phone is not in your hand five minutes from now, it calls someone itself.');yield* P3.wait(1.5)}
  else{say('No answer. It does not wait: it calls the people you have chosen, and brings the phone all the same.');yield* P3.wait(2);ring_('No answer.')}
 }
 if(phone.where==='hand'){yield* stay();return}
 phase(2)
 for(let n=0;n<7;n++){
  st.tries=n
  if(phone.where==='high'){st.what='Going to look';yield* giveUp('The phone is on the table, 40 cm up, and nothing hangs down to pull. The robot cannot get it.');return}
  let why='';if(phone.where==='strip'){why=yield* pullDown();if(why){yield* giveUp(why);return}continue}
  if(phone.where==='floor'){phase(2);why=yield* load();if(why==='moved')continue;if(why){if(n<1&&/cling|follow/.test(why)){say(why+' It tries once more from the other end.');st.log.push(why);continue}yield* giveUp(why);return}}
  if(phone.where==='drawer'){why=yield* give();if(why==='moved')continue;if(why==='far'){st.log.push('set down too far');say('That is too far from your hand. It picks the phone up again.');continue}if(why){if(/sticks/.test(why)&&n<4){st.log.push(why);continue}yield* giveUp(why);return}
   yield* take();if(!st.call){st.call={n:0,t:2,state:'ringing',by:'you'}}yield* near_(470);yield* stay();return}
 }
 yield* giveUp('It has tried several times without getting the phone to you.')
}
function* halt(){yield* tidyUp();st.busy=false;st.what='Stopped';phase(-1);say('Stopped.'+(phone.where==='drawer'?' The phone is in its drawer.':'')+(st.call?' The call has been made and stays made.':'')+' Press Bring my phone to go on.')}

// ================= a new start =================
let want='any'                                             // where the visitor wants the phone to be
const clearOf=(x,y,r)=>{for(const s of solids)if(boxGap(s,x,y)<r)return false;for(const s of rounds)if(Math.hypot(x-s[0],y-s[1])<s[2]+r)return false;return x>AREA[0]+r&&x<AREA[2]-r&&y>AREA[1]+r&&y<AREA[3]-r}
/** A new random start. Most starts that turn out to have no way through are dealt again; one start in five is kept whatever it is, because real rooms are like that. */
function deal(n){
 if(n!==undefined)seed=n;st.seed=seed
 const any=chance(.2);for(let k=0;k<14;k++){
  lay();if(any)break
  const G=givingPlaces();let ok=G.length>0,S=[];if(ok&&phone.where==='floor'){nav.skip=true;nav.survey();S=seatsFor(phone);ok=S.length>0;nav.skip=false;nav.survey()}
  if(ok&&phone.where==='strip'){nav.pull=true;nav.survey();ok=nav.fits([strip.x+STAND.y,EDGE-2-STAND.x,90]);if(ok){const w=[phone.y,phone.a];phone.y=EDGE-147;S=seatsFor(phone);ok=S.length>0;[phone.y,phone.a]=w}nav.pull=false;nav.survey()}
  if(ok){const f=nav.flood(HOME);let F;while(!(F=f.next()).done);F=F.value;ok=G.some(s=>nav.nodeBy(F,s.pre))&&(!S.length||S.some(s=>nav.nodeBy(F,s.pre)))}
  if(ok)break
 }
}
function lay(){
 P3.run(null);set.height=34;set.stance=0;P3.teleport(...HOME);Object.assign(st,{busy:false,time:0,what:'Resting',strokes:0,slips:0,forced:0,ended:'',tries:0,log:[],call:null,gap:1e9,why:'',taken:false,taking:false,answer:chance(.8),landed:null,closest:''});talk.length=0;fall.on=false;nav.moved=false;nav.skip=nav.pull=false
 // the person: somewhere on the open floor, any way round
 for(let k=0;k<4000;k++){
  st.pose=pick(['side','side2','front','back']);const flip=chance(.5),x=between(-800,850),y=between(-850,150),turn=between(0,360),P=layDown(st.pose,flip,x,y,turn,onRug(x,y)?RUG.h:0);who.pose_(P)
  if(who.caps.some(([a,b,ra,rb])=>[0,.5,1].some(u=>{const p=mix(a,b,u);return !clearOf(p[0],p[1],(p[2]<390?ra+(rb-ra)*u:0)+15)||p[1]>TABLE.y0-60&&p[0]>TABLE.x0-80}))||who.dist([HOME[0],HOME[1]-40,60])<330)continue
  body=P;const free=st.pose==='side'||st.pose==='back'?0:1;st.hand=flip?1-free:free;break
 }
 rest={J:JSON.parse(JSON.stringify(who.J))};st.restHand=JSON.parse(JSON.stringify(body.hands[st.hand]));st.dirty=true
 // what lies about
 clutter.length=0
 const tryPut=(make,tries=300,gap=45)=>{for(let k=0;k<tries;k++){const c=make();c.low=lowPoints(c.bars);if(c.bars.some(([a,b,r])=>{const m=Math.ceil(P3.len(P3.sub(b,a))/60);for(let j=0;j<=m;j++){const p=mix(a,b,j/m);if(who.dist(p)<r+12||!clearOf(p[0],p[1],r+5)&&p[2]<800||p[1]>TABLE.y0-20&&p[0]>TABLE.x0-20&&p[2]>370)return true}return false}))continue
   if(c.low.some(p=>who.dist([p[0],p[1],20])<gap||Math.hypot(p[0]-HOME[0],p[1]-HOME[1])<300||clutter.some(o=>o.low.some(q=>Math.hypot(p[0]-q[0],p[1]-q[1])<p[2]+q[2]+10))||plateAt(p[0],p[1]+90)))continue
   clutter.push(c);return true}return false}
 const by=(r0,r1)=>{const a=between(0,2*Math.PI),r=between(r0,r1),H=who.J[pick(['chest','pelvis','knee0','hand'+st.hand])];return [H[0]+Math.cos(a)*r,H[1]+Math.sin(a)*r]}
 if(chance(.85))tryPut(()=>{const [x,y]=by(350,950),a=between(0,360),down=chance(.6),side=chance(.5)?90:-90;return {id:'walker',down,m:down?mul(mats(x,y,a),mul(move(0,0,side>0?245:225),turnX(side))):mats(x,y,a),get bars(){return tipped(WALKER,this.m)}}})
 if(chance(.5))tryPut(()=>{const [x,y]=by(300,900),a=between(0,360),m=mats(x,y,a);return {id:'cane',m,bars:tipped([[[-400,0,12],[380,0,12],11],[[380,0,12],[400,-60,12],13],[[400,-60,12],[385,-100,12],13]],m)}})
 for(const s of [1,-1])if(chance(.55))tryPut(()=>{const [x,y]=by(260,700),a=between(0,360),m=mats(x,y,a);return {id:'slipper',s,m,bars:tipped([[[-85,0,30],[85,0,30],42]],m)}},300,25)
 if(chance(.35))tryPut(()=>{const e=pick([0,1,2,3]),v=e<2,x=v?(e?RUG.x1:RUG.x0):between(-900,400),y=v?between(-900,-50):(e===3?RUG.y1:RUG.y0),a=(v?90:0)+between(-12,12),m=mats(x,y,a);return {id:'ruck',m,bars:tipped([[[-150,0,2],[150,0,2],26]],m)}},200,15)
 // the phone
 phone.th=0;phone.lit=0;phone.down=chance(.4);strip.on=false;strip.X=null
 const u=rnd(),w=want==='any'?(u<.55?'floor':u<.67?'plate':u<.87?'strip':'high'):want
 const sx=between(TABLE.x0+130,TABLE.x1-280),hang=between(313,TAIL);layStrip(sx,w==='high'?between(100,250):hang)
 if(w==='strip'||w==='high'&&chance(.5))Object.assign(phone,{where:w==='strip'?'strip':'high',x:sx,y:EDGE+TAIL-strip.H+2+phone.L/2,a:-90,z:TABLE.z+3,down:false})
 else if(w==='high')Object.assign(phone,{where:'high',x:sx+between(190,240),y:between(EDGE+130,TABLE.y1-110),a:between(0,360),z:TABLE.z})
 else if(w==='plate')Object.assign(phone,{where:'floor',x:PLATE.x+between(-5,5),y:PLATE.y+between(-8,8),a:90+between(-4,4),down:false})
 else for(let k=0;k<3000;k++){const x=between(AREA[0]+90,AREA[2]-90),y=between(AREA[1]+90,AREA[3]-90),a=between(0,360);Object.assign(phone,{x,y,a,where:'floor'});const e=[[75,37],[75,-37],[-75,37],[-75,-37],[0,0]].map(q=>toWorld([x,y,a],q)),r=onRug(x,y)
  if(e.some(q=>!clearOf(q[0],q[1],6)||onRug(...q)!==r||who.dist([q[0],q[1],15])<45||plateAt(...q)||clutter.some(c=>c.low.some(o=>Math.hypot(o[0]-q[0],o[1]-q[1])<o[2]+12)))||Math.hypot(x-HOME[0],y-HOME[1])<330||inReach(x,y)||Math.hypot(x-rest.J['hand'+st.hand][0],y-rest.J['hand'+st.hand][1])<380)continue;break}
 phone.mu=friction();nav.build();phase(-1)
 say('This time you lie '+LIE[st.pose].name+', and can move your '+(st.hand?'right':'left')+' hand. The phone is '+({floor:plateAt(phone.x,phone.y)?'on its charging plate':'on the floor',strip:'on its strip on the table',high:'on the table, with nothing to pull'})[phone.where]+'. Press Bring my phone.')
}
who.pose_=P=>{const {T,J}=FIG.solvePose(P);who.T=T;who.J=J;who.P=P;who.caps=FIG.CAPS(J);return who}
// ================= drawing =================
const look={},hideWall=e=>e[1]>970
function lathe(x,y,prof,N=30){const P=[],I=[];for(const [r,z] of prof)for(let j=0;j<=N;j++){const t=j/N*2*Math.PI;P.push(x+Math.cos(t)*r,y+Math.sin(t)*r,z)}for(let k=0;k<prof.length-1;k++)for(let j=0;j<N;j++){const a=k*(N+1)+j,b=a+N+1;I.push(a,a+1,b,a+1,b+1,b)}const g={p:P,i:I};g.n=P3.normals(P,I,true);return g}
function room(){
 const W=970,back={cast:false,hide:hideWall}
 put(box([-7000,-7000,-12],[7000,7000,0]),{color:'#b28a60',grain:[.018,.0014,.5],cast:false,shine:.1})
 put(box([-7000,W,0],[7000,W+14,2700]),{...back,color:'#dcd3c1',shine:0});put(box([-7000,W-12,0],[7000,W,100]),{...back,color:'#f4efe4'});put(box([-7000,W-7,820],[7000,W,850]),{...back,color:'#f0e8d8'})
 put(box([-7000,W-3,100],[7000,W,820]),{...back,color:'#c3cdbd',shine:0})
 put(roundBox([RUG.x0,RUG.y0,0],[RUG.x1,RUG.y1,RUG.h],4,2),{color:'#8c4a43',grain:[.1,.1,.1],shine:0});put(roundBox([RUG.x0+60,RUG.y0+60,2],[RUG.x1-60,RUG.y1-60,RUG.h+.5],2,1),{color:'#d9c39c',grain:[.1,.1,.1],shine:0,cast:false});put(roundBox([RUG.x0+95,RUG.y0+95,2],[RUG.x1-95,RUG.y1-95,RUG.h+1],2,1),{color:'#a05a50',grain:[.1,.1,.1],shine:0,cast:false})
 {const g=[];for(let i=0;i<5;i++)for(let j=0;j<3;j++){const x=RUG.x0+260+i*320,y=RUG.y0+240+j*410;g.push(cylinder([x,y,2],[x,y,RUG.h+1.6],62,4),cylinder([x+160,y+205,2],[x+160,y+205,RUG.h+1.6],26,4))}put(merge(g.slice(0)),{color:'#d3b98d',grain:[.1,.1,.1],shine:0,cast:false})}
 // armchair with a knitted blanket
 const [cx0,cy0,cx1,cy1]=CHAIR,cl={color:'#5f7a68',grain:[.13,.13,.13],shine:0};put(merge([roundBox([cx0+20,cy0+40,90],[cx1-20,cy1-40,330],30),roundBox([cx0,cy0,90],[cx0+165,cy1-30,600],60),roundBox([cx1-165,cy0,90],[cx1,cy1-30,600],60),roundBox([cx0+40,cy1-250,250],[cx1-40,cy1-10,1010],80)]),cl)
 put(roundBox([cx0+170,cy0+10,300],[cx1-170,cy1-240,465],45),{...cl,color:'#6d8a76'});put(cushion([(cx0+cx1)/2,cy1-300,640],[180,70,170],.55,.9,16),{color:'#d9a441',grain:[.15,.15,.15],shine:0});put(merge([[cx0+60,cy0+50],[cx1-60,cy0+50],[cx0+60,cy1-70],[cx1-60,cy1-70]].map(([x,y])=>cylinder([x,y,0],[x,y,95],20,12))),{color:'#4b3322'})
 put(merge([roundBox([cx1-172,cy0+130,300],[cx1+9,cy0+480,612],62)]),{color:'#c98a7a',grain:[.25,.25,.25],shine:0})
 // sideboard: photographs, a radio, a vase
 const [bx0,by0,bx1,by1]=BOARD,Z=700;put(roundBox([bx0,by0+12,110],[bx1,by1,Z],10,2),{color:'#a56f41',grain:[.0025,.04,.04],shine:.15});put(box([bx0+30,by0+40,0],[bx1-30,by1,112]),{color:'#50341f'})
 const doors=[],knobs=[];for(let k=0;k<3;k++){const x=bx0+20+k*(bx1-bx0-30)/3,w=(bx1-bx0-30)/3-10;doors.push(roundBox([x,by0,130],[x+w,by0+14,Z-24],4,2));knobs.push(cylinder([x+w-36,by0,430],[x+w-36,by0-20,430],11,12))}put(merge(doors),{color:'#b67d4c',grain:[.0025,.04,.04],shine:.15});put(merge(knobs),{color:'#e0c27a',shine:.4})
 for(const [x,w,h,c,p] of [[bx0+160,130,170,'#efe7d6','#7f9aa8'],[bx0+330,100,130,'#d8b46a','#c7a184'],[bx0+470,150,110,'#efe7d6','#8aa27e']]){const m=mul(move(x,by1-90,Z),turnX(-9));put(roundBox([-w/2,-8,0],[w/2,8,h],4,2),{color:c,model:m});put(box([-w/2+14,-9.5,14],[w/2-14,-8,h-14]),{color:p,model:m,shine:0});put(merge([cushion([-14,-10,h*.45],[13,2,15],1,1,8),cushion([16,-10,h*.42],[12,2,14],1,1,8)]),{color:'#f0d9c4',model:m,shine:0})}
 put(roundBox([bx1-420,by1-170,Z],[bx1-190,by1-60,Z+140],16,3),{color:'#8b5a35',grain:[.02,.05,.05],shine:.2});put(merge([cylinder([bx1-360,by1-170,Z+70],[bx1-360,by1-174,Z+70],46,28)]),{color:'#d9c8a4',shine:0});put(merge([cylinder([bx1-250,by1-170,Z+90],[bx1-250,by1-182,Z+90],15,16),cylinder([bx1-250,by1-170,Z+48],[bx1-250,by1-182,Z+48],15,16)]),{color:'#efe3c6'})
 put(lathe(bx1-95,by1-120,[[0,Z],[42,Z],[60,Z+60],[52,Z+120],[26,Z+165],[34,Z+190],[28,Z+190],[20,Z+165]]),{color:'#5e88a0',shine:.35});{const g=[],f=[];for(let k=0;k<9;k++){const a=k*2.4,r=40+30*((k*.37)%1),h=Z+300+80*((k*.61)%1),x=bx1-95,y=by1-120;g.push(tube([[x,y,Z+170],[x+Math.cos(a)*r*.4,y+Math.sin(a)*r*.4,Z+250],[x+Math.cos(a)*r,y+Math.sin(a)*r,h]],3,5));f.push(cushion([x+Math.cos(a)*r,y+Math.sin(a)*r,h],[24,24,17],1,1,8))}put(merge(g),{color:'#4e7f4f'});put(merge(f),{color:'#f2f0e6',shine:0})}
 // the table, a mug, a book
 put(merge([roundBox([TABLE.x0,TABLE.y0,TABLE.z-22],[TABLE.x1,TABLE.y1,TABLE.z],5,2),...tableLegs.map(([x,y])=>roundBox([x-18,y-18,0],[x+18,y+18,TABLE.z-20],5,2)),box([TABLE.x0+30,TABLE.y0+28,TABLE.z-70],[TABLE.x1-30,TABLE.y0+40,TABLE.z-20])]),{color:'#8a5a34',grain:[.003,.03,.03],shine:.18})
 put(lathe(TABLE.x1-90,TABLE.y1-110,[[0,TABLE.z],[33,TABLE.z],[38,TABLE.z+86],[33,TABLE.z+86],[30,TABLE.z+8],[0,TABLE.z+8]]),{color:'#e9e2d2',shine:.3});put(merge([roundBox([TABLE.x0+30,TABLE.y1-190,TABLE.z],[TABLE.x0+215,TABLE.y1-55,TABLE.z+22],2,1)]),{color:'#41627c'});put(box([TABLE.x0+33,TABLE.y1-193,TABLE.z+3],[TABLE.x0+212,TABLE.y1-58,TABLE.z+19]),{color:'#f3ecdb'})
 // lamp, plant, window with curtains, clock, pictures
 put(merge([cylinder([LAMP[0],LAMP[1],0],[LAMP[0],LAMP[1],18],105,30),cylinder([LAMP[0],LAMP[1],18],[LAMP[0],LAMP[1],1380],10,12)]),{color:'#6b5237',shine:.3});put(lathe(LAMP[0],LAMP[1],[[175,1340],[105,1600]]),{color:'#f3dcae',emit:.35,shine:0})
 put(lathe(POT[0],POT[1],[[0,2],[84,2],[112,220],[100,220],[80,14],[0,14]]),{color:'#c46f4c',shine:.05});{const g=[];for(let k=0;k<17;k++){const a=k*2.4,h=480+330*((k*.37)%1),r=90+170*((k*.61)%1),x=POT[0],y=POT[1];g.push(tube([[x,y,190],[x+Math.cos(a)*r*.35,y+Math.sin(a)*r*.35,h*.7],[x+Math.cos(a)*r,y+Math.sin(a)*r,h]],6,6),cushion([x+Math.cos(a)*r,y+Math.sin(a)*r,h],[80,60,14],1,1,7))}put(merge(g),{color:'#4c7a4c',shine:.1})}
 const wx=[880,1560],wz=[1010,2050];put(merge([box([wx[0],W-24,wz[0]],[wx[1],W,wz[0]+40]),box([wx[0],W-24,wz[1]-40],[wx[1],W,wz[1]]),box([wx[0],W-24,wz[0]],[wx[0]+40,W,wz[1]]),box([wx[1]-40,W-24,wz[0]],[wx[1],W,wz[1]]),box([1204,W-20,wz[0]],[1236,W,wz[1]]),box([wx[0]-40,W-70,wz[0]-24],[wx[1]+40,W,wz[0]])]),{...back,color:'#fbf8f1'})
 put(box([wx[0]+40,W-6,wz[0]+40],[wx[1]-40,W-4,wz[1]-40]),{...back,color:'#cfe5ee',emit:.5,shine:0});for(const x of [wx[0]-190,wx[1]+10]){const g=[];for(let k=0;k<7;k++)g.push(cylinder([x+k*29,W-60+(k%2?12:0),700],[x+k*29,W-60+(k%2?12:0),2150],20,10));put(merge(g),{color:'#e6d3b2',cast:false,shine:0,hide:hideWall})}
 put(cylinder([170,W-18,1650],[170,W,1650],150,40),{...back,color:'#7a5433'});put(cylinder([170,W-21,1650],[170,W-17,1650],132,40),{...back,color:'#f8f4ea',shine:0});put(merge(Array.from({length:12},(_,k)=>{const a=k*30*D;return box([170+Math.sin(a)*114-4,W-23,1650+Math.cos(a)*114-4],[170+Math.sin(a)*114+4,W-20,1650+Math.cos(a)*114+4])})),{...back,color:'#3a2f26'})
 for(const [l,w,a] of [[70,7,275],[104,5,60]])put(box([-w,-2,-14],[w,0,l]),{...back,color:'#3a2f26',model:mul(move(170,W-23,1650),lift(-a))})
 for(const [x,z,w,h,c] of [[-1370,1560,420,300,'#9db3a2'],[-260,1540,240,320,'#c9a06a']]){put(roundBox([x-w/2,W-20,z-h/2],[x+w/2,W,z+h/2],6,2),{...back,color:'#6e4e30'});put(box([x-w/2+24,W-22,z-h/2+24],[x+w/2-24,W-19,z+h/2-24]),{...back,color:c,shine:0});put(cushion([x,W-22,z-h/2+60],[w/2-40,2,46],.9,1,12),{...back,color:'#5f7f6a',shine:0})}
 // the robot's own corner, and the charging plate for the phone
 put(roundBox([HOME[0]-95,HOME[1]-100,0],[HOME[0]+95,688,3],1.5,1),{color:'#3c4a45',shine:.05,cast:false});put(roundBox([HOME[0]-60,662,0],[HOME[0]+60,692,70],8,3),{color:'#eef0ea',shine:.2});look.dock=put(cylinder([HOME[0],660,46],[HOME[0],663,46],7,14),{color:'#4fd68a',emit:1})
 put(roundBox([PLATE.x-55,PLATE.y-92,0],[PLATE.x+55,688,PLATE.h],1,1),{color:'#3a4146',shine:.35,cast:false});put(merge([ring([PLATE.x,PLATE.y,2.2],26,1.1),ring([PLATE.x,PLATE.y,2.2],18,1.1)]),{color:'#e0a93b',cast:false})
}
function movables(){
 const bars=(l,seg=9)=>merge(l.map(([a,b,r])=>cylinder(a,b,r,seg)))
 look.walker=[put(merge([bars(WALKER,12),...WALKER.flatMap(([a,b,r])=>[a,b].map(p=>cushion(p,[r,r,r],1,1,6)))]),{color:'#b9c0c4',shine:.5}),put(merge([-1,1].map(s=>cylinder([s*251,-125,803],[s*251,55,836],19,14))),{color:'#3b4147'}),put(merge([-1,1].flatMap(s=>[-230,210].map(y=>cylinder([s*270,y,0],[s*270,y,38],18,12)))),{color:'#3b4147'})]
 look.cane=[put(merge([bars([[[-400,0,12],[380,0,12],10]],12),tube([[380,0,12],[415,-14,12],[425,-50,12],[408,-86,12],[385,-100,12]],11,10)]),{color:'#7c4f2c',grain:[.02,.2,.2],shine:.25}),put(cylinder([-425,0,12],[-396,0,12],14,12),{color:'#2c2c2c'})]
 const slip=s=>[put(merge([cushion([0,0,9],[128,44,10],.8,.7,16)]),{color:'#4b3b33',shine:0}),put(cushion([52,0,32],[74,43,34],.9,.9,16),{color:'#7b8fa6',grain:[.2,.2,.2],shine:0}),put(cushion([52,0,58],[46,28,12],1,1,12),{color:'#f1ece0',grain:[.3,.3,.3],shine:0})]
 look.slipper1=slip(1);look['slipper-1']=slip(-1);look.ruck=[put(cushion([0,0,3],[185,36,27],.9,1,20),{color:'#8c4a43',grain:[.1,.1,.1],shine:0})]
 look.phone=[put(roundBox([-75,-37,-5],[75,37,5],4.5,3),{color:'#2d5d8a',shine:.3}),put(roundBox([-71,-33.5,4.4],[71,33.5,5.4],.4,1),{color:'#11161a',shine:.6}),put(merge([cylinder([-62,22,-5],[-62,22,-6.6],8,14),cylinder([-42,22,-5],[-42,22,-6.6],8,14)]),{color:'#10151a',shine:.5})]
 look.call=[put(cylinder([18,0,5.4],[18,0,5.8],17,26),{color:'#ffffff',emit:.6,cast:false}),put(merge([box([-42,-20,5.4],[-37,20,5.8]),box([-32,-12,5.4],[-28,12,5.8])]),{color:'#eafff2',emit:.6,cast:false})]
 {const g=ribbon();look.strip=put(g,{color:'#d8752f',grain:[.2,.2,.2],shine:0,dynamic:true})}look.ring=put(ring([0,0,0],14,3,[0,1,0],24),{color:'#c9ced2',shine:.6})
}
/** The strip as a flat ribbon: narrow where it is tail, wide where the phone lies. */
function ribbon(){
 const X=strip.X,P=[],N=[],I=[],w=k=>k*DS<TAIL-18?12:k*DS<TAIL?12+31*(k*DS-TAIL+18)/18:43
 for(let k=0;k<NS;k++){const a=X[Math.max(0,k-1)],b=X[Math.min(NS-1,k+1)],t=P3.norm(P3.sub(b,a)),n=P3.norm(P3.cross([1,0,0],t)),u=P3.norm(P3.cross(t,n));for(const s of [-1,1]){const e=P3.add(X[k],P3.mulS(u,s*w(k)));P.push(...e);N.push(...n)}}
 for(let k=0;k<NS-1;k++){const a=2*k;I.push(a,a+1,a+2,a+1,a+3,a+2)}return {p:P,n:N,i:I}
}
const bareMat=(x,y,z,a,th)=>mul(mul(move(x,y,z),turnZ(a)),lift(th))
function show(){
 if(st.dirty){who.pose(body);st.dirty=false}
 for(const id of ['walker','cane','slipper1','slipper-1','ruck']){const c=clutter.find(o=>(o.id==='slipper'?o.id+o.s:o.id)===id);for(const o of look[id]){o.visible=!!c;if(c)o.model=c.m}}
 const flat=!['air','hand'].includes(phone.where),z=phone.where==='air'?phone.z:phoneZ()+phone.H/2,m=mul(bareMat(phone.x,phone.y,z,phone.a,phone.th),phone.down?turnX(180):P3.ONE);for(const o of [...look.phone,...look.call])o.model=m
 const lit=phone.lit>0,c=lit?'#2f9e63':'#11161a';if(look.phone[1].color!==c)look.phone[1].paint(c);look.phone[1].emit=lit?.7:0;for(const o of look.call)o.visible=lit
 look.strip.visible=look.ring.visible=strip.on;if(strip.on&&live){P3.refresh(look.strip.mesh,ribbon());const r=strip.X[0];look.ring.model=move(r[0],r[1],Math.max(r[2]-12,bot.ground(r[0],r[1])+3))}
 look.dock.emit=st.call?(performance.now()%700<350?1.4:.2):1;const dc=st.call?'#ff7a45':'#4fd68a';if(look.dock.color!==dc)look.dock.paint(dc)
}
const VIEWS={Room:()=>({az:-80,el:30,dist:5000,at:[-20,-230,150]}),'By the hand':()=>{const H=rest.J['hand'+st.hand];return {az:-62,el:32,dist:1500,at:[H[0],H[1],50]}},'At the table':()=>({az:-128,el:16,dist:1700,at:[strip.x+40,200,190]}),'From above':()=>({az:-90,el:86,dist:5200,at:[0,-260,0]})}
const cam={follow:false,shown:0},clock=t=>Math.floor(t/60)+':'+String(Math.floor(t%60)).padStart(2,'0')
function setView(n){Object.assign(view,VIEWS[n]());cam.follow=false;if(stage.clientWidth<560)view.dist*=1.15;marks()}
function marks(){
 const s=(q,v)=>$(q).setAttribute('aria-pressed',v);$('#pause').textContent=app.paused?'Play':'Pause';s('#follow',cam.follow);s('#labels',scene.showLabels)
 document.querySelectorAll('#speeds button').forEach(b=>b.setAttribute('aria-pressed',b.textContent==='×'+app.speed));document.querySelectorAll('#colors button').forEach((b,k)=>b.setAttribute('aria-pressed',k===P3.finish));document.querySelectorAll('#where button').forEach(b=>b.setAttribute('aria-pressed',WHERE[b.textContent]===want))
}
const WHERE={Anywhere:'any','On the floor':'floor','On its strip':'strip','Out of reach':'high'}
function start(mode){if(st.busy)return;if(app.paused){app.paused=false;marks()}if(st.time===0||st.ended){if(st.ended){say('That one is done. Press New random start for another.');return}st.mode=mode}P3.run(job)}
const stop=()=>{if(st.busy){st.what='Stopping';P3.run(halt)}}
function page(){
 P3.buttons('#views',Object.keys(VIEWS),setView);P3.buttons('#speeds',['×1','×2','×4'],n=>{app.speed=+n.slice(1);marks()});P3.buttons('#colors',['Clay','Sage','Graphite'],n=>{P3.finish=['Clay','Sage','Graphite'].indexOf(n);marks()})
 P3.buttons('#where',Object.keys(WHERE),n=>{want=WHERE[n];deal();marks()});$('#steps').innerHTML=STEPS.map(s=>'<li>'+s+'</li>').join('')
 $('#pause').onclick=()=>{app.paused=!app.paused;marks()};$('#follow').onclick=()=>{cam.follow=!cam.follow;if(cam.follow)view.dist=Math.min(view.dist,1700);marks()};$('#labels').onclick=()=>{scene.showLabels=!scene.showLabels;marks()};$('#plus').onclick=()=>P3.zoom(1/1.2);$('#minus').onclick=()=>P3.zoom(1.2)
 $('#go').onclick=()=>start('voice');$('#missed').onclick=()=>start('missed');$('#stop').onclick=stop;$('#new').onclick=()=>{deal();marks()}
 // the phone can be dragged about on the floor
 let grab=null;const floorAt=r=>{const t=(8-r.from[2])/r.dir[2];return t>0?[r.from[0]+r.dir[0]*t,r.from[1]+r.dir[1]*t]:null}
 app.onGrab=r=>{const p=floorAt(r);if(!p||phone.where!=='floor'||st.taken||phoneGap(...p)>22)return false;grab=[phone.x-p[0],phone.y-p[1]];return true}
 app.onDrag=r=>{const p=floorAt(r);if(!p||!grab||phone.where!=='floor')return;const x=p[0]+grab[0],y=p[1]+grab[1],b=toBody(sim.pose,[x,y]);if(!clearOf(x,y,45)||who.dist([x,y,15])<55||Math.hypot(b[0],b[1])<200)return;phone.x=x;phone.y=y}
 app.onDrop=()=>{if(grab){phone.mu=friction();nav.moved=true}grab=null}
 scene.labels=[{text:'The phone',p:()=>[phone.x,phone.y,phoneZ()+10],dx:30,dy:-60},{text:'The hand you can move',p:()=>handAt(),dx:-90,dy:-70},{text:'Ring on the felt strip',p:()=>strip.on?strip.X[0]:null,dx:40,dy:50},{text:'Charging plate',p:[PLATE.x,PLATE.y,4],dx:30,dy:55},{text:'The robot’s own place',p:[HOME[0],650,60],dx:-150,dy:-40},{text:'Walking frame',p:()=>{const c=clutter.find(o=>o.id==='walker');return c?at(c.m,[250,0,835]):null},dx:40,dy:-40},{text:'Rug rucked up',p:()=>{const c=clutter.find(o=>o.id==='ruck');return c?at(c.m,[0,0,25]):null},dx:40,dy:-40}]
}
const needs=()=>phone.mu*phone.kg*9.81
app.tick=dt=>{
 st.clock+=dt;if(st.busy)st.time+=dt;stripStep(dt,strip.held>=0?clawAt():null)
 if(phone.where==='strip'&&phone.y<EDGE-1)tip();if(fall.on)fallStep(dt);if(phone.where==='drawer'||phone.where==='paws')fromRel()
 callStep(dt);if(st.busy&&!st.call&&!st.taken&&st.time>LIMIT)ring_('Five minutes have passed.')
 if(++st.n%16===0){                                         // how near does any part of it come to the person; are all joints inside their limits
  if(sim.q.some((q,i)=>!allowed(i,q))||sim.bad.some(b=>b))st.joints++
  const b=robotBase_(),c=who.J.pelvis;if(Math.hypot(b[12]-c[0],b[13]-c[1])<1600){const f=P3.legFrames();let g=1e9;for(const p of [[98,40,20],[98,-40,20],[-69,76,30],[-69,-76,30],[60,76,30],[60,-76,30],[0,0,60]])g=Math.min(g,who.dist(at(b,p)));f.forEach((m,i)=>{g=Math.min(g,who.dist(at(m[2],i<2?[80,0,0]:foot[i].p)),who.dist(at(m[1],[C.FEM,0,0]))-8)});st.now=g;if(g<st.gap&&!st.taking){st.gap=g;st.closest=st.what}}else st.now=1e9
 }
}
st.n=0;st.joints=0;st.now=1e9;const robotBase_=P3.robotBase
app.frame=dt=>{
 show();if(cam.follow){const e=1-Math.exp(-dt/.4),b=bodyPose(),to=[b[0],b[1],60];view.at=view.at.map((x,k)=>x+(to[k]-x)*e)}
 if(performance.now()-cam.shown>150){
  cam.shown=performance.now();const h=handAt(),left=LIMIT-st.time
  P3.stats([['Time',clock(st.time)],['Phone to hand',(Math.hypot(phone.x-h[0],phone.y-h[1])/1000).toFixed(2)+' m'],['It calls by itself',st.call&&st.call.by==='robot'?'has called':st.taken?'not needed':'in '+clock(Math.max(0,left))],['Phone to drag',needs().toFixed(1)+' N of 4 N'],['Nearest to you',st.gap>900?'over 90 cm':(st.gap/10).toFixed(0)+' cm'],['Now',st.what]])
 }
}
app.overlay=fg=>{                                          // what is said, as bubbles
 fg.font='600 14px system-ui';fg.textBaseline='middle';const W=stage.clientWidth,H=stage.clientHeight
 for(const t of talk){
  if(t.until<st.clock||!t.text)continue;const b=bodyPose(),p=P3.project(t.by==='you'?P3.add(who.J.head,[0,0,95]):[b[0],b[1],150]);if(!p)continue
  const words=t.text.split(' '),lines=[''],max=Math.min(230,W-40);for(const w of words){const l=lines[lines.length-1];if(l&&fg.measureText(l+' '+w).width>max)lines.push(w);else lines[lines.length-1]=l?l+' '+w:w}
  const w=Math.max(...lines.map(l=>fg.measureText(l).width))+22,h=lines.length*19+13,x=clamp(p[0]-w/2+(t.by==='contact'?90:0),6,W-w-6),y=clamp(p[1]-h-20-(t.by==='contact'?h+8:0),6,H-h-20),you=t.by==='you'
  fg.fillStyle=you?'#ffffff':t.by==='contact'?'#ffe9d6':'#94edbd';fg.strokeStyle='#10261c';fg.lineWidth=1.5;fg.beginPath();fg.roundRect(x,y,w,h,10);fg.fill();fg.stroke();fg.beginPath();fg.moveTo(clamp(p[0]-7,x+10,x+w-24),y+h-.8);fg.lineTo(p[0],y+h+14);fg.lineTo(clamp(p[0]+7,x+24,x+w-10),y+h-.8);fg.fill();fg.stroke();fg.fillStyle='#10261c';lines.forEach((l,k)=>fg.fillText(l,x+11,y+16+k*19))
 }
}
const wants=typeof location!=='undefined'&&new URLSearchParams(location.search).get('seed')
deal(wants?+wants:undefined)
if(live){who.build();room();movables();scene.centre=[0,-250,300];scene.radius=2500;scene.sky='#dcd3c1';scene.sun=P3.norm([-.45,-.62,1]);Object.assign(view,{min:350,max:9000});page();app.speed=2;setView('Room');marks();P3.start()}
return {st,phone,strip,who,clutter,deal,start,stop,halt,job,nav,fall,givingPlaces,seatsFor,inReach,setView,want:w=>{want=w},get rest(){return rest},
 report:()=>({seed:st.seed,t:Math.round(st.time),what:st.what,ended:st.ended,closest:st.closest,why:st.why,pose:st.pose,phone:phone.where,clutter:clutter.map(c=>c.id+(c.down?' down':'')).join(),strokes:st.strokes,slips:st.slips,forced:st.forced,gap:Math.round(st.gap),joints:st.joints,call:st.call&&st.call.by,landed:st.landed,log:st.log})}
})()
if(typeof module!=='undefined')module.exports=FALL
