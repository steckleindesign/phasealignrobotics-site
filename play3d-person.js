'use strict'
// A simple human figure, 1.7 m tall, for scenes where the robot works on or beside a person. Loaded after play3d.js. mm, z up.
// The body is one smooth surface round a set of bones, so a page can also ask where that surface is: dist(p), top(x,y), normal(p).
// It is a stand-in for scale, not a model of a person: the skin does not give and the figure does not move by itself.
// makePerson({pose:'prone'|'sitting'|'reclined', at:[x,y,z], turn:degrees, joints:{name:[x,y,z]}, cell})
//   prone:    lies face down on a flat surface at z=0 of its frame, pelvis at the origin, head towards +y, arms up beside the head
//   sitting:  sits on a surface at z=0 of its frame, pelvis at the origin, facing -y, leaning back a little; feet hang to z=-seat (option seat, 440)
//   reclined: lies on its back on a surface at z=0, head raised towards +y, knees bent
const makePerson=(()=>{
const {sub,add,mulS,dot,len,norm}=P3
const POSES={
 prone:()=>({pelvis:[0,0,108],belly:[0,190,104],chest:[0,390,118],neck:[0,560,112],head:[0,672,104],crown:[0,745,108],hip:[88,-10,98],knee:[105,-430,66],ankle:[112,-830,52],toe:[122,-960,34],shoulder:[165,480,112],elbow:[390,560,52],wrist:[330,790,42],hand:[290,880,34]}),
 sitting:seat=>({pelvis:[0,10,98],belly:[0,40,235],chest:[0,75,410],neck:[0,100,570],head:[0,72,690],crown:[0,82,752],hip:[90,-10,88],knee:[125,-440,62],ankle:[128,-455,75-seat],toe:[136,-590,34-seat],shoulder:[168,88,490],elbow:[245,20,250],wrist:[165,-190,175],hand:[130,-270,160]}),
 reclined:()=>({pelvis:[0,0,100],belly:[0,170,125],chest:[0,340,185],neck:[0,490,275],head:[0,575,372],crown:[0,620,425],hip:[90,-20,98],knee:[112,-370,265],ankle:[112,-660,58],toe:[122,-800,45],shoulder:[165,430,205],elbow:[265,215,82],wrist:[130,60,215],hand:[60,20,225]}),
}
const smin=(a,b,k)=>{const h=Math.max(k-Math.abs(a-b),0)/k;return Math.min(a,b)-h*h*k*.25}
// distance to a bone: a bar from a to b with radius ra at one end and rb at the other
const bone=(a,b,ra,rb)=>{const d=sub(b,a),l2=dot(d,d)||1;return p=>{const e=sub(p,a),t=Math.max(0,Math.min(1,dot(e,d)/l2));return len(sub(e,mulS(d,t)))-ra-(rb-ra)*t}}
/** A smooth surface where f(p)=0 inside the box lo..hi (surface nets): {p,n,i}. */
function skin(f,lo,hi,c){
 const n=[0,1,2].map(k=>Math.ceil((hi[k]-lo[k])/c)+1),[nx,ny,nz]=n,id=(x,y,z)=>(z*ny+y)*nx+x,F=new Float32Array(nx*ny*nz),V=new Int32Array(nx*ny*nz).fill(-1),P=[],N=[],I=[]
 for(let z=0;z<nz;z++)for(let y=0;y<ny;y++)for(let x=0;x<nx;x++)F[id(x,y,z)]=f([lo[0]+x*c,lo[1]+y*c,lo[2]+z*c])
 const E=[[0,1],[2,3],[4,5],[6,7],[0,2],[1,3],[4,6],[5,7],[0,4],[1,5],[2,6],[3,7]]
 for(let z=0;z<nz-1;z++)for(let y=0;y<ny-1;y++)for(let x=0;x<nx-1;x++){
  const v=[];let m=0;for(let k=0;k<8;k++){v[k]=F[id(x+(k&1),y+(k>>1&1),z+(k>>2))];if(v[k]<0)m|=1<<k}
  if(!m||m===255)continue
  let s=[0,0,0],q=0;for(const [a,b] of E)if((v[a]<0)!==(v[b]<0)){const t=v[a]/(v[a]-v[b]);for(let r=0;r<3;r++)s[r]+=(a>>r&1)+((b>>r&1)-(a>>r&1))*t;q++}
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
const grad=(f,p)=>norm([0,1,2].map(k=>{const a=p.slice(),b=p.slice();a[k]+=2;b[k]-=2;return f(a)-f(b)}))
return function(o={}){
 const J={...POSES[o.pose||'prone'](o.seat??440),...o.joints},m=p=>[-p[0],p[1],p[2]],both=g=>[g(p=>p),g(m)].flat(),K=o.cell||13
 const side=(r,x)=>both(M=>[bone(M(r[0]),M(r[1]),r[2],r[3])]),up=(p,x)=>[p[0]+x,p[1],p[2]]
 const across=(a,b,xa,xb,ra,rb)=>both(M=>[bone(M(up(J[a],xa)),M(up(J[b],xb)),ra,rb)])
 const L=(a,b,ra,rb)=>both(M=>[bone(M(J[a]),M(J[b]),ra,rb)]),mid=(a,b,t)=>add(J[a],mulS(sub(J[b],J[a]),t))
 const sleeve=mid('shoulder','elbow',.62),ell=J.elbow
 // k: how far neighbouring bones flow into each other
 const make=(list,k)=>p=>{let d=1e9;for(const b of list)d=smin(d,b(p),k);return d}
 const part={
  shirt:{color:o.shirt||'#c9d3cf',f:make([...across('pelvis','belly',52,48,96,88),...across('belly','chest',48,72,88,96),...across('chest','neck',72,18,96,58),bone(J.pelvis,J.chest,98,102),...L('chest','shoulder',90,62),...both(M=>[bone(M(J.shoulder),M(sleeve),60,52)])],46)},
  trousers:{color:o.trousers||'#46566b',f:make([...across('pelvis','pelvis',56,58,97,97),...L('hip','knee',88,60),...L('knee','ankle',58,43)],40)},
  skin:{color:o.skin||'#c98f6b',f:make([bone(J.neck,J.head,54,58),bone(J.head,J.crown,80,82),...both(M=>[bone(M(sleeve),M(ell),44,38)]),...L('elbow','wrist',38,28),...L('wrist','hand',29,33)],22)},
  feet:{color:o.socks||'#e8e4da',f:make(L('ankle','toe',41,33),20)},
 }
 {const c=mid('head','crown',.75),b=sub(J.crown,J.head),h=norm(b),back=o.pose==='sitting'?[0,1,0]:o.pose==='reclined'?[0,.7,-.7]:[0,.35,.95],q=add(c,mulS(norm(add(h,mulS(back,1.1))),17));part.hair={color:o.hair||'#3c2c22',f:p=>len(sub(p,q))-88}}
 const a=(o.turn||0)*D,ca=Math.cos(a),sa=Math.sin(a),T=o.at||[0,0,0],M=mul(move(...T),turnZ(o.turn||0))
 const into=p=>{const x=p[0]-T[0],y=p[1]-T[1];return [ca*x+sa*y,-sa*x+ca*y,p[2]-T[2]]},out=p=>[T[0]+ca*p[0]-sa*p[1],T[1]+sa*p[0]+ca*p[1],T[2]+p[2]]
 const all=Object.values(part).map(q=>q.f),local=p=>{let d=1e9;for(const f of all)d=Math.min(d,f(p));return d}
 const box=()=>{const pts=Object.values(J).flatMap(p=>[p,m(p)]);return [[0,1,2].map(k=>Math.min(...pts.map(p=>p[k]))-125),[0,1,2].map(k=>Math.max(...pts.map(p=>p[k]))+125)]}
 const api={
  /** Distance from a point in the room to the body's surface (negative inside). Close to exact near the surface. */
  dist:p=>local(into(p)),
  /** Which way the surface faces nearest to a point. */
  normal:p=>{const n=grad(local,into(p));return [ca*n[0]-sa*n[1],sa*n[0]+ca*n[1],n[2]]},
  /** Height of the body's upper surface above (x,y), or null beside it. from: start looking at this height. */
  top(x,y,from=T[2]+900){let z=from;for(let k=0;k<90;k++){const d=api.dist([x,y,z]);if(d<.4)return z;z-=Math.max(.4,d*.8);if(z<T[2]-600)return null}return z},
  /** Where a joint is in the room: pelvis, belly, chest, neck, head, crown; hip, knee, ankle, toe, shoulder, elbow, wrist, hand (side 1 or -1). */
  joint:(name,side=1)=>out(side<0?m(J[name]):J[name]),
  /** Adds the figure to the scene; returns the scene objects by part. */
  build(){const [lo,hi]=box(),r={};for(const [name,q] of Object.entries(part))r[name]=P3.put(skin(q.f,lo,hi,K),{color:q.color,model:M,shine:name==='hair'?.1:.02});return r},
 }
 return api
}
})()
if(typeof module!=='undefined')module.exports={makePerson}
