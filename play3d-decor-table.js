'use strict'
// Things on and round a table, for the workbench, the chess table, the mosaic corner and the first playground. Same style as play3d-decor.js, loaded after it. mm, z up.
// Two kinds of functions: pieces put themselves into the scene (DECOR_TABLE.pegboard({at,...})); builders (first argument: to) add their shapes to a piece that is being made,
// so that many tools become few objects. Flat tools lie on z=0 with their length along y, working end at +y; hang() stands them up on a wall.
const DECOR_TABLE=(()=>{
const {box,roundBox,tube,cylinder,ring,cushion,normals,merge,moved,facet,put,sub,add,mulS,norm,cross,len}=P3
const {M,X,Y,Z,wood,shade,blend,randoms,turnY,lathe,sheet,plate,disc,taper}=DECOR
const V={beech:'#d9b184',ash:'#dcc39a',grip:'#c8502f',dark:'#2a2d30',steel:'#b4b9bc'}
const place=(x,y,z=0,a=0)=>mul(move(x,y,z),turnZ(a))
/** The same collector, with everything moved by m first; wood keeps its grain along the same edge. */
const grainOf=(g,m)=>{const a=g[0]<=g[1]&&g[0]<=g[2]?0:g[1]<=g[2]?1:2,v=[0,1,2].map(k=>Math.abs(m[4*a+k])),b=v[0]>=v[1]&&v[0]>=v[2]?0:v[1]>=v[2]?1:2;return [X,Y,Z][b]}
const via=(to,m)=>(mat,...s)=>to(mat.grain?{...mat,grain:grainOf(mat.grain,m)}:mat,s.flat().filter(Boolean).map(g=>moved(g,m)))
/** Many pieces of this file as one: shapes of the same material in all of them become one object. together({hide},()=>{DECOR_TABLE.rack(...);...}) */
let outer=null
/** near: how far apart two colours of the same material may be (0..1) and still be painted as one; keeps the number of objects small. */
const ALIKE={chrome:'steel',metal:'steel',rubber:'plastic'}
const together=(o,f)=>DECOR.piece(o,to=>{const seen=[],near=o.near??.10,join=(mat,...s)=>{const c=rgb(mat.color),k=JSON.stringify([ALIKE[mat.mat]||mat.mat,mat.cast,mat.emit||0,mat.grain,(mat.mat==='gloss'&&mat.rough<.2)])
  let m=seen.find(q=>q.k===k&&Math.hypot(q.c[0]-c[0],q.c[1]-c[1],q.c[2]-c[2])<near);if(!m)seen.push(m={k,c,mat});to(m.mat,...s)};outer=join;try{f(join)}finally{outer=null}})
const piece=(o,build)=>{if(!outer)return DECOR.piece(o,build);const {at:p=[0,0,0],turn=0,tip=0,scale=1}=o;let m=mul(move(...p),turnZ(turn));if(tip)m=mul(m,turnX(tip));if(scale!==1)m=mul(m,[scale,0,0,0,0,scale,0,0,0,0,scale,0,0,0,0,1]);build(via(outer,m));return []}
/** Stands a flat tool up on a wall that faces -y: its middle at x, z. */
const hang=(x,y,z,a=0)=>mul(move(x,y,z),mul(turnX(90),turnZ(a)))
const ALONG=turnX(-90)                                       // z becomes y: turned things laid along y

// ---- shapes
/** A rounded bar along a path, half width w and half thickness h (numbers or one per point). n: 2 round .. 6 nearly square. The ends are rounded. */
function sweep(path,w,h,{seg=12,n=2.3,flat=false,up=[0,0,1]}={}){
 const m=path.length,W=k=>w.length?w[k]:w,Hh=k=>h.length?h[k]:h,P=[],I=[],R=[]
 const dir=k=>norm(sub(path[Math.min(m-1,k+1)],path[Math.max(0,k-1)])),q=v=>Math.sign(v)*Math.pow(Math.abs(v),2/n)
 const row=(c,t,a,b)=>{let s=cross(up,t);s=len(s)<1e-4?[1,0,0]:norm(s);const u=cross(t,s),o=P.length/3;for(let j=0;j<seg;j++){const g=j/seg*2*Math.PI,x=q(Math.cos(g))*a,y=q(Math.sin(g))*b;P.push(c[0]+s[0]*x+u[0]*y,c[1]+s[1]*x+u[1]*y,c[2]+s[2]*x+u[2]*y)}R.push(o)}
 const e=flat?[[0,1]]:[[.9,.35],[.55,.8],[0,1]],r=(k)=>Math.min(W(k),Hh(k))
 for(const [d,s] of e)row(add(path[0],mulS(dir(0),-d*r(0))),dir(0),W(0)*s,Hh(0)*s);for(let k=1;k<m-1;k++)row(path[k],dir(k),W(k),Hh(k));for(const [d,s] of e.slice().reverse())row(add(path[m-1],mulS(dir(m-1),d*r(m-1))),dir(m-1),W(m-1)*s,Hh(m-1)*s)
 for(let k=0;k<R.length-1;k++)for(let j=0;j<seg;j++){const a=R[k]+j,b=R[k]+(j+1)%seg,c=R[k+1]+j,d=R[k+1]+(j+1)%seg;I.push(a,b,d,a,d,c)}
 const g={p:P,i:I};g.n=normals(P,I);const fan=(o,f)=>{const p=[],i=[];for(let j=0;j<seg;j++)p.push(P[3*(o+j)],P[3*(o+j)+1],P[3*(o+j)+2]);for(let j=1;j<seg-1;j++)f?i.push(0,j,j+1):i.push(0,j+1,j);return {p,i}};return merge([g,fan(R[0],false),fan(R[R.length-1],true)])
}
/** Triangles of a simple outline [[x,y],...], hollows allowed. */
function ears(pts){
 const area=pts.reduce((s,p,k)=>{const q=pts[(k+1)%pts.length];return s+p[0]*q[1]-q[0]*p[1]},0),l=pts.map((_,k)=>k);if(area<0)l.reverse();const T=[],c=(a,b,d)=>(b[0]-a[0])*(d[1]-a[1])-(b[1]-a[1])*(d[0]-a[0]);let guard=9999
 while(l.length>3&&guard--){let done=false;for(let k=0;k<l.length;k++){const a=l[(k+l.length-1)%l.length],b=l[k],d=l[(k+1)%l.length],A=pts[a],B=pts[b],C=pts[d];if(c(A,B,C)<=1e-9)continue
  if(l.some(j=>j!==a&&j!==b&&j!==d&&c(A,B,pts[j])>=0&&c(B,C,pts[j])>=0&&c(C,A,pts[j])>=0))continue;T.push(a,b,d);l.splice(k,1);done=true;break}if(!done)l.splice(0,1)}
 if(l.length===3)T.push(...l);return T
}
/** A flat part cut from sheet: any outline, from z0 to z1, with a bevel b on the upper (and lower) edges. */
function cut(pts,z0,z1,b=0,both=true){
 if(pts.reduce((s,p,k)=>{const q=pts[(k+1)%pts.length];return s+p[0]*q[1]-q[0]*p[1]},0)<0)pts=pts.slice().reverse()
 const n=pts.length,inn=b?pts.map((p,k)=>{const a=pts[(k+n-1)%n],c=pts[(k+1)%n],u=norm([p[0]-a[0],p[1]-a[1],0]),v=norm([c[0]-p[0],c[1]-p[1],0]),m=[-(u[1]+v[1]),u[0]+v[0]],l=Math.max(.5,(m[0]*m[0]+m[1]*m[1])/2);return [p[0]+m[0]/l*b,p[1]+m[1]/l*b]}):pts
 const T=ears(pts),p=[],i=[],row=(q,z)=>{const o=p.length/3;for(const [x,y] of q)p.push(x,y,z);return o},wall_=(a,c)=>{for(let k=0;k<n;k++){const j=(k+1)%n;i.push(a+k,a+j,c+j,a+k,c+j,c+k)}}
 const lo=b&&both?row(inn,z0):row(pts,z0);let r=lo;if(b&&both){const s=row(pts,z0+b);wall_(r,s);r=s}{const s=row(pts,z1-b);wall_(r,s);r=s}if(b){const s=row(inn,z1);wall_(r,s);r=s}
 for(let k=0;k<T.length;k+=3){i.push(lo+T[k],lo+T[k+2],lo+T[k+1]);i.push(r+T[k],r+T[k+1],r+T[k+2])}
 return {p,i}
}
/** A turned handle with grooves along it: profile [[r,z],...] as for lathe, grooved between za and zb. */
function fluted(profile,za,zb,k=6,depth=.09,seg=36){
 const P=[],I=[];profile.forEach(([r,z])=>{const g=clamp((z-za)/6,0,1)*clamp((zb-z)/6,0,1);for(let j=0;j<seg;j++){const a=j/seg*2*Math.PI,q=r*(1-depth*g*Math.pow(.5+.5*Math.cos(a*k),2.2));P.push(q*Math.cos(a),q*Math.sin(a),z)}})
 for(let a=0;a<profile.length-1;a++)for(let j=0;j<seg;j++){const p=a*seg+j,q=a*seg+(j+1)%seg;I.push(p,q,q+seg,p,q+seg,p+seg)}return {p:P,i:I,n:normals(P,I)}
}
/** A knob with a ribbed rim, on z=0. */
const knob=(r,h,k=18)=>{const P=[],I=[],seg=k*4,rows=[[1,0],[1,h*.75],[.9,h],[0,h]];for(const [s,z] of rows)for(let j=0;j<seg;j++){const a=j/seg*2*Math.PI,q=r*s*(s===1?(j%4<2?1:.93):1);P.push(q*Math.cos(a),q*Math.sin(a),z)}for(let a=0;a<3;a++)for(let j=0;j<seg;j++){const p=a*seg+j,q=a*seg+(j+1)%seg;I.push(p,q,q+seg,p,q+seg,p+seg)}return facet({p:P,i:I})}
/** A flat ring slice: angles in degrees, between radii r0 and r1, height z0..z1, corners softened by b. */
function arcPlate(cx,cy,r0,r1,a0,a1,z0,z1,b=1,n=40){const o=[];for(let k=0;k<=n;k++){const a=(a0+(a1-a0)*k/n)*D;o.push([cx+Math.cos(a)*r1,cy+Math.sin(a)*r1])}for(let k=n;k>=0;k--){const a=(a0+(a1-a0)*k/n)*D;o.push([cx+Math.cos(a)*r0,cy+Math.sin(a)*r0])}
 const m=o.length,inn=o.map(([x,y],k)=>{const up=k<=n,s=up?r1-b:r0+b,q=up?k:2*n+1-k,e=b/((r0+r1)/2)/D,a=clamp(a0+(a1-a0)*q/n,a0+e,a1-e)*D;return [cx+Math.cos(a)*s,cy+Math.sin(a)*s]}),p=[],i=[]
 for(const [l,z] of [[o,z0],[o,z1-b],[inn,z1]])for(const [x,y] of l)p.push(x,y,z);for(const r of [0,1])for(let k=0;k<m;k++){const j=(k+1)%m;i.push(r*m+k,r*m+j,(r+1)*m+j,r*m+k,(r+1)*m+j,(r+1)*m+k)}for(let k=0;k<n;k++){const a=2*m+k,c=2*m+m-1-k;i.push(a,a+1,c-1,a,c-1,c)}return {p,i}}
/** The corner points of a rounded rectangle, n steps a corner, anticlockwise. */
const rrect=(w,d,r,n=6,cx=0,cy=0)=>{const o=[];for(const [x,y,a] of [[w/2-r,-d/2+r,-90],[w/2-r,d/2-r,0],[-w/2+r,d/2-r,90],[-w/2+r,-d/2+r,180]])for(let k=0;k<=n;k++){const g=(a+90*k/n)*D;o.push([cx+x+r*Math.cos(g),cy+y+r*Math.sin(g)])}return o}
/** Loops of equal length joined to a skin: rows [[loop,z],...]; first and last closed if asked. Smooth round the corners, sharp where the slope changes much. */
function loops(rows,{lo=false,hi=false}={}){const p=[],i=[],n=rows[0][0].length;for(let r=0;r<rows.length-1;r++){const o=p.length/3;for(const [l,z] of [rows[r],rows[r+1]])for(const [x,y] of l)p.push(x,y,z);for(let k=0;k<n;k++){const j=(k+1)%n;i.push(o+k,o+j,o+n+j,o+k,o+n+j,o+n+k)}}
 const g={p,i,n:normals(p,i)},out=[g];for(const [on,[l,z],s] of [[lo,rows[0],-1],[hi,rows[rows.length-1],1]])if(on){const q=[],T=[];for(const [x,y] of l)q.push(x,y,z);for(let k=1;k<n-1;k++)s>0?T.push(0,k,k+1):T.push(0,k+1,k);out.push({p:q,i:T,n:l.flatMap(()=>[0,0,s])})}return merge(out)}
/** A box with rounded upright corners R and a soft upper edge e, solid. */
const slab=(w,d,R,z0,z1,e=1.5,lowE=0,cx=0,cy=0)=>{const l=s=>rrect(w-2*s,d-2*s,Math.max(.2,R-s),6,cx,cy);return loops([...(lowE?[[l(lowE),z0],[l(lowE*.3),z0+lowE*.3],[l(0),z0+lowE]]:[[l(0),z0]]),[l(0),z1-e],[l(e*.3),z1-e*.3],[l(e),z1]],{lo:true,hi:true})}
/** An upright rim: a rounded rectangle with walls t thick. */
const rim=(w,d,R,t,z0,z1,e=.5,cx=0,cy=0)=>{const l=s=>rrect(w-2*s,d-2*s,Math.max(.2,R-s),6,cx,cy);return loops([[l(t),z0],[l(0),z0],[l(0),z1-e],[l(e),z1],[l(t-e),z1],[l(t),z1-e],[l(t),z0]])}
/** Lines drawn on a surface: flat ribbons along paths [[[x,y],...],...] at height z. */
function ribbon(paths,w,z=0){const p=[],i=[],e=w/2;for(const l of paths)for(let k=0;k<l.length-1;k++){const [ax,ay]=l[k],[bx,by]=l[k+1],d=Math.hypot(bx-ax,by-ay)||1,u=(bx-ax)/d*e,v=(by-ay)/d*e,o=p.length/3;p.push(ax-u+v,ay-v-u,z,ax-u-v,ay-v+u,z,bx+u-v,by+v+u,z,bx+u+v,by+v-u,z);i.push(o,o+3,o+2,o,o+2,o+1)}return {p,i}}
const FONT={0:[[1,0,3,0,4,1,4,5,3,6,1,6,0,5,0,1,1,0]],1:[[1,5,2,6,2,0],[1,0,3,0]],2:[[0,5,1,6,3,6,4,5,4,4,0,0,4,0]],3:[[0,6,4,6,2,3.6,3,3.6,4,2.6,4,1,3,0,1,0,0,1]],4:[[3,0,3,6,0,2,4,2]],5:[[4,6,0,6,0,3.4,3,3.4,4,2.6,4,1,3,0,0,0]],6:[[4,5,3,6,1,6,0,5,0,1,1,0,3,0,4,1,4,2.4,3,3.4,0,3.4]],7:[[0,6,4,6,1.5,0]],8:[[1,3.2,0,4,0,5,1,6,3,6,4,5,4,4,3,3.2,1,3.2,0,2.2,0,1,1,0,3,0,4,1,4,2.2,3,3.2]],9:[[4,2.8,1,2.8,0,3.6,0,5,1,6,3,6,4,5,4,1,3,0,1,0,0,1]],
 A:[[0,0,2,6,4,0],[.7,2,3.3,2]],B:[[0,0,0,6,3,6,4,5,4,4,3,3.2,0,3.2],[3,3.2,4,2.2,4,1,3,0,0,0]],C:[[4,5,3,6,1,6,0,5,0,1,1,0,3,0,4,1]],D:[[0,0,0,6,2.6,6,4,4.6,4,1.4,2.6,0,0,0]],E:[[4,6,0,6,0,0,4,0],[0,3.2,3,3.2]],F:[[4,6,0,6,0,0],[0,3.2,3,3.2]],G:[[4,5,3,6,1,6,0,5,0,1,1,0,3,0,4,1,4,3,2.4,3]],H:[[0,0,0,6],[4,0,4,6],[0,3.2,4,3.2]],I:[[2,0,2,6]],K:[[0,0,0,6],[4,6,0,2.6],[1.3,3.6,4,0]],L:[[0,6,0,0,4,0]],M:[[0,0,0,6,2,2.6,4,6,4,0]],N:[[0,0,0,6,4,0,4,6]],O:[[1,0,3,0,4,1,4,5,3,6,1,6,0,5,0,1,1,0]],P:[[0,0,0,6,3,6,4,5,4,4,3,3,0,3]],R:[[0,0,0,6,3,6,4,5,4,4,3,3,0,3],[2,3,4,0]],S:[[4,5,3,6,1,6,0,5,0,4,1,3.2,3,3,4,2.2,4,1,3,0,1,0,0,1]],T:[[0,6,4,6],[2,6,2,0]],U:[[0,6,0,1,1,0,3,0,4,1,4,6]],V:[[0,6,2,0,4,6]],W:[[0,6,1,0,2,4,3,0,4,6]],X:[[0,0,4,6],[0,6,4,0]],Y:[[0,6,2,3,4,6],[2,3,2,0]],Z:[[0,6,4,6,0,0,4,0]],'+':[[2,1,2,5],[0,3,4,3]],'-':[[0,3,4,3]],'.':[[1.8,0,2.2,0]],':':[[2,1,2,1.4],[2,4,2,4.4]],'%':[[0,0,4,6]],'/':[[0,0,4,6]]}
/** Printed letters: height h, starting at x,y (align 0 left, .5 middle, 1 right), turned a degrees. */
function letters(text,x,y,h,{z=0,align=.5,a=0,w=.14}={}){const s=h/6,adv=5.6*s,L=[...String(text)].length*adv-1.6*s,out=[],c=Math.cos(a*D),q=Math.sin(a*D);[...String(text).toUpperCase()].forEach((ch,k)=>{for(const f of FONT[ch]||[]){const l=[];for(let j=0;j<f.length;j+=2){const u=k*adv+f[j]*s-L*align,v=f[j+1]*s-h/2;l.push([x+u*c-v*q,y+u*q+v*c])}out.push(l)}});return ribbon(out,h*w,z)}

// ---- forms that are modelled, not turned
const smin=(a,b,k)=>{const h=Math.max(k-Math.abs(a-b),0)/k;return Math.min(a,b)-h*h*k*.25}
/** Distance to a bone from a to b that is ra thick at a and rb at b. */
const boneOf=(a,b,ra,rb)=>{const d=sub(b,a),l=d[0]*d[0]+d[1]*d[1]+d[2]*d[2]||1;return (x,y,z)=>{const e=x-a[0],f=y-a[1],g=z-a[2],t=clamp((e*d[0]+f*d[1]+g*d[2])/l,0,1);return Math.hypot(e-d[0]*t,f-d[1]*t,g-d[2]*t)-ra-(rb-ra)*t}}
/** The smooth surface where f(x,y,z)=0 inside the box lo..hi, in steps of c. */
function sculpt(f,lo,hi,c){
 const [nx,ny,nz]=[0,1,2].map(k=>Math.ceil((hi[k]-lo[k])/c)+1),id=(x,y,z)=>(z*ny+y)*nx+x,F=new Float32Array(nx*ny*nz),W=new Int32Array(nx*ny*nz).fill(-1),P=[],I=[],E=[[0,1],[2,3],[4,5],[6,7],[0,2],[1,3],[4,6],[5,7],[0,4],[1,5],[2,6],[3,7]]
 for(let z=0;z<nz;z++)for(let y=0;y<ny;y++)for(let x=0;x<nx;x++)F[id(x,y,z)]=f(lo[0]+x*c,lo[1]+y*c,lo[2]+z*c)
 for(let z=0;z<nz-1;z++)for(let y=0;y<ny-1;y++)for(let x=0;x<nx-1;x++){const v=[];let m=0;for(let k=0;k<8;k++){v[k]=F[id(x+(k&1),y+(k>>1&1),z+(k>>2))];if(v[k]<0)m|=1<<k}if(!m||m===255)continue
  const s=[0,0,0];let q=0;for(const [a,b] of E)if((v[a]<0)!==(v[b]<0)){const t=v[a]/(v[a]-v[b]);for(let r=0;r<3;r++)s[r]+=(a>>r&1)+((b>>r&1)-(a>>r&1))*t;q++}W[id(x,y,z)]=P.length/3;P.push(lo[0]+(x+s[0]/q)*c,lo[1]+(y+s[1]/q)*c,lo[2]+(z+s[2]/q)*c)}
 const quad=(a,b,d,e,flip)=>{if(a<0||b<0||d<0||e<0)return;flip?I.push(a,b,d,a,d,e):I.push(a,d,b,a,e,d)}
 for(let z=1;z<nz-1;z++)for(let y=1;y<ny-1;y++)for(let x=1;x<nx-1;x++){const a=F[id(x,y,z)]<0;if(a!==F[id(x+1,y,z)]<0)quad(W[id(x,y-1,z-1)],W[id(x,y,z-1)],W[id(x,y,z)],W[id(x,y-1,z)],a);if(a!==F[id(x,y+1,z)]<0)quad(W[id(x-1,y,z-1)],W[id(x-1,y,z)],W[id(x,y,z)],W[id(x,y,z-1)],a);if(a!==F[id(x,y,z+1)]<0)quad(W[id(x-1,y-1,z)],W[id(x,y-1,z)],W[id(x,y,z)],W[id(x-1,y,z)],a)}
 return {p:P,i:I,n:normals(P,I)}
}
const arcLine=(r,z,from=-1,to=1,n=7)=>Array.from({length:n+1},(_,k)=>{const t=(from+(to-from)*k/n)*Math.PI/2;return [Math.max(0,r*Math.cos(t)),z+r*Math.sin(t)]})
/** A turned chess piece standing on z=0: 1 pawn .. 6 king; b the radius of its foot. Heights as on the chess page (15.5, 19, 21.5, 17, 24.5, 27.5). */
function chessman(type,b){
 const foot=[[0,0],[b-.35,0],[b,.35],[b,1.35],[b*.965,1.75],[b*.90,1.9],[b*.90,2.15],[b*.94,2.5],[b*.90,2.95],[b*.76,3.5],[b*.62,4.1]],T=(o,s=36)=>lathe(0,0,o,s),neck=(r0,z0,r1,z1,n=6)=>Array.from({length:n},(_,k)=>{const t=(k+1)/n;return [r1+(r0-r1)*Math.pow(1-t,2.1),z0+(z1-z0)*t]}),collar=(r,z)=>[[r*.80,z],[r,z+.32],[r,z+.62],[r*.80,z+.95]]
 if(type===1)return T([...foot,...neck(b*.62,4.1,1.75,8.1),...collar(3.05,8.3),[1.85,9.35],...arcLine(3.2,12.25,-.72,1,9)])
 if(type===2){
  const P=[[-3.2,6.4],[-4.2,9.2],[-4.1,12],[-3,14.6],[-1.2,16.9]],k=[boneOf([-.2,0,5],[-1.5,0,8.6],3.5,2.95),boneOf([-1.5,0,8.6],[-1.2,0,12.4],2.95,2.8),boneOf([-1.2,0,12.4],[.2,0,14.7],2.8,2.35)],hd=[boneOf([.1,0,14.7],[3.3,0,13.2],2.4,1.75),boneOf([3.3,0,13.2],[5.7,0,11.5],1.75,1.38)],jaw=boneOf([1.5,0,12.8],[1.9,0,12.7],2.05,2),mane=P.slice(1).map((q,j)=>boneOf([P[j][0],0,P[j][1]],[q[0],0,q[1]],1.15,1.1)),ear=[1,-1].map(s=>boneOf([-.5,s*1.15,16.4],[-.9,s*1.3,18.55],.72,.22)),mouth=boneOf([4.3,0,11.0],[7.4,0,11.35],.30,.34),eye=boneOf([2.0,0,14.35],[2.05,0,14.4],.4,.4)
  const f=(x,y,z)=>{const Y=y*1.28;let d=1e9;for(const q of k)d=smin(d,q(x,Y,z),1.6);let e=smin(hd[0](x,Y,z),hd[1](x,Y,z),1);e=smin(e,jaw(x,Y,z),1.1);d=smin(d,e,1.5);let m=1e9;for(const q of mane)m=Math.min(m,q(x,Y*1.15,z));m+=.28*Math.sin((z*1.0-x*.8)*2.6)+.12;d=smin(d,m,.35);for(const q of ear)d=smin(d,q(x,y,z),.5);const g=mouth(x,Math.max(0,Math.abs(y)-3)*0,z);d=Math.max(d,-g*1);const ay=Math.abs(y)-1.62;d=smin(d,Math.hypot(x-1.9,ay,z-14.5)-.46,.18);d=Math.max(d,-(Math.hypot(x-5.9,Math.abs(y)-1.05,z-12.1)-.30));return Math.max(d,5-z)}
  return merge([T([...foot,[b*.60,4.4],[b*.74,4.75],[b*.76,5.2],[b*.60,5.6],[0,5.7]]),sculpt(f,[-6.2,-3.6,4.6],[8.0,3.6,19.2],.36)])}
 if(type===3){const mitre=(x,y,z)=>{const r=Math.hypot(x,y),t=clamp((z-13.4)/6.9,0,1),w=3.38*Math.pow(Math.sin(Math.PI*Math.pow(.12+.88*(1-t),.72)*.5+0),.9)*Math.min(1,Math.sqrt(Math.max(0,(1-t))*3.4)),d=Math.max(r-w,13.4-z,z-20.4)*.8;const c=.64*x+.77*(z-18.1);return Math.max(d,-Math.max(Math.abs(c)-.30,-(x-.2)))}
  return merge([T([...foot,...neck(b*.62,4.1,1.75,10.3),...collar(3.3,10.4),[2,11.6],...collar(2.55,11.9),[2.1,13],[3.0,13.6],[0,13.7]]),sculpt(mitre,[-4.2,-4.2,12.8],[4.2,4.2,21],.34),T([[.5,19.8],...arcLine(1.0,20.5,-.75,1,6)],18)])}
 if(type===4)return merge([T([...foot,...neck(b*.62,4.1,3.0,10.2),...collar(4.1,10.3),[3.5,11.5],[4.1,12.6],[4.45,13.4],[4.5,14.7],[2.9,14.7],[2.9,13.9],[0,13.9]]),...[0,1,2,3,4,5].map(k=>arcPlate(0,0,2.9,4.5,k*60+9,k*60+51,14.6,17,.22,5))])
 const crown=(r0,z0,r1,z1)=>{const P=[],I=[],N=60,R=[[r0,z0,0],[(r0+r1)/2-.15,(z0+z1)/2,0],[r1,z1-.6,.2],[r1+.05,z1,1],[r1-.75,z1-.1,1],[r1-1.3,z1-1.2,0]];for(const [r,z,w] of R)for(let j=0;j<N;j++){const a=j/N*2*Math.PI;P.push(r*Math.cos(a),r*Math.sin(a),z-w*.55*(.5+.5*Math.cos(a*10)))}for(let k=0;k<R.length-1;k++)for(let j=0;j<N;j++){const a=k*N+j,c=k*N+(j+1)%N;I.push(a,c,c+N,a,c+N,a+N)}return {p:P,i:I,n:normals(P,I)}}
 if(type===5)return merge([T([...foot,[b*.66,4.5],...neck(b*.60,4.6,1.95,12.9,8),...collar(3.6,13),[2.3,14.1],...collar(2.9,14.4),[2.25,15.5]]),crown(2.3,15.4,4.35,21.3),T([[3.1,20.2],[2.6,21.4],[1.7,22.2],[.9,22.45],...arcLine(1.12,23.36,-.7,1,6)],24)])
 const pat=[];for(let k=0;k<4;k++){const c=Math.cos(k*Math.PI/2),s=Math.sin(k*Math.PI/2);for(const [x,y] of [[.46,-.46],[1.85,-1.0],[1.85,1.0]])pat.push([x*c-y*s,x*s+y*c])}
 return merge([T([...foot,[b*.66,4.5],...neck(b*.60,4.6,2.05,12.9,8),...collar(3.7,13),[2.4,14.1],...collar(3.0,14.4),[2.4,15.4],[2.9,17.4],[3.6,19.6],[4.0,21.1],[3.95,21.6],[3.4,21.9],[2.2,22.8],[1.0,23.5],[.8,23.9],[0,23.95]]),moved(cut(pat,-.62,.62,.16),mul(move(0,0,25.6),turnX(90)))])
}
/** A cup of tea on its saucer, with a spoon. */
function teaCup(to,{color='#e9e4d6',band='#35596a',tea='#8a4a1c'}={}){
 const g={color,mat:'porcelain'};to(g,lathe(0,0,[[0,2],[24,2],[25,0],[28,0],[29,3],[52,9],[68,15],[70,16.6],[68.6,17.4],[52,11.6],[30,6.4],[0,6]],52),lathe(0,0,[[0,7],[20,7],[20.5,6],[22,6.4],[23,9],[32,20],[38.5,38],[41,58],[41.4,63],[40.2,63.6],[39.2,62],[37,42],[30,22],[18,13],[0,12]],52),sweep([[38,0,54],[52,0,58],[62,0,50],[60,0,36],[48,0,26],[33,0,23]],[3.6,3,2.8,2.8,3,3.6],[4.6,4,3.8,3.8,4,4.4],{seg:12,up:[0,1,0]}))
 to({color:band,mat:'gloss',cast:false},lathe(0,0,[[41.35,58],[41.75,60.4],[41.6,61.8],[41.2,62]],52),lathe(0,0,[[64,13.9],[68.2,15.6],[67.6,16.0],[64,14.4]],52));to({color:tea,mat:'gloss',rough:.05,cast:false},disc(0,0,52,38.7,40));to({color:'#c0c5c8',mat:'chrome'},moved(merge([sweep([[-48,0,0],[-10,0,1],[30,0,3]],[2,1.7,2.6],[.8,.8,1],{seg:10}),moved(cushion([0,0,0],[13,9,3],1,1,10),move(-60,0,1))]),mul(move(6,-52,15.4),turnZ(14))))
}
/** A tablet on a small wooden stand, leaning back. Local frame: x up along the glass, y sideways, z out of the glass; m: where its lower edge sits. w wide, h high. Returns nothing; screen parts are handed to lit(mat, shapes). */
function tablet(to,m,{h=146,w=72,lit=null}={}){
 const S=(g,z)=>moved(g,m),R=(r,x0,y0,x1,y1)=>rrect(x1-x0,y1-y0,r,6,(x0+x1)/2,(y0+y1)/2),e=lit||to;to({color:'#3a3f43',mat:'metal',rough:.35},S(loops([[R(8,.8,-w/2+.8,h-.8,w/2-.8),-4],[R(9,0,-w/2,h,w/2),-3.2],[R(9,0,-w/2,h,w/2),3],[R(8.4,.5,-w/2+.5,h-.5,w/2-.5),3.6]],{lo:true})));to({color:'#0e1214',mat:'gloss',rough:.07},S(loops([[R(8.4,.5,-w/2+.5,h-.5,w/2-.5),3.6],[R(8,.9,-w/2+.9,h-.9,w/2-.9),4]],{hi:true})))
 to({color:'#101416',mat:'gloss'},S(lathe(h-3,0,[[1.1,4.02],[1.1,4.1],[0,4.1]],12)));const r=(x0,y0,x1,y1,z=4.12)=>S({p:[x0,y0,z,x1,y0,z,x1,y1,z,x0,y1,z],i:[0,1,2,0,2,3]}),f=(c,k)=>({color:c,mat:'flat',emit:k,cast:false})
 e(f('#20343a',.55),r(6,-w/2+4,h-6,w/2-4));const q=(w-20)/8,x0=48,a=[],b=[];for(let k=0;k<64;k++){const i=k&7,j=k>>3;((i+j)&1?a:b).push(r(x0+j*q,-w/2+10+i*q,x0+(j+1)*q,-w/2+10+(i+1)*q,4.2))}e(f('#e6d3a8',.62),a);e(f('#8d6a45',.62),b);e(f('#cfe3dc',.6),r(h-20,-w/2+22,h-17,w/2-24,4.2),r(h-26,-w/2+22,h-24,w/2-34,4.2),r(36,-w/2+10,40,w/2-18,4.2),r(28,-w/2+10,32,w/2-30,4.2));e(f('#d9825f',.7),S(disc(h-21.5,-w/2+14,4.2,4.6,20)));e(f('#7fc4a0',.7),r(13,-w/2+10,22,w/2-10,4.2))
}

// ---- hand tools (builders)
/** A screwdriver along +z, tip at 0, L long. */
function driver(to,{L=162,shaft=57,r=10,color='#d9892b',cap='#2a2d30',blade=2.1,tip='cross'}={}){
 const a=shaft,b=L
 to(M.steel,lathe(0,0,[[0,0],[blade*.35,0],[blade*(tip==='cross'?.75:.95),3.4],[blade,7],[blade,a+4]],14));if(tip==='cross')to({color:'#3a3e41',mat:'steel'},box([-blade*.8,-.35,.1],[blade*.8,.35,3.1]),box([-.35,-blade*.8,.1],[.35,blade*.8,3.1]))
 to({color:cap,mat:'rubber'},lathe(0,0,[[blade,a-2],[blade+1.6,a-1.4],[r*.46,a+2],[r*.62,a+7],[r*.60,a+9]],24))
 to({color,mat:'gloss',rough:.2},fluted([[0,a+8],[r*.62,a+8],[r*.86,a+13],[r*.94,a+20],[r*.84,a+30],[r*.90,a+40],[r,a+54],[r*1.02,b-34],[r,b-18]],a+30,b-14,6,.13))
 to({color:cap,mat:'rubber'},fluted([[r,b-19],[r*1.03,b-17],[r*1.0,b-8],[r*.82,b-2],[r*.5,b],[0,b]],b-24,b-2,6,.10));to({color:shade(color,.35),mat:'gloss'},lathe(0,0,[[r*1.035,b-22],[r*1.06,b-21],[r*1.06,b-19.4],[r*1.03,b-18.6]],30))
}
/** Pliers lying flat, middle at the origin. kind 'cutters', 'long' (long nose) or 'combi'. */
function pliers(to,{L=136,kind='cutters',color='#c23b2c',dark='#2a2d30',open=1}={}){
 const s=L/136,h=6.6*s,py=kind==='long'?6:22,mid=6.9*s,p=(x,y)=>[x*s,y*s,mid],jaw=kind==='long'?[[4,py-4],[6.5,py+10],[4.4,py+30],[2.3,py+60]]:kind==='combi'?[[5,py-4],[8,py+10],[7,py+26],[4.6,py+44]]:[[5,py-4],[9.5,py+9],[9,py+22],[3.2,py+40]],jw=kind==='long'?[6,6.2,4.2,1.9]:kind==='combi'?[7,7.6,6.4,4]:[7,9,8,2.6]
 for(const e of [-1,1]){
  to({color:'#a7adb0',mat:'steel'},sweep(jaw.map(([x,y])=>p(e*x,y)),jw.map(v=>v*s),kind==='cutters'?[h*.8,h*.95,h*.8,h*.35]:[h*.8,h*.9,h*.7,h*.45],{seg:12,n:3}),sweep([p(e*3,py+3),p(-e*7,py-9),p(-e*12.5*open,py-22)],[7*s,5*s,4.2*s],[h*.8,h*.7,h*.55],{seg:12,n:3}))
  const g=[[-e*11.5*open,py-20],[-e*17*open,py-38],[-e*19.5*open,py-62],[-e*17.5*open,-54],[-e*14.5*open,-63]]
  to({color,mat:'rubber',rough:.55},sweep(g.map(([x,y])=>p(x,y)),[4.6*s,5.6*s,5.9*s,5.5*s,4.4*s],[5.2*s,6*s,6.2*s,5.9*s,4.8*s],{seg:14,n:2.6}))
  to({color:dark,mat:'rubber'},sweep([[-e*20.5*open,py-36],[-e*23.4*open,py-60],[-e*21*open,-52]].map(([x,y])=>p(x,y)),[2.4*s,3*s,2.4*s],[4.6*s,5.2*s,4.2*s],{seg:10}),moved(ring([0,0,0],6.0*s,1.1*s,[0,1,0],18),place(-e*12.4*open*s,(py-23)*s,mid,e*16)))
 }
 to({color:'#5c6265',mat:'steel'},lathe(0,py*s,[[0,mid+h],[5.4*s,mid+h],[6.2*s,mid+h-1.2],[6.2*s,1]].reverse(),22));to({color:'#23272a',mat:'steel'},box([-4*s,py*s-.6*s,mid+h],[4*s,py*s+.6*s,mid+h+.25]))
}
/** An open-ended and ring spanner, L long, for a nut s wide. */
function spanner(to,{L=150,s=13,color=V.steel}={}){
 const y0=-L/2+s*.9,y1=L/2-s*1.0,R=s*1.02,t=Math.max(3,s*.36),o=[],a0=15*D;for(let k=0;k<=20;k++){const a=a0+Math.PI/2+.52+(2*Math.PI-1.04)*k/20;o.push([R*Math.cos(a),y1+R*Math.sin(a)])}
 const q=(x,y)=>[x*Math.cos(a0)-y*Math.sin(a0),y1+x*Math.sin(a0)+y*Math.cos(a0)];o.push(q(s*.5,s*.1),q(s*.3,-s*.34),q(-s*.3,-s*.34),q(-s*.5,s*.1))
 to({color,mat:'chrome',rough:.2},cut(o,0,t*1.2,.5),lathe(0,y0,[[s*.52,0],[s*.86,0],[s*.92,t*.3],[s*.92,t],[s*.86,t*1.25],[s*.52,t*1.25],[s*.50,t*.6],[s*.52,0]],24),sweep([[0,y0+s*.8,t*.6],[0,(y0+y1)/2,t*.6],[0,y1-s*.8,t*.6]],[s*.40,s*.30,s*.42],[t*.5,t*.42,t*.5],{seg:12,n:4}))
}
function hammer(to,{L=300,grip='#2a2d30'}={}){
 const y=L/2-14,z=13;to(wood(V.ash,Y),sweep([[0,-L/2+6,z],[0,-L/2+50,z],[0,-L*.1,z],[0,L*.25,z],[0,y+8,z]],[13,14.5,11,9.5,9.5],[10,11,9,8,8.5],{seg:16}));to({color:'#8f9599',mat:'steel'},box([-9,y-13,z-12],[9,y+13,z+12]),roundBox([-13,y-14,z-13],[13,y+14,z+13],3,2),moved(lathe(0,0,[[9,0],[8.6,12],[12,18],[14,20],[14,34],[12.6,36],[0,36.6]],24),mul(move(12,y,z),turnY(90))),sweep([[-10,y,z],[-34,y+2,z],[-58,y-8,z]],[12,9,3],[12,10,9],{seg:12,n:4}));to({color:grip,mat:"rubber"},sweep([[0,-L/2+4,z],[0,-L/2+46,z],[0,-L/2+92,z]],[14,15.4,13],[11,12,10.4],{seg:16}))
}
function handsaw(to,{L=430}={}){
 const y0=-L/2+110,y1=L/2,o=[[-46,y0],[-46,y1]],n=52;for(let k=0;k<=n;k++){const t=k/n,x=8+48*t,y=y1+(y0-y1)*t;o.push([x+(k%2?3.2:0),y])}
 to({color:'#bfc5c8',mat:'steel'},cut(o,5.4,6.8,0));const h=[[-34,y0+34],[4,y0+34],[46,y0+20],[40,y0-6],[34,y0-44],[44,y0-84],[14,y0-98],[-20,y0-92],[-46,y0-60],[-44,y0-6],[-34,y0+34]]
 const smooth_=pts=>{const r=[];for(let k=0;k<pts.length-1;k++){const a=pts[Math.max(0,k-1)],b=pts[k],c=pts[k+1],d=pts[Math.min(pts.length-1,k+2)];for(let j=0;j<4;j++){const t=j/4;r.push([0,1].map(i=>.5*((2*b[i])+(-a[i]+c[i])*t+(2*a[i]-5*b[i]+4*c[i]-d[i])*t*t+(-a[i]+3*b[i]-3*c[i]+d[i])*t*t*t)))}}return r}
 to(wood('#b5713c',Y),sweep(smooth_(h).map(([x,y])=>[x,y,6]),11,9,{seg:12,n:2.8}),roundBox([-40,y0-4,-3],[44,y0+42,15],6,2));to(M.brass,...[[-22,20],[0,28],[24,18]].map(([x,y])=>lathe(x,y0+y,[[0,14],[5.5,14],[5.5,15.6],[4.6,16.4],[0,16.6]],16)))
}
function trysquare(to,{L=200}={}){to(wood('#7a4a2c',X,'walnut'),roundBox([-70,-L/2,0],[70,-L/2+34,14],3,1));to(M.brass,box([-70,-L/2+33,2],[70,-L/2+36,12]),...[-50,-30,30].map(x=>disc(x,-L/2+17,14.2,4)));to({color:'#c3c9cc',mat:'steel'},box([-64,-L/2+20,5],[-34,L/2,7]));to({color:'#33383b',mat:'flat',cast:false},ribbon(Array.from({length:Math.floor((L-50)/5)},(_,k)=>[[-34,-L/2+44+k*5],[-34-(k%10?k%5?4:7:11),-L/2+44+k*5]]),.5,7.1))}
function scissors(to,{L=190,color='#d9622f'}={}){for(const e of [-1,1]){to({color:'#bcc2c5',mat:'steel'},cut([[e*1,0],[e*9,6],[e*7,40],[-e*1.5,L*.56],[-e*2,30],[-e*8,4]],e>0?5:7.4,e>0?7.2:9.6,.5));const c=[e*-20,-L*.29],l=[];for(let k=0;k<=18;k++){const a=k/18*2*Math.PI;l.push([c[0]+Math.cos(a)*13,c[1]+Math.sin(a)*22,7])}to({color,mat:'plastic'},tube(l,5,10,true),sweep([[e*-10,-L*.17,7],[e*-3,-2,7]],[6,7],[4.6,4],{seg:10}))}to(M.steel,lathe(0,8,[[5,4],[5,10.6],[4,11.4],[0,11.6]],18))}
function brush(to,{L=190,w=38}={}){to(wood('#c98d4e',Y),sweep([[0,-L/2,8],[0,-L/2+30,8],[0,-L*.1,8],[0,L*.12,8],[0,L*.18,8]],[8,9,6.5,13,w/2-1],[5.5,6,5.5,7,7],{seg:14}));to(M.brass,roundBox([-w/2,L*.18,0],[w/2,L*.32,15],3,1));to({color:'#3b2c22',mat:'fur'},roundBox([-w/2+1.5,L*.31,1.5],[w/2-1.5,L/2,13.5],4,2))}
function clampF(to,{L=220,color='#c8502f'}={}){to({color:'#8b9195',mat:'steel'},box([-6,-L/2,4],[6,L/2,12]));to({color,mat:'gloss'},sweep([[-2,L/2-12,8],[40,L/2-10,8],[70,L/2-18,8]],[11,8,8],[8,7,7],{seg:10,n:4}),sweep([[-4,-L*.12,8],[40,-L*.12+2,8],[70,-L*.12,8]],[14,10,10],[9,8,8],{seg:10,n:4}));to({color:'#6b7175',mat:'steel'},cylinder([68,-L*.12-40,8],[68,L*.18,8],5,12));to(wood('#b98348',Y),moved(fluted([[0,-46],[8,-46],[11,-38],[12,0],[9,40],[7,44],[0,44]],-40,40,8,.08,32),mul(move(68,-L*.12-74,8),ALONG)))}
function tapeMeasure(to,{color='#e0a526'}={}){to({color,mat:'plastic'},roundBox([-31,-30,0],[31,32,30],9,3));to({color:'#2a2d30',mat:'rubber'},roundBox([-33,-32,5],[-8,34,25],8,2),lathe(0,2,[[0,30],[17,30],[17,31.2],[0,31.2]],26));to({color:'#f0e3a8',mat:'gloss'},box([10,32,3],[29,46,3.6]));to(M.steel,box([9,46,-1],[30,47.4,5]))}
/** Side by side in a wall rack: blade down. */
const TOOLS={driver,pliers,spanner,hammer,handsaw,trysquare,scissors,brush,clampF,tapeMeasure}

// ---- reels, tape, tins, cups
/** A reel of wire or filament standing on its flange, or lying on its rim (stand:true: axis along x). */
function spool(to,{r=60,h=46,color='#c8502f',body='#e9e6de',hub=.42,turns=7}={}){
 const w=[],k=turns*3;for(let j=0;j<=k;j++)w.push([r*(.84+.018*Math.cos(j/k*turns*2*Math.PI)),4+(h-8)*j/k]);to({color,mat:'gloss',rough:.36},lathe(0,0,w,34))
 const f=z=>lathe(0,0,[[r*.2,z],[r-1,z],[r,z+1],[r,z+3],[r-1,z+4],[r*.2,z+4],[r*.2,z]],36);to({color:body,mat:'plastic'},f(0),f(h-4),lathe(0,0,[[r*.2,h],[r*.2,0]],20));to({color:shade(body,-.55),mat:'plastic',cast:false},...[0,1,2,3,4].map(j=>{const a=j*72*D;return disc(r*.55*Math.cos(a),r*.55*Math.sin(a),h+.15,r*.15,14)}))
}
/** A roll of tape lying down: outer radius r, height h; the paper core inside, one end lifted a little. */
function tapeRoll(to,{r=34,ri=20,h=22,color='#d7b878',core='#b28a5a'}={}){
 to({color,mat:'gloss',rough:.34},lathe(0,0,[[ri+2.2,.4],[r-.6,.4],[r,1],[r,h-1],[r-.6,h-.4],[ri+2.2,h-.4]],48));to({color:shade(color,-.13),mat:'gloss',cast:false},...[.3,.5,.7,.88].map(t=>ribbon([Array.from({length:49},(_,k)=>{const a=k/48*2*Math.PI,q=ri+2+(r-ri-2)*t;return [q*Math.cos(a),q*Math.sin(a)]})],.35,h-.32)))
 to({color:core,mat:'paper'},lathe(0,0,[[ri,0],[ri+2.4,0],[ri+2.4,h],[ri,h],[ri,0]],40));to({color:shade(color,.12),mat:'gloss'},sheet(6,1,(u,v)=>{const a=-.2+u*.5,q=r+.3+u*u*5;return [q*Math.cos(a),q*Math.sin(a),1+v*(h-2)]}))
}
/** An enamel mug, middle on z=0; r, h without the handle. drink: colour or null */
function mugOf(to,{r=39,h=92,color='#e9e2d2',rim='#2f4858',drink='#3b2114',handle=50,inside='#f4f0e6'}={}){
 to({color,mat:'porcelain'},lathe(0,0,[[0,1.2],[r*.78,1.2],[r*.82,0],[r*.90,.5],[r*.985,5],[r,12],[r,h-2.5]],44),moved(sweep([[r-2,0,h*.80],[r+12,0,h*.83],[r+21,0,h*.68],[r+20,0,h*.42],[r+8,0,h*.24],[r-2,0,h*.22]].map(p=>p),[5.4,4.6,4.2,4.2,4.6,5.4],[4,3.4,3.2,3.2,3.4,4],{seg:12,up:[0,1,0]}),turnZ(handle)));to({color:rim,mat:'gloss'},lathe(0,0,[[r,h-3],[r+.6,h-1.6],[r-.8,h],[r-2.6,h-.6],[r-3,h-3]],44));to({color:inside,mat:'porcelain'},lathe(0,0,[[r-3,h-3],[r-3.2,h*.4],[r*.8,8],[0,7]],40))
 if(drink)to({color:drink,mat:'gloss',rough:.06,cast:false},disc(0,0,h-15,r-3.1,36)),to({color:shade(drink,.22),mat:'gloss',rough:.15,cast:false},ring([0,0,h-15],r-4,.8,[0,0,1],36))
}
/** A printed tin full of small parts, closed or open. */
function tin(to,{r=38,h=58,color='#3f6681',band='#ead9b0',lid=true}={}){
 to({color,mat:'gloss',rough:.3},lathe(0,0,[[0,0],[r-1.6,0],[r-1.2,2],[r-1.2,h-(lid?17:2)]],44));to(M.steel,lathe(0,0,[[r-1.6,0],[r-.1,.4],[r-.1,1.8],[r-1.2,2.4]],44));to({color:band,mat:'print'},lathe(0,0,[[r-1,h*.24],[r-.8,h*.24],[r-.8,h*.56],[r-1,h*.56]],44))
 if(lid)to(M.steel,lathe(0,0,[[r-1.4,h-17],[r,h-16.6],[r,h-1.6],[r-1.4,h-.2],[r-4,h-1.4],[0,h-1.4]],44));else to(M.steel,lathe(0,0,[[r-1.2,h-2.4],[r,h-1.6],[r-.6,h],[r-1.8,h-1],[r-2,h*.6],[0,h*.6]],44))
}

// ---- electronics
/** A circuit board on z=0: outline [[x,y],...], thickness t. parts are drawn on top: chips [x,y,w,d,h,pins], caps [x,y,r,h,color], passives n, sockets [x,y,w,d,h], coils, holes [x,y,r]. */
function pcb(to,{outline,t=2,color='#1f6b45',chips=[],caps=[],sockets=[],coils=[],holes=[],small=[],leds=[],headers=[],nets=[],seed=1,label=null}={}){
 to({color,mat:'gloss',rough:.3},cut(outline,0,t,.25,false));const z=t+.05,line=shade(color,.20),gold={color:'#d8b25a',mat:'brass',rough:.3,cast:false},silk={color:'#e9efe6',mat:'flat',cast:false},pin={color:'#c9ced0',mat:'steel',cast:false},q=randoms(seed)
 if(nets.length)to({color:line,mat:'gloss',rough:.3,cast:false},ribbon(nets,.55,z));const via_=nets.flatMap(l=>[l[0],l[l.length-1]]);if(via_.length)to(gold,...via_.map(([x,y])=>disc(x,y,z+.03,.75,8)))
 for(const [x,y,r] of holes){to(gold,lathe(x,y,[[r,z],[r+1.7,z],[r+1.7,z+.06],[r,z+.06]],16));to({color:'#17191a',mat:'flat',cast:false},disc(x,y,z+.02,r,14))}
 for(const [x,y,w,d,h,n] of chips){to({color:'#26292b',mat:'plastic',rough:.5},roundBox([x-w/2,y-d/2,t+.4],[x+w/2,y+d/2,t+h],.5,1));to({color:'#8d9290',mat:'flat',cast:false},disc(x-w/2+1.5,y-d/2+1.5,t+h+.04,.5,8),ribbon([[[x-w*.22,y+d*.12],[x+w*.30,y+d*.12]],[[x-w*.22,y-d*.10],[x+w*.18,y-d*.10]]],.45,t+h+.04))
  const m=Math.max(2,n>>1),g=[];for(let k=0;k<m;k++){const u=x-w/2+w*(k+.5)/m,e=Math.min(.45,w/m*.3);for(const s of [-1,1])g.push(box([u-e,Math.min(y+s*d/2,y+s*(d/2+1.5)),t],[u+e,Math.max(y+s*d/2,y+s*(d/2+1.5)),t+.7]))}to(pin,g);to(silk,ribbon([[[x-w/2-.8,y-d/2-2.2],[x+w/2+.8,y-d/2-2.2],[x+w/2+.8,y+d/2+2.2],[x-w/2-.8,y+d/2+2.2],[x-w/2-.8,y-d/2-2.2]]],.28,z+.02))}
 for(const [x,y,r,h,c='#2b3b57'] of caps){to({color:c,mat:'gloss',rough:.3},lathe(x,y,[[r-.3,t],[r,t+.4],[r,t+1.2],[r-.35,t+1.6],[r,t+2],[r,t+h-.5],[r-.4,t+h]],20));to({color:'#c6cbcd',mat:'steel',cast:false},disc(x,y,t+h+.01,r-.35,18));to({color:'#6e7476',mat:'flat',cast:false},ribbon([[[x-r*.6,y],[x+r*.6,y]],[[x,y-r*.6],[x,y+r*.6]]],.2,t+h+.06))}
 for(const [x,y,w,d,h,c='#e8e4d6'] of sockets){to({color:c,mat:'plastic'},roundBox([x-w/2,y-d/2,t],[x+w/2,y+d/2,t+h],.4,1));to({color:shade(c,-.75),mat:'flat',cast:false},box([x-w/2+.9,y-d/2+.9,t+h],[x+w/2-.9,y+d/2-.9,t+h+.05]));const m=Math.max(2,Math.round(w/2.5));to(gold,Array.from({length:m-1},(_,k)=>box([x-w/2+(k+1)*w/m-.3,y-.3,t+h],[x-w/2+(k+1)*w/m+.3,y+.3,t+h+.3])))}
 for(const [x,y,r,h] of coils)to({color:'#b8703a',mat:'brass'},...[0,1,2,3].map(k=>ring([x,y,t+h*(k+.6)/4.4],r-.6,h/9,[0,0,1],18))),to({color:'#3a3d40',mat:'plastic'},lathe(x,y,[[r*.55,t],[r*.55,t+h],[0,t+h]],14))
 const a=[],b=[],e=[];for(const [x,y,v,k] of small){const w=v?.65:1.3,d=v?1.3:.65;a.push(...(v?[box([x-w,y-d,t],[x+w,y-d+.55,t+.75]),box([x-w,y+d-.55,t],[x+w,y+d,t+.75])]:[box([x-w,y-d,t],[x-w+.55,y+d,t+.75]),box([x+w-.55,y-d,t],[x+w,y+d,t+.75])]));(k?b:e).push(v?box([x-w+.05,y-d+.5,t],[x+w-.05,y+d-.5,t+.85]):box([x-w+.5,y-d+.05,t],[x+w-.5,y+d-.05,t+.85]))}
 if(a.length)to(pin,a);if(b.length)to({color:'#25282a',mat:'gloss',cast:false},b);if(e.length)to({color:'#b69468',mat:'gloss',cast:false},e)
 for(const [x,y,n,v] of headers){const g=[],p=[];for(let k=0;k<n;k++){const u=(k-(n-1)/2)*2.54,X=x+(v?0:u),Y=y+(v?u:0);g.push(roundBox([X-1.2,Y-1.2,t],[X+1.2,Y+1.2,t+2.5],.35,1));p.push(box([X-.3,Y-.3,t+2.5],[X+.3,Y+.3,t+8]))}to({color:'#1f2224',mat:'plastic'},g);to(gold,p)}
 for(const [x,y,c] of leds)to({color:c,mat:'gloss',emit:1.5,cast:false},roundBox([x-1,y-.7,t],[x+1,y+.7,t+.9],.2,1));if(label)to(silk,letters(label[0],label[1],label[2],label[3],{z:z+.02,a:label[4]||0}))
}
/** Tracks for a board: from point to point with 45 degree corners, bundles of n beside each other. */
const track=(a,b,n=1,s=1.2)=>Array.from({length:n},(_,k)=>{const o=(k-(n-1)/2)*s,dx=b[0]-a[0],dy=b[1]-a[1],m=Math.min(Math.abs(dx),Math.abs(dy)),h=Math.abs(dx)>Math.abs(dy);const p=[a[0]+(h?0:o),a[1]+(h?o:0)],e=[b[0]+(h?0:o),b[1]+(h?o:0)],l=(h?Math.abs(dx):Math.abs(dy))-m,c=h?[p[0]+Math.sign(dx)*l*.5,p[1]]:[p[0],p[1]+Math.sign(dy)*l*.5],d=[c[0]+Math.sign(dx)*m,c[1]+Math.sign(dy)*m];return [p,c,d,e]})
/** A soldering station with its iron in the holder. Facing -y, about 260 wide. */
function solderStation(o){return piece(o,to=>{
 const body={color:'#2f5d73',mat:'plastic'},dk={color:'#25292c',mat:'plastic'};to(body,roundBox([-130,-60,8],[0,60,96],9,3));to(dk,roundBox([-122,-64,16],[-8,-56,88],4,2),...[[-112,-44],[-18,-44],[-112,44],[-18,44]].map(([x,y])=>lathe(x,y,[[0,0],[9,0],[10,2],[10,9]],14)),roundBox([-116,-40,95],[-14,44,97.4],2,1))
 to({color:'#11201c',mat:'gloss',rough:.1},roundBox([-112,-66.5,50],[-46,-63,80],2,1));to({color:'#ffb347',mat:'flat',emit:1.6,cast:false},moved(letters('350',0,0,19,{w:.13}),mul(move(-80,-66.8,65),turnX(90))));to({color:'#d8d4c8',mat:'plastic'},moved(knob(13,13,16),mul(move(-27,-64,64),turnX(90))));to({color:'#c8502f',mat:'plastic'},roundBox([-110,-67,24],[-92,-63,38],2,1));to({color:'#8fd46a',mat:'flat',emit:1.6,cast:false},moved(lathe(0,0,[[2.6,0],[2.4,2],[0,3]],10),mul(move(-78,-64,31),turnX(90))));to(M.chrome,moved(lathe(0,0,[[9,0],[9,6],[6,7],[6,12]],16),mul(move(-52,-64,30),turnX(90))))
 to(dk,roundBox([22,-52,0],[126,46,9],4,2),roundBox([28,18,6],[62,40,44],4,1));to({color:'#b9bfc2',mat:'chrome'},tube(Array.from({length:100},(_,k)=>{const a=k/100*8.5*2*Math.PI,t=k/100,r=17-5*t;return at(mul(move(46,18,56),mul(turnZ(-2),turnX(52))),[r*Math.cos(a),r*Math.sin(a),-6-t*66])}),1.5,6));to({color:'#d9b34a',mat:'wicker'},cushion([98,-18,12],[24,24,13],.9,.9,14));to(M.steel,lathe(98,-18,[[27,8],[29,9],[29,20],[27,20],[27,8]],26))
 const I=mul(move(46,18,56),turnX(52));to({color:'#23272a',mat:'rubber'},moved(lathe(0,0,[[0,120],[6,120],[8,112],[9,90],[7.6,60],[9.5,40],[12,24],[12,18],[8,14]],20),I));to({color:'#e07b34',mat:'plastic'},moved(lathe(0,0,[[9.4,44],[9.9,42],[10.6,36],[10.2,34]],20),I));to(M.steel,moved(lathe(0,0,[[8,14],[6.5,12],[6.5,-20],[3,-26],[3,-44],[.6,-58]],16),I))
 const e=at(I,[0,0,118]);to({color:'#1f2325',mat:'rubber'},tube([e,[e[0],e[1]+14,e[2]+10],[34,e[1]+30,e[2]-16],[14,52,40],[-10,72,10],[-60,78,5],[-70,60,30]],3,8))
})}
/** Small-parts drawers: nx by nz drawers in a frame, facing -y. */
function partDrawers(o){const {w=360,h=230,d=150,nx=6,nz=5,color='#3c4a52',front='#dfe6e4',seed=4}=o,q=randoms(seed);return piece(o,to=>{
 const t=5,cw=(w-t)/nx,ch=(h-t)/nz;to({color,mat:'plastic'},box([-w/2,-d/2+10,0],[w/2,d/2,h]),roundBox([-w/2,-d/2,0],[-w/2+t,d/2,h],1.5,1),roundBox([w/2-t,-d/2,0],[w/2,d/2,h],1.5,1),...Array.from({length:nz+1},(_,k)=>box([-w/2,-d/2,k*ch],[w/2,d/2,k*ch+t])),...Array.from({length:nx-1},(_,k)=>box([-w/2+(k+1)*cw,-d/2,0],[-w/2+(k+1)*cw+t,d/2,h])))
 const fr=[],lip=[],lab=[],ink=[],stuff=[[],[],[],[]],C=['#b8bdc0','#c9a259','#a7442f','#33383b'];for(let i=0;i<nx;i++)for(let j=0;j<nz;j++){const x=-w/2+t+i*cw+1.5,z=t+j*ch+1.5,W=cw-t-3,H=ch-t-3,out=q()<.07?26:0,y=-d/2+2-out;fr.push(roundBox([x,y,z],[x+W,y+(out?out+4:4),z+H],1.2,1));lip.push(roundBox([x+W*.28,y-7,z+H*.16],[x+W*.72,y+.5,z+H*.16+4],1.4,1));lab.push(box([x+W*.16,y-.5,z+H*.50],[x+W*.84,y,z+H*.88]));const l=W*(.2+.25*q());ink.push(box([x+W*.5-l/2,y-.8,z+H*.64],[x+W*.5+l/2,y-.4,z+H*.72]));const s=stuff[Math.floor(q()*4)];s.push(roundBox([x+3,y-.35,z+2],[x+W-3,y+.2,z+H*(.1+.05*q())+3],1,1))}
 to({color:front,mat:'gloss',rough:.18},fr);to({color:shade(front,.2),mat:'gloss',rough:.2},lip);to({...M.paper,cast:false},lab);to({color:'#40474a',mat:'flat',cast:false},ink);stuff.forEach((s,k)=>s.length&&to({color:C[k],mat:'metal',cast:false},s))
})}
/** A lamp with two sprung arms. The base at the origin; the head hangs at reach [x,y,z] and shines down. */
function benchLamp(o){const {head=[180,-200,360],elbow=null,color='#c9402f',on=true,r=62}=o;return piece(o,to=>{
 const e=elbow||[head[0]*-.18,head[1]*-.12+30,head[2]*.86],H=[head[0],head[1],head[2]+42],s=[0,0,34],arm=M.steel;to({color,mat:'gloss',rough:.28},lathe(0,0,[[0,0],[66,0],[70,3],[70,10],[62,17],[20,22],[14,30],[0,31]],40));to(arm,cylinder([0,0,28],[0,0,46],8,14))
 for(const [a,b] of [[s,e],[e,H]]){const d=norm(sub(b,a)),sd=norm(cross(d,[0,0,1]));for(const k of [-7,7])to(arm,tube([add(a,mulS(sd,k)),add(b,mulS(sd,k))],3.2,8));const p0=add(a,mulS(d,18)),L=len(sub(b,a))*.34,u=norm(cross(sd,d)),pts=[];for(let k=0;k<=120;k++){const w=k/120*13*2*Math.PI;pts.push(add(add(p0,mulS(d,L*k/120)),add(mulS(sd,5*Math.cos(w)),mulS(u,8+5*Math.sin(w)))))}to(M.chrome,tube(pts,1.1,5))}
 for(const p of [s,e,H]){const sd=norm(cross(norm(sub(H,s)),[0,0,1]));to({color:'#2a2d30',mat:'plastic'},cylinder(add(p,mulS(sd,-13)),add(p,mulS(sd,13)),9,16))}
 const A=mul(move(head[0],head[1],head[2]),turnX(o.nod||-8));to({color,mat:'gloss',rough:.28},moved(lathe(0,0,[[r,0],[r+1.5,1],[r*.98,16],[r*.72,44],[r*.42,62],[r*.40,84],[r*.3,92],[0,94]],40),A));to({color:'#f7f3e4',mat:'gloss',emit:on?.9:0,cast:false},moved(lathe(0,0,[[r*.40,58],[r*.70,42],[r-2,2],[r,0]],36),A));to({color:'#fff3d0',mat:'flat',emit:on?3:0,cast:false},moved(cushion([0,0,26],[24,24,26],1,1,14),A))
})}
/** A round magnifier with a ring of light on a sprung arm; at is the clamp on the edge. */
function magnifier(o){const {head=[-120,-190,300],r=62,on=true}=o;return piece(o,to=>{
 const w={color:'#e8e7e1',mat:'gloss'},e=[head[0]*.1,40,head[2]*.9+30],H=[head[0],head[1]+r+14,head[2]+16];to(w,roundBox([-18,-24,-8],[18,20,14],4,2),cylinder([0,0,10],[0,0,40],9,16));for(const [a,b] of [[[0,0,36],e],[e,H]])to(w,sweep([a,b],7,5,{seg:10,n:4}));to({color:'#8d9498',mat:'plastic'},cylinder([e[0]-14,e[1],e[2]],[e[0]+14,e[1],e[2]],11,18),cylinder([H[0]-12,H[1],H[2]],[H[0]+12,H[1],H[2]],9,16))
 const A=mul(move(...head),turnX(o.nod||12));to(w,moved(lathe(0,0,[[r*.80,-8],[r*1.18,-8],[r*1.22,-4],[r*1.22,16],[r*1.14,22],[r*.86,22],[r*.80,14]],48),A));to({color:'#dff0ee',mat:'glass'},moved(lathe(0,0,[[0,4],[r*.5,5.4],[r*.8,8],[r*.8,10],[r*.5,13],[0,15]],36),A));to({color:'#fffaf0',mat:'flat',emit:on?2:0,cast:false},moved(ring([0,0,-8],r*.98,5,[0,0,1],40),A))
})}
/** A measuring instrument with a green trace on its screen, facing -y. */
function scope(o){const {w=300,h=150,d=110}=o;return piece(o,to=>{
 to({color:'#d6d5cc',mat:'plastic'},roundBox([-w/2,-d/2,10],[w/2,d/2,h],10,3));to({color:'#33393d',mat:'plastic'},roundBox([-w/2+10,-d/2-4,20],[w/2-10,-d/2+4,h-10],5,2),...[-1,1].map(s=>sweep([[s*(w/2-30),-d/2+10,4],[s*(w/2-30),d/2-10,4]],8,5,{seg:8})),tube([[-w/2+40,0,h-4],[-w/2+44,0,h+24],[w/2-44,0,h+24],[w/2-40,0,h-4]],6,10))
 const S=[-w/2+20,-w/2+20+w*.52],z0=32,z1=h-22,y=-d/2-5;to({color:'#0d1a18',mat:'gloss',rough:.08,emit:.2},box([S[0],y,z0],[S[1],y+3,z1]));const F=mul(move(0,y-.3,0),turnX(90)),gl_=[];for(let k=1;k<8;k++)gl_.push([[S[0]+(S[1]-S[0])*k/8,z0+2],[S[0]+(S[1]-S[0])*k/8,z1-2]]);for(let k=1;k<5;k++)gl_.push([[S[0]+2,z0+(z1-z0)*k/5],[S[1]-2,z0+(z1-z0)*k/5]])
 to({color:'#2c5a4e',mat:'flat',emit:.7,cast:false},moved(ribbon(gl_,.5),F));to({color:'#7dffb0',mat:'flat',emit:2.2,cast:false},moved(ribbon([Array.from({length:70},(_,k)=>[S[0]+4+(S[1]-S[0]-8)*k/69,(z0+z1)/2+(z1-z0)*.30*Math.sin(k*.36)*Math.exp(-((k-35)**2)/900)])],1.3,.2),F));to({color:'#ffc561',mat:'flat',emit:1.8,cast:false},moved(ribbon([Array.from({length:14},(_,k)=>[[S[0]+4+k*(S[1]-S[0]-8)/14,z0+10+(k%2?12:0)],[S[0]+4+(k+1)*(S[1]-S[0]-8)/14,z0+10+(k%2?12:0)]]).flat()],1,.2),F))
 for(const [x,z,r] of [[.70,.72,12],[.86,.72,12],[.70,.42,9],[.86,.42,9]])to({color:'#c9c7bc',mat:'plastic'},moved(knob(r,11,14),mul(move(-w/2+w*x,-d/2-4,z*h),turnX(90))));for(let k=0;k<4;k++)to(M.chrome,moved(lathe(0,0,[[6,0],[6,8],[4,9],[2,9]],14),mul(move(-w/2+w*(.66+.075*k),-d/2-4,30),turnX(90))))
})}
/** A multimeter lying on its back or leaning. */
function meter(to,{color='#d9782d'}={}){to({color,mat:'rubber'},roundBox([-40,-78,0],[40,78,30],10,3));to({color:'#2b3033',mat:'plastic'},roundBox([-33,-70,26],[33,70,33],6,2));to({color:'#b9c6b0',mat:'gloss',rough:.12},roundBox([-27,30,32],[27,60,34],2,1));to({color:'#20261f',mat:'flat',cast:false},letters('4.98',4,45,17,{z:34.2,w:.14}));to({color:'#3d4448',mat:'plastic'},moved(knob(19,10,22),move(0,-8,32)));to({color:'#f1ece0',mat:'flat',cast:false},box([-1,-8,42.1],[1,8,42.3]),ribbon(Array.from({length:12},(_,k)=>{const a=k*30*D;return [[23*Math.sin(a),-8+23*Math.cos(a)],[26*Math.sin(a),-8+26*Math.cos(a)]]}),1,33.2));for(const [x,c] of [[-18,'#1d2022'],[0,'#b23a2b'],[18,'#1d2022']])to({color:c,mat:'plastic'},lathe(x,-54,[[6,32],[6,35],[3.4,35],[3.4,32]],16))}

// ---- the workbench and its wall
/** A bench top of glued staves with a softened edge and signs of use; its top at z=0, half sizes tx, ty. */
function benchTop(o){const {tx,ty,t=46,color=V.beech,seed=8,staves=9,marks=true}=o,q=randoms(seed),tone=[-1.5,-.5,.3,1.1].map(k=>shade(color,k*.055)),bins=tone.map(()=>[]);return piece(o,to=>{
 const w=2*ty/staves,e=5;for(let k=0;k<staves;k++){let x=-tx;const y0=-ty+k*w,y1=y0+w;while(x<tx-1){let l=360+q()*620;if(tx-x-l<220)l=tx-x;const x1=x+l,first=k===0,last=k===staves-1,a=x===-tx?e:0,b=x1>=tx-1?e:0,p=[],B=bins[Math.floor(q()*4)],Y0=first?e:0,Y1=last?e:0
   for(const [z,s] of [[-t,1],[-e,0],[0,1]])for(const [X_,Y_] of [[x+(s?a:0),y0+(s?Y0:0)],[x1-(s?b:0),y0+(s?Y0:0)],[x1-(s?b:0),y1-(s?Y1:0)],[x+(s?a:0),y1-(s?Y1:0)]])p.push(X_,Y_,z);const i=[8,9,10,8,10,11];for(const r of [0,4])for(let j=0;j<4;j++){const n=(j+1)%4;i.push(r+j,r+n,r+4+n,r+j,r+4+n,r+4+j)}B.push(facet({p,i}));x=x1}}
 bins.forEach((b,k)=>b.length&&to(wood(tone[k],X),b));to({color:shade(color,-.42),mat:'flat',cast:false},ribbon(Array.from({length:staves-1},(_,k)=>[[-tx+6,-ty+(k+1)*w],[tx-6,-ty+(k+1)*w]]),.5,.12))
 if(marks){const cutm={color:shade(color,-.30),mat:'flat',cast:false,rough:.9},ringm={color:shade(color,-.20),mat:'flat',cast:false,rough:.7},burn={color:'#7b5335',mat:'flat',cast:false,rough:.95};to(cutm,ribbon(Array.from({length:34},()=>{const x=(q()*2-1)*tx*.94,y=(q()*2-1)*ty*.94,a=(q()-.5)*1.4+(q()<.3?1.57:0),l=12+q()*46;return [[x,y],[x+l*Math.cos(a),y+l*Math.sin(a)]]}),.55,.14))
  for(const [x,y,r] of [[-tx*.72,ty*.62,40],[tx*.60,-ty*.72,38]])to(ringm,ribbon([Array.from({length:30},(_,k)=>{const a=.6+k/29*5.1;return [x+r*Math.cos(a),y+r*Math.sin(a)]})],1.5,.13));to(burn,...Array.from({length:9},()=>disc((q()*2-1)*tx*.8,(q()*2-1)*ty*.85,.15,1.2+q()*2.6,10)));for(const c of ['#c8502f','#e9e2d2','#3f6681'])to({color:c,mat:'gloss',cast:false},...Array.from({length:4},()=>disc((q()*2-1)*tx*.92,(q()*2-1)*ty*.9,.17,.9+q()*2,10)))}
})}
/** The frame under a bench: legs, rails, a lower board with boxes. */
function benchFrame(o){const {tx,ty,top=-46,floor=-740,color='#c39a6b',boxes=true}=o;return piece(o,to=>{
 const x=tx-90,y=ty-60,W=wood(color,Z,'pine'),R=wood(color,X,'pine'),S=wood(color,Y,'pine');for(const a of [-x,x])for(const b of [-y,y])to(W,roundBox([a-42,b-42,floor],[a+42,b+42,top],5,2));to(R,...[-y,y].flatMap(b=>[roundBox([-x+42,b-20,top-120],[x-42,b+20,top],4,1),roundBox([-x+42,b-20,floor+130],[x-42,b+20,floor+210],4,1)]));to(S,...[-x,x].flatMap(a=>[roundBox([a-20,-y+42,top-120],[a+20,y-42,top],4,1),roundBox([a-20,-y+42,floor+130],[a+20,y-42,floor+210],4,1)]));to(R,...Array.from({length:6},(_,k)=>roundBox([-x-30,-y+30+k*(2*y-60)/6+2,floor+210],[x+30,-y+30+(k+1)*(2*y-60)/6-2,floor+232],3,1)))
 to(M.steel,...[-x,x].flatMap(a=>[-y,y].flatMap(b=>[top-34,top-88].map(z=>moved(lathe(0,0,[[0,6],[9,6],[10,4],[10,0]].reverse(),6),mul(move(a,b+(b<0?-42:42),z),turnX(b<0?90:-90)))))))
 if(boxes){const z=floor+232;for(const [a,w,h,c] of [[-x+190,300,210,'#7d5a3b'],[-x+560,260,170,'#4f6b6e'],[x-250,320,230,'#7d5a3b']]){to(wood(c,X,'pine'),roundBox([a-w/2,-y+60,z],[a+w/2,y-80,z+h],5,1));to({color:shade(c,-.5),mat:'flat'},box([a-w/2+14,-y+74,z+h-1],[a+w/2-14,y-94,z+h+.5]),roundBox([a-44,-y+56,z+h-64],[a+44,-y+61,z+h-40],10,2));to(M.paper,box([a-50,-y+58,z+40],[a+50,-y+59.5,z+84]))}}
})}
/** A metal vice on the end of a bench; jaws just under the top's surface. at: the middle of the bench's end edge, turn 0: sticks out to +x. */
function vice(o){return piece(o,to=>{const c={color:'#355a6b',mat:'iron'};to(c,roundBox([-6,-86,-96],[30,86,-3],6,2),roundBox([64,-86,-96],[104,86,-3],8,2),roundBox([30,-24,-80],[64,24,-40],5,1));to(wood('#c08a52',Y),box([30,-80,-60],[38,80,-4]),box([56,-80,-60],[64,80,-4]));to(M.steel,cylinder([20,0,-56],[136,0,-56],11,18),cylinder([30,-54,-60],[64,-54,-60],7,14),cylinder([30,54,-60],[64,54,-60],7,14),moved(lathe(0,0,[[0,0],[17,0],[19,4],[19,22],[15,28],[0,28]],22),mul(move(124,0,-56),turnY(90))),tube([[138,-60,-90],[138,58,-22]],5,10),cushion([138,-62,-91],[9,9,9],1,1,8),cushion([138,60,-21],[9,9,9],1,1,8))})}
/** A pegboard with tools in order. Facing -y; at: the middle of its lower edge on the wall. */
function pegboard(o){const {w=1300,h=560,color='#e6dfcf',frame='#b98a56',seed=3}=o,q=randoms(seed);return piece({cast:true,...o},to=>{
 to({color,mat:'paint'},box([-w/2,-10,0],[w/2,-2,h]));to(wood(frame,X),roundBox([-w/2-16,-20,-16],[w/2+16,0,4],3,1),roundBox([-w/2-16,-20,h-4],[w/2+16,0,h+16],3,1));to(wood(frame,Z),roundBox([-w/2-16,-20,-16],[-w/2+4,0,h+16],3,1),roundBox([w/2-4,-20,-16],[w/2+16,0,h+16],3,1))
 const H=[],n=[],s=33;for(let x=-w/2+24;x<w/2-10;x+=s)for(let z=22;z<h-10;z+=s){const k=H.length/3;for(let j=0;j<6;j++){const a=j*Math.PI/3;H.push(x+3*Math.cos(a),-10.3,z+3*Math.sin(a))}n.push(k,k+1,k+2,k,k+2,k+3,k,k+3,k+4,k,k+4,k+5)}to({color:shade(color,-.62),mat:'flat',cast:false,shine:0},{p:H,i:n})
 const pegs=(x,z,g=26)=>to(M.chrome,...[-g/2,g/2].map(a=>tube([[x+a,-9,z],[x+a,-30,z],[x+a,-34,z+7]],1.8,6))),on=(x,z,f,opt,a=0,y=-14)=>f(via(to,hang(x,y,z,a)),opt),W=w/2
 // big tools above, a row of small ones in reach below
 on(-W+120,h*.60,handsaw,{L:Math.min(430,h*.76)},180);pegs(-W+120,h*.60-20,40);on(-W+262,h*.56,hammer,{L:Math.min(300,h*.56)});pegs(-W+262,h*.56+Math.min(300,h*.56)*.38,34);on(-W+378,h*.68,trysquare,{L:200},0);pegs(-W+378,h*.68-60,80)
 const S=[24,21,19,17,15,13,11,10,8,7];S.forEach((d,k)=>{const L=64+d*6.6;on(-W+470+k*30,h*.86-L/2,spanner,{L,s:d},180)});to(wood(frame,X),roundBox([-W+446,-34,h*.86-18],[-W+470+S.length*30-6,-8,h*.86-8],2,1));to(M.chrome,...S.map((d,k)=>cylinder([-W+470+k*30,-10,h*.86-d*.9],[-W+470+k*30,-30,h*.86-d*.9],2.4,8)))
 const c0=-W+820;['cutters','long','combi','cutters'].forEach((k,j)=>{on(c0+j*62,h*.73,pliers,{L:[132,158,166,150][j],kind:k,color:['#c23b2c','#2f6f8f','#d9a12b','#3f7d5a'][j]});pegs(c0+j*62,h*.73-4,20)})
 on(c0+266,h*.70,scissors,{L:200},180);pegs(c0+266,h*.70+50,26);if(W>560){on(c0+350,h*.66,clampF,{L:Math.min(230,h*.42)},0);pegs(c0+342,h*.66+60,20)}
 // the driver rack: a slotted strip with eight handles
 const rz=h*.36,rx=-W+330;to(wood(frame,X),roundBox([rx-24,-52,rz-8],[rx+9*36-12,-10,rz+6],3,1));for(let k=0;k<9;k++){const big=k<5;via(to,mul(move(rx+k*36,-34,rz-(big?72:60)),move(0,0,0)));driver(via(to,move(rx+k*36,-34,rz-(big?92:66))),{L:big?200-k*7:140,shaft:big?90:64,r:big?13-k*.5:8,color:['#c8502f','#c8502f','#d9a12b','#d9a12b','#3f7d5a','#2f6f8f','#2f6f8f','#2f6f8f','#7b4b8a'][k],tip:k%2?'slot':'cross',blade:big?3:2})}
 // brushes, tape measure and a coil of cable
 on(-W+80,h*.17,brush,{L:150,w:34});on(-W+132,h*.17,brush,{L:140,w:22});pegs(-W+80,h*.17+10,16);pegs(-W+132,h*.17+10,12);via(to,hang(-W+210,-12,h*.2));tapeMeasure(via(to,hang(-W+214,-12,h*.22)),{});pegs(-W+214,h*.22-34,30)
 for(const [x,z,r,c] of [[c0+20,h*.27,48,'#c8502f'],[c0+134,h*.27,52,'#23282b'],[c0+250,h*.27,46,'#3f6681']]){for(let k=0;k<5;k++)to({color:c,mat:'rubber'},moved(ring([0,0,0],r-k*1.6+(k%2)*2,3.1,[0,1,0],34),mul(move(x+(q()-.5)*4,-16-k*4.6,z+(q()-.5)*4),turnY(q()*9))));to({color:'#e9e2d2',mat:'plastic'},roundBox([x-5,-44,z+r-12],[x+5,-10,z+r+12],3,1));pegs(x,z+r-7,24)}
})}
/** A sheet of printed cutting mat on z=0, half sizes a, b, height t: grid of 10 mm with heavier lines at 50, numbers on the border, a few cuts. */
function cuttingMat(to,{a=165,b=120,t=2.2,color='#2f6656',ink='#c9dcc9'}={}){
 to({color,mat:'rubber',rough:.72},roundBox([-a,-b,0],[a,b,t],2,1));const z=t+.06,A=a-15,B=b-12,f=[],g=[],n=[];for(let x=-A;x<=A+.1;x+=10)(Math.round(x+A)%50?f:g).push([[x,-B],[x,B]]);for(let y=-B;y<=B+.1;y+=10)(Math.round(y+B)%50?f:g).push([[-A,y],[A,y]])
 to({color:blend(color,ink,.34),mat:'flat',cast:false,rough:.8},ribbon(f,.35,z));to({color:blend(color,ink,.85),mat:'flat',cast:false,rough:.8},ribbon(g,.7,z+.04),ribbon([[[-A,-B],[A,-B],[A,B],[-A,B],[-A,-B]]],1,z+.05));for(let k=0;k*50<=2*A;k++)n.push(letters(k*5,-A+k*50,-B-6,5,{z}),letters(k*5,-A+k*50,B+6,5,{z}));for(let k=0;k*50<=2*B;k++)n.push(letters(k*5,-A-8,-B+k*50,5,{z}),letters(k*5,A+8,-B+k*50,5,{z}));to({color:blend(color,ink,.9),mat:'flat',cast:false},n)
 const L=[[-A,B,-60],[-A,-B,45]].map(([x,y])=>{const e=Math.min(2*B,2*A);return [[x,y],[x+e,y-Math.sign(y)*e]]});to({color:blend(color,ink,.45),mat:'flat',cast:false},ribbon(L,.45,z+.02));to({color:shade(color,-.35),mat:'flat',cast:false},ribbon([[[-A+30,-20],[A-70,-23]],[[-60,-B+20],[-52,B-40]],[[20,30],[A-20,34]]],.3,z+.07))
}
/** A tin box or crate of loose things etc. can be added the same way. A plank shelf on brackets: facing -y, at: middle of its back edge on the wall, its top at z. */
function ledge(o){const {w=1400,d=200,t=26,color='#b98a56',brackets=4}=o;return piece(o,to=>{to(wood(color,X),roundBox([-w/2,-d,-t],[w/2,0,0],4,2));for(let k=0;k<brackets;k++){const x=-w/2+w*(k+.5)/brackets;to({color:'#2a2d30',mat:'iron'},roundBox([x-13,-d+22,-t-7],[x+13,0,-t],2,1),roundBox([x-13,-7,-t-d*.72],[x+13,0,-t],2,1),sweep([[x,-d+44,-t-6],[x,-d*.42,-t-d*.30],[x,-5,-t-d*.62]],5,4,{seg:8,up:[1,0,0]}))}})}
/** A tool chest on wheels, its drawers facing -y. at: on the floor. */
function toolChest(o){const {w=640,h=760,d=420,color='#a8432f',rows=[1,1,1,1.6,1.6,2.2]}=o;return piece(o,to=>{
 const c={color,mat:'gloss',rough:.3},z0=110,H=h-z0-34,sum=rows.reduce((a,b)=>a+b,0);to(c,roundBox([-w/2,-d/2+8,z0],[w/2,d/2,h-20],8,2));to({color:'#24282b',mat:'rubber'},roundBox([-w/2+6,-d/2+10,h-24],[w/2-6,d/2-6,h],8,2));let z=h-34;rows.forEach(r=>{const q=H*r/sum;to(c,roundBox([-w/2+18,-d/2,z-q+5],[w/2-18,-d/2+20,z-3],3,1));to(M.chrome,roundBox([-w/2+30,-d/2-9,z-17],[w/2-30,-d/2+2,z-9],3,2));z-=q})
 for(const x of [-w/2+60,w/2-60])for(const y of [-d/2+60,d/2-60]){to({color:'#25282a',mat:'rubber'},cylinder([x-17,y,46],[x+17,y,46],46,24));to(M.steel,cylinder([x-19,y,46],[x+19,y,46],24,16),roundBox([x-26,y-20,46],[x-20,y+20,z0+2],2,1),roundBox([x+20,y-20,46],[x+26,y+20,z0+2],2,1),box([x-30,y-30,z0-6],[x+30,y+30,z0]))}
 to(M.chrome,tube([[w/2,-d/2+60,h-90],[w/2+34,-d/2+60,h-90],[w/2+34,d/2-60,h-90],[w/2,d/2-60,h-90]],9,10))
})}
/** An open rack of posts and boards with crates, tins and coils on it. Facing -y. */
function rack(o){const {w=900,h=1800,d=380,n=5,color='#c39a6b',seed=6}=o,q=randoms(seed);return piece(o,to=>{
 for(const x of [-w/2+20,w/2-20])for(const y of [-d/2+20,d/2-20])to(wood(color,Z,'pine'),roundBox([x-20,y-20,0],[x+20,y+20,h],4,1));for(let k=0;k<n;k++){const z=90+k*(h-130)/(n-1);to(wood(color,X,'pine'),roundBox([-w/2,-d/2,z],[w/2,d/2,z+22],4,1));if(k===n-1)continue
  let x=-w/2+56;const room=(h-130)/(n-1)-50;while(x<w/2-150){const kind=q(),W=k===0?250:150+q()*120;if(x+W>w/2-44)break;const c=x+W/2,H=Math.min(room,130+q()*130);if(kind<.55){const col=['#8a6a48','#4f6b6e','#b9824f','#6f7d5a'][Math.floor(q()*4)];to(wood(col,X,'pine'),roundBox([x,-d/2+26,z+22],[x+W-12,d/2-30,z+22+H],6,1));to({color:shade(col,-.45),mat:'flat'},roundBox([c-46,-d/2+22,z+H-26],[c+34,-d/2+27,z+H-6],8,2));to(M.paper,box([c-50,-d/2+24,z+52],[c+38,-d/2+25.4,z+92]))}
   else if(kind<.8)for(let j=0;j<2;j++)tin(via(to,move(x+48+j*96,-d/2+90,z+22)),{r:42,h:96+q()*40,color:['#3f6681','#a8432f','#c9a03f','#54715a'][Math.floor(q()*4)]});else{spool(via(to,mul(move(c-20,-d/2+100,z+22+82),turnX(90))),{r:80,h:60,color:['#c8502f','#e0a526','#3f7d8c','#eceae2'][Math.floor(q()*4)]})}x+=W}}
})}
/** Boards and lengths of moulding leaning in a corner. Lean towards +y. */
const timber=o=>piece(o,to=>{const C=['#c9a06c','#b98a56','#dcc39a','#a87848','#c9a06c'];[[0,150,1650,22],[70,95,1900,28],[-120,44,1500,44],[160,60,1750,18],[-60,120,1250,18]].forEach(([x,w,l,t],k)=>to(wood(C[k],Z,'rawwood'),moved(roundBox([x-w/2,0,0],[x+w/2,t,l],2,1),mul(move(0,-190-k*28,0),turnX(-9)))))})

// ---- toys for the playground
/** The robot's CAD triangles (whole numbers, 0.01 mm) with directions per corner: round parts smooth, edges over 35 degrees sharp. For pages that draw it as scene objects. */
function creased(v,f){
 const n=f.length/3,F=new Float32Array(3*n),A=new Float32Array(3*n),ids=new Map(),id=new Int32Array(v.length/3);for(let k=0;k<id.length;k++){const key=v[3*k]+','+v[3*k+1]+','+v[3*k+2];let e=ids.get(key);if(e===undefined)ids.set(key,e=ids.size);id[k]=e}
 const of_=Array.from({length:ids.size},()=>[]);for(let t=0;t<n;t++){const [a,b,c]=[0,1,2].map(k=>3*f[3*t+k]),u=[0,1,2].map(k=>v[b+k]-v[a+k]),w=[0,1,2].map(k=>v[c+k]-v[a+k]),x=cross(u,w),l=len(x)||1;F.set(x.map(q=>q/l),3*t);A.set(x,3*t);for(let k=0;k<3;k++)of_[id[f[3*t+k]]].push(t)}
 const P=new Int16Array(9*n),N=new Float32Array(9*n),I=3*n>65535?new Uint32Array(3*n):new Uint16Array(3*n);for(let t=0;t<n;t++)for(let k=0;k<3;k++){const o=3*t+k,q=f[o],s=[0,0,0];for(const e of of_[id[q]])if(F[3*e]*F[3*t]+F[3*e+1]*F[3*t+1]+F[3*e+2]*F[3*t+2]>.82)for(let j=0;j<3;j++)s[j]+=A[3*e+j];const l=len(s);for(let j=0;j<3;j++){P[3*o+j]=v[3*q+j];N[3*o+j]=l>1?s[j]/l:F[3*t+j]}I[o]=o}
 return {p:P,n:N,i:I}
}
/** A toy brick 4 by 2, its middle at the origin: 31.8 x 15.8 x 9.6, studs up to 6.5. */
const toyBrick=()=>merge([roundBox([-15.9,-7.9,-4.8],[15.9,7.9,4.8],.55,2),...[0,1,2,3].flatMap(i=>[-4,4].map(y=>lathe((i-1.5)*8,y,[[2.4,4.7],[2.4,6.15],[2.1,6.5],[0,6.5]],20)))])
/** A wooden train of an engine and n wagons along x, wheels on z=0. */
function toyTrain(o){return piece(o,to=>{
 const W=(c,x)=>wood(c,X,'oak'),pm=(c)=>({color:c,mat:'gloss',rough:.3}),wheel=(x,y,r)=>{const m=mul(move(x,y,r),turnX(90));to(pm('#2f4858'),moved(lathe(0,0,[[0,-4],[r-1,-4],[r,-3],[r,3],[r-1,4],[0,4]],26),m));to(wood('#dcc39a',X),moved(lathe(0,0,[[0,4],[4,4],[3.4,6],[0,6.4]],14),m),moved(lathe(0,0,[[0,-6.4],[3.4,-6],[4,-4],[0,-4]],14),m))}
 to(W('#d4ad78'),roundBox([-58,-19,14],[58,19,26],4,2));to(pm('#b0452f'),moved(lathe(0,0,[[0,0],[17,0],[19,2],[19,60],[17,63],[0,63]],32),mul(move(-8,0,44),turnY(90))));to(pm('#3f7d6a'),roundBox([-56,-21,26],[-10,21,72],4,2));to(W('#d4ad78'),roundBox([-62,-25,72],[-4,25,80],4,2));to(pm('#e0b04a'),lathe(34,0,[[7,60],[7,72],[11,84],[11,88],[8,88],[0,84]],24),lathe(12,0,[[8,62],[8,66],[5,72],[0,74]],20),roundBox([-44,-22,44],[-24,22,62],3,1));for(const x of [-38,0,38])for(const y of [-22,22])wheel(x,y,x<-20?15:12)
 const n=o.wagons??2,C=['#d9a94f','#4f7f93','#c8694a'];for(let k=0;k<n;k++){const x=-130-k*112;to({color:'#5b3d26',mat:'gloss'},cylinder([x+48,0,18],[x+72,0,18],2.4,10));to(W('#d4ad78'),roundBox([x-46,-19,14],[x+46,19,25],4,2));for(const a of [-28,28])for(const y of [-22,22])wheel(x+a,y,11);to(pm(C[k%3]),roundBox([x-44,-19,25],[x+44,-14,46],2,1),roundBox([x-44,14,25],[x+44,19,46],2,1),roundBox([x-44,-19,25],[x-39,19,46],2,1),roundBox([x+39,-19,25],[x+44,19,46],2,1));if(k%2===0)for(const [a,b,c] of [[-20,0,'#b0452f'],[8,4,'#3f7d6a'],[24,-6,'#e0b04a']])to(pm(c),moved(roundBox([-9,-9,0],[9,9,18],2,1),place(x+a,b,26,a*2)));else to(wood('#a87848',X),...[[-8,32],[8,32],[0,45]].map(([y,z])=>moved(lathe(0,0,[[0,-38],[7,-38],[7,38],[0,38]],16),mul(move(x,y,z),turnY(90)))))}
})}
/** Rings on a peg. */
const ringTower=o=>piece(o,to=>{to(wood('#d4ad78',X),lathe(0,0,[[0,0],[48,0],[50,3],[50,10],[47,14],[0,14]],40));to(wood('#d4ad78',Z),lathe(0,0,[[8,14],[7,104],[0,106]],18));[[44,'#2f6f8f'],[39,'#3f7d6a'],[34,'#e0b04a'],[29,'#d9785a'],[24,'#b0452f']].forEach(([r,c],k)=>to({color:c,mat:'gloss',rough:.3},ring([0,0,14+8+k*16.4],r-8.4,8.3,[0,0,1],36)));to({color:'#b0452f',mat:'gloss',rough:.3},cushion([0,0,110],[13,13,12],1,1,14))})
/** Building blocks put together to a gate with a tower. */
const blocks=o=>piece(o,to=>{const p=c=>({color:c,mat:'gloss',rough:.36}),w=wood('#d9b98a',Z),b=(m,x0,y0,z0,x1,y1,z1)=>to(m,roundBox([x0,y0,z0],[x1,y1,z1],2.4,1));b(w,-75,-19,0,-37,19,76);b(p('#c8694a'),37,-19,0,75,19,38);b(w,37,-19,38,75,19,76);b(p('#4f7f93'),-86,-19,76,86,19,98);to(p('#e0b04a'),moved(cut([[19,0],...Array.from({length:13},(_,k)=>[19*Math.cos(k/12*Math.PI),19*Math.sin(k/12*Math.PI)]).slice(1),[-38,0],...Array.from({length:17},(_,k)=>[-38*Math.cos(k/16*Math.PI),38*Math.sin(k/16*Math.PI)]).slice(1)],-19,19,1.4),mul(move(0,0,98),turnX(90))));b(p('#3f7d6a'),-84,-16,98,-52,16,130);to(p('#b0452f'),moved(cut([[-22,0],[22,0],[0,30]],-17,17,1.4),mul(move(-68,0,130),turnX(90))));to(w,lathe(66,0,[[0,98],[13,98],[13,146],[0,146]],24));to(p('#e0b04a'),lathe(66,0,[[17,146],[0,178]],24))})
/** Paper with a child's drawing on it and wax crayons beside it. */
const drawing=o=>piece(o,to=>{to({color:'#f6f1e4',mat:'paper'},sheet(8,6,(u,v)=>[(u-.5)*210,(v-.5)*148,.6+5*Math.pow(Math.max(0,u*v-.55)*2,2)]));const l=(c,w,...p)=>to({color:c,mat:'flat',cast:false},ribbon(p,w,1.1)),arc=(x,y,r,a,b,n=22)=>Array.from({length:n+1},(_,k)=>{const g=(a+(b-a)*k/n)*D;return [x+r*Math.cos(g),y+r*Math.sin(g)]});l('#4f8f5a',3,[[-92,-46],[-40,-42],[20,-48],[88,-43]],[[-90,-50],[84,-49]]);l('#b0452f',2.6,[[-60,-42],[-60,4],[-10,4],[-10,-44]],[[-66,4],[-35,34],[-4,4]]);l('#4f7f93',2.4,[[-50,-12],[-38,-12],[-38,-2],[-50,-2],[-50,-12]],[[-28,-43],[-28,-18],[-17,-18],[-17,-43]]);l('#e0a92f',3,arc(66,44,13,0,360),...[0,45,90,135,180,225,270,315].map(a=>[[66+18*Math.cos(a*D),44+18*Math.sin(a*D)],[66+27*Math.cos(a*D),44+27*Math.sin(a*D)]]));l('#5b8a4a',3,arc(38,-6,18,0,360));l('#7a4a2c',3.4,[[38,-24],[38,-46]])
 ;[['#b0452f',130,30,20],['#e0a92f',142,-6,-34],['#4f7f93',128,-46,64],['#4f8f5a',160,16,95]].forEach(([c,x,y,a])=>{const m=mul(place(x,y,5,a),mul(move(-26,0,0),turnY(90)));to({color:c,mat:'rubber',rough:.5},moved(lathe(0,0,[[0,0],[4.8,0],[4.8,44],[3.8,45],[1.4,55],[0,55.6]],16),m));to({color:shade(c,.35),mat:'paper'},moved(lathe(0,0,[[4.95,6],[5,6.2],[5,38],[4.95,38.2]],16),m))})})
/** An open box of toy bricks: a low crate w by d by h, filled. */
const brickCrate=o=>piece(o,to=>{const {w=300,d=220,h=120,color='#d4ad78',C=['#c22318','#1f5fbf','#e3b21c','#2f8f4e','#e0701c','#e4e2da']}=o,q=randoms(o.seed||3),b=toyBrick();to(wood(color,X,'pine'),roundBox([-w/2,-d/2,0],[w/2,-d/2+10,h],2.5,1),roundBox([-w/2,d/2-10,0],[w/2,d/2,h],2.5,1),box([-w/2+4,-d/2+4,2],[w/2-4,d/2-4,10]));to(wood(color,Y,'pine'),roundBox([-w/2,-d/2+10,0],[-w/2+10,d/2-10,h+22],2.5,1),roundBox([w/2-10,-d/2+10,0],[w/2,d/2-10,h+22],2.5,1));to({color:shade(color,-.6),mat:'flat'},...[-1,1].map(s=>roundBox([s*(w/2-5)-5.6,-34,h-8],[s*(w/2-5)+5.6,34,h+8],4,1)));to({color:'#7d6a55',mat:'flat'},box([-w/2+10,-d/2+10,h*.5],[w/2-10,d/2-10,h*.62]));C.forEach((c,k)=>{const l=[];for(let j=0;j<6;j++)l.push(moved(b,mul(mul(move((q()-.5)*(w-60),(q()-.5)*(d-54),h*.66+q()*h*.24),turnZ(q()*360)),mul(turnX((q()-.5)*90),turnY((q()-.5)*70)))));to({color:c,mat:'gloss',rough:.24},l)})})

/** An armchair, its open side to -y: soft arms with a sewn cord that follows their rounded front, one seat and one back cushion, a pillow. */
const armchair=(o={})=>{const {w=800,d=780,seat=430,back=820,arm=590,armW=136,fabric='#3f6670',legs='#5b3d26',pillow='#d9a24b'}=o,mat=o.mat||'linen',{puff,piping,taper}=DECOR;return piece(o,to=>{
 const f={color:fabric,mat},dark={color:shade(fabric,-.14),mat},x0=-w/2,x1=w/2,y0=-d/2,y1=d/2,a0=x0+armW,a1=x1-armW,cw=a1-a0
 to(f,puff([x0+8,y0+34,118],[x1-8,y1,seat-128],16,2,1,.5),puff([x0+20,y1-170,seat-140],[x1-20,y1,back-20],52,6,2,1.5),puff([x0,y0+14,112],[a0,y1-10,arm],30,5,3,1.2),puff([a1,y0+14,112],[x1,y1-10,arm],30,5,4,1.2),puff([a0+3,y0,seat-132],[a1-3,y1-190,seat],34,13,10,2.4))
 to(dark,piping(a0+10,y0+7,a1-10,y1-198,seat-13,34),piping(a0+10,y0+7,a1-10,y1-198,seat-119,34))
 const T=mul(move(0,y1-176,seat+4),turnX(-11));to(f,moved(puff([-cw/2+4,-88,0],[cw/2-4,62,back-seat+46],46,20,20,3.4),T))
 to(wood(legs,Z,'walnut'),...[[x0+80,y0+80],[x1-80,y0+80],[x0+80,y1-70],[x1-80,y1-70]].map(([x,y])=>taper(x,y,0,122,13,25,Math.sign(x)*14,Math.sign(y)*14)))
 to({color:pillow,mat:'linen'},moved(DECOR.pillow(400,400,160,{seed:3}),mul(mul(mul(move(-cw/2+190,y1-330,seat+190),turnZ(16)),turnX(-20)),turnY(-9))))
})}
return {armchair,creased,toyBrick,toyTrain,ringTower,blocks,drawing,brickCrate,smin,boneOf,sculpt,chessman,teaCup,tablet,together,piece,rrect,loops,slab,rim,toolChest,rack,timber,V,place,via,hang,ALONG,sweep,ears,cut,fluted,knob,arcPlate,ribbon,letters,...TOOLS,spool,tapeRoll,mugOf,tin,pcb,track,solderStation,partDrawers,benchLamp,magnifier,scope,meter,benchTop,benchFrame,vice,pegboard,cuttingMat,ledge}
})()
