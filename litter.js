'use strict'
// Sweeping round the litter box: the room, the cat, a few thousand grains of litter, two brushes and the routine. Loaded after play3d.js.
// x east, y north (the wall is y=0), z up; mm, seconds, grams. The grains are simulated one by one: thrown, bounced, slid to a stop, pushed by a brush,
// heaped up on each other, caught in the tile joints. The robot goes through the same kinematics as the other pages: the gait places the
// feet, the arm is solved from where the brush must be, and every pose is kept inside the design's joint limits.
const LITTER=(()=>{
const {box,roundBox,tube,cylinder,cushion,merge,view,scene,bot,app,TICK,mix,wrap}=P3
const live=!!gl,put=live?P3.put:(g,o={})=>({model:P3.ONE,visible:true,mesh:{},...o,paint(c){this.color=c}}),refresh=live?P3.refresh:()=>{}
const add=P3.add,sub=P3.sub,scl=P3.mulS,len=P3.len,norm=P3.norm,dot3=P3.dot,cross=P3.cross
let seed=(Math.random()*2**31)|0
const rnd=()=>{seed=seed+0x6D2B79F5|0;let t=Math.imul(seed^seed>>>15,1|seed);t=t+Math.imul(t^t>>>7,61|t)^t;return ((t^t>>>14)>>>0)/4294967296}
const between=(a,b)=>a+(b-a)*rnd(),chance=p=>rnd()<p,pick=a=>a[Math.floor(rnd()*a.length)],cs=a=>[Math.cos(a*D),Math.sin(a*D)],soft=(a,b,rate,dt)=>a+(b-a)*(1-Math.exp(-rate*dt))
const st={spent:{},busy:false,what:'Waiting',said:'',stage:-1,time:0,forced:0,joints:0,hits:{},log:[],n:0,ended:false,coat:0,sits:0,passes:0,sweeps:0,trod:0,visits:0},state=st,look={}
// ---- getting about: a map of how much room there is round every spot, and a search over place and heading with the robot's outline
const rectGap=(o,x,y)=>{const q=toBody([...o.c,o.a],[x,y]),u=Math.abs(q[0])-o.h[0],v=Math.abs(q[1])-o.h[1];return u>0&&v>0?Math.hypot(u,v):Math.max(u,v)}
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
  const S=still(),B=S.filter(s=>s.length===4),C=S.filter(s=>s.length===3),O=S.filter(s=>s.h)       // O: boxes turned by an angle, {c,a,h}
  for(let j=0;j<ny;j++)for(let i=0;i<nx;i++){const x=X0+i*g,y=Y0+j*g;let d=Math.min(x-X0,X1-x,y-Y0,Y1-y);for(const b of B)d=Math.min(d,boxGap(b,x,y)-14);for(const c of C)d=Math.min(d,Math.hypot(x-c[0],y-c[1])-c[2]-14);for(const o of O)d=Math.min(d,rectGap(o,x,y)-14);fixed[j*nx+i]=d}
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
 const fits=N.fits=(p,more=0)=>{if(room(p[0],p[1])<20)return false;const c=Math.cos(p[2]*D),s=Math.sin(p[2]*D),e=carried();for(const [x,y] of HULL)if(room(p[0]+c*x-s*y,p[1]+s*x+c*y)<more)return false;if(e)for(const [x,y] of e)if(room(p[0]+c*x-s*y,p[1]+s*x+c*y)<more-9)return false;return true}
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
  yield* standUp(UP)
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
const UP=42,DOWN=34                                       // body heights: the broom behind it hangs clear of the floor, or lies on it
function* standUp(h=UP){if(set.height===h&&Math.abs(sim.h-h)<.1)return;set.height=h;set.stance=0;while(Math.abs(sim.h-h)>.05)yield;yield* P3.wait(.12)}
const sitting=()=>set.height<5
const hyp=Math.hypot,bell=()=>(rnd()+rnd()+rnd()+rnd()-2)*1.73,ringPts=(c,r,n)=>Array.from({length:n},(_,k)=>[c[0]+r*Math.cos(k/n*6.2832),c[1]+r*Math.sin(k/n*6.2832)])
const undo=m=>{const t=[m[12],m[13],m[14]],d=k=>-(m[k*4]*t[0]+m[k*4+1]*t[1]+m[k*4+2]*t[2]);return [m[0],m[4],m[8],0,m[1],m[5],m[9],0,m[2],m[6],m[10],0,d(0),d(1),d(2),1]}
// ================ the cat's body: bones, a pose, and one skin over them
// its own frame: x forwards, y left, z up, the origin on the floor under the middle of the body
const B0={P:[-150,0,205],M:[-10,0,197],C:[125,0,200],N:[176,0,232],H:[226,0,274]}
const ARM=[88,82],LEG=[94,100,62]
const link2=(a,c,l1,l2,pole)=>{const d=sub(c,a),L=clamp(len(d),Math.abs(l1-l2)+2,l1+l2-.5),u=norm(d),x=(l1*l1-l2*l2+L*L)/(2*L),h=Math.sqrt(Math.max(0,l1*l1-x*x)),p=norm(sub(pole,scl(u,dot3(pole,u))));return [add(a,add(scl(u,x),scl(p,h))),add(a,scl(u,L))]}
/** The 26 bones [from, to, side hint] of a pose, all in one frame. S: {P,M,C,N,H, fwdC, fwdP, look, up, feet[4], heel[4], tail[8]} */
function bonesOf(S){
 const out=[],Z=[0,0,1],lc=cross(Z,S.fwdC),lp=cross(Z,S.fwdP)
 out.push([S.P,S.M,Z],[S.M,S.C,Z],[S.C,S.N,Z],[S.N,S.H,Z],[S.H,add(S.H,scl(S.look,40)),S.up],[S.P,add(S.P,add(scl(S.fwdP,-46),[0,0,8])),Z])
 for(const i of [0,1]){const s=i?-1:1,a=add(S.C,add(scl(S.fwdC,-6),add(scl(lc,37*s),[0,0,-14]))),f=S.feet[i],w=add(f,add(scl(S.fwdC,-10),[0,0,30])),[e,ww]=link2(a,w,ARM[0],ARM[1],add(scl(S.fwdC,-1),scl(lc,.25*s)));out.push([a,e,lc],[e,ww,lc],[ww,add(ww,sub(add(f,[0,0,-2]),w)),lc])}
 for(const i of [2,3]){const s=i===3?-1:1,a=add(S.P,add(scl(S.fwdP,4),add(scl(lp,33*s),[0,0,-12]))),f=S.feet[i],g=S.heel[i]*D,h=add(f,add(scl(S.fwdP,-LEG[2]*Math.cos(g)),[0,0,LEG[2]*Math.sin(g)])),[k,hh]=link2(a,h,LEG[0],LEG[1],add(S.fwdP,add(scl(lp,.22*s),[0,0,.15])));out.push([a,k,lp],[k,hh,lp],[hh,add(hh,sub(f,h)),lp])}
 for(let k=0;k<7;k++)out.push([S.tail[k],S.tail[k+1],Z]);out.push([S.tail[7],add(S.tail[7],sub(S.tail[7],S.tail[6])),Z])
 return out
}
const frameB=([a,b,h])=>{const x=norm(sub(b,a));let z=sub(h,scl(x,dot3(h,x)));if(len(z)<.05)z=Math.abs(x[2])<.9?sub([0,0,1],scl(x,x[2])):[1,0,0];z=norm(z);const y=cross(z,x);return [...x,0,...y,0,...z,0,...a,1]}
const standTail=(()=>{const t=[[-192,0,214]];let el=8;for(let k=0;k<7;k++){el+=5;t.push(add(t[k],[-40*Math.cos(el*D),0,40*Math.sin(el*D)]))}return t})()
const BIND={...B0,fwdC:[1,0,0],fwdP:[1,0,0],look:[1,0,0],up:[0,0,1],feet:[[128,38,9],[128,-38,9],[-142,38,9],[-142,-38,9]],heel:[0,0,68,68],tail:standTail}
const skin=(()=>{
 const smin=(a,b,k)=>{const e=a-b;if(e>=k)return b;if(e<=-k)return a;const h=(k-Math.abs(e))/k;return Math.min(a,b)-h*h*k*.25}
 const seg=(a,b,ra,rb)=>{const d=sub(b,a),l2=dot3(d,d)||1;return p=>{const x=p[0]-a[0],y=p[1]-a[1],z=p[2]-a[2],t=Math.max(0,Math.min(1,(x*d[0]+y*d[1]+z*d[2])/l2));const u=x-d[0]*t,v=y-d[1]*t,w=z-d[2]*t;return Math.sqrt(u*u+v*v+w*w)-ra-(rb-ra)*t}}
 const b=bonesOf(BIND),R=[[53,52],[52,56],[51,40],[35,28],[0,0],[44,20],...[0,1].flatMap(()=>[[29,20],[18.5,13.5],[13.5,15]]),...[0,1].flatMap(()=>[[44,27],[23,13],[13,14.5]]),...[0,1,2,3,4,5,6,7].map(k=>[14.5-k*.35,14.2-k*.35])],H=B0.H,at_=(x,y,z)=>add(H,[x,y,z])
 const f=b.map(([a,c],i)=>i===4?(()=>{const q=[seg(at_(-6,0,0),at_(8,0,0),41,38),seg(at_(16,0,-12),at_(37,0,-14),24,17),seg(at_(8,19,-10),at_(18,13,-14),21,17),seg(at_(8,-19,-10),at_(18,-13,-14),21,17)];return p=>{let d=1e9;for(const g of q)d=smin(d,g(p),14);return d}})():seg(a,c,...R[i]))
 // the soft belly and chest hang a little below the spine
 const extra=[seg([-90,0,178],[60,0,172],44,46),seg([120,0,176],[150,0,196],44,40)],group=b.map((_,i)=>i<6?0:i<18?1+Math.floor((i-6)/3):5)
 const g=[0,0,0,0,0,0],all=p=>{for(let k=0;k<6;k++)g[k]=1e9;for(let i=0;i<f.length;i++)g[group[i]]=smin(g[group[i]],f[i](p),group[i]?9:24);for(const e of extra)g[0]=smin(g[0],e(p),30);let d=g[0];for(let k=1;k<6;k++)d=smin(d,g[k],k===5?16:22);return d}
 const c=10.5,lo=[-505,-88,-9],n=[Math.ceil(795/c),Math.ceil(176/c)+1,Math.ceil(400/c)],id=(x,y,z)=>(z*n[1]+y)*n[0]+x,F=new Float32Array(n[0]*n[1]*n[2]),V=new Int32Array(F.length).fill(-1),P=[],N=[],I=[]
 const hot=new Uint8Array(40000),hid=(x,y,z)=>((z>>2)*30+(y>>2))*120+(x>>2)
 for(let z=0;z<n[2];z+=4)for(let y=0;y<n[1];y+=4)for(let x=0;x<n[0];x+=4){            // look at blocks of cells first: most are nowhere near the skin
  const m=all([lo[0]+(x+1.5)*c,lo[1]+(y+1.5)*c,lo[2]+(z+1.5)*c]),near=Math.abs(m)<c*2.7+14;if(near)hot[hid(x,y,z)]=1
  for(let k=z;k<Math.min(z+4,n[2]);k++)for(let j=y;j<Math.min(y+4,n[1]);j++)for(let i=x;i<Math.min(x+4,n[0]);i++)F[id(i,j,k)]=near?all([lo[0]+i*c,lo[1]+j*c,lo[2]+k*c]):m
 }
 const E=[[0,1],[2,3],[4,5],[6,7],[0,2],[1,3],[4,6],[5,7],[0,4],[1,5],[2,6],[3,7]],grad=p=>norm([0,1,2].map(k=>{const u=p.slice(),v=p.slice();u[k]+=2;v[k]-=2;return all(u)-all(v)}))
 for(let z=0;z<n[2]-1;z++)for(let y=0;y<n[1]-1;y++)for(let x=0;x<n[0]-1;x++){if(!hot[hid(x,y,z)]&&!hot[hid(x+1,y+1,z+1)])continue;const v=[];let m=0;for(let k=0;k<8;k++){v[k]=F[id(x+(k&1),y+(k>>1&1),z+(k>>2))];if(v[k]<0)m|=1<<k}if(!m||m===255)continue
  const s=[0,0,0];let q=0;for(const [a,e] of E)if((v[a]<0)!==(v[e]<0)){const t=v[a]/(v[a]-v[e]);for(let r=0;r<3;r++)s[r]+=(a>>r&1)+((e>>r&1)-(a>>r&1))*t;q++}
  const p=[lo[0]+(x+s[0]/q)*c,lo[1]+(y+s[1]/q)*c,lo[2]+(z+s[2]/q)*c];V[id(x,y,z)]=P.length/3;P.push(...p);N.push(...grad(p))}
 const quad=(a,e,d,g,flip)=>{if(a<0||e<0||d<0||g<0)return;flip?I.push(a,e,d,a,d,g):I.push(a,d,e,a,g,d)}
 for(let z=1;z<n[2]-1;z++)for(let y=1;y<n[1]-1;y++)for(let x=1;x<n[0]-1;x++){if(!hot[hid(x,y,z)]&&!hot[hid(x+1,y+1,z+1)])continue;const a=F[id(x,y,z)]<0
  if(a!==F[id(x+1,y,z)]<0)quad(V[id(x,y-1,z-1)],V[id(x,y,z-1)],V[id(x,y,z)],V[id(x,y-1,z)],a);if(a!==F[id(x,y+1,z)]<0)quad(V[id(x-1,y,z-1)],V[id(x-1,y,z)],V[id(x,y,z)],V[id(x,y,z-1)],a);if(a!==F[id(x,y,z+1)]<0)quad(V[id(x-1,y-1,z)],V[id(x,y-1,z)],V[id(x,y,z)],V[id(x-1,y,z)],a)}
 // the coat: white patches, then stripes. Triangles are cut along the edge of each patch, so that the edges run smoothly.
 const near=(p,list)=>Math.min(...list.map(i=>f[i](p))),vert=k=>[[P[3*k],P[3*k+1],P[3*k+2]],[N[3*k],N[3*k+1],N[3*k+2]]]
 const where_=p=>p[0]<-205?'tail':p[0]>188&&p[2]>228?'head':Math.min(near(p,[6,7,8,9,10,11]),near(p,[12,13,14,15,16,17]))<near(p,[0,1,2,3,4,5])?'leg':'body'
 const white=k=>{const [[x,y,z],m]=vert(k),w=where_([x,y,z]);return w==='tail'?-9:w==='head'?Math.max(Math.min(x-248,H[2]-3-z,24-Math.abs(y)),Math.min(x-262,9-Math.abs(y),H[2]+22-z)):Math.max(36-z,w==='body'?(-.45-m[2])*30:-9,Math.min(x-150,(m[0]-.3)*50,238-z,z-120))}
 const stripe=k=>{const [[x,y,z]]=vert(k),w=where_([x,y,z]),a=Math.abs(y);return w==='tail'?Math.max(-440-x,(Math.sin(x*.135)-.4)*7):w==='head'?Math.max(Math.min((Math.sin(y*.34+1.57)-.6)*8,z-H[2]-18,254-x),Math.min((Math.sin(z*.34-x*.03)-.5)*8,a-27,H[2]+8-z)):w==='leg'?Math.min((Math.sin(z*.17)-.5)*6,152-z,z-52):Math.min(z-148,Math.max(8-a,(Math.sin(x*.128+a*.018+.35*Math.sin(z*.07))-.55)*8))}
 const cut=(tris,field)=>{
  const yes=[],no=[],val={},mid={},at_v=k=>val[k]??(val[k]=field(k)||1e-6),m_=(i,j)=>{const key=i<j?i+'_'+j:j+'_'+i;if(mid[key]===undefined){const a=at_v(i),e=at_v(j),t=clamp(a/(a-e),.04,.96);for(let r=0;r<3;r++){P.push(P[3*i+r]+(P[3*j+r]-P[3*i+r])*t);N.push(N[3*i+r]+(N[3*j+r]-N[3*i+r])*t)}mid[key]=P.length/3-1}return mid[key]}
  for(let t=0;t<tris.length;t+=3){const v=[tris[t],tris[t+1],tris[t+2]],q=v.map(k=>at_v(k)>0),n=q.filter(Boolean).length;if(n===3){yes.push(...v);continue}if(!n){no.push(...v);continue}
   const o=q.findIndex(e=>e===(n===1)),a=v[o],e=v[(o+1)%3],g=v[(o+2)%3],x=m_(a,e),y=m_(a,g);(n===1?yes:no).push(a,x,y);(n===1?no:yes).push(x,e,g,x,g,y)}
  return [yes,no]}
 const [whites,rest]=cut(I,white),[dark,plain]=cut(rest,stripe),parts=[plain,dark,whites]
 // which bones move each point: the three nearest, the nearer the more
 const nv=P.length/3,W=new Float32Array(nv*3),J=new Uint8Array(nv*3),inv=b.map(q=>frameB(q))
 for(let v=0;v<nv;v++){const p=[P[3*v],P[3*v+1],P[3*v+2]],d=f.map((g,i)=>[Math.max(0,g(p))+(i>=6&&i<18&&(i-6)%6<3!==p[1]>0?60:0),i]).sort((x,y)=>x[0]-y[0]).slice(0,3),w=d.map(q=>1/Math.pow(4+q[0],2.6)),s=w[0]+w[1]+w[2];for(let k=0;k<3;k++){J[3*v+k]=d[k][1];W[3*v+k]=w[k]/s}}
 // every point once more, as seen from each of its bones
 const Q=new Float32Array(nv*9),U=new Float32Array(nv*9);for(let v=0;v<nv;v++)for(let k=0;k<3;k++){const m=inv[J[3*v+k]],q=back(m,[P[3*v],P[3*v+1],P[3*v+2]]),u=[0,1,2].map(r=>m[r*4]*N[3*v]+m[r*4+1]*N[3*v+1]+m[r*4+2]*N[3*v+2]);for(let r=0;r<3;r++){Q[9*v+3*k+r]=q[r];U[9*v+3*k+r]=u[r]}}
 const uv=[];for(let v=0;v<nv;v++){const q=J[3*v]===4?[Q[9*v],Q[9*v+1],Q[9*v+2]+4]:[P[3*v],P[3*v+1],P[3*v+2]-150],R=hyp(q[1],q[2]);uv.push((q[0]-R*.8)/3.4,Math.atan2(Math.abs(q[1]),q[2])*58)}      // the coat's pattern runs from the nose backwards and moves with the skin
 return {nv,W,J,Q,U,parts,uv,p:new Float32Array(nv*3),n:new Float32Array(nv*3)}
})()
/** Moves the skin to a pose. */
function flex(S){
 const M=bonesOf(S).map(frameB),{nv,W,J,Q,U,p,n}=skin
 for(let v=0;v<nv;v++){let x=0,y=0,z=0,a=0,b=0,c=0;for(let k=0;k<3;k++){const w=W[3*v+k],m=M[J[3*v+k]],o=9*v+3*k,q0=Q[o],q1=Q[o+1],q2=Q[o+2],u0=U[o],u1=U[o+1],u2=U[o+2]
   x+=w*(m[0]*q0+m[4]*q1+m[8]*q2+m[12]);y+=w*(m[1]*q0+m[5]*q1+m[9]*q2+m[13]);z+=w*(m[2]*q0+m[6]*q1+m[10]*q2+m[14]);a+=w*(m[0]*u0+m[4]*u1+m[8]*u2);b+=w*(m[1]*u0+m[5]*u1+m[9]*u2);c+=w*(m[2]*u0+m[6]*u1+m[10]*u2)}
  const o=3*v,l=hyp(a,b,c)||1;p[o]=x;p[o+1]=y;p[o+2]=z;n[o]=a/l;n[o+1]=b/l;n[o+2]=c/l}
 return M
}

// ---- how it holds itself. Heights of hips and shoulders, how far forward they are, where the feet rest, the head, the tail.
const POSES={
 stand:{hip:205,cz:200,px:-150,cx:125,hx:102,hz:74,ff:[128,38],hf:[-142,40],heel:68,tail:34,curl:4,wag:5,lie:0},
 walk:{hip:203,cz:198,px:-150,cx:125,hx:108,hz:58,ff:[128,36],hf:[-142,38],heel:66,tail:40,curl:5,wag:7,lie:0},
 sit:{hip:88,cz:212,px:-98,cx:58,hx:58,hz:98,ff:[86,33],hf:[-14,64],heel:9,tail:-9,curl:0,wag:3,round:24,lie:0},
 stalk:{hip:142,cz:112,px:-150,cx:128,hx:112,hz:26,ff:[142,44],hf:[-112,52],heel:40,tail:-14,curl:1,wag:6,lie:0},
 ready:{hip:134,cz:96,px:-142,cx:122,hx:112,hz:22,ff:[140,46],hf:[-84,54],heel:22,tail:-13,curl:2,wag:16,lie:0},
 hold:{hip:156,cz:92,px:-140,cx:118,hx:92,hz:-22,ff:[205,26],hf:[-108,56],heel:34,tail:28,curl:5,wag:22,lie:0},
 lie:{hip:74,cz:84,px:-118,cx:86,hx:74,hz:72,ff:[142,36],hf:[-52,64],heel:6,tail:-9,curl:0,wag:3,round:22,lie:1},
 sleep:{hip:68,cz:68,px:-108,cx:78,hx:66,hz:-18,ff:[112,30],hf:[-40,58],heel:6,tail:-9,curl:0,wag:0,round:30,lie:1},
 eat:{hip:176,cz:110,px:-146,cx:120,hx:96,hz:-44,ff:[134,42],hf:[-120,48],heel:46,tail:8,curl:3,wag:5,lie:0},
}
const cat={p:[1500,-1400],a:0,v:0,z:0,pose:'sit',now:{...POSES.sit,round:0},feet:[],phase:0,bend:0,look:null,head:[0,0],tailT:0,ears:0,eyes:1,pupil:.3,air:null,reach:null,sway:0}
const FEET=[[0,1],[0,-1],[1,1],[1,-1]]
const restOf=i=>{const [h,s]=FEET[i],r=h?cat.now.hf:cat.now.ff,c=cs(cat.a);return [cat.p[0]+c[0]*r[0]-c[1]*r[1]*s,cat.p[1]+c[1]*r[0]+c[0]*r[1]*s]}
function settle(){cat.now={round:0,...POSES[cat.pose]};cat.now.ff=cat.now.ff.slice();cat.now.hf=cat.now.hf.slice();cat.feet=[0,1,2,3].map(i=>({p:[...restOf(i),0],s:null}))}
function posture(dt){
 const T=POSES[cat.pose],N=cat.now,rate=cat.pose==='hold'||cat.air?16:cat.pose==='ready'||cat.pose==='stalk'?6:4.2
 for(const k of Object.keys(T))N[k]=Array.isArray(T[k])?T[k].map((v,j)=>soft(N[k][j],v,rate,dt)):soft(N[k]??0,T[k],rate,dt);if(T.round===undefined)N.round=soft(N.round,0,4,dt)
 cat.tailT+=dt
 // feet: in turn while it walks, one at a time while it only shifts
 if(!cat.air){
  const v=Math.abs(cat.v),fast=v>560,T0=fast?.34:clamp(210/Math.max(v,60),.42,1.5),duty=fast?.48:.64,off=fast?[0,.5,.5,0]:[.25,.75,0,.5]
  if(v>25)cat.phase=(cat.phase+dt/T0)%1
  const busy=cat.feet.some(f=>f.s)
  cat.feet.forEach((f,i)=>{
   if(cat.reach&&cat.reach[i]){f.p=f.p.map((c,k)=>soft(c,cat.reach[i][k],22,dt));f.s=null;return}
   const r=restOf(i),d=hyp(f.p[0]-r[0],f.p[1]-r[1])
   if(f.s){f.s.t+=dt;const u=Math.min(1,f.s.t/f.s.T),e=u*u*(3-2*u),lead=v*T0*duty*.5,c=cs(cat.a),to=[r[0]+c[0]*lead*Math.sign(cat.v||1),r[1]+c[1]*lead*Math.sign(cat.v||1)];f.p=[f.s.a[0]+(to[0]-f.s.a[0])*e,f.s.a[1]+(to[1]-f.s.a[1])*e,Math.sin(Math.PI*u)*(f.s.h)];if(u>=1){f.p[2]=0;f.s=null}return}
   f.p[2]=soft(f.p[2],0,20,dt)
   if(v>25){const u=(cat.phase+off[i])%1;if(u>duty||d>230)f.s={a:f.p.slice(),t:0,T:Math.max(.09,(1-duty)*T0),h:cat.pose==='stalk'?16:fast?44:30}}
   else if(d>20&&!busy&&!cat.feet.some(q=>q.s))f.s={a:f.p.slice(),t:0,T:.16,h:18}
  })
 }
}
/** The pose now, for the skin. */
function poseNow(){
 const N=cat.now,c=cs(cat.a),L=(x,y,z)=>[cat.p[0]+c[0]*x-c[1]*y,cat.p[1]+c[1]*x+c[0]*y,z+cat.z],bob=cat.air?0:Math.sin(cat.phase*4*Math.PI)*Math.min(5,Math.abs(cat.v)*.012),breath=Math.sin(cat.tailT*1.7)*1.1
 const fc=[...cs(cat.a+cat.bend),0],fp=[...cs(cat.a-cat.bend),0],t=cat.air?cat.air.tilt:0
 const P=L(N.px,cat.sway,N.hip+bob-t*.9),C=L(N.cx,cat.bend*.8+cat.sway*.2,N.cz-bob*.7+breath+t*.9),M=mix(P,C,.5);M[2]+=N.lie?6:clamp((250-(N.hip+N.cz)/2)*.03,0,12);M[0]+=c[1]*cat.bend*.9;M[1]-=c[0]*cat.bend*.9
 const [hy,hp]=cat.head,ha=cs(cat.a+hy*.55),NK=add(C,[ha[0]*N.hx*.5,ha[1]*N.hx*.5,N.hz*.5+4]),H=add(C,[ha[0]*N.hx,ha[1]*N.hx,N.hz]);H[2]=Math.max(H[2],46+cat.z)
 const l=cs(cat.a+hy),e=Math.cos(hp*D),look=[l[0]*e,l[1]*e,Math.sin(hp*D)],up=norm(sub([0,0,1],scl(look,look[2])))
 const tail=[add(P,add(scl(fp,-42),[0,0,9]))];let ya=cat.a-cat.bend+180,el=N.tail;for(let k=0;k<7;k++){ya+=N.round*(k?1:.4)+Math.sin(cat.tailT*(4+N.wag*.25)-k*.75)*N.wag*(.3+k*.17);el+=N.curl;const w=cs(ya),q=[w[0]*40*Math.cos(el*D),w[1]*40*Math.cos(el*D),40*Math.sin(el*D)],p=add(tail[k],q);if(p[2]<13+cat.z){p[2]=13+cat.z}tail.push(p)}
 return {P,M,C,N:NK,H,fwdC:fc,fwdP:fp,look,up,feet:cat.feet.map(f=>[f.p[0],f.p[1],f.p[2]+9]),heel:[0,0,1,1].map((h,i)=>h?(cat.air?55:N.heel+Math.min(20,cat.feet[i].p[2]*.5)):0),tail}
}

const COATS=[['#d08a4a','#a35c26','#f3ece0'],['#8f8d88','#55534f','#ecebe6'],['#6b5a4a','#3b3029','#e6dccd'],['#3c3b3d','#29282a','#f1efea']]
const blob=(c,rad,n=14)=>cushion(c,rad,1,1,n)
const coat=k=>COATS[state.coat||0][k]
function earMesh(w,h,t,fwd){                                 // a pointed shell, open towards the front
 const P=[],I=[],n=10,m=7;for(let k=0;k<=m;k++){const u=k/m,a=w*Math.pow(1-u,.72)+.4,b=t*Math.pow(1-u,.6)+.3;for(let j=0;j<n;j++){const q=j/n*2*Math.PI,x=Math.cos(q)*b,y=Math.sin(q)*a;P.push(x*(x>0?.35:1)+fwd-u*u*5,y-u*2,u*h)}}
 for(let k=0;k<m;k++)for(let j=0;j<n;j++){const a=k*n+j,b=k*n+(j+1)%n;I.push(a,b,a+n,b,b+n,a+n)}return {p:P,n:P3.normals(P,I),i:I}
}
function lidMesh(r){const P=[],N=[],I=[],n=26,m=10;for(let k=0;k<=m;k++)for(let j=0;j<=n;j++){const a=k/m*Math.PI/1.85,b=j/n*2*Math.PI,v=[Math.cos(a),Math.sin(a)*Math.cos(b),Math.sin(a)*Math.sin(b)];P.push(v[0]*r,v[1]*r,v[2]*r);N.push(...v)}for(let k=0;k<m;k++)for(let j=0;j<n;j++){const a=k*(n+1)+j;I.push(a,a+n+1,a+1,a+1,a+n+1,a+n+2)}return {p:P,n:N,i:I}}
const hairy=(o,b=.22)=>{if(o.surface)o.surface[0][2]=b;return o}      // short hair: hardly any relief
function catBuild(){
 look.skin=skin.parts.map(i=>hairy(put({p:skin.p,n:skin.n,uv:skin.uv,i},{color:'#ffffff',dynamic:true,mat:'fur',scale:.5})))
 look.head=[]
 const H=(g,o)=>{const m=put(g,o);if(o.mat==='fur')hairy(m,.12);look.head.push(m);return m},hair=(p,d,l,w)=>{const e=norm(d),q=norm(cross(e,[.3,.1,1])),P=[],I=[];for(let k=0;k<=3;k++){const u=k/3,c=add(p,[e[0]*l*u,e[1]*l*u,e[2]*l*u-l*.18*u*u]),r=w*(1-u)+.12;P.push(...sub(c,scl(q,r)),...add(c,scl(q,r)));if(k)I.push(2*k-2,2*k-1,2*k,2*k-1,2*k+1,2*k)}return {p:P,i:I,n:P3.normals(P,I,true)}}
 // nose: broad above, narrow below, with a line down to the mouth; the two soft pads the whiskers grow from
 {const P=[],I=[],n=12,m=6;for(let j=0;j<=m;j++)for(let k=0;k<=n;k++){const v=j/m,u=k/n*2-1,w=6.2*(1-.62*v)*Math.sqrt(Math.max(0,1-Math.pow(Math.abs(u),3)*.6)),x=57.8-2.6*u*u-1.8*Math.pow(2*v-1,2);P.push(x,u*w,-2.6-v*7.6)}for(let j=0;j<m;j++)for(let k=0;k<n;k++){const a=j*(n+1)+k;I.push(a,a+n+1,a+1,a+1,a+n+1,a+n+2)}H({p:P,i:I,n:P3.normals(P,I,true)},{color:'#c4766f',mat:'skin',rough:.32})}
 H(merge([blob([56,3.4,-7.6],[1.4,1.5,1.0],8),blob([56,-3.4,-7.6],[1.4,1.5,1.0],8)]),{color:'#5a2f2c',cast:false});look.pads=[H(merge([blob([48.5,8.2,-13.6],[9.5,9.6,7.6],16),blob([48.5,-8.2,-13.6],[9.5,9.6,7.6],16),blob([45,0,-20.6],[8.5,8.4,5.6],14)]),{color:'#f3ece0',mat:'fur',scale:.3})]
 H(merge([tube([[57,0,-10],[57.6,0,-13.6],[56.6,3.2,-17.2],[52.2,9.4,-18.4],[46.5,14.6,-16.6]],.75,6),tube([[57.6,0,-13.6],[56.6,-3.2,-17.2],[52.2,-9.4,-18.4],[46.5,-14.6,-16.6]],.75,6)]),{color:'#6a4640',cast:false})
 {const d=[],w=[];for(const s of [1,-1]){for(let k=0;k<3;k++)for(let j=0;j<3;j++)d.push(blob([56.2-j*2.6-k*.4,s*(8.5+j*3.1),-10.6-k*2.9],[.8,.8,.7],6));for(let k=0;k<6;k++){const y=k%3,j=k>2?1:0;w.push(tube([[54-j*3,s*(11+j*3),-10.6-y*2.9],[56,s*(34+j*6),-7-y*6.5],[47-j*3,s*(60-y*3),-8-y*12.5],[33-j*4,s*(83-y*5-j*8),-13-y*17]],[.5,.42,.3,.14][0],4))}for(let k=0;k<2;k++)w.push(tube([[36,s*(12+k*4),25],[44,s*(17+k*6),43],[40,s*(24+k*8),58]],.3,4))}H(merge(d),{color:'#7a5f55',cast:false});H(merge(w),{color:'#fbf9f4',cast:false,mat:'gloss',rough:.3})}
 // longer hair on the cheeks
 look.tufts=[H(merge([1,-1].flatMap(s=>[...Array(26)].map((_,k)=>{const a=(k*2.399)%1.9-.75,z=-26+((k*7)%11)*3.1;return hair([6+Math.cos(a)*5-k%3*5,s*(34+(k%4)*1.2),z],[-.75,s*(.62+.1*(k%3)),-.55],15+k%5*2.2,1.7)}))),{color:'#ffffff',mat:'fur',scale:.3})]
 look.ears=[1,-1].map(s=>[s,hairy(put(earMesh(21,47,9,0),{color:'#ffffff',mat:'fur',scale:.5}),.1),put(earMesh(14,36,5,3.6),{color:'#d9a79c',mat:'skin',cast:false}),put(merge([...Array(9)].map((_,k)=>hair([4.6,s*(-11+k*1.5),3+k*1.4],[.55,s*(.55-.02*k),.95],19+k%3*4,1.1))),{color:'#f6efe2',mat:'fur',scale:.3,cast:false})])
 look.eyes=[1,-1].map(s=>[s,put(blob([0,0,0],[12,12,12],26),{color:'#c9b23f',mat:'glass',rough:.12,cast:false}),put(blob([0,0,0],[1,1,1],16),{color:'#0d0d0c',mat:'glass',cast:false}),hairy(put(lidMesh(13.2),{color:'#ffffff',mat:'fur',scale:.5,cast:false}),.1),put(merge([blob([-.4,0,0],[1.3,1.5,1.5],10),blob([-1.6,4.6,-7],[.8,.8,.8],8)]),{color:'#ffffff',mat:'glass',emit:.5,cast:false}),put(P3.ring([5.6,0,0],10.9,1.35,[1,0,0],28),{color:'#33261f',mat:'gloss',rough:.4,cast:false})])
}
const paint=(m,c)=>{if(m.paint&&live)m.paint(c);m.color=c}
const spinY=a=>{const c=Math.cos(a*D),s=Math.sin(a*D);return [c,0,-s,0,0,1,0,0,s,0,c,0,0,0,0,1]},spinX=a=>{const c=Math.cos(a*D),s=Math.sin(a*D);return [1,0,0,0,0,c,s,0,0,-s,c,0,0,0,0,1]},size=(x,y,z)=>[x,0,0,0,0,y,0,0,0,0,z,0,0,0,0,1]
function catShow(){
 const M=flex(poseNow())[4];for(const m of look.skin)refresh(m.mesh,skin.partsMesh||{p:skin.p,n:skin.n})
 for(const m of look.head)m.model=M
 for(const [s,a,b,q] of look.ears){const back_=clamp(cat.ears,0,1.1),T=mul(M,mul(move(-3-back_*7,s*23,27-back_*3),mul(mul(turnZ(s*(18+back_*95)),spinX(-s*(20+back_*8))),spinY(back_*-46))));a.model=T;b.model=T;q.model=T}
 const shut=1-clamp(cat.eyes,0,1)
 for(const [s,e,p,l,g,r] of look.eyes){const T=mul(M,mul(move(29.9,s*17,6),mul(turnZ(s*21),spinY(-6))));e.model=T;r.model=T;p.model=mul(T,mul(move(7.6,0,0),size(4.9,1.3+cat.pupil*6.2,8.4)));g.model=mul(T,move(11.4,-2.9,4));g.visible=shut<.3;l.model=mul(T,spinY(-104+shut*96))}
}
// ================= the room =================
const AREA=[-1350,-1800,1350,0],WASHER=[720,-600,1320,-20],BASKET=[-1330,-420,-930,-30],BED=[1010,-1390],HOMEP=[-1080,-1530,60]
const tray={c:[0,-250],a:0,h:[275,195],z:150,low:78,exit:0}           // the litter box. exit: which side is low, as an angle in its own frame
const mat={on:true,c:[0,-700],a:0,h:[300,200],z:9},stool={c:[-500,-1100],a:0,half:145,r:13}
const stoolLegs=()=>[[-1,-1],[1,-1],[1,1],[-1,1]].map(([u,v])=>[...toWorld([...stool.c,stool.a],[u*stool.half,v*stool.half]),stool.r])
const inRect=(o,x,y,m=0)=>{const q=toBody([...o.c,o.a],[x,y]);return Math.abs(q[0])<o.h[0]+m&&Math.abs(q[1])<o.h[1]+m}
const exitDir=()=>cs(tray.a+tray.exit),exitPt=d=>{const e=exitDir(),r=(tray.exit%180?tray.h[1]:tray.h[0])+d;return [tray.c[0]+e[0]*r,tray.c[1]+e[1]*r]}
const PAN={x0:3,x1:132,y:46},PAN_HULL=[[132,-46],[132,-15],[132,15],[132,46]],BX=176,BW2=125,BROOM_HULL=[[-184,-126],[-184,-80],[-184,-40],[-184,0],[-184,40],[-184,80],[-184,126],[-168,126],[-168,-126]]
const nav=makeNav({area:AREA,people:()=>[],still:()=>[WASHER,BASKET,tray,...(mat.on?[mat]:[]),...stoolLegs(),[...BED,215]],carried:()=>[...PAN_HULL,...BROOM_HULL]})
const posts=()=>stoolLegs()

// ================= the grains =================
// Where each grain is: AIR flying or sliding, REST on the floor or on other grains, JOINT down in a tile joint, MATTED held by the mat, FOOT stuck to a foot,
// PANNED in the scoop (in the robot's frame), UNDER pinned below the sitting robot, BOXED back in the box.
const AIR=1,REST=2,JOINT=3,MATTED=4,FOOT=5,PANNED=6,UNDER=7,BOXED=0,NMAX=6000
const g={n:0,x:new Float32Array(NMAX),y:new Float32Array(NMAX),z:new Float32Array(NMAX),vx:new Float32Array(NMAX),vy:new Float32Array(NMAX),vz:new Float32Array(NMAX),d:new Float32Array(NMAX),v:new Float32Array(NMAX),s:new Uint8Array(NMAX),leak:new Float32Array(NMAX),who:new Uint8Array(NMAX),dirty:new Uint8Array(NMAX),next:new Int32Array(NMAX)}
const RHO=.0018,PACK=.58,GRAM=k=>g.v[k]*RHO                 // a clay grain: 1.8 g per cm3; heaped grains fill 58% of the space: assumed
let drawDirty=true;const touch=k=>{g.dirty[k]=1;drawDirty=true}
const C4=4,GX0=-1402,GY0=-1802,NI=688,NJ=451,NC=NI*NJ,TILE_=300
const head_=new Int32Array(NC).fill(-1),hgt=new Float32Array(NC),solid=new Uint8Array(NC),seatMask=new Uint8Array(NC),jointN=new Uint8Array(NC),isJoint=new Uint8Array(NC),brushAt=new Int32Array(NC),jointOf_=new Map()
for(let i=0;i<NI;i++)for(let j=0;j<NJ;j++)if((i*C4+2)%TILE_===2&&i%75===0||(j-75)%75===0)isJoint[j*NI+i]=1
const cellOf=(x,y)=>{const i=Math.floor((x-GX0)/C4),j=Math.floor((y-GY0)/C4);return i<1||j<1||i>=NI-1||j>=NJ-1?-1:j*NI+i}
const active=[],queued=new Uint8Array(NC),wakeCell=c=>{if(!queued[c]){queued[c]=1;active.push(c)}}
const tall=k=>g.v[k]/PACK/(C4*C4)
function restack(c){let z=0;const l=[];for(let k=head_[c];k>=0;k=g.next[k])l.push(k);for(let q=l.length-1;q>=0;q--){const k=l[q],h=tall(k),nz=z+Math.min(g.d[k],h+1)/2;if(Math.abs(g.z[k]-nz)>.05){g.z[k]=nz;touch(k)}z+=h}hgt[c]=z}
/** Lay a grain down in the cell it is in. False if something solid is there. */
function lay(k,x,y,slide){
 x=Math.fround(x);y=Math.fround(y);const c=cellOf(x,y);if(c<0||solid[c]||seatMask[c]===1)return false
 g.x[k]=x;g.y[k]=y
 if(isJoint[c]&&!seatMask[c]&&g.d[k]<2.3&&jointN[c]<2&&rnd()<(slide?.055:.5)){g.s[k]=JOINT;jointN[c]++;g.z[k]=-1.1;let l=jointOf_.get(c);if(!l)jointOf_.set(c,l=[]);l.push(k);touch(k);return true}
 g.s[k]=REST;g.next[k]=head_[c];head_[c]=k;const h=tall(k);g.z[k]=hgt[c]+Math.min(g.d[k],h+1)/2;hgt[c]+=h;wakeCell(c);touch(k);return true
}
function lift_(k){const c=cellOf(g.x[k],g.y[k]);let p=-1,q=head_[c];while(q>=0&&q!==k){p=q;q=g.next[q]}if(q<0)return;if(p<0)head_[c]=g.next[k];else g.next[p]=g.next[k];hgt[c]=Math.max(0,hgt[c]-tall(k));if(p>=0)restack(c);for(const n of [c+1,c-1,c+NI,c-NI])if(head_[n]>=0)wakeCell(n)}
const NB=[1,-1,NI,-NI]
/** A heap is as steep as it can be: where a grain sits too high above the cell next to it, it rolls down. */
function slump(){
 const l=active.splice(0);for(const c of l)queued[c]=0
 for(const c of l){
  for(let n=0;n<2;n++){
   const k=head_[c];if(k<0||g.next[k]<0)break
   const base=hgt[c]-tall(k);let low=base-1.7,to=-1;const r=Math.floor(rnd()*4);for(let q=0;q<4;q++){const m=c+NB[(q+r)&3];if(solid[m]||seatMask[m]===1||brushAt[m]===tickNo)continue;if(hgt[m]<low){low=hgt[m];to=m}}
   if(to<0)break
   lift_(k);const i=to%NI,j=(to-i)/NI;if(!lay(k,GX0+(i+.15+.7*rnd())*C4,GY0+(j+.15+.7*rnd())*C4,true)){lay(k,g.x[k],g.y[k],true);break}wakeCell(c)
  }
 }
}
let tickNo=1
const flying=[]
const spare=[]                                            // places in the lists that grains fallen back into the box have left
function spawn(x,y,z,vx,vy,vz){if(!spare.length&&g.n>=NMAX)return -1;const k=spare.length?spare.pop():g.n++,d=clamp(1.55+bell()*.42+(chance(.25)?.7*rnd():0),.8,3.6);g.d[k]=d;g.v[k]=Math.PI/6*d*d*d;g.x[k]=x;g.y[k]=y;g.z[k]=z;g.vx[k]=vx;g.vy[k]=vy;g.vz[k]=vz;g.s[k]=AIR;g.leak[k]=0;flying.push(k);touch(k);return k}
const wallTop=(x,y)=>{                                       // height of what stands at a place: the rim of the box is lower on its open side
 const i=Math.floor((x-GX0)/C4),j=Math.floor((y-GY0)/C4);if(i<1||j<1||i>=NI-1||j>=NJ-1)return 900
 const o=solid[j*NI+i];if(o===0||o===3)return 0;if(o===1)return 900
 const q=toBody([...tray.c,tray.a],[x,y]),e=cs(tray.exit),u=q[0]*e[0]+q[1]*e[1],r=tray.exit%180?tray.h[1]:tray.h[0],w=tray.exit%180?Math.abs(q[0]):Math.abs(q[1]);if(Math.min(tray.h[0]-Math.abs(q[0]),tray.h[1]-Math.abs(q[1]))>12)return -1
 return u>r-13&&w<120?tray.low:tray.z}
function fly(dt){
 for(let q=flying.length-1;q>=0;q--){
  const k=flying[q];let x=g.x[k]+g.vx[k]*dt,y=g.y[k]+g.vy[k]*dt,done=false
  const t=wallTop(x,y)
  if(t>0&&g.z[k]<t){const u=wallTop(x,g.y[k]),w=wallTop(g.x[k],y),bx=u>0&&g.z[k]<u,by=w>0&&g.z[k]<w;if(bx||!by)g.vx[k]*=-.3;if(by||!bx)g.vy[k]*=-.3;x=g.x[k];y=g.y[k]}
  g.x[k]=x;g.y[k]=y
  if(g.z[k]>0||g.vz[k]>0){g.vz[k]-=9810*dt;g.z[k]+=g.vz[k]*dt}
  if(t<0){if(g.z[k]<45){g.s[k]=BOXED;done=true}}
  else if(g.z[k]<=0||g.vz[k]===0){
   const onMat=mat.on&&solid[cellOf(x,y)]===3;if(onMat&&(g.vz[k]===0||chance(.3))){g.s[k]=MATTED;g.z[k]=mat.z-2+rnd()*2;done=true}
   else{
    if(g.vz[k]<-260){g.vz[k]*=-(.18+.22*rnd());const f=.55+.25*rnd(),e=hyp(g.vx[k],g.vy[k])*.22;g.vx[k]=g.vx[k]*f+bell()*e;g.vy[k]=g.vy[k]*f+bell()*e;g.z[k]=.01}
    else{g.vz[k]=0;g.z[k]=0;const s=hyp(g.vx[k],g.vy[k]),n=Math.max(0,s-3400*dt);if(n<12){done=lay(k,x,y,false);if(!done){g.s[k]=BOXED;done=true}}else{g.vx[k]*=n/s;g.vy[k]*=n/s}}
   }
  }
  touch(k);if(done){if(g.s[k]===BOXED)spare.push(k);flying[q]=flying[flying.length-1];flying.pop()}
 }
}
// ---- pushing. A brush is a strip of bristles: x, y its middle, a the way it faces, W half its length, T half its thickness.
const hist=[]
function push_(b,dt){
 const c=Math.cos(b.a*D),s=Math.sin(b.a*D),vn=b.vx*c+b.vy*s,vt=-b.vx*s+b.vy*c,sp=hyp(b.vx,b.vy),ds=sp*dt;let load=0
 const cells=[];for(let t=-b.W;t<=b.W;t+=2.8)for(let n=-b.T;n<=b.T;n+=2.8){const k=cellOf(b.x+c*n-s*t,b.y+s*n+c*t);if(k>=0&&brushAt[k]!==tickNo){brushAt[k]=tickNo;cells.push(k)}}
 for(const k0 of cells){
  if(jointN[k0]&&ds>0){const l=jointOf_.get(k0);if(l)for(let q=l.length-1;q>=0;q--)if(rnd()<ds*b.dig){const k=l[q];l.splice(q,1);jointN[k0]--;move_(k,b,c,s,vn,vt,dt)}}
  for(let k=head_[k0];k>=0;){
   const nx=g.next[k],dx=g.x[k]-b.x,dy=g.y[k]-b.y,n=c*dx+s*dy,t=-s*dx+c*dy
   if(Math.abs(n)<b.T&&Math.abs(t)<b.W){
    if(g.leak[k]>0)g.leak[k]-=ds
    else if(ds>0&&rnd()<ds*b.slip*(g.d[k]<1.5?2.2:.5)){g.leak[k]=b.T*2.6}                   // a small grain finds a way between the bristles
    else{lift_(k);if(!move_(k,b,c,s,vn,vt,dt,n,t))lay(k,g.x[k],g.y[k],true);load++}
   }
   k=nx
  }
 }
 return load
}
function move_(k,b,c,s,vn,vt,dt,n=0,t=null){
 if(t===null){const dx=g.x[k]-b.x,dy=g.y[k]-b.y;t=-s*dx+c*dy}
 const side=Math.abs(vn)>8?Math.sign(vn):n<0?-1:1
 for(let q=0;q<5;q++){const m=side*(b.T+.4+rnd()*(q?6:2.6)),u=t+vt*dt*.6+(rnd()-.5)*(2.2+q*4);if(lay(k,b.x+c*m-s*u,b.y+s*m+c*u,true))return true}
 return false
}
const inScoop=(x,y)=>{const u=toBody(seated.p,[x,y]);return u[0]>PAN.x0&&u[0]<PAN.x1&&Math.abs(u[1])<PAN.y}
const count={floor:0,joint:0,mat:0,pan:0,feet:0,box:0,gone:0,behind:0,edge:0,grams:0}
function tally(){let r=0,j=0,m=0,p=0,f=0,w=0,b=0;for(let k=0;k<g.n;k++)switch(g.s[k]){case REST:case UNDER:case AIR:if(seated.on&&g.s[k]===REST&&inScoop(g.x[k],g.y[k])){p++;w+=GRAM(k)}else{r++;if(g.y[k]>tray.c[1]&&inRect(tray,g.x[k],g.y[k],70))b++}break;case JOINT:j++;break;case MATTED:m++;break;case PANNED:p++;w+=GRAM(k);break;case FOOT:f++}Object.assign(count,{floor:r,joint:j,mat:m,pan:p,feet:f,behind:b,grams:w})}
// ---- the robot sitting on the floor: its body and the sides of the scoop are walls, the lip and the scoop are floor
const seated={on:false,p:[0,0,0],cells:[]}
function eachCell(p,x0,y0,x1,y1,f){const c=cs(p[2]);let a=[1e9,1e9],b=[-1e9,-1e9];for(const x of [x0,x1])for(const y of [y0,y1]){const w=toWorld(p,[x,y]);for(const k of [0,1]){a[k]=Math.min(a[k],w[k]);b[k]=Math.max(b[k],w[k])}}for(let x=a[0]-C4;x<=b[0]+C4;x+=C4)for(let y=a[1]-C4;y<=b[1]+C4;y+=C4){const k=cellOf(x,y);if(k<0)continue;const i=k%NI,j=(k-i)/NI,w=[GX0+(i+.5)*C4,GY0+(j+.5)*C4],u=toBody(p,w);f(k,u[0],u[1])}}
function seatHere(on){
 if(on){
  seated.on=true;seated.p=bodyPose();const p=seated.p
  eachCell(p,-72,-79,PAN.x1,79,(k,x,y)=>{const inP=x>PAN.x0+1&&x<PAN.x1&&Math.abs(y)<PAN.y-1.5,body=x<70&&x>-70&&Math.abs(y)<77,side=x>=66&&x<PAN.x1-3&&Math.abs(y)<PAN.y+3;if(!seatMask[k]&&(body||side||inP)){seatMask[k]=inP?2:1;seated.cells.push(k)}})
  for(const k of seated.cells)while(head_[k]>=0){const q=head_[k];lift_(q);g.s[q]=UNDER;touch(q)}
  for(let k=0;k<g.n;k++)if(g.s[k]===PANNED){const w=toWorld(p,[g.x[k],g.y[k]]);if(!lay(k,...w,true)){const v=toWorld(p,[clamp(g.x[k],10,PAN.x1-8),clamp(g.y[k],-PAN.y+7,PAN.y-7)]);lay(k,...v,true)}}
 }else{
  for(const k of seated.cells)if(seatMask[k]===2)while(head_[k]>=0){const q=head_[k];lift_(q);const u=toBody(seated.p,[g.x[q],g.y[q]]);g.s[q]=PANNED;g.x[q]=u[0];g.y[q]=u[1];touch(q)}
  for(const k of seated.cells)seatMask[k]=0;seated.cells.length=0;seated.on=false
  for(let k=0;k<g.n;k++)if(g.s[k]===UNDER)lay(k,g.x[k],g.y[k],false)
 }
}
// ---- feet: a few small grains stick to a foot that comes down on them, and fall off some steps later
let onFeet=0;const footUp=[false,false,false,false]
function feet_(){
 for(let i=0;i<4;i++){
  const up=sim.air[i]||sim.arm&&sim.arm.leg===i
  if(!up&&footUp[i]){const f=sim.feet[i];let n=0
   if(onFeet)for(let k=0;k<g.n;k++)if(g.s[k]===FOOT&&g.who[k]===i&&chance(.3)&&onFeet--){if(!lay(k,f[0]+bell()*5,f[1]+bell()*5,false))g.s[k]=BOXED}
   for(let x=-8;x<=8;x+=4)for(let y=-8;y<=8;y+=4){const c=cellOf(f[0]+x,f[1]+y);if(c<0)continue;for(let k=head_[c];k>=0;){const nx=g.next[k];n++;if(g.d[k]<2.2&&chance(.12)){lift_(k);g.s[k]=FOOT;onFeet++;g.who[k]=i;touch(k)}k=nx}}
   if(n)st.trod++}
  footUp[i]=up
 }
}
/** What stands where, on the same 4 mm grid: 1 furniture, 2 the box, 3 the mat. */
function solids(){
 solid.fill(0);const fill=(x0,y0,x1,y1,f,v)=>{const i0=Math.max(0,Math.floor((x0-GX0)/C4)),i1=Math.min(NI-1,Math.ceil((x1-GX0)/C4)),j0=Math.max(0,Math.floor((y0-GY0)/C4)),j1=Math.min(NJ-1,Math.ceil((y1-GY0)/C4));for(let j=j0;j<=j1;j++)for(let i=i0;i<=i1;i++)if(f(GX0+(i+.5)*C4,GY0+(j+.5)*C4))solid[j*NI+i]=v}
 const turned=(o,v)=>{const r=hyp(...o.h);fill(o.c[0]-r,o.c[1]-r,o.c[0]+r,o.c[1]+r,(x,y)=>inRect(o,x,y),v)}
 if(mat.on)turned(mat,3);for(const o of [WASHER,BASKET])fill(...o,()=>true,1);turned(tray,2);fill(BED[0]-200,BED[1]-200,BED[0]+200,BED[1]+200,(x,y)=>hyp(x-BED[0],y-BED[1])<200,1);for(const l of stoolLegs_)fill(l[0]-15,l[1]-15,l[0]+15,l[1]+15,(x,y)=>hyp(x-l[0],y-l[1])<l[2],1);fill(GX0,-3,1500,5,()=>true,1)
}
let stoolLegs_=[]

// ================= the two brushes =================
// The wide broom hangs behind the robot on a loose hinge: it lies on the floor while the body is low and clears it when the body stands up.
const broom={x:0,y:0,a:0,z:9,W:BW2,T:6,vx:0,vy:0,dig:.018,slip:.0007,load:0,was:null},REST_=35
function broomStep(dt){
 const b=bodyPose(),w=toWorld(b,[-BX,0]);broom.vx=broom.was?(w[0]-broom.was[0])/dt:0;broom.vy=broom.was?(w[1]-broom.was[1])/dt:0;broom.was=w;broom.x=w[0];broom.y=w[1];broom.a=b[2];broom.z=Math.max(0,sim.h-REST_)
 broom.load=broom.z<1.5&&hyp(broom.vx,broom.vy)>4?push_(broom,dt):0
}
// The hand brush: the left claw grips its handle; the head sits 5 cm lower. P is the middle of the bristles in the frame of the shin. (The same tool as under the high chair.)
const HIP=[C.HX,C.HY],P_=[78,0,-50],HOLD=10,TURNED=60,BW=34
const tool={cradle:'brush',claw:null},CRADLE=[20,112,-72,HOLD],OPENED=[20,112,-72,30],LIFTED=[20,103,-63,HOLD]
function toolQ(x,y,z,claw=HOLD){
 const dx=x-HIP[0],dy=y-HIP[1];let best=null
 for(const bend of [-1,1]){const q=solve(0,[HIP[0]+dx,HIP[1]+dy,z-sim.h],P_,bend,claw);if(!q||!allowed(0,q))continue;const p=q[1]-q[2];if(p<-90||p>38)continue;if(!best||Math.abs(p+20)<Math.abs(best[1]-best[2]+20))best=q}
 return best
}
const shinNow=i=>mul(P3.robotBase(),frames(i,sim.q[i])[2])
const head={on:false,x:0,y:0,z:99,a:0,W:BW,T:6,vx:0,vy:0,dig:.045,slip:.0006};let headWas=null
function headStep(dt){
 if(!tool.claw){head.on=false;headWas=null;return}
 const m=shinNow(0),p=at(m,P_);head.vx=headWas?(p[0]-headWas[0])/dt:0;head.vy=headWas?(p[1]-headWas[1])/dt:0;headWas=p;head.on=true
 head.x=p[0];head.y=p[1];head.z=p[2];head.a=Math.atan2(m[1],m[0])/D+TURNED;if(head.z<5)push_(head,dt)
}
function pathQ(pts,step=7){const out=[];for(let k=0;k<pts.length-1;k++){const a=pts[k],b=pts[k+1],n=Math.max(1,Math.ceil(hyp(b[0]-a[0],b[1]-a[1],b[2]-a[2])/step));for(let j=k?1:0;j<=n;j++){const p=mix(a,b,j/n),q=toolQ(...p);if(!q)return null;out.push([q,p])}}return out}
function* glide(way,speed){
 let a=sim.arm.q.slice(),pa=null
 for(let k=0;k<way.length;k++){const [q,p]=way[k],v=typeof speed==='function'?speed(k/way.length):speed,T=Math.max(TICK,(pa?hyp(p[0]-pa[0],p[1]-pa[1],p[2]-pa[2]):8)/v,...[0,1,2].map(j=>Math.abs(q[j]-a[j])/480));for(let t=TICK;t<T;t+=TICK){sim.arm={...sim.arm,q:mix(a,q,t/T)};yield}sim.arm={...sim.arm,q:q.slice()};yield;a=q;pa=p}
}
function hover_(p,z){for(let r=0;r<=60;r+=6)for(let a=0;a<360;a+=(r?30:360)){const q=[p[0]+r*Math.cos(a*D),p[1]+r*Math.sin(a*D),z];if(toolQ(...q))return q}return null}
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
function* legBack(){if(!sim.arm)return;yield* via(sim.arm.from);sim.arm=null}
function* fromCradle(){yield* takeArm(0);yield* via(OPENED);yield* P3.arm(CRADLE,120);tool.claw=tool.cradle;tool.cradle=null;yield* P3.arm(LIFTED,120)}
function* toCradle(){yield* via(LIFTED);yield* P3.arm(CRADLE,120);tool.cradle=tool.claw;tool.claw=null;yield* P3.arm(OPENED,120);yield* legBack()}
function* sitDown_(){yield* sitDown();seatHere(true)}
function* getUp(){if(seated.on)seatHere(false);yield* standUp(UP)}

// ================= planning. The map of grains: how many lie in each 20 mm square =================
const BS=20,MX=136,MY=91,bins=new Float32Array(MX*MY),fail=new Float32Array(MX*MY)
let list=[]
function survey(){bins.fill(0);for(let k=0;k<g.n;k++)if(g.s[k]===REST){const i=Math.floor((g.x[k]-GX0)/BS),j=Math.floor((g.y[k]-GY0)/BS);bins[j*MX+i]++}list=[];for(let b=0;b<bins.length;b++)if(bins[b]){const i=b%MX;list.push([GX0+(i+.5)*BS,GY0+((b-i)/MX+.5)*BS,bins[b]/(1+fail[b]),b])}}
// the floor in front of the sitting robot that the brush can reach, in 6 mm squares: worked out once
const ZX=96,ZY=-44,ZN=20,ZM=30,zone=new Uint8Array(ZN*ZM)
{const h=sim.h;sim.h=.3;for(let i=0;i<ZN;i++)for(let j=0;j<ZM;j++)zone[i*ZM+j]=toolQ(ZX+(i+.5)*6,ZY+(j+.5)*6,1)?1:0;sim.h=h}
const inZone=(x,y)=>{const i=Math.floor((x-ZX)/6),j=Math.floor((y-ZY)/6);return i>=0&&j>=0&&i<ZN&&j<ZM&&zone[i*ZM+j]===1}
const END=[107,3]
const flatGap=(x,y)=>{let d=Math.min(-3-y,boxGap(WASHER,x,y),boxGap(BASKET,x,y),rectGap(tray,x,y),hyp(x-BED[0],y-BED[1])-205);if(mat.on)d=Math.min(d,rectGap(mat,x,y)+4);for(const l of stoolLegs_)d=Math.min(d,hyp(x-l[0],y-l[1])-l[2]);return d}
/** Is the way from the shoulder to a point (robot's frame, sitting at p) free, and the head of the brush there too? */
function armFree(p,x,y,m=2){
 const h=toWorld(p,HIP),e=toWorld(p,[x,y]),d=hyp(e[0]-h[0],e[1]-h[1]);for(let r=0;r<d-20;r+=22)if(flatGap(h[0]+(e[0]-h[0])*r/d,h[1]+(e[1]-h[1])*r/d)<17)return false
 const a=(Math.atan2(e[1]-h[1],e[0]-h[0])/D+TURNED+90)*D;for(const t of [-BW,0,BW])if(flatGap(e[0]+Math.cos(a)*t,e[1]+Math.sin(a)*t)<7+m)return false
 return true
}
let sweepWays=null
/** Every sweep the arm can make, solved once: they are the same wherever the robot sits. */
function solveSweeps(){
 if(sweepWays)return;const h=sim.h;sim.h=.3;sweepWays=[]
 for(const x of [206,196,186,176,162,146])for(const y of [120,102,84,66,48,30,12,-6,-22])for(const w of [0,1]){if(w&&y<50)continue;const pts=[[x,y,1],...(w?[[Math.min(x,172),18,1]]:[]),[...END,1]],q=pathQ(pts);if(q)sweepWays.push({pts,w:q})}
 sim.h=h
}
/** The sweep that takes the most along, from a seat at p. all: the grains near it, in the robot's frame [x, y, how many]. */
function sweepsAt(p,all){
 solveSweeps();const ranked=[]
 for(const s of sweepWays){
  let v=0;for(const q of all){let d=1e9;for(let k=0;k<s.pts.length-1;k++){const a=s.pts[k],c=s.pts[k+1],dx=c[0]-a[0],dy=c[1]-a[1],u=((q[0]-a[0])*dx+(q[1]-a[1])*dy)/(dx*dx+dy*dy);if(k===0&&u*hyp(dx,dy)<2)continue;const t=clamp(u,0,1),e=hyp(a[0]+dx*t-q[0],a[1]+dy*t-q[1]);d=Math.min(d,e)}if(d<25)v+=q[2]}
  if(v>=1)ranked.push([v-s.w.length*.06,s])
 }
 ranked.sort((a,b)=>b[0]-a[0]);for(const [v,s] of ranked.slice(0,24)){let ok=true;for(let k=0;k<s.w.length&&ok;k+=2)ok=armFree(p,s.w[k][1][0],s.w[k][1][1]);if(ok)return {v,s}}
 return null
}
const nearSeat=p=>{const o=[];for(const [x,y,n] of list){const q=toBody(p,[x,y]);if(q[0]>PAN.x1-6&&q[0]<232&&q[1]>-74&&q[1]<152)o.push([q[0],q[1],n])}return o}
/** The best place to sit and sweep: many grains within reach, few under the body, not far to walk. */
function* chooseSit(F,least){
 if(!list.length)return null
 const L=list.slice().sort((a,b)=>b[2]-a[2]),T=L.filter((_,k)=>k<24||k%Math.ceil(L.length/50)===0),seats=[];let n=0
 for(const b of T)for(let h=0;h<16;h++)for(const [x,y] of [[150,25],[174,55]]){
  if(++n%30===0)yield
  const a=h*22.5+(rnd()-.5)*10,o=toWorld([0,0,a],[x,y]),p=[b[0]-o[0],b[1]-o[1],a];if(!nav.fits(p,8))continue
  let v=0,u=0;const c=cs(a);for(const m of list){const dx=m[0]-p[0],dy=m[1]-p[1];if(dx*dx+dy*dy>62000)continue;const q0=c[0]*dx+c[1]*dy,q1=-c[1]*dx+c[0]*dy;if(q0>-75&&q0<PAN.x1+2&&Math.abs(q1)<(q0<67?80:PAN.y+2))u+=m[2];else if(inZone(q0,q1))v+=m[2]}
  if(v<least||v<u*1.2)continue;const e=nav.nodeBy(F,p);if(!e)continue;seats.push([(v-u*.8)/(16+e.c/80+Math.min(v,260)*.05),p,v,e])
 }
 seats.sort((a,b)=>b[0]-a[0])
 for(const s of seats.slice(0,24)){yield;const k=sweepsAt(s[1],nearSeat(s[1]));if(k&&k.v>=least*.4)return {p:s[1],e:s[3],v:s[2],k}}
 return null
}
/** Sweeps from the seat until nothing worth a sweep is left within reach. */
function* sweepHere(max=24){
 const p=seated.p;yield* fromCradle();let poor=0,got=0
 for(let n=0;n<max;n++){
  survey();tally();const k=sweepsAt(p,nearSeat(p));if(!k||k.v<(n<2?3:4))break
  const up=k.s.w.map(([,o])=>o).slice().reverse(),out=[];for(let i=0;i<up.length;i+=3){const o=hover_(up[i],27);if(o&&(!out.length||hyp(o[0]-out[out.length-1][0],o[1]-out[out.length-1][1])>9))out.push(o)}
  const w0=pathQ([out[0],...out.slice(1)],14)||out.map(o=>[toolQ(...o),o]);if(n===0)yield* via(w0[0][0]);yield* glide(w0,340)
  yield* via(k.s.w[0][0],240);const was=count.pan
  yield* glide(k.s.w,u=>u<.75?170:170+(u-.75)*300);yield* P3.wait(.08);tally();st.sweeps++;got+=count.pan-was
  if(count.pan-was<Math.min(4,k.v*.12)){for(const m of nearSeat(p)){const w=toWorld(p,m),b=Math.floor((w[1]-GY0)/BS)*MX+Math.floor((w[0]-GX0)/BS);let d=1e9;for(const [,o] of k.s.w)d=Math.min(d,hyp(o[0]-m[0],o[1]-m[1]));if(d<26)fail[b]+=1}if(++poor>3)break}
  const h=hover_([END[0]+4,-4],24);if(h)yield* via(toolQ(...h),260)
 }
 yield* toCradle();return got
}
// ---- the wide broom: straight passes, walking backwards, towards one gathering place
const PUSH=32,OFFS=[-110,-55,0,55,110]
let ends=[]                                               // where the broom put its loads down: those grains are gathered already
const gathered=(x,y)=>ends.some(e=>{const q=toBody(e,[x,y]);return Math.abs(q[0])<42&&Math.abs(q[1])<150})
/** The straight lanes along which the broom can push to a gathering place G: how far back each one can start, and which grains lie in it. */
function* lanes(G){
 const out=[],loose=list.filter(q=>!gathered(q[0],q[1]));for(let h=0;h<PUSH;h++){yield;for(const off of OFFS){
  const a=h*360/PUSH,u=cs(a),E=[G[0]-u[1]*off-u[0]*25,G[1]+u[0]*off-u[1]*25];let S=0
  for(let s=0;s<=1700;s+=50){const b=[E[0]-u[0]*s,E[1]-u[1]*s];if(!nav.fits([b[0]-u[0]*BX,b[1]-u[1]*BX,a+180],1))break;S=s;if(s===0)S=1}
  if(S<200)continue
  const al=[];for(const q of loose){const x=E[0]-q[0],y=E[1]-q[1],d=x*u[0]+y*u[1];if(d>95&&d<S-16&&Math.abs(-x*u[1]+y*u[0])<112)al.push([d,q[2],q[3]])}
  if(al.length)out.push({u,a,E,S,al:al.sort((p,q)=>p[0]-q[0])})}}
 return out
}
/** Where to gather: a clear place to sit at, to which the most grains can be pushed in straight lines. */
function* chooseHeap(F){
 const L=list.length>200?list.filter((_,k)=>k%Math.ceil(list.length/200)===0):list,rough=[];let n=0
 for(let x=AREA[0]+200;x<AREA[2]-150;x+=75)for(let y=AREA[1]+200;y<-150;y+=75){
  if(nav.room(x,y)<150)continue;if(++n%8===0)yield;if(![0,90,180,270].some(a=>nav.fits([x,y,a],3)))continue
  let v=0;for(const [a,b,m] of L){const d=hyp(a-x,b-y);if(d>1500)continue;let ok=true;for(let r=100;r<d-40&&ok;r+=90)ok=nav.room(x+(a-x)*r/d,y+(b-y)*r/d)>95;if(ok)v+=m/(1+d/420)}
  rough.push([v,x,y])}
 rough.sort((a,b)=>b[0]-a[0]);const tops=[];for(const r of rough){if(tops.every(t=>hyp(t[1]-r[1],t[2]-r[2])>150))tops.push(r);if(tops.length>=7)break}
 const all=[];for(const t of tops){const seen=new Map();for(const l of yield* lanes([t[1],t[2]]))for(const [d,m,b] of l.al)seen.set(b,m/(1+d/1500));let v=0;for(const m of seen.values())v+=m;for(const q of list)if(hyp(q[0]-t[1],q[1]-t[2])<120)v+=q[2];all.push([v,t[1],t[2]])}
 all.sort((a,b)=>b[0]-a[0])
 // only a place that a pass can really end at is any use
 for(const [v,x,y] of all){if(v<=7)break;const p=yield* choosePass(F,[x,y]);if(p&&p.sum>=5&&p.v>.15)return [x,y]}
 return all.length&&all[0][0]>7&&(yield* chooseDraw(F))?[all[0][1],all[0][2]]:null
}
/** The next pass with the broom: a line towards the heap that takes many grains along for the time it costs. */
function* choosePass(F,G){
 let best=null
 for(const l of yield* lanes(G)){
  let sum=0,i=0;for(let s=200;s<=l.S;s+=50){while(i<l.al.length&&l.al[i][0]<s-16)sum+=l.al[i++][1];if(sum<5)continue
   if(best&&sum/(7+s/80)<=best.v)continue;const b=[l.E[0]-l.u[0]*s,l.E[1]-l.u[1]*s],p=[b[0]-l.u[0]*BX,b[1]-l.u[1]*BX,wrap(l.a+180)],e=nav.nodeBy(F,p);if(!e)continue
   const v=sum/(7+s/80+e.c/90);if(!best||v>best.v)best={v,sum,s,e,from:p,to:[l.E[0]-l.u[0]*BX,l.E[1]-l.u[1]*BX,p[2]]}}
 }
 return best
}
/** Grains by a wall cannot be pushed: there is no room behind them to walk. So it backs up to the wall, lowers the broom behind them and draws them out, walking forwards. */
function* chooseDraw(F,G){
 const W=list.filter(q=>nav.room(q[0],q[1])<185&&!gathered(q[0],q[1])),T=W.slice().sort((a,b)=>b[2]-a[2]).filter((_,k)=>k<20||k%Math.ceil(W.length/40)===0);let best=null,n=0
 for(const t of T)for(let h=0;h<16;h++)for(const off of [0,60,-60]){
  if(++n%12===0)yield
  const a=h*22.5,u=cs(a),B=[t[0]-u[0]*22-u[1]*off,t[1]-u[1]*22+u[0]*off],at_=s=>[B[0]+u[0]*(s+BX),B[1]+u[1]*(s+BX),a];if(!nav.fits(at_(0),9))continue
  let S=0;for(let s=50;s<=850;s+=50){if(!nav.fits(at_(s),9))break;S=s;if(nav.room(B[0]+u[0]*s,B[1]+u[1]*s)>330)break}
  if(S<150||nav.room(B[0]+u[0]*S,B[1]+u[1]*S)<230)continue
  let sum=0;for(const q of W){const x=q[0]-B[0],y=q[1]-B[1],d=x*u[0]+y*u[1];if(d>8&&d<S&&Math.abs(-x*u[1]+y*u[0])<112)sum+=q[2]}
  if(sum<6)continue;const p=at_(0);p[2]=wrap(a);const e=nav.nodeBy(F,p);if(!e)continue;const v=sum/(16+S/80+e.c/90);if(!best||v>best.v)best={v,sum,s:S,e,from:p,to:[...at_(S).slice(0,2),p[2]]}
 }
 return best
}
/** Walk along a straight line holding the heading, forwards or backwards. */
function* backAlong(a,b,top){
 const L=hyp(b[0]-a[0],b[1]-a[1])||1,u=[(b[0]-a[0])/L,(b[1]-a[1])/L]
 for(let n=0;n<240*60;n++){
  const x=sim.pose[0]-a[0],y=sim.pose[1]-a[1],s=x*u[0]+y*u[1],e=-x*u[1]+y*u[0],left=L-s;if(left<4)break
  const v=Math.min(top,left*2.4+6),w=[u[0]*v+u[1]*clamp(e*2.2,-30,30),u[1]*v-u[0]*clamp(e*2.2,-30,30)],c=cs(sim.pose[2]);sim.order=P3.rein([c[0]*w[0]+c[1]*w[1],-c[1]*w[0]+c[0]*w[1],clamp(wrap(b[2]-sim.pose[2])*2.4,-30,30)]);yield
 }
 sim.order=[0,0,0];while(!P3.still())yield
}

// ================= the job. It looks again before every move, so it can be stopped and started again at any point =================
const say=t=>{st.said=t;const e=$('#task');if(e)e.textContent=t}
const STEPS=['Look where the grains lie and choose a place to gather them','Walk backwards with the wide broom, pass by pass, towards that place','Sit down at the heap: the scoop’s lip lies on the floor','Brush the heap into the scoop with one claw','Go round for the patches the broom could not reach','Say what is left, and where']
const phase=n=>{st.stage=n;if(!live)return;document.querySelectorAll('#steps li').forEach((li,k)=>{li.className=k===n?'now':k<n?'done':''})}
const LIMIT=900,PANMAX=70                                            // grams the scoop may hold: assumed
function* flood(){nav.survey();return yield* nav.flood(sim.pose)}
let heap=null;const ahead=(p,d)=>[p[0]+cs(p[2])[0]*d,p[1]+cs(p[2])[1]*d,p[2]]
function* job(){
 st.busy=true;st.ended=false;let idle=0;fail.fill(0);heap=null;ends=[]
 st.what='Looking';phase(0);say('It looks where the grains lie.');yield* standUp(UP);yield* P3.wait(.6)
 let heaps=0,broomed=false,draws=0,since=0,late=0;const T0=st.time
 for(let round=0;round<160;round++){
  survey();tally();if(count.grams>PANMAX||st.time-T0>LIMIT)break
  const F=yield* flood()
  if(!heap&&!broomed&&heaps<9){ends=[];heap=yield* chooseHeap(F);heaps++;if(!heap)broomed=true}
  if(heap&&!broomed&&since<6){                            // after a few passes it empties the heap into the scoop before it goes on
   let s=yield* choosePass(F,heap),d=draws<15?yield* chooseDraw(F,heap):null
   if(d&&d.v>.28&&(!s||d.v>s.v*.9)){
    phase(1);st.what='Walking';say('These lie close to the wall, with no room behind them to push from. It backs up to the wall.')
    if(!(yield* nav.goTo(d.from))){draws+=2;continue}
    st.what='Drawing out';say('It lowers the broom behind the grains and draws them away from the wall, walking forwards.');yield* standUp(DOWN);yield* backAlong(d.from,d.to,70);yield* standUp(UP);draws++;since++;st.passes++;yield* backAlong(d.to,ahead(d.to,60),70);continue
   }
   if(s&&s.sum>=5&&s.v>.15){
    phase(1);st.what='Walking';say('Walking to the far side of the grains. The broom hangs clear of the floor while the robot stands tall.')
    if(!(yield* nav.goTo(s.from))){if(++idle>6)break;continue}
    st.what='Sweeping backwards';say('It lowers its body until the broom lies on the floor, and pushes the grains backwards to the heap. This way its feet walk where it has already swept.')
    yield* standUp(DOWN);yield* backAlong(s.from,s.to,90);yield* P3.wait(.1);ends.push([broom.x,broom.y,broom.a]);yield* standUp(UP);since++;st.passes++;yield* backAlong(s.to,ahead(s.to,45),70);continue
   }
  }
  // sit down at the heap, or later at any patch that is left
  const least=broomed?6:since>=6?35:9,s=late<8?yield* chooseSit(F,least):null
  if(s){
   if(broomed)late++
   const at_=heap&&!broomed&&hyp(s.p[0]-heap[0],s.p[1]-heap[1])<420;phase(at_?2:broomed?4:3);st.what='Walking';say(at_?'Most of it lies in one heap now. It goes to sit down in front of it.':'Walking to a patch that is left.')
   if(!(yield* nav.goTo(s.p))){if(++idle>8)break;continue}
   st.what='Sitting down';yield* sitDown_();st.sits++;phase(broomed?4:3);st.what='Brushing into the scoop';say(broomed?'A small patch: it brushes what it can reach into the scoop.':'It sits, so the lip of its scoop lies flat on the floor, and brushes the grains in with one claw.')
   const n=yield* sweepHere();yield* getUp();if(n<4){survey();for(const [x,y,,b] of list){const q=toBody(s.p,[x,y]);if(q[0]>90&&q[0]<230&&q[1]>-70&&q[1]<150)fail[b]+=1}}
   continue
  }
  if(heap&&!broomed&&since>=6){since=0;continue}
  since=0
  if(!broomed){heap=null;ends=[];if(heaps>=9)broomed=true;else{const c=yield* chooseHeap(F),t=c&&(yield* choosePass(F,c));let w=t&&t.sum>=6&&t.v>.17;if(!w&&c&&draws<15){const d=yield* chooseDraw(F,c);w=d&&d.v>.28}if(w){heap=c;heaps++}else broomed=true}continue}
  break
 }
 phase(5);st.what='Walking home';say(count.grams>PANMAX?'The scoop is full. Walking back.':st.time-T0>LIMIT?'A quarter of an hour is enough. Walking back.':'Nothing is left that is worth another stop. Walking back.');for(const p of [HOMEP,[-900,-1450,60],[-600,-1500,60]])if(yield* nav.goTo(p))break
 yield* standUp(DOWN);tally();phase(6);st.busy=false;st.ended=true;st.what='Done';report_()
}
const many=(n,w)=>n+' '+w+(n===1?'':'s')
function edges(){let n=0;for(let k=0;k<g.n;k++)if(g.s[k]===REST&&(flatGap(g.x[k],g.y[k])<45||g.y[k]>tray.c[1]&&inRect(tray,g.x[k],g.y[k],70)))n++;count.edge=n}
function report_(){
 edges()
 say('Done in '+clock(st.time)+'. '+count.pan+' grains, about '+count.grams.toFixed(0)+' g, are in the scoop, for you to tip out. Left: '+[count.floor-count.edge+' scattered on the open floor',...(count.edge?[count.edge+' tight against the box, the walls and the furniture, where no brush gets behind them']:[]),count.joint+' down in the tile joints',...(mat.on?[count.mat+' in the mat, which you shake out']:[])].join(', ')+'.')
}
/** Stop: the brush goes back into its cradle and the robot stands on four feet. */
function* recover(){
 sim.order=[0,0,0]
 if(sim.arm){if(tool.claw){yield* via(LIFTED,200);yield* P3.arm(CRADLE,130);tool.cradle=tool.claw;tool.claw=null;yield* P3.arm(OPENED,130)}yield* legBack()}
 while(!P3.still())yield;yield* getUp();sim.leanAim=null
}
function* halt(){st.what='Stopping';yield* recover();st.busy=false;phase(-1);st.what='Stopped';say('Stopped. It has put the brush away and stands on four feet. Press Sweep up to go on from here.')}

// ================= the cat's visit to its box =================
const visit={on:false,s:'',t:0,path:[],k:0,paws:0,side:0}
function turnTo(a,rate,dt){const e=wrap(a-cat.a),s=clamp(e*6,-rate,rate);cat.a=wrap(cat.a+s*dt);cat.bend=soft(cat.bend,clamp(s*.1,-15,15),8,dt);return Math.abs(e)}
const toward=(a,b)=>Math.atan2(b[1]-a[1],b[0]-a[0])/D,far=(a,b)=>hyp(a[0]-b[0],a[1]-b[1])
function catWalk(p,v,dt,near=60){const d=far(cat.p,p);if(d<near)return true;const e=turnTo(toward(cat.p,p),240,dt);cat.v=soft(cat.v,e>50?40:v,5,dt);const c=cs(cat.a);cat.p=[cat.p[0]+c[0]*cat.v*dt,cat.p[1]+c[1]*cat.v*dt];return false}
function hop(b,h,T){cat.air={t:0,T,a:cat.p.slice(),z0:cat.z,z1:0,b,h,tilt:0};cat.v=0}
function hopStep(dt){const a=cat.air;a.t+=dt;const u=Math.min(1,a.t/a.T);cat.p=[a.a[0]+(a.b[0]-a.a[0])*u,a.a[1]+(a.b[1]-a.a[1])*u];cat.z=a.z0+(a.z1-a.z0)*u+a.h*4*u*(1-u);a.tilt=40*Math.cos(Math.PI*u);cat.feet.forEach((f,i)=>{const r=restOf(i);f.p=[r[0],r[1],cat.z+(i>1?-10:0)+20*Math.sin(Math.PI*u)];f.s=null});if(u>=1){cat.air=null;cat.z=a.z1;return true}return false}
const between_=(a,b,r)=>{const q=toBody([...tray.c,tray.a],a),w=toBody([...tray.c,tray.a],b),d=hyp(w[0]-q[0],w[1]-q[1])||1;let t=0;for(let s=0;s<d;s+=20){const x=q[0]+(w[0]-q[0])*s/d,y=q[1]+(w[1]-q[1])*s/d;if(Math.abs(x)<tray.h[0]+r&&Math.abs(y)<tray.h[1]+r)t++}return t}
const kick=(n,dir_,lo,hi)=>{const o=toWorld([...cat.p,cat.a],[-60,0]);for(let k=0;k<n;k++){const a=dir_+bell()*27,v=between(lo,hi)*(.55+.6*rnd()),e=between(38,72)*D,c=cs(a),x=clamp(o[0]+bell()*50,-1300,1300),y=Math.min(-6,o[1]+bell()*40);spawn(x,y,between(48,75),c[0]*v*Math.cos(e),c[1]*v*Math.cos(e),v*Math.sin(e))}}
function visitStep(dt){
 const v=visit;if(!v.on){cat.v=soft(cat.v,0,10,dt);return}
 v.t+=dt;const go=s=>{v.s=s;v.t=0},front=exitPt(235),mid=tray.c
 switch(v.s){
  case 'wait':if(v.t>.3)go('come');break
  case 'come':cat.pose='walk';if(v.k<v.path.length){if(catWalk(v.path[v.k],430,dt,70))v.k++}else{cat.v=soft(cat.v,0,12,dt);if(turnTo(toward(cat.p,mid),240,dt)<8&&v.t>.4){hop(mid,85,.5);cat.air.z1=40;go('in')}}break
  case 'in':cat.pose='stand';if(hopStep(dt)){go('turn');v.want=wrap(tray.a+tray.exit+pick([0,0,180,90,-90])+between(-25,25))}break
  case 'turn':cat.pose='stand';cat.z=40;if(turnTo(v.want,170,dt)<6||v.t>2){go('dig');v.next=.15;v.n=0}break
  case 'dig':{cat.pose='eat';const u=(v.t*3.2)%1,i=Math.floor(v.t*3.2)%2,c=cs(cat.a),lp=x=>[cat.p[0]+c[0]*x-c[1]*(i?-34:34),cat.p[1]+c[1]*x+c[0]*(i?-34:34)];cat.reach=[null,null];cat.reach[i]=[...lp(165-95*u),40+38*Math.sin(Math.PI*u)*(u<.4?1:.2)]
   v.next-=dt;if(v.next<=0){v.next=.31;kick(v.amount*between(.6,1.4)|0,cat.a+180,900,2500)}if(v.t>v.digT){cat.reach=null;go(v.second?'out0':'sit')}}break
  case 'sit':cat.pose='sit';if(v.t>2){v.second=true;v.want=wrap(cat.a+between(100,200));go('turn')}break
  case 'out0':cat.pose='stand';if(turnTo(toward(mid,front),220,dt)<8||v.t>2.4){const e=exitDir(),r=between(235,330)+(mat.on&&chance(.6)?130:0);hop([mid[0]+e[0]*r+bell()*30-e[0]*0,mid[1]+e[1]*r+bell()*30],95,.46);v.burst=false;go('out')}break
  case 'out':cat.pose='stand';{const a=cat.air;if(a&&a.t>.1&&!v.burst){v.burst=true;kick(v.exitN,toward(mid,front),700,2100)}
   if(hopStep(dt)){const c=cat.p;for(let k=0;k<v.exitN*.8;k++){const a=rnd()*360,s=between(150,900),q=cs(a);spawn(c[0]+bell()*45,c[1]+bell()*45,between(8,60),q[0]*s,q[1]*s,between(100,700))}v.k=v.back?0:0;v.paws=26;v.path=v.home;go('home')}}break
  case 'home':cat.pose='walk';if(v.k<v.path.length){if(catWalk(v.path[v.k],v.k?380:520,dt,v.k===v.path.length-1?25:70))v.k++;if(cat.feet.some(f=>f.s&&f.s.t<=dt)&&v.paws>0){v.paws--;const f=pick(cat.feet);for(let k=0;k<Math.round(rnd()*v.paws*.5);k++)spawn(f.p[0]+bell()*12,f.p[1]+bell()*12,between(4,25),bell()*130,bell()*130,0)}}else{cat.v=soft(cat.v,0,12,dt);if(turnTo(-150,160,dt)<6)go('settle')}break
  case 'settle':cat.pose='sit';cat.v=0;if(v.t>1.2&&!flying.length){v.on=false;cat.pose=v.lie}break
 }
}
function catStep(dt){
 visitStep(dt);if(!cat.reach)cat.reach=null;posture(dt)
 const r=toBody([...cat.p,cat.a],sim.pose),w=visit.on?0:clamp(toward([0,0],r),-65,65),still_=cat.pose==='sleep';cat.head=[soft(cat.head[0],still_?0:w,2.4,dt),soft(cat.head[1],still_?-10:visit.s==='dig'&&visit.on?-38:-8,3,dt)];cat.eyes=soft(cat.eyes,still_?0:1,3,dt);cat.pupil=soft(cat.pupil,st.busy?.6:.3,2,dt)
}
/** The cat's way there and back: along the free floor, not through the stool or the robot. */
function catPath(a,b){
 const ok=(p,q)=>{const d=far(p,q),n=Math.ceil(d/30);for(let k=1;k<n;k++){const x=p[0]+(q[0]-p[0])*k/n,y=p[1]+(q[1]-p[1])*k/n;if(Math.min(boxGap(WASHER,x,y),boxGap(BASKET,x,y),rectGap(tray,x,y),-y-60)<110||stoolLegs_.some(l=>hyp(x-l[0],y-l[1])<95)||far([x,y],sim.pose)<330)return false}return true}
 if(ok(a,b))return [b];let best=null;for(let x=-1200;x<=1200;x+=120)for(let y=-1650;y<=-300;y+=120){const m=[x,y],L=far(a,m)+far(m,b);if(best&&L>=best[0])continue;if(ok(a,m)&&ok(m,b))best=[L,m]}
 return best?[best[1],b]:null
}
function startVisit(now){
 const f=exitPt(235),A=catPath(BED,f),B=catPath(exitPt(290),BED);if(!A||!B)return false
 Object.assign(visit,{on:true,s:'wait',t:0,k:0,path:A,home:B,second:false,digT:between(1.6,2.8),amount:between(110,230),exitN:between(420,900)|0,lie:pick(['sleep','lie','sit'])});st.visits++;return true
}
/** Another visit while the robot is about: it gets out of the way first, and waits. */
function* another(again){
 st.busy=true;st.what='Making way';say('The cat wants to go. The robot stops, gets well out of the way, and waits.');yield* recover();for(const p of [HOMEP,[-900,-1450,60],[-600,-1500,60]])if(yield* nav.goTo(p))break
 st.what='Waiting';if(!startVisit())say('The cat has changed its mind.');else{say('The robot keeps still and keeps away while the cat is in its box.');while(visit.on)yield;yield* P3.wait(1)}
 survey();tally();if(again)yield* job();else{st.busy=false;st.what='Waiting';say(started())}
}
const started=()=>'The cat has been: '+(count.floor+count.joint+count.mat).toLocaleString('en-GB')+' grains outside the box'+(mat.on?', '+count.mat+' of them held by the mat':', and no mat to catch any')+'. Press Sweep up.'

// ================= a new start =================
function deal(){
 P3.run(null);if(seated.on){for(const k of seated.cells)seatMask[k]=0;seated.cells.length=0;seated.on=false}
 g.n=0;g.s.fill(0);g.dirty.fill(1);drawDirty=true;onFeet=0;spare.length=0;flying.length=0;active.length=0;queued.fill(0);head_.fill(-1);hgt.fill(0);jointN.fill(0);jointOf_.clear();seatMask.fill(0)
 Object.assign(st,{busy:false,ended:false,time:0,sits:0,passes:0,sweeps:0,trod:0,visits:0,spent:{},forced:0,joints:0,hits:{},log:[],what:'Waiting',coat:Math.floor(rnd()*COATS.length)})
 tool.cradle='brush';tool.claw=null;broom.was=null
 set.gait='Trot';set.rate=GAITS.Trot.rate;set.step=14;set.height=DOWN;set.stance=0;P3.teleport(...HOMEP)
 for(let n=0;n<60;n++){
  tray.a=between(-7,7);tray.exit=-90;const gap=between(28,75);tray.c=[between(-220,15),-(tray.h[1]+gap+12)];if(tray.exit!==-90)tray.c[1]-=between(0,40)
  if(tray.exit===0&&tray.c[0]>-40||tray.exit===180&&tray.c[0]<-60)continue
  mat.on=chance(.7);const skew=between(-7,7);const e=exitPt(between(3,9)+160+230*Math.abs(Math.sin(skew*D))),s=cs(tray.a+tray.exit+90),off=between(-90,90);mat.c=[e[0]+s[0]*off,e[1]+s[1]*off];mat.a=tray.a+tray.exit+90+skew;mat.h=[230,160];if(mat.c[1]>-245)mat.c[1]=-245
  stool.c=[between(-750,650),between(-1500,-900)];stool.a=between(0,90);stoolLegs_=stoolLegs()
  const f=exitPt(235);if(stoolLegs_.some(l=>l[1]>-1020&&Math.abs(l[0]-tray.c[0])>230))continue   // not across the gaps beside the box
  if(mat.on&&stoolLegs_.some(l=>inRect(mat,l[0],l[1],150))||stoolLegs_.some(l=>rectGap(tray,l[0],l[1])<230||hyp(l[0]-HOMEP[0],l[1]-HOMEP[1])<330||hyp(l[0]-BED[0],l[1]-BED[1])<330||hyp(l[0]-f[0],l[1]-f[1])<150))continue
  if(mat.on&&[[1,1],[1,-1],[-1,1],[-1,-1]].some(([u,w])=>{const q=toWorld([...mat.c,mat.a],[u*230,w*160]);return boxGap(WASHER,...q)<5||boxGap(BASKET,...q)<5||rectGap(tray,...q)<-2}))continue
  if(catPath(BED,f)&&catPath(exitPt(290),BED))break
 }
 solids();nav.build();Object.assign(cat,{p:BED.slice(),a:-150,v:0,z:0,air:null,reach:null,pose:'sit',bend:0,head:[0,-6],eyes:1});settle()
 // one or two visits have already happened
 bot.visible=false;for(let n=chance(.45)?2:1;n--;){startVisit();for(let t=0;t<60&&visit.on;t+=TICK){tickNo++;catStep(TICK);fly(TICK);if(tickNo%4===0)slump()}}for(let k=0;k<80;k++){tickNo++;slump()}bot.visible=true
 cat.eyes=cat.pose==='sleep'?0:1;settle()
 survey();tally();st.start=count.floor+count.joint+count.mat;st.loose0=count.floor;phase(-1);if(live)placeRoom();say(started())
}
const clock=t=>Math.floor(t/60)+':'+String(Math.floor(t%60)).padStart(2,'0')
// ---- every tick
app.tick=dt=>{
 tickNo++;st.n++;if(st.busy){st.time+=dt;st.spent[st.what]=(st.spent[st.what]||0)+dt}
 broomStep(dt);headStep(dt);if(flying.length)fly(dt);if(active.length&&st.n%2===0)slump();feet_();catStep(dt)
 if(st.n%60===0)tally()
 if(st.n%12===0){                                         // for the tests: joints inside their limits, nothing of the robot inside furniture
  const w=sim.q.findIndex((q,i)=>!allowed(i,q)||sim.bad[i]);if(w>=0){st.joints++;if(st.log.length<8)st.log.push(['joint',st.what,w,sim.q[w].map(Math.round)])}
  const hit=k=>{st.hits[k+' '+st.what]=(st.hits[k+' '+st.what]||0)+1}
  P3.legFrames().forEach((m,i)=>{for(const o of [at(m[2],i<2?[66,0,0]:foot[i].p),at(m[1],[C.FEM,0,0])])if(o[2]<120&&flatGap(o[0],o[1])<3){hit('leg '+i);if(st.log.length<8&&!st.log.some(l=>l[0]==='leg'))st.log.push(['leg',i,st.what,...o.map(Math.round),Math.round(flatGap(o[0],o[1])),...sim.pose.map(Math.round)])}})
  if(head.on&&head.z<40&&flatGap(head.x,head.y)<6){hit('brush');if(st.log.length<8&&!st.log.some(l=>l[0]==='brush'))st.log.push(['brush',st.what,Math.round(head.x),Math.round(head.y),Math.round(flatGap(head.x,head.y))])};for(const t of [-BW2,0,BW2]){const q=toWorld(bodyPose(),[-BX,t]);if(flatGap(...q)<2){hit('broom');if(st.log.length<8&&!st.log.some(l=>l[0]==='broom'))st.log.push(['broom',st.what,...q.map(Math.round),Math.round(flatGap(...q)),...sim.pose.map(Math.round)])}}
 }
}
const report=()=>({edge:(edges(),count.edge),what:st.what,busy:st.busy,ended:st.ended,t:Math.round(st.time),start:st.start,loose0:st.loose0,...count,grams:+count.grams.toFixed(1),n:g.n,mat_:mat.on,passes:st.passes,sits:st.sits,sweeps:st.sweeps,trod:st.trod,forced:st.forced,joints:st.joints,hits:st.hits,log:st.log.slice(0,5),spent:Object.entries(st.spent).map(([k,v])=>k+' '+Math.round(v)).join(', ')})
// ================= drawing =================
const hideN=e=>e[1]>-5,hideE=e=>e[0]>1345
function lathe(x,y,prof,N=30){const P=[],I=[];for(const [r,z] of prof)for(let j=0;j<=N;j++){const t=j/N*2*Math.PI;P.push(x+Math.cos(t)*r,y+Math.sin(t)*r,z)}for(let k=0;k<prof.length-1;k++)for(let j=0;j<N;j++){const a=k*(N+1)+j,b=a+N+1;I.push(a,a+1,b,a+1,b+1,b)}const g={p:P,i:I};g.n=P3.normals(P,I,true);return g}
function room(){
 const Q=DECOR,H=DECOR_HALL,M=Q.M,s0=seed,UP='#aebda6',WD='#c0905e';seed=5
 H.batch(()=>{
 // slate tiles with real joints between them: the grains lie in those
 {const tones=['#536368','#4d5d63','#5a6a6d','#495a5f'],G=tones.map(()=>[]);for(let i=-9;i<5;i++)for(let j=-9;j<0;j++)G[Math.floor(rnd()*4)].push(roundBox([i*300+2,j*300+2,-9],[(i+1)*300-2,(j+1)*300-2,0],1.3,2));G.forEach((l,k)=>l.length&&put(merge(l),{color:tones[k],mat:'stone',rough:.5,cast:false}));put(box([-2700,-2700,-12],[1502,0,-2.2]),{color:'#2b383b',mat:'concrete',cast:false})}
 // walls: upright cream tiles up to a metre, green above
 Q.wall({from:[1350,0],to:[-2700,0],color:UP,hide:hideN});Q.wall({from:[1350,-2700],to:[1350,0],color:UP,hide:hideE,openings:[{a:1000,b:1900,z0:1130,z1:2130}]})
 const T={z0:92,z1:1010,tw:75,th:150,color:'#f0e9d6',b:'#e6dcc2',share:.3,grout:'#cfc8b4',trim:'#c98a4b',gap:3};H.wallTiles({...T,at:[-2700,0,0],w:4050,hide:hideN});H.wallTiles({...T,at:[1350,0,0],turn:-90,w:2700,hide:hideE,seed:8})
 Q.window({at:[1350,-1250,1130],turn:-90,w:900,h:1000,view:'garden',curtains:'#f0e2c4',closed:.02,drop:-60,hide:hideE})
 // washing machine with a wooden top; soap, folded washing and a plant on it
 {const [x0,y0,x1,y1]=WASHER,x=(x0+x1)/2;H.washer({at:[x,y0,0],w:x1-x0,d:y1-y0,h:850,load:['#c97f5d','#e9e2d2','#5f7f98']});Q.piece({},to=>to(Q.wood(WD,Q.X),roundBox([x0-6,y0+4,850],[x1+6,y1+6,872],5,2)))
  H.bottle({at:[x0+80,y1-120,872],kind:'jug',h:235,color:'#5f86a0',label:'#f3ead6'});H.bottle({at:[x0+165,y1-90,872],kind:'spray',h:210,color:'#e9e6dc',label:'#c98a4b'});H.towelStack({at:[x0+330,y0+290,872],w:250,d:220,n:3,t:46,colors:['#d9a08a','#f0e6d0','#7f9f94'],band:'#f3ead6'});Q.plant({at:[x1-70,y1-110,872],kind:'fern',h:300,r:56,color:'#d9b08a',seed:3})}
 // the laundry basket, full
 {const [x0,y0,x1,y1]=BASKET;H.hamper({at:[(x0+x1)/2,(y0+y1)/2,0],w:x1-x0,d:y1-y0,h:350,color:'#b98c55',lining:'#efe6d2',fill:['#d98f7a','#ece6d8','#6f8fa3']})}
 // a shelf with plants and jars, hooks with a towel, an apron-like bag and a brush, a rail with small washing
 H.shelf({at:[-70,-4,1356],w:980,d:190,color:WD,hide:hideN});for(const [x,c,k,h] of [[-430,'#c9765a','trailing',220],[250,'#e8e2d4','herb',230]])Q.plant({at:[x,-100,1356],kind:k,h,r:54,color:c,potMat:'ceramic',trail:90,hide:hideN});Q.basket({at:[60,-100,1356],r:78,h:120,hide:hideN});Q.piece({at:[-200,-100,1356],hide:hideN},to=>{for(const [x,c,h] of [[-110,'#efe9da',150],[-20,'#d9c9a4',120],[62,'#b9c9c4',95]]){to({color:c,mat:'ceramic'},Q.lathe(x,0,[[0,0],[34,0],[37,5],[37,h],[33,h+4],[0,h+4]],28));to(Q.wood('#b98a5c',Q.X),Q.lathe(x,0,[[0,h+3],[35,h+3],[35,h+14],[10,h+17],[12,h+28],[0,h+32]],24));to(M.paper,roundBox([x-17,-38.2,h*.35],[x+17,-36,h*.7],.5,1))}})
 {const R={at:[-860,-4,1400],w:480,hooks:[-.36,0,.36],color:WD,hide:hideN};H.coatRack({...R,metal:'brass'});H.tote({at:H.hook(R,1),color:'#e3b04b',print:'#f3ead6',w:270,h:300,hide:hideN});const p=H.hook(R,0);Q.piece({at:p,cast:false,hide:hideN},to=>H.towelOnBar(to,{w:150,len:430,back:380,color:'#7f9f94',band:'#f3ead6',r:9}));const q=H.hook(R,2);Q.piece({at:q,cast:false,hide:hideN},to=>{to(Q.wood(WD,Q.Z),tube([[0,-24,-20],[2,-26,-180],[0,-26,-330]],9,10));to(M.iron,P3.ring([0,-24,2],20,2,[0,1,0],18));to({color:'#efe6d0',mat:'cotton'},...[...Array(34)].map((_,k)=>{const u=(k%17)/16-.5,v=k<17?-6:6;return tube([[u*150,-26+v,-352],[u*178,-26+v*1.6,-420]],3.4,5)}));to(Q.wood(WD,Q.X),roundBox([-84,-42,-356],[84,-10,-328],7,2))})}
 Q.piece({at:[420,-8,1880],cast:false,hide:hideN},to=>{to(Q.wood(WD,Q.X),cylinder([-420,-150,0],[420,-150,0],11,14));to(M.brass,...[-380,380].flatMap(x=>[tube([[x,0,70],[x,-60,64],[x,-150,14]],5,8),P3.ring([x,-150,0],17,3,[1,0,0],16)]))
  const cl=(x,w,h,color,mat='cotton',leg=0)=>to({color,mat},Q.sheet(18,16,(u,v)=>{const X=(u-.5)*w*(1+.03*Math.sin(v*4));return [x+X+4*Math.sin(v*6+u*3),-150-12*Math.cos(v*2)*(v<.03?0:1)+7*Math.sin(u*9+v*2)*v,12-v*h*(1+.02*Math.sin(u*7))]}),Q.sheet(18,3,(u,v)=>[x+(u-.5)*w,-150+14*v+2,12-v*46]));cl(-270,190,330,'#d98f7a');cl(-60,150,250,'#f0e9d8');cl(120,170,300,'#6f8fa3');cl(290,120,190,'#e3b04b');to(Q.wood('#d9b483',Q.Z),...[-345,-200,-118,-6,52,188,244,336].map(x=>roundBox([x-4,-164,-22],[x+4,-138,26],2,1)))})
 Q.picture({at:[1350,-420,1520],turn:-90,w:300,h:380,art:'leaf',frame:WD,hide:hideE});Q.socket({at:[560,-8,1130],gang:2,hide:hideN})
 // the cat's round bed: a soft ring and a cushion
 Q.piece({at:[BED[0],BED[1],0]},to=>{to({color:'#b9674f',mat:'linen'},H.loftF(56,20,(j,a)=>{const t=j*2*Math.PI,r=184+(19+1.2*Math.sin(t*28))*Math.cos(a),z=17+(17+1.5*Math.sin(t*28+1))*Math.sin(a);return [Math.cos(t)*r,Math.sin(t)*r,Math.max(0,z)]}));to({color:'#ecd6b6',mat:'towel',scale:.7},cushion([0,0,14],[168,168,16],.95,.9,34));to({color:'#8f4a38',mat:'cotton'},P3.ring([0,0,19],168,2.6,[0,0,1],60))})
 })
 seed=s0
 // the litter box, open on one side: one shape for each side it can be open on. The mat. The stool.
 look.box=new Map();for(const ex of [-90,0,180]){
  const [a,b]=tray.h,t=9,g=[],rim=[],z=tray.z,lo=tray.low,side=(x0,y0,x1,y1,h)=>{g.push(roundBox([x0,y0,2],[x1,y1,h],4,3));const w=x1-x0>y1-y0,o=6;rim.push(w?roundBox([x0,y0>0?y0-o:y0,h-9],[x1,y0>0?y1:y1+o,h],4.4,3):roundBox([x0>0?x0-o:x0,y0,h-9],[x0>0?x1:x1+o,y1,h],4.4,3))};side(-a,b-t,a,b,z)
  if(ex===-90){side(-a,-b,-120,-b+t,z);side(120,-b,a,-b+t,z);side(-122,-b,122,-b+t,lo)}else side(-a,-b,a,-b+t,z)
  for(const [e,x] of [[180,-a],[0,a-t]])if(ex===e){side(x,-b,x+t,-120,z);side(x,120,x+t,b,z);side(x,-122,x+t,122,lo)}else side(x,-b,x+t,b,z)
  g.push(roundBox([-a+4,-b+4,1],[a-4,b-4,8],3,2));for(const [x,y] of [[-a+5,-b+5],[a-5,-b+5],[a-5,b-5],[-a+5,b-5]])g.push(cylinder([x,y,2],[x,y,z-1],5,16))
  look.box.set(ex,[put(merge(g),{color:'#7f9fae',mat:'plastic'}),put(merge(rim),{color:'#e9ecea',mat:'plastic'})])}
 {const [a,b]=[tray.h[0]-9,tray.h[1]-9],P=[],I=[],n=40,m=28,h=(x,y)=>43+5*Math.sin(x*.021+1)*Math.cos(y*.027)+4*Math.sin(x*.05+y*.04)+14*Math.exp(-((x-110)**2+(y-40)**2)/2600)-12*Math.exp(-((x-40)**2+(y+30)**2)/3000)+rnd()*2.2;for(let j=0;j<=m;j++)for(let i=0;i<=n;i++){const x=-a+2*a*i/n,y=-b+2*b*j/m;P.push(x,y,h(x,y))}for(let j=0;j<m;j++)for(let i=0;i<n;i++){const k=j*(n+1)+i;I.push(k,k+1,k+n+1,k+1,k+n+2,k+n+1)}const s={p:P,i:I};s.n=P3.normals(P,I);look.fill=put(s,{color:'#d3cdbf',mat:'concrete',scale:.4});const st_=[];for(let k=0;k<620;k++){const x=(rnd()*2-1)*(a-6),y=(rnd()*2-1)*(b-6),r=1.4+rnd()*1.6;st_.push(P3.moved({p:[r,0,0,-r,0,0,0,r,0,0,-r,0,0,0,r],i:[0,2,4,2,1,4,1,3,4,3,0,4]},mul(move(x,y,h(x,y)+.4),turnZ(rnd()*360))))}look.fill=[look.fill,...[0,1].map(q=>put(P3.facet(merge(st_.filter((_,k)=>k%3===0===(q===1)))),{color:q?'#a5b2b6':'#ece7da',mat:'concrete',cast:false}))]}
 {const [a,b]=[230,160],g=[];for(let x=-a+8;x<=a-4;x+=17)for(let y=-b+8;y<=b-4;y+=17)g.push(DECOR.lathe(x,y,[[4.6,4.8],[5.2,8.5],[7.4,8.5],[8.2,4.8]],6));look.mat=[put(roundBox([-a,-b,0],[a,b,5],2.4,2),{color:'#3a4a4e',mat:'rubber'}),put(merge(g),{color:'#6f8286',mat:'rubber',cast:false}),put(tube([[-a+4,-b+4,6],[a-4,-b+4,6],[a-4,b-4,6],[-a+4,b-4,6]],3,6,true),{color:'#5c6f73',mat:'rubber',cast:false})]}
 {const h=stool.half,Q=DECOR,g=[];for(const [u,v] of [[-1,-1],[1,-1],[1,1],[-1,1]])g.push(cylinder([u*h,v*h,0],[u*(h-22),v*(h-22),430],stool.r,16));const W=c=>Q.wood('#c79a63',c),rung=[];for(const [a,b] of [[[-1,-1],[1,-1]],[[-1,1],[1,1]]])rung.push(cylinder([a[0]*(h-9),a[1]*(h-9),190],[b[0]*(h-9),b[1]*(h-9),190],9,12));look.stool=[put(merge([...g]),W(Q.Z)),put(Q.lathe(0,0,[[0,452],[120,455],[164,458],[172,450],[172,438],[162,428],[0,428]],48),W(Q.X)),put(merge(rung),W(Q.X))]
  look.stool[1].hide=e=>{if(view.dist>2300)return false;const a=view.at,d=P3.sub(e,a),q=P3.sub([stool.c[0],stool.c[1],445],a),t=clamp(P3.dot(q,d)/P3.dot(d,d),0,1);return t>.02&&P3.len(P3.sub(q,P3.mulS(d,t)))<430}}
}
function placeRoom(){
 const m=mul(move(tray.c[0],tray.c[1],0),turnZ(tray.a));for(const [k,l] of look.box)for(const o of l){o.visible=k===tray.exit;o.model=m}for(const o of look.fill)o.model=m
 const q=mul(move(mat.c[0],mat.c[1],0),turnZ(mat.a));for(const o of look.mat){o.visible=mat.on;o.model=q}
 const s=mul(move(stool.c[0],stool.c[1],0),turnZ(stool.a));for(const o of look.stool)o.model=s
 for(let k=0;k<3;k++)paint(look.skin[k],coat(k));for(const [,a] of look.ears)paint(a,coat(0));for(const o of look.pads)paint(o,coat(2));for(const o of look.tufts)paint(o,coat(0));for(const e of look.eyes){paint(e[3],coat(0));paint(e[1],['#b9a53a','#8fae4a','#c98f35','#d6b83c'][st.coat])}
}
// ---- the grains: three shades of clay, each a mesh of little eight-sided stones; what lies in the scoop is a second set that moves with the robot
const SHADE=['#ece7da','#cfc3a9','#9fb0b8'],shadeOf=k=>k%10<6?0:k%10<9?1:2,place_=new Int32Array(NMAX),stones=new Float32Array(NMAX*18)
function grainsBuild(){
 const n=[0,0,0];for(let k=0;k<NMAX;k++)place_[k]=n[shadeOf(k)]++
 for(let k=0;k<NMAX;k++){const a=rnd()*6.28,b=rnd()*6.28,c=Math.cos(a),s=Math.sin(a),e=Math.cos(b),f=Math.sin(b),X=[c*e,s*e,f],Y=[-s,c,0],Z=[-c*f,-s*f,e];[X,Y,Z].forEach((v,j)=>{const r=.42+.2*rnd();for(const q of [1,-1])for(let t=0;t<3;t++)stones[k*18+(j*2+(q<0?1:0))*3+t]=v[t]*r*q})}
 look.grains=[0,1].map(()=>SHADE.map((color,j)=>{const P=new Float32Array(n[j]*18),I=[];for(let k=0;k<P.length;k+=3)P[k+2]=-60;for(let k=0;k<n[j];k++)for(const [x,y,z] of [[0,2,4],[2,1,4],[1,3,4],[3,0,4],[2,0,5],[1,2,5],[3,1,5],[0,3,5]])I.push(k*6+x,k*6+y,k*6+z);return {P,o:put({p:P,i:I},{color,dynamic:true,cast:true,shine:.05})}}))
}
function showGrains(){
 const base=P3.robotBase();for(const s of look.grains[1])s.o.model=base
 const big=clamp(view.dist/1150,1.15,3.2)*(stage.clientWidth<560?1.3:1);if(Math.abs(big/cam.big-1)>.1){cam.big=big;g.dirty.fill(1,0,g.n);drawDirty=true}   // from far away a grain is less than a pixel, so it is drawn larger
 if(!drawDirty)return;drawDirty=false;const hot=[[0,0,0],[0,0,0]]
 for(let k=0;k<NMAX;k++){
  if(!g.dirty[k])continue;g.dirty[k]=0;const j=shadeOf(k),s=k<g.n?g.s[k]:0,at_=place_[k]*18,inPan=s===PANNED,z=g.z[k]+(inPan?.9:s===REST&&seated.on&&seatMask[cellOf(g.x[k],g.y[k])]===2?1.2:0)
  for(const side of [0,1]){const P=look.grains[side][j].P,on=s!==BOXED&&s!==FOOT&&(side===1)===inPan;hot[side][j]=1;if(!on){for(let t=0;t<18;t+=3){P[at_+t]=0;P[at_+t+1]=0;P[at_+t+2]=-60}continue}const d=g.d[k]*cam.big,q=k*18;for(let t=0;t<18;t+=3){P[at_+t]=g.x[k]+stones[q+t]*d;P[at_+t+1]=g.y[k]+stones[q+t+1]*d;P[at_+t+2]=z+stones[q+t+2]*d*(s===JOINT?.5:1)}}
 }
 for(const side of [0,1])for(const j of [0,1,2])if(hot[side][j])refresh(look.grains[side][j].o.mesh,{p:look.grains[side][j].P})
}
// ---- the tools
function tools(){
 const grip={color:'#ff6a00',shine:.2},dark={color:'#2b2f33',shine:.2},bristle=(W,x0,x1,z0,z1)=>{const l=[];for(let y=-W+2.5;y<W;y+=4.6)for(const x of [x0,x1])l.push(box([x-1.5,y-1.7,z0],[x+1.5,y+1.7,z1]));return merge(l)}
 look.brush=[put(merge([tube([[50,0,7.4],[74,0,7.4],[80,0,2],[80,0,-28]],3.7,10)]),grip),put(roundBox([-6.5,-BW,-34],[6.5,BW,-25],3,2),{color:'#f2f4f0',shine:.25,local:mul(move(78,0,0),turnZ(TURNED))}),put(bristle(BW,-3.2,2.6,-50,-33),{color:'#3f7f8a',shine:0,local:mul(move(78,0,0),turnZ(TURNED))})]
 const f=frames(0,CRADLE)[2],p=x=>at(f,[x,0,7.4]),post=q=>box([q[0]-3,q[1]-3,44],[q[0]+3,q[1]+3,q[2]-3.6])
 look.fix=[put(merge([post(p(50)),post(p(72)),box([-78,-34,38],[-66,34,52])]),dark)]
 look.scoop=put(merge([box([94,-PAN.y,.1],[PAN.x1,PAN.y,.9]),...[-1,1].map(q=>box([68,q*PAN.y-.8,.1],[PAN.x1-3,q*PAN.y+.8,12]))]),{color:'#ff6a00',shine:.25})
 const B=-REST_;look.broom=[put(merge([...[-24,24].map(y=>tube([[-70,y,45],[-150,y,40],[-BX,y,B+34]],3.6,8)),tube([[-70,-34,45],[-70,34,45]],4.5,10)]),dark),put(roundBox([-BX-8,-BW2,B+24],[-BX+8,BW2,B+36],4,2),{color:'#ff6a00',shine:.25}),put(bristle(BW2,-BX-4,-BX+3,B,B+25),{color:'#3f7f8a',shine:0})]
}
function showTools(){
 const base=P3.robotBase(),inC=mul(base,frames(0,CRADLE)[2]);for(const o of look.fix)o.model=base;look.scoop.model=mul(base,move(sim.drawer,0,0))
 const m=tool.claw?shinNow(0):inC;for(const o of look.brush)o.model=o.local?mul(m,o.local):m
 const up=Math.max(0,REST_-sim.h),b=mul(base,mul(mul(move(-70,0,45),lift(-Math.asin(Math.min(.9,up/(BX-70)))/D)),move(70,0,-45)));for(const o of look.broom)o.model=b
}
const VIEWS={Room:()=>({az:-110,el:25,dist:4300,at:[-60,-700,270]}),'At the box':()=>({az:-98,el:34,dist:1750,at:[tray.c[0],tray.c[1]-260,30]}),'Low down':()=>({az:-112,el:9,dist:2000,at:[tray.c[0]-60,tray.c[1]-330,70]}),'The cat':()=>({az:-150,el:15,dist:1250,at:[BED[0],BED[1],110]}),'From above':()=>({az:-90,el:86,dist:4100,at:[0,-880,0]})}
const cam={follow:false,shown:0,mark:false,big:1,nap:0}
function setView(n){Object.assign(view,VIEWS[n]());cam.follow=false;if(stage.clientWidth<560)view.dist*=1.25;marks()}
function marks(){
 const s=(q,v)=>$(q).setAttribute('aria-pressed',v);$('#pause').textContent=app.paused?'Play':'Pause';s('#follow',cam.follow);s('#labels',scene.showLabels);s('#mark',cam.mark)
 document.querySelectorAll('#speeds button').forEach(b=>b.setAttribute('aria-pressed',b.textContent==='×'+app.speed));document.querySelectorAll('#colors button').forEach((b,k)=>b.setAttribute('aria-pressed',k===P3.finish))
}
const wake=()=>{if(app.paused){app.paused=false;marks()}}
function page(){
 P3.buttons('#views',Object.keys(VIEWS),setView);P3.buttons('#speeds',['×1','×2','×4'],n=>{app.speed=+n.slice(1);marks()});P3.buttons('#colors',['Clay','Sage','Graphite'],n=>{P3.finish=['Clay','Sage','Graphite'].indexOf(n);marks()})
 $('#steps').innerHTML=STEPS.map(s=>'<li>'+s+'</li>').join('')
 $('#pause').onclick=()=>{app.paused=!app.paused;marks()};$('#follow').onclick=()=>{cam.follow=!cam.follow;if(cam.follow){view.dist=Math.min(view.dist,1450);view.el=Math.max(view.el,26)}marks()};$('#labels').onclick=()=>{scene.showLabels=!scene.showLabels;marks()};$('#plus').onclick=()=>P3.zoom(1/1.2);$('#minus').onclick=()=>P3.zoom(1.2);$('#mark').onclick=()=>{cam.mark=!cam.mark;marks()}
 $('#go').onclick=()=>{if(st.busy)return;wake();if(visit.on){say('The cat is still about. Let it finish first.');return}survey();tally();if(st.ended&&count.floor-count.behind<60){say('There is little left that it can reach. Press The cat goes again, or New random start.');return}if(st.ended||!st.time)st.time=0;P3.run(job)}
 $('#stop').onclick=()=>{if(!st.busy){say('The robot is not working.');return}wake();P3.run(halt)}
 $('#more').onclick=()=>{if(visit.on||st.what==='Making way')return;if(count.floor+count.joint+count.mat+count.pan>NMAX-2200){say('There is no room for more grains in this simulation. Press New random start.');return}wake();const again=st.busy;P3.run(()=>another(again))}
 $('#new').onclick=()=>{wake();deal();setView('Room')}
 scene.labels=[{text:'Wide broom on a loose hinge',p:()=>at(P3.robotBase(),[-BX,40,-6]),dx:-190,dy:-60},{text:'Scoop with a flat lip',p:()=>at(P3.robotBase(),[PAN.x1-8,0,4]),dx:50,dy:60},{text:'Hand brush',p:()=>at(tool.claw?shinNow(0):mul(P3.robotBase(),frames(0,CRADLE)[2]),[78,0,-30]),dx:60,dy:-80},{text:'Open side of the box',p:()=>[...exitPt(0),tray.low],dx:40,dy:-90},{text:'Mat that holds grains',p:()=>mat.on?[...mat.c,9]:null,dx:60,dy:70},{text:'Joint between two tiles',p:()=>[-600,-1200,0],dx:-60,dy:60},{text:'Behind the box: out of reach',p:()=>[tray.c[0]-100,-14,0],dx:-150,dy:-130}]
 app.speed=2;marks()
}
app.frame=dt=>{
 if(!(cat.pose==='sleep'&&!visit.on&&++cam.nap%5))catShow();showTools();showGrains()
 if(cam.follow){const b=at(P3.robotBase(),[20,0,0]),k=1-Math.exp(-dt/.5);view.at=[view.at[0]+(b[0]-view.at[0])*k,view.at[1]+(b[1]-view.at[1])*k,view.at[2]+(40-view.at[2])*k]}
 if(performance.now()-cam.shown>200){cam.shown=performance.now();if(!st.busy||visit.on)tally()
  P3.stats([['Loose on the floor',count.floor],['In the scoop',count.pan+' ('+count.grams.toFixed(1)+' g)'],['In the tile joints',count.joint],['In the mat',mat.on?count.mat:'no mat'],['Broom passes',st.passes],['Stops with the brush',st.sits],['Time',clock(st.time)],['Now',st.what]])}
}
app.overlay=fg=>{
 if(!cam.mark)return
 for(const [states,c,r] of [[[REST,UNDER],'#ff6a00',1.5],[[JOINT],'#ffd23c',1.8],[[MATTED],'#8fe0b0',1.3]]){fg.fillStyle=c;fg.beginPath();for(let k=0;k<g.n;k++)if(states.includes(g.s[k])&&!(seated.on&&inScoop(g.x[k],g.y[k]))){const p=P3.project([g.x[k],g.y[k],0]);if(p){fg.moveTo(p[0]+r,p[1]);fg.arc(p[0],p[1],r,0,7)}}fg.fill()}
}
bot.ground=()=>0
if(live){room();catBuild();grainsBuild();tools();scene.centre=[0,-900,200];scene.radius=1750;scene.sky='#efe6d6';scene.sun=P3.norm([-.45,-.62,1.05]);DECOR.sunbeam({u:200,z:850,w:900,h:1000,far:1900,k:.4,at:[-300,-900]});page();deal();Object.assign(view,{min:300,max:8000});setView('Room')}
P3.start()
return {st,g,job,halt,another,deal,report,nav,survey,tally,count,cat,visit,mat,tray,stool,set seed(v){seed=v|0},get list(){return list},get heap(){return heap}}
})()
if(typeof module!=='undefined'&&module)module.exports=LITTER
