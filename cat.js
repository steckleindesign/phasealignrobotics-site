'use strict'
// Playing with the cat: a feather on a string, a wand that rides on the robot's back or sits in a front claw, and a cat that decides.
// Loaded after play3d.js. x east, y north, z up, mm and seconds. The cat is one smooth skin over 26 bones; its feet plant and step,
// its moods follow a small set of rules (interest, excitement, breath). The string is simulated as a chain of points.
const CATPLAY=(()=>{
const {box,roundBox,tube,cylinder,ring,cushion,merge,view,scene,bot,app,TICK,mix,wrap}=P3
const live=!!gl,put=live?P3.put:(g,o={})=>({model:P3.ONE,visible:true,mesh:{},...o,paint(){}}),refresh=live?P3.refresh:()=>{}
const add=P3.add,sub=P3.sub,scl=P3.mulS,len=P3.len,norm=P3.norm,dot3=P3.dot,cross=P3.cross,hyp=Math.hypot
let seed=1
const rnd=()=>{seed=seed+0x6D2B79F5|0;let t=Math.imul(seed^seed>>>15,1|seed);t=t+Math.imul(t^t>>>7,61|t)^t;return ((t^t>>>14)>>>0)/4294967296}
const span=(a,b)=>a+(b-a)*rnd(),pick=a=>a[Math.floor(rnd()*a.length)],cs=a=>[Math.cos(a*D),Math.sin(a*D)],dir=(a,b)=>Math.atan2(b[1]-a[1],b[0]-a[0])/D,far=(a,b)=>hyp(a[0]-b[0],a[1]-b[1])
const soft=(a,b,rate,dt)=>a+(b-a)*(1-Math.exp(-rate*dt))

// ---- the room
const XE=3500,YS=-2750,BED=[390,-400]                       // east wall, front edge of the floor, the cat's own cushion in the far left corner
const SOFA={lo:[980,-800],hi:[2460,-20],h:430,k:'sofa'}
const TOYBOX={lo:[XE-160,-1560],hi:[XE-60,-1190],h:60,k:'toybox'}
const rects=[]                                             // furniture as boxes on the floor: {lo,hi,h,k}
const inRect=(o,x,y,r)=>x>o.lo[0]-r&&x<o.hi[0]+r&&y>o.lo[1]-r&&y<o.hi[1]+r
const clear=(x,y,r)=>x>r&&x<XE-r&&y<-r&&y>YS+r&&rects.every(o=>!inRect(o,x,y,r))
const CELL=60,NX=Math.ceil(XE/CELL)+1,NY=Math.ceil(-YS/CELL)+1
/** A way from a to b for something of radius r. shy: {p,r} a place to stay away from. null: there is none. */
function way(a,b,r,shy){
 const id=(i,j)=>j*NX+i,ci=v=>clamp(Math.round(v/CELL),0,NX-1),cj=v=>clamp(Math.round((v-YS)/CELL),0,NY-1),s=id(ci(a[0]),cj(a[1])),g=id(ci(b[0]),cj(b[1])),N=NX*NY
 const near=(x,y,m=0)=>shy&&hyp(x-shy.p[0],y-shy.p[1])<shy.r-m
 const cost=new Float32Array(N).fill(1e9),prev=new Int32Array(N).fill(-1),done=new Uint8Array(N),free=new Int8Array(N).fill(-1),bins=[]
 const ok=k=>{if(free[k]<0){const x=(k%NX)*CELL,y=YS+Math.floor(k/NX)*CELL;free[k]=clear(x,y,r)&&!near(x,y)?1:0}return free[k]||k===g}
 const push=(k,c)=>{const n=Math.floor(c);(bins[n]=bins[n]||[]).push(k)};cost[s]=0;push(s,0)
 for(let n=0;n<bins.length;n++)for(let m=0;bins[n]&&m<bins[n].length;m++){
  const k=bins[n][m];if(done[k])continue;done[k]=1;if(k===g){n=1e9;break}
  const i=k%NX,j=Math.floor(k/NX)
  for(let di=-1;di<=1;di++)for(let dj=-1;dj<=1;dj++){if(!di&&!dj)continue;const u=i+di,v=j+dj;if(u<0||v<0||u>=NX||v>=NY)continue;const q=id(u,v);if(done[q]||!ok(q)&&!(k===s&&!ok(s)))continue
   const c=cost[k]+hyp(di,dj);if(c<cost[q]){cost[q]=c;prev[q]=k;push(q,c)}}
 }
 if(!done[g])return null
 const p=[];for(let k=g;k>=0;k=prev[k])p.push([(k%NX)*CELL,YS+Math.floor(k/NX)*CELL]);p.reverse();p[0]=[a[0],a[1]];p.push([b[0],b[1]])
 const sees=(u,v)=>{const n=Math.ceil(far(u,v)/25);for(let k=1;k<n;k++){const x=u[0]+(v[0]-u[0])*k/n,y=u[1]+(v[1]-u[1])*k/n;if(!clear(x,y,r-12)||near(x,y,20))return false}return true}
 const out=[p[0]];for(let i=0;i<p.length-1;){let j=p.length-1;while(j>i+1&&!sees(p[i],p[j]))j--;out.push(p[j]);i=j}return out
}
/** Can something at a see something at b, past the furniture? */
function sight(a,b){for(const o of rects){if(o.h<150)continue;let t0=0,t1=1,hit=true;for(const k of [0,1]){const d=b[k]-a[k];if(Math.abs(d)<1e-6){if(a[k]<o.lo[k]||a[k]>o.hi[k]){hit=false;break}continue}let u=(o.lo[k]-a[k])/d,v=(o.hi[k]-a[k])/d;if(u>v)[u,v]=[v,u];t0=Math.max(t0,u);t1=Math.min(t1,v)}if(hit&&t0<t1)return false}return true}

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
 const b=bonesOf(BIND),R=[[54,52],[51,55],[52,43],[38,33],[0,0],[45,20],...[0,1].flatMap(()=>[[31,20],[17.5,12.5],[12.2,11.5]]),...[0,1].flatMap(()=>[[46,27],[22,12.5],[12,11.5]]),...[0,1,2,3,4,5,6,7].map(k=>[14+1.3*Math.sin(k*.55)-k*.2,14+1.3*Math.sin((k+1)*.55)-(k+1)*.2])],H=B0.H,at_=(x,y,z)=>add(H,[x,y,z])
 const f=b.map(([a,c],i)=>i===4?(()=>{const q=[seg(at_(-10,0,-2),at_(2,0,0),30,28)];return p=>{let d=1e9;for(const g of q)d=smin(d,g(p),14);return d}})():seg(a,c,...R[i]))
 // the soft belly and chest hang a little below the spine
 const extra=[seg([-90,0,178],[60,0,172],44,46),seg([120,0,176],[150,0,196],44,40)],group=b.map((_,i)=>i<6?0:i<18?1+Math.floor((i-6)/3):5)
 const g=[0,0,0,0,0,0],all=p=>{for(let k=0;k<6;k++)g[k]=1e9;for(let i=0;i<f.length;i++)g[group[i]]=smin(g[group[i]],f[i](p),group[i]?9:24);for(const e of extra)g[0]=smin(g[0],e(p),30);let d=g[0];for(let k=1;k<6;k++)d=smin(d,g[k],k===5?16:22);return d}
 const c=8.5,lo=[-505,-88,-9],n=[Math.ceil(795/c),Math.ceil(176/c)+1,Math.ceil(400/c)],id=(x,y,z)=>(z*n[1]+y)*n[0]+x,F=new Float32Array(n[0]*n[1]*n[2]),V=new Int32Array(F.length).fill(-1),P=[],N=[],I=[]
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
 const uv=new Float32Array(nv*2);for(let v=0;v<nv;v++){const w=where_([P[3*v],P[3*v+1],P[3*v+2]]),leg=w==='leg';uv[2*v]=leg?P[3*v]+P[3*v+1]:P[3*v]*.42;uv[2*v+1]=leg?P[3*v+2]*.42:P[3*v+2]+Math.abs(P[3*v+1])*.9}
 return {uv,nv,W,J,Q,U,parts,p:new Float32Array(nv*3),n:new Float32Array(nv*3)}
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

// ================ the toy: a light rod, a string of 26 cm, a feather
const GRIP=[65.2,0,12],ROD=[54,352],PARKQ=[12,104,-61],PARKM=frames(0,[...PARKQ,30])[2],HOLD=16,FREE=58,NS=14,GAP=20
const toy={held:false,where:'back',x:[],o:[],pin:null,v:[0,0,0],tip:[0,0,0],rodM:null,slack:0}   // where: back (on the robot), box (put away)
const wandM=()=>toy.where==='box'?toy.rodM:mul(P3.robotBase(),toy.held?frames(0,sim.q[0])[2]:PARKM)
const feather=()=>toy.x[NS-1]
function hang(){const t=at(wandM(),[ROD[1],0,12]);toy.x=[...Array(NS)].map((_,k)=>[t[0]-k*3,t[1]+k*2,Math.max(6,t[2]-k*GAP)]);toy.o=toy.x.map(p=>p.slice());toy.tip=t;toy.v=[0,0,0];toy.pin=null}
function string(dt){
 const t=at(wandM(),[ROD[1],0,12]),X=toy.x,O=toy.o,g=9810*dt*dt,f0=feather().slice();toy.tip=t
 for(let k=1;k<NS;k++){
  const p=X[k],o=O[k],last=k===NS-1,r=last?9:2,drag=last?.982:.996;if(last&&toy.pin){O[k]=p.slice();X[k]=toy.pin.slice();continue}
  let vx=(p[0]-o[0])*drag,vy=(p[1]-o[1])*drag;const vz=(p[2]-o[2])*drag-g
  if(p[2]<=r+.5){const s=hyp(vx,vy),m=(last?.4:.3)*g;if(s<=m)vx=vy=0;else{vx*=1-m/s;vy*=1-m/s}}
  O[k]=p.slice();X[k]=[p[0]+vx,p[1]+vy,p[2]+vz]
 }
 X[0]=t.slice()
 for(let n=0;n<14;n++)for(let k=1;k<NS;k++){
  const a=X[k-1],b=X[k],d=sub(b,a),l=len(d);if(l<=GAP||l<1e-6)continue
  const e=(l-GAP)/l,fa=k===1?0:1,fb=k===NS-1&&toy.pin?0:1,s=fa+fb;if(!s)continue
  for(let r=0;r<3;r++){a[r]+=d[r]*e*fa/s;b[r]-=d[r]*e*fb/s}
 }
 toy.stretch=toy.pin?len(sub(X[NS-1],X[NS-2]))/GAP:1
 const body=toy.pin||far(cat.p,X[NS-1])>560&&far(cat.p,X[0])>560?null:(()=>{const c=cs(cat.a),N=cat.now,q=(x,z)=>[cat.p[0]+c[0]*x,cat.p[1]+c[1]*x,z+cat.z];return [[q(N.px,N.hip),q(N.cx,N.cz),58],[q(N.cx,N.cz),q(N.cx+N.hx,N.cz+N.hz),44],[q(N.cx+4,N.cz-10),q(N.ff[0],8),30]]})()
 for(let k=1;k<NS;k++){
  const p=X[k],r=k===NS-1?9:2
  if(body)for(const [a,b,w] of body){const d=sub(b,a),t=clamp(dot3(sub(p,a),d)/(dot3(d,d)||1),0,1),e=sub(p,add(a,scl(d,t))),l=len(e);if(l<w&&l>1e-3){const m=(w-l)*.5/l;p[0]+=e[0]*m;p[1]+=e[1]*m;p[2]+=Math.max(0,e[2]*m)}}
  for(const o of rects)if(p[2]<o.h&&p[0]>o.lo[0]-r&&p[0]<o.hi[0]+r&&p[1]>o.lo[1]-r&&p[1]<o.hi[1]+r){
   if(o.k==='toybox'){if(toy.stow){for(const j of [0,1])p[j]=clamp(p[j],o.lo[j]+8,o.hi[j]-8);p[2]=Math.max(p[2],8+(k%3)*3)}continue}
   const q=[p[0]-o.lo[0]+r,o.hi[0]+r-p[0],p[1]-o.lo[1]+r,o.hi[1]+r-p[1]],m=q.indexOf(Math.min(...q));if(m===0)p[0]=o.lo[0]-r;else if(m===1)p[0]=o.hi[0]+r;else if(m===2)p[1]=o.lo[1]-r;else p[1]=o.hi[1]+r
  }
  if(p[2]<r)p[2]=r
 }
 toy.v=toy.v.map((v,k)=>soft(v,(feather()[k]-f0[k])/dt,14,dt))
}

// ================ the cat's mind. All numbers here are made up to look right; none are measured.
const MOODS=[{n:'playful',play:1.15,edgy:.8,wind:1.15},{n:'lazy',play:.62,edgy:.7,wind:.6},{n:'quick to boil over',play:1.1,edgy:1.75,wind:1.1},{n:'curious',play:.9,edgy:1,wind:.9},{n:'not in the mood',play:.2,edgy:1.2,wind:.8}]
const mind={s:'watch',t:0,interest:0,arousal:.1,wind:1,play:1,edgy:1,mood:'',seen:false,last:[0,0],leaps:0,catches:0,misses:0,over:false,treat:null,ate:false,path:null,pt:0,timer:0,bored:0,asleep:false}
const to_=(s,t=0)=>{mind.s=s;mind.t=0;mind.timer=t;mind.path=null}
const paws=(d=205)=>{const c=cs(cat.a);return [cat.p[0]+c[0]*d,cat.p[1]+c[1]*d]}
const LIMIT=.64,ROBOTR=330
function turnTo(a,rate,dt){const e=wrap(a-cat.a);let s=clamp(e*6,-rate,rate);const n=apart(cat.p,cat.a+s*dt);if(n<APART&&n<apart(cat.p,cat.a)&&far(cat.p,sim.pose)>60)s=0;cat.a=wrap(cat.a+s*dt);cat.bend=soft(cat.bend,clamp(s*.1,-15,15),8,dt);return Math.abs(e)}
/** The nearest place to p where a cat has room to stand. */
function roomAt(p,from){if(clear(p[0],p[1],114))return p;let b=null;for(let d=40;d<520&&!b;d+=40)for(let k=0;k<24;k++){const c=cs(k*15),q=[p[0]+c[0]*d,p[1]+c[1]*d];if(clear(q[0],q[1],116)){const s=far(q,from);if(!b||s<b.s)b={s,q}}}return b?b.q:p}
/** Walk towards a place round the furniture and the robot. True once within `near`. */
function walkTo(p,v,near,dt,r=ROBOTR){
 p=roomAt(p,cat.p);const d=far(cat.p,p);if(d<near){cat.v=soft(cat.v,0,12,dt);return true}
 mind.pt-=dt;if(!mind.path||mind.pt<0){mind.pt=.45;const safe=far(cat.p,sim.pose)>r+30&&far(p,sim.pose)>r;{const o={p:sim.pose,r:safe?r:Math.max(150,Math.min(r,far(cat.p,sim.pose)-20,far(p,sim.pose)-20))};mind.path=way(cat.p,p,112,o)||way(cat.p,p,80,o)};mind.i=1}
 const w=mind.path;if(!w){cat.v=soft(cat.v,0,12,dt);return false}
 while(mind.i<w.length-1&&far(cat.p,w[mind.i])<70)mind.i++
 const e=turnTo(dir(cat.p,w[Math.min(mind.i,w.length-1)]),v>500?420:240,dt),want=v*Math.max(0,Math.cos(Math.min(90,e*1.2)*D))*Math.min(1,(d-near)/120+.25)
 cat.v+=clamp(want-cat.v,-3000*dt,1700*dt);advanceCat(dt);return false
}
/** Room between the robot and the cat's whole length (nose to rump) if it stood at p, facing a. */
const apart=(p,a)=>{const c=cs(a),d=[sim.pose[0]-p[0],sim.pose[1]-p[1]],t=clamp(d[0]*c[0]+d[1]*c[1],-170,245);return hyp(d[0]-c[0]*t,d[1]-c[1]*t)},APART=228
function advanceCat(dt){const c=cs(cat.a),q=[cat.p[0]+c[0]*cat.v*dt,cat.p[1]+c[1]*cat.v*dt];{const n=apart(q,cat.a);if(n<APART&&n<apart(cat.p,cat.a)){for(const o of [40,-40,75,-75,110,-110]){const e=cs(cat.a+o),w=[cat.p[0]+e[0]*cat.v*dt*.6,cat.p[1]+e[1]*cat.v*dt*.6];if(clear(w[0],w[1],95)&&apart(w,cat.a)>n+.01&&apart(w,cat.a)>=apart(cat.p,cat.a)){cat.p=w;return}}cat.v=0;return}}if(clear(q[0],q[1],95)||!clear(cat.p[0],cat.p[1],95)){cat.p=q;return}
 for(const o of [25,-25,50,-50,75,-75,95,-95]){const e=cs(cat.a+o),w=[cat.p[0]+e[0]*cat.v*dt*.7,cat.p[1]+e[1]*cat.v*dt*.7];if(clear(w[0],w[1],95)){cat.p=w;cat.v*=.97;return}}cat.v*=.8}         // brushes along the furniture
function leap(at_){                                        // off the hind legs, front paws first
 const a=dir(cat.p,at_),d=clamp(far(cat.p,at_)-205,40,640),c=cs(a),q=[cat.p[0]+c[0]*d,cat.p[1]+c[1]*d];let k=1;while(k>.1&&!(clear(cat.p[0]+(q[0]-cat.p[0])*k,cat.p[1]+(q[1]-cat.p[1])*k,100)&&[.5,1].every(u=>apart([cat.p[0]+(q[0]-cat.p[0])*k*u,cat.p[1]+(q[1]-cat.p[1])*k*u],a)>APART+12)))k-=.1
 cat.air={t:0,T:.27+d*k*.00036,a:cat.p.slice(),b:[cat.p[0]+(q[0]-cat.p[0])*k,cat.p[1]+(q[1]-cat.p[1])*k],h:60+d*.17,to:a,tilt:0};mind.leaps++;mind.wind-=.055/1;mind.arousal+=.075*mind.edgy;cat.pose='ready';cat.v=0;to_('leap')
}
function fly(dt){
 const f=cat.air;f.t+=dt;const u=Math.min(1,f.t/f.T);cat.a=wrap(cat.a+wrap(f.to-cat.a)*Math.min(1,dt*18));cat.p=mix(f.a,f.b,u);cat.z=4*f.h*u*(1-u);f.tilt=34*(1-2*u)
 const c=cs(cat.a),out=Math.sin(Math.PI*Math.min(1,u*1.15));cat.feet.forEach((g,i)=>{const [h,s]=FEET[i],x=h?-150-95*out+60*u:135+95*u+25*out,y=(h?44:34)*s,z=h?cat.z*(.95-.35*u)+(u<.12?0:12):cat.z*(1-.45*u)+44*out;const q=[cat.p[0]+c[0]*x-c[1]*y,cat.p[1]+c[1]*x+c[0]*y,Math.max(0,z)];g.s=null;g.p=h&&u<.1?g.p:g.p.map((v,k)=>soft(v,q[k],40,dt))})
 if(u<1)return false
 cat.air=null;cat.z=0;return true
}
const caught=()=>{const f=feather(),p=paws();return far(f,p)<118&&f[2]<150}
function grab(){to_('hold',span(2.2,4.4));mind.catches++;mind.interest=Math.min(1,mind.interest+.1);mind.arousal=Math.max(0,mind.arousal-.03);cat.pose='hold';cat.v=0}
function letGo(){toy.pin=null;cat.reach=null;to_('watch',span(3.5,7));mind.interest*=.4}
/** What the robot can tell from outside: it reads ears and tail, which here simply means it is told. */
const wild=()=>mind.arousal
function think(dt){
 const m=mind,f=feather(),out=toy.where==='back',eye=cat.p,d=far(cat.p,f),v=hyp(toy.v[0],toy.v[1]),view_=Math.abs(wrap(dir(cat.p,f)-cat.a))<100||d<500
 const near=out&&!m.asleep&&d<2700&&sight(eye,f),vis=near&&view_;if(near&&!vis&&v>40)m.heard=1.5;m.heard=Math.max(0,(m.heard||0)-dt);const away=((f[0]-cat.p[0])*toy.v[0]+(f[1]-cat.p[1])*toy.v[1])/(d||1);m.t+=dt;m.vis=vis
 if(!m.asleep){
  let g=-.03;if(vis){if(v>35)g+=.3*(m.quit?.12:1)*m.play*Math.min(1,v/120)*(away>10?1.3:away<-80?.25:1);else g-=.012;m.last=[f[0],f[1]]}else if(m.seen&&v>30&&out)m.interest+=(m.quit?0:.2)*m.play      // it went round the corner
  if(m.s==='hold')g=0;m.interest=clamp(m.interest+g*dt,0,1);m.arousal=clamp(m.arousal+dt*(vis&&v>90?.05*m.edgy*Math.min(2.2,v/260):m.s==='hold'?-.012:m.s==='watch'||m.s==='laze'||m.s==='rest'?-.026:-.012),0,1)
 }
 m.seen=vis;m.wind=Math.min(1.3,m.wind+dt*.0035)
 cat.ears=soft(cat.ears,m.arousal>.62?(m.arousal-.62)/.3:0,5,dt);cat.pupil=soft(cat.pupil,m.asleep?.2:.22+.75*Math.max(m.arousal,m.s==='ready'||m.s==='stalk'?.75:0),5,dt);cat.eyes=soft(cat.eyes,m.asleep||m.s==='rest'&&m.t>6?0:m.s==='watch'&&m.interest<.12?.55:1,4,dt);cat.sway=soft(cat.sway,0,10,dt);cat.reach=null
 let look=vis&&m.interest>.08?[f[0],f[1],f[2]]:null
 const lead=.09
 if(m.arousal>.93&&!m.over&&!cat.air&&m.s!=='hold'&&m.s!=='huff'){m.over=true;to_('huff',1.8)}
 if(!cat.air&&!m.asleep&&['watch','laze','rest','miss','eat'].includes(m.s)&&apart(cat.p,cat.a)<((state.wait||0)>2.5?320:262)&&(m.near=(m.near||0)+dt)>.25){          // too close for comfort: it gets up and moves over
  m.near=0;let b=null;for(let k=0;k<24;k++){const c=cs(k*15),q=[cat.p[0]+c[0]*480,cat.p[1]+c[1]*480],s=far(q,sim.pose)+Math.abs(wrap(k*15-cat.a))*-.6;if(clear(q[0],q[1],120)&&(!b||s>b.s)&&way(cat.p,q,100,{p:sim.pose,r:Math.min(230,far(cat.p,sim.pose)-20)}))b={s,q}}
  if(b){m.aside=b.q;m.eating=false;to_('aside')}}
 if(cat.air){if(fly(dt)){if(caught()&&v<1500)grab();else{m.misses++;m.arousal+=.06*m.edgy;to_('miss',.35)}}look=[f[0],f[1],f[2]]}
 else switch(m.s){
  case 'sleep':cat.pose='sleep';cat.v=0;break
  case 'watch':{
   cat.v=soft(cat.v,0,12,dt);cat.pose=m.wind<.2?'lie':'sit'
   if(m.treat&&!m.ate&&m.t>1.2&&!m.over){to_('eat');break}
   if((look||m.heard>0)&&Math.abs(wrap(dir(cat.p,f)-cat.a))>38)turnTo(dir(cat.p,f),150,dt);else if(!vis&&m.t>5&&m.t%7<1.2&&!mind.quit)turnTo(dir(cat.p,sim.pose),110,dt)                 // where is that thing now?
   else cat.bend=soft(cat.bend,0,6,dt)
   m.bored=m.interest<.07&&(state.stage>0||m.quit)?m.bored+dt*(vis?1:.4):0
   if(m.t>m.timer&&vis&&m.interest>.42&&m.wind>.14)to_('stalk')
   else if(m.bored>(m.quit?6:30)||m.wind<.04)to_(m.quit||rnd()<.5?'off':'laze')
   break}
  case 'laze':cat.pose='lie';cat.v=0;if(m.treat&&!m.ate&&!m.over)to_('eat');else if(m.interest>.35&&m.wind>.25)to_('watch');else if(m.heard>0)turnTo(dir(cat.p,f),120,dt);break
  case 'stalk':{
   cat.pose='stalk';const goal=vis?[f[0],f[1]]:m.last
   if(m.interest<.2||m.wind<.1){to_('watch',1);break}
   if(vis&&v>330&&d>760&&m.t>.4&&rnd()<dt*2.2*m.play){to_('chase');break}
   if(vis&&d<690){cat.v=soft(cat.v,0,12,dt);if(turnTo(dir(cat.p,f),200,dt)<10)to_('ready',span(.6,1.6));break}
   if(walkTo(goal,vis?(v<30?95:170):260,vis?640:240,dt)&&!vis){m.interest-=.12*dt;turnTo(cat.a+40,60,dt)}      // where did it go?
   look=look||[...m.last,20];break}
  case 'ready':{
   cat.pose='ready';cat.v=0;turnTo(dir(cat.p,f),160,dt);cat.sway=12*Math.sin(m.t*30)*Math.min(1,m.t*2)
   if(vis&&d<370){to_('bat',span(.7,1.4));break}
   if(!vis||d>860){to_(vis&&rnd()<.5*m.play?'chase':'stalk');break}
   if(m.t>m.timer)leap([f[0]+toy.v[0]*lead,f[1]+toy.v[1]*lead]);break}
  case 'chase':{
   cat.pose='walk';m.wind-=dt*.03;m.arousal+=dt*.02*m.edgy;if(!vis&&m.t>1.2||m.t>4||m.wind<.1){to_('stalk');break}
   if(vis&&d<470&&Math.abs(wrap(dir(cat.p,f)-cat.a))<30){leap([f[0]+toy.v[0]*lead*1.6,f[1]+toy.v[1]*lead*1.6]);break}
   walkTo(vis?[f[0],f[1]]:m.last,900,230,dt,270);break}
  case 'hold':{
   cat.pose='hold';cat.v=0;const p=paws(),c=cs(cat.a+90);if(!toy.pin)toy.pin=feather().slice();const k=1-Math.exp(-dt*14);toy.pin=[toy.pin[0]+(p[0]-toy.pin[0])*k,toy.pin[1]+(p[1]-toy.pin[1])*k,toy.pin[2]+(16+6*Math.sin(m.t*9)-toy.pin[2])*k]
   cat.reach=[[p[0]+c[0]*17,p[1]+c[1]*17,3],[p[0]-c[0]*17,p[1]-c[1]*17,3]];cat.sway=5*Math.sin(m.t*7);look=[...p,0]
   if(toy.stretch>1.35||m.t>m.timer)letGo();break}
  case 'miss':cat.pose='ready';if(m.t>m.timer){if(d<380&&vis)to_('bat',span(.7,1.5));else if(vis&&v>250&&rnd()<.5*m.play)to_('chase');else to_('watch',span(.4,1.6))}break
  case 'bat':{
   cat.pose=d<330?'ready':'stalk';cat.v=0;turnTo(dir(cat.p,f),260,dt);const u=(m.t*3.1)%1,i=Math.floor(m.t*3.1)%2,b=paws(120+Math.min(130,Math.max(0,d-150))*Math.sin(Math.PI*u)),z=55*Math.sin(Math.PI*u)*(u<.5?1.3:.7);cat.reach=[null,null];cat.reach[i]=[...b,z]
   if(u>.42&&u<.5&&far(f,b)<85&&f[2]<110){if(rnd()<.05)grab();else if(rnd()<.2){const w=cs(cat.a+(i?50:-50));toy.o[NS-1]=add(feather(),[-w[0]*3,-w[1]*3,-1.5])}}
   if(m.t>m.timer||d>460)to_('watch',span(.4,1.4));break}
  case 'aside':cat.pose='walk';look=null;if(m.t>4||walkTo(m.aside,420,50,dt,240))to_('watch',1);break
  case 'huff':{                                            // too much: ears flat, tail lashing, a swipe, and off
   cat.pose='stand';cat.now.wag=46;cat.v=soft(cat.v,0,12,dt);turnTo(dir(cat.p,f),200,dt);if(m.t<.7){const u=m.t/.7;cat.reach=[[...paws(120+120*Math.sin(Math.PI*u)),130*Math.sin(Math.PI*u)]]}
   if(m.t>m.timer)to_('off');break}
  case 'off':cat.pose='walk';if(walkTo(BED,m.over?620:300,60,dt)){to_('rest')}else if(!mind.path){cat.pose='sit';if(m.t>12)to_('rest')}else if(m.treat&&!m.ate&&!m.over)to_('eat');break
  case 'rest':cat.v=0;cat.pose=m.t<1.5?'sit':m.t>14&&!m.over?'sleep':'lie';turnTo(-38,120,dt);if(m.treat&&!m.ate&&!m.over&&m.t>1)to_('eat');break
  case 'eat':{
   if(!m.treat){to_('watch',1);break}look=[...m.treat,0]
   if(!m.eating){cat.pose='walk';if(far(m.treat,sim.pose)<430){cat.v=soft(cat.v,0,12,dt);cat.pose='sit';break}if(walkTo(m.treat,300,222,dt)&&turnTo(dir(cat.p,m.treat),160,dt)<6){m.eating=true;m.t=0}}
   else{cat.pose='eat';cat.v=0;if(m.t>2.6){m.ate=true}if(m.t>4.2){m.eating=false;m.treat=null;to_('laze')}}
   break}
 }
 const L=look||(far(cat.p,sim.pose)<1500&&!m.asleep&&m.s!=='rest'?[sim.pose[0],sim.pose[1],60]:null),h=[cat.p[0]+cs(cat.a)[0]*180,cat.p[1]+cs(cat.a)[1]*180,cat.now.cz+cat.now.hz]
 let hy=0,hp=cat.pose==='sleep'?-34:-6;if(L){hy=clamp(wrap(dir(h,L)-cat.a),-78,78);hp=clamp(Math.atan2(L[2]-h[2],far(h,L))/D,-58,35)}else if(m.s==='watch'||m.s==='laze')hy=32*Math.sin(cat.tailT*.35)
 cat.head=[soft(cat.head[0],hy,9,dt),soft(cat.head[1],hp,9,dt)]
}

// ================ the robot plays
const STEPS=['Looks at the cat first: asleep, or ready to play?','Shows the feather from well away','Plays: drags it past, hides it round a corner, keeps still, lets the cat catch it','Watches the excitement: if it climbs too high, the feather lies still','One last catch, then a treat','Puts wand, string and feather away in the box with the lid']
const state={what:'Waiting',busy:false,time:0,stage:-1,end:null,overdo:false,calms:0,bouts:0,log:[],near:1e9,free:true,playT:0}
const say=t=>{const e=$('#task');if(e&&state.said!==t){state.said=t;e.textContent=t}}
const phase=n=>{state.stage=n;document.querySelectorAll('#steps li').forEach((li,k)=>{li.className=k<n?((state.skipped||[]).includes(k)?'':'done'):k===n?'now':''})}
const PACE={walk:['Trot',1.5,14],soft:['Trot',1.2,10]},pace=n=>{[set.gait,set.rate,set.step]=PACE[n]}
const L0=[-18,-16],RAD=172
const lidA={a:78,v:0,push:false},treats=[true,true],treat={at:null,held:false}
const free4=(x,y)=>clear(x,y,RAD)
/** Is there still a way out for the cat to its cushion if the robot stands at p? */
const escape=p=>far(cat.p,BED)<350||!!way(cat.p,BED,112,{p,r:Math.min(430,Math.max(200,far(cat.p,p)-30))})
/** Along a path, facing ahead. speed(): asked all the time; 0 = stand still. stop(): give up. */
function* go(path,speed,stop){
 for(let k=1;k<path.length;k++){const last=k===path.length-1
  for(let n=0;n<240*90;n++){
   if(stop&&stop()){sim.order=[0,0,0];while(!P3.still())yield;return false}
   const e=toBody(sim.pose,path[k]),d=hyp(...e);if(d<(last?12:55))break
   const gap=apart(cat.p,cat.a),ux=(path[k][0]-sim.pose[0])/d*20,uy=(path[k][1]-sim.pose[1])/d*20,close=gap<300&&!cat.air&&apart([cat.p[0]-ux,cat.p[1]-uy],cat.a)<gap       // the cat is in the way: stand still and let it pass
   if(close){state.wait=(state.wait||0)+TICK;sim.order=[0,0,0];if(state.wait>9){state.wait=0;while(!P3.still())yield;return false}yield;continue}state.wait=0
   const top=typeof speed==='function'?speed():speed,da=d>40?Math.atan2(e[1],e[0])/D:0,v=Math.min(top,last?d*2+10:1e9)*Math.max(0,Math.cos(clamp(da*1.3,-90,90)*D))/d
   sim.order=top?P3.rein([e[0]*v,e[1]*v,clamp(da*2,-48,48)]):[0,0,0];yield
  }}
 sim.order=[0,0,0];while(!P3.still())yield;return true
}
function* face(a,rate=45,tol=2){for(let n=0;n<240*25;n++){const da=wrap(a-sim.pose[2]);if(Math.abs(da)<tol)break;sim.order=P3.rein([0,0,clamp(da*2.4,-rate,rate)]);yield}sim.order=[0,0,0];while(!P3.still())yield}
function* until(sec,ok){for(let t=0;t<sec;t+=TICK){if(ok&&ok())return true;yield}return false}
const gone_=()=>mind.over||mind.s==='off'||mind.s==='rest'||mind.s==='laze'&&mind.wind<.2
const tooWild=()=>!state.overdo&&wild()>LIMIT
/** Lay everything still until the cat has come down. */
function* calm(){
 state.calms++;state.what='Holding still';phase(3);say('Ears turning, tail lashing: the cat is getting too excited. The feather lies still until it has calmed down.')
 sim.order=[0,0,0];yield* until(35,()=>wild()<.36||gone_());if(!gone_()){phase(2);say('Calm again. On with the game, more slowly.')}
}
/** The cat has the feather: give way, wait, then the softest of tugs. */
function* giveIn(){
 if(state.overdo&&state.stage<5){                                         // how not to do it: snatch it away every time
  state.what='Snatching it away';say('Caught, and pulled away at once. Again and again. This is how play turns into a scratched hand.');sim.order=[0,0,0]
  yield* P3.wait(.45);if(mind.s==='hold')letGo();mind.interest=Math.max(.6,mind.interest);mind.timer=.3;mind.arousal=Math.min(1,mind.arousal+.13*mind.edgy);yield;return}
 state.what='Letting it win';say('Caught! The robot gives way and lets the cat have it for a moment. A hunt that never ends in a catch only makes a cat cross.')
 sim.order=[0,0,0];while(mind.s==='hold')yield;yield* P3.wait(.6);state.what='Playing on'
}
const evade=()=>{if(state.leapSeen!==mind.leaps){state.leapSeen=mind.leaps;state.dodge=state.overdo||state.dodged<2&&rnd()<.55;state.dodged=state.dodge?state.dodged+1:0}return state.dodge}
/** The feather trails behind like a tail while the robot walks. */
function* tail(){
 const me=sim.pose;let best=null
 for(let n=0;n<70;n++){
  const p=[span(RAD,XE-RAD),span(YS+RAD,-RAD)],d=far(me,p);if(d<650||d>2100||!free4(...p)||far(p,cat.p)<900||far(p,BED)<750)continue
  const w=way(me,p,RAD,{p:cat.p,r:Math.min(640,far(cat.p,me)-20)});if(!w)continue
  const a=dir(cat.p,me),off=Math.abs(wrap(dir(me,p)-a)),hide=!sight(cat.p,p),s=(hide?900:0)-off*3-Math.abs(d-1300)*.3+rnd()*300;if(!best||s>best.s)best={s,p,w,hide}
 }
 if(!best||!escape(best.p))return false
 state.what=best.hide?'Hiding it round a corner':'Dragging the feather';say(best.hide?'The feather slides away behind the furniture. Nothing makes a cat more curious than something that has just gone out of sight.':'The wand rides on its back and the feather trails along the floor behind it, always away from the cat, never towards it.')
 pace('walk');let t=0
 yield* go(best.w,()=>{t+=TICK;if(mind.s==='ready')return state.overdo?95:0;if(mind.s==='leap')return evade()?110:0;if(mind.s==='stalk')return state.overdo?95:t%4.5<3?52:0;return t%6<4.6?88:0},()=>mind.s==='hold'||tooWild()||gone_()||t>32)
 return true
}
/** Little runs in curves, with stops: the feather darts and lies still, darts and lies still. */
function* wag(n=2){
 state.what='Showing the feather';let side=rnd()<.5?1:-1
 for(let k=0;k<n;k++){
  const T=span(.9,1.5),e=cs(sim.pose[2]+side*30),ahead=[70,140,210].every(k=>free4(sim.pose[0]+e[0]*k,sim.pose[1]+e[1]*k)&&free4(sim.pose[0]+cs(sim.pose[2])[0]*k,sim.pose[1]+cs(sim.pose[2])[1]*k))&&far([sim.pose[0]+e[0]*300,sim.pose[1]+e[1]*300],cat.p)>620
  for(let t=0;t<T;t+=TICK){if(mind.s==='hold'||tooWild()||gone_())break;sim.order=P3.rein([ahead?105:0,0,side*(ahead?46:60)]);yield}
  sim.order=[0,0,0];while(!P3.still())yield;if(mind.s==='hold'||tooWild()||gone_())return
  yield* until(span(.7,1.6),()=>mind.s==='leap'||mind.s==='hold');if(!ahead||rnd()<.75)side=-side
 }
}
const FQ=(w,up=0)=>[w,34+up,26+up*.2,HOLD]                  // the wand held out in front
function* takeWand(){yield* P3.freeLeg(0);yield* P3.armVia([...PARKQ,FREE],190);yield* P3.arm([...PARKQ,HOLD],200);toy.held=true;yield* P3.arm([12,86,-30,HOLD],150)}
function* storeWand(){yield* P3.arm([sim.arm.q[0],80,0,HOLD],150);yield* P3.arm([12,86,-30,HOLD],150);yield* P3.arm([...PARKQ,HOLD],120);toy.held=false;yield* P3.arm([...PARKQ,FREE],200);yield* down4()}
function* down4(){if(!sim.arm)return;yield* P3.armVia([45,80,-20,FREE],190);yield* P3.plantLeg()}
/** Standing on three feet, the wand in one front claw. */
function* flick(sec,gentle){
 const a0=dir(sim.pose,cat.p);let a=null                    // face past the cat, to one side: the feather must cross its view, not fly at it
 for(const o of [45,-45,65,-65,25,-25,85,-85]){const c=wrap(a0+o);let ok=true;for(const w of [-35,-12,12,35])for(const q of [330,480,610]){const d=cs(c+w);if(!clear(sim.pose[0]+d[0]*q,sim.pose[1]+d[1]*q,25)){ok=false;break}}if(ok){a=c;break}}
 if(a===null)return false
 pace('soft');yield* face(a,50,4);if(gone_()||mind.s==='hold')return true
 state.what='Flicking the wand';say('Standing on three feet with the wand in one front claw. Quick little runs, long pauses, a twitch: like something small that hopes not to be seen.')
 yield* takeWand();let w=0;yield* P3.arm(FQ(0,30),150);yield* P3.arm(FQ(0),120)
 const side=Math.sign(wrap(dir(sim.pose,cat.p)-sim.pose[2]))||1,sweep=function*(to,rate,up=0){to=clamp(to,-38,42)
  const h=at(P3.robotBase(),[C.HX,C.HY,0]),d=far(h,cat.p),e=wrap(dir(h,cat.p)-sim.pose[2]),keep=d<760?Math.min(70,Math.asin(Math.min(.95,190/d))/D):0          // the rod never sweeps into the cat
  if(keep&&Math.abs(to-e)<keep||keep&&(to-e)*(w-e)<0){const s=w>=e?1:-1;to=clamp(e+s*keep,-60,60);up=Math.abs(to-e)<keep-1?30:up}
  yield* P3.arm(FQ(to,up),rate);w=to;yield};let t0=state.time
 while(state.time-t0<sec&&!gone_()){
  if(mind.s==='hold'){const q=sim.arm.q.slice();yield* P3.arm([q[0],12,8,HOLD],90);yield* giveIn();if(gentle)break;yield* sweep(w,120);continue}
  if(tooWild()){yield* calm();if(gone_())break;continue}
  if(mind.s==='leap'){if(evade()&&!gentle){yield* sweep(w>0?w-52:w+52,320,14);yield* sweep(w,200)}else yield* P3.wait(.1);continue}
  if(mind.s==='ready'){if(state.overdo)yield* sweep(w+span(-20,20),220);else yield* P3.wait(.15);continue}      // it is about to jump: keep still
  if(mind.s==='stalk'){yield* sweep(w-side*span(6,14),45);yield* until(span(.4,1.1),()=>mind.s==='leap');if(Math.abs(w)>32)yield* sweep(-w*.6,130,8);continue}
  if(mind.s==='chase'||mind.s==='bat'||mind.s==='miss'){yield* sweep(w+span(-16,16),state.overdo?260:110);yield* until(state.overdo?.1:span(.2,.7),()=>mind.s==='leap');continue}
  yield* sweep(w>0?span(-38,-14):span(14,40),gentle?80:state.overdo?260:170,rnd()<.35?10:0);yield* until(state.overdo?.15:span(.5,1.6),()=>mind.s==='leap')
  if(rnd()<.6)for(let k=0;k<3;k++)yield* sweep(w+(k%2?-7:7),150)
 }
 if(mind.s==='hold')yield* giveIn()
 yield* storeWand();return true
}
/** Somewhere to stand at about d from the cat, in its sight, with its way out left open. */
function place_(d){let best=null;for(let k=0;k<36;k++)for(const r of [d,d+220,d-150]){const c=cs(k*10),p=[cat.p[0]+c[0]*r,cat.p[1]+c[1]*r];if(!free4(...p)||!sight(cat.p,p)||far(p,BED)<700)continue;const s=far(p,sim.pose)+Math.abs(wrap(k*10-cat.a))*3;if(!best||s<best.s)best={s,p}}return best&&escape(best.p)?best.p:null}
function* near_(d,v){const p=place_(d),w=p&&way(sim.pose,p,RAD,{p:cat.p,r:Math.min(d-280,far(cat.p,sim.pose)-20)});if(!w)return false;pace('walk');return yield* go(w,v,()=>hunting()||tooWild()||gone_())}
const clock=t=>Math.floor(t/60)+':'+String(Math.floor(t%60)).padStart(2,'0')
const hunting=()=>['stalk','ready','leap','hold','chase','bat','miss'].includes(mind.s)
const awake=()=>mind.interest>.4||hunting()
function* job(){
 Object.assign(state,{skipped:[],busy:true,time:0,end:null,calms:0,bouts:0,log:[],playT:0,dodged:0,leapSeen:0});Object.assign(mind,{leaps:0,catches:0,misses:0,ate:false,treat:null,quit:false})
 phase(0);state.what='Looking at the cat';yield* recover();yield* P3.wait(1.6)
 if(mind.asleep){state.end='asleep';state.busy=false;state.what='Leaving it in peace';phase(-1);say('The cat is asleep. A sleeping cat is left alone, so the robot does nothing. Press Another cat for a different day.');return}
 if(toy.where==='box'){say('Getting the wand out of the box again is your job. Press Another cat.');state.busy=false;return}
 phase(1);state.what='Going over';say('Awake. The robot walks to a spot more than a metre away, never straight at the cat, and leaves the way to its cushion open.')
 let keen=false
 for(let k=0;k<4&&!keen&&!gone_();k++){const ok=yield* near_(k<2?1350:1150,84);if(!ok&&k===0)yield* near_(1700,84);say('Here is the feather. Any interest?');yield* face(dir(cat.p,sim.pose)+span(-25,25),50,5);yield* wag(3+k);keen=yield* until(3.5,awake)}
 if(!keen||gone_()){state.log.push('no interest')}
 else{
  phase(2);let stuck=0;const flickFirst=rnd()<.6
  while(state.time<330&&!gone_()&&stuck<5&&(mind.catches<7||state.overdo)){
   state.bouts++;const n0=mind.catches
   if(tooWild())yield* calm();if(gone_())break
   const d=far(sim.pose,cat.p),wantFlick=state.bouts%2===(flickFirst?1:0)
   let did=false
   if(wantFlick){if(d<900||d>1500||!sight(cat.p,sim.pose))yield* near_(1150,88);const e=far(sim.pose,cat.p);if(e>640&&e<1800&&sight(cat.p,sim.pose)&&!gone_()&&mind.s!=='hold')did=yield* flick(span(18,32))}
   if(!did)did=yield* tail()
   if(mind.s==='hold')yield* giveIn()
   if(!did){stuck++;if(!(yield* near_(1350,80)))yield* wag(2)}else if(rnd()<.4&&!tooWild()&&!gone_()&&mind.s!=='hold')yield* wag(2)
   if(mind.s==='watch'&&mind.interest<.2&&!gone_()){if(far(sim.pose,cat.p)>1500||!mind.vis)yield* near_(1300,80);yield* wag(3)}
   if(mind.catches>n0)stuck=0
   if(mind.wind<.2)break
  }
 }
 state.playT=state.time;const over=mind.over,left=gone_()&&!over
 if(over){state.end='too wild';state.skipped=[4];phase(3);state.what='Stopping';say('Too much. Ears flat, a swipe, and off it goes. The game is over and the robot does not go after it.');yield* P3.wait(3.5)}
 else if(!keen){state.end='no';state.skipped=[2,3,4];say('Not today. The cat looks away, so the robot stops asking.');yield* P3.wait(2.5)}
 else{
  phase(4)
  if(!gone_()&&mind.catches<8&&(yield* near_(1200,70))){state.what='Winding down';say('Slower and slower now, and one easy catch to finish on.');state.dodged=9;const n=mind.catches;yield* flick(24,true);if(mind.catches===n)state.log.push('no last catch')}
  mind.quit=true;state.end=left?'had enough':'played'
 }
 if(!over&&keen)yield* giveTreat()
 mind.quit=true;const away=yield* putAway()
 state.busy=false;state.what='Done';phase(6)
 if(!away){state.skipped=[...state.skipped,5];phase(6);state.log.push('not put away');say('The robot could not get to the box. The wand is still on its back. Please put it away yourself now: string is dangerous for a cat.');return}
 const tally=mind.catches+(mind.catches===1?' catch':' catches')+' and '+mind.leaps+(mind.leaps===1?' leap':' leaps')
 say(state.end==='too wild'?'It ended badly: '+tally+', then too much excitement. The wand is away and the cat has the cushion to itself.':state.end==='no'?'No game today, and that is fine. The wand is back in its box.':'A game of '+clock(state.playT)+': '+tally+(state.calms?', '+state.calms+(state.calms===1?' pause':' pauses')+' to calm down':'')+(mind.ate?', and a treat':'')+'. The string and the feather are shut away.')
}
// ---- a treat from the little cup beside the tray
/** Walk off sideways or backwards, whichever way is free of furniture and of the cat. */
function* backAway(d){
 let best=null;for(let a=60;a<=300;a+=20){const e=cs(sim.pose[2]+a);let k=0;while(k<d){const p=[sim.pose[0]+e[0]*(k+45),sim.pose[1]+e[1]*(k+45)];if(!free4(...p)||far(p,cat.p)<Math.min(520,far(sim.pose,cat.p)))break;k+=45}const s=k-Math.abs(a-180)*.4;if(k>80&&(!best||s>best.s))best={s,k,e}}
 if(best)yield* P3.walk([sim.pose[0]+best.e[0]*best.k,sim.pose[1]+best.e[1]*best.k,sim.pose[2]],60,8,5)
}
const TREATQ=[62,96,-46],TREATP=at(frames(0,[...TREATQ,HOLD])[2],GRIP)
const clawAt=()=>at(P3.legFrames()[0][2],GRIP)
function* giveTreat(){
 if(far(sim.pose,cat.p)<750){const p=place_(1000)||place_(800),w=p&&way(sim.pose,p,RAD,{p:cat.p,r:Math.min(500,far(cat.p,sim.pose)-20)});if(w){pace('walk');yield* go(w,70)}}
 state.what='Giving a treat';say('A treat, put down on the floor. Then the robot backs off, because no cat likes to be watched while it eats.')
 yield* P3.freeLeg(0);yield* P3.armVia([...TREATQ,45],190);yield* P3.arm([...TREATQ,18],200);treat.held=true;treats[mind.ate?1:0]=false
 yield* P3.arm([40,82,0,18],140);const down=P3.reach(0,[C.HX+92*Math.cos(20*D),C.HY+92*Math.sin(20*D),8-set.height],GRIP,18,-75,-140,-20);if(down){yield* P3.armVia([down[0],down[1]+22,down[2]+4,18],150);yield* P3.arm(down,100);yield* P3.arm([...down.slice(0,3),44],160)}
 const c=clawAt();treat.held=false;treat.at=[c[0],c[1]];if(down)yield* P3.arm([down[0],down[1]+24,down[2]+4,44],130);yield* down4()
 pace('soft');yield* backAway(540);mind.treat=treat.at.slice()
 yield* until(16,()=>mind.ate);if(!mind.ate){say('It does not want it now. The treat stays where it is.');yield* P3.wait(1)}
}
// ---- the box with the lid
const HOME=(()=>{const x=(TOYBOX.lo[0]+TOYBOX.hi[0])/2,r=L0[1]+C.HY;return [x-r,TOYBOX.hi[1]+88+C.HX+L0[0],-90]})()          // stands at its north end, the left arm over the box
function* putAway(){
 phase(5);state.what='Putting the wand away';say('The string and the feather must not stay on the floor: a cat that swallows string can become very ill. They go into the box by the wall.')
 const pre=[HOME[0]-30,HOME[1]+140],w=way(sim.pose,pre,150,{p:cat.p,r:Math.min(420,far(cat.p,sim.pose)-20)})||way(sim.pose,pre,140);pace('walk')
 for(let k=0,p=w;p&&k<6;k++){if(yield* go(p,84,()=>mind.s==='hold'))break;if(mind.s==='hold')yield* giveIn();else yield* P3.wait(1.5);p=way(sim.pose,pre,150,{p:cat.p,r:Math.min(420,far(cat.p,sim.pose)-20)})||way(sim.pose,pre,150)}
 if(far(sim.pose,pre)>70)return false
 pace('soft');yield* face(-90,45,1.5);if(mind.s==='hold')yield* giveIn();yield* P3.walk(HOME,45,2,1)
 yield* takeWand();yield* P3.arm([0,75,-5,HOLD],110);yield* P3.arm([0,55,0,HOLD],90);yield* P3.wait(1.4);toy.stow=true
 yield* P3.arm([0,30,0,HOLD],40);yield* P3.arm([0,-4,-8,HOLD],36);yield* P3.arm([0,-24,-26,HOLD],36);yield* P3.wait(.5)
 toy.rodM=wandM();toy.where='box';toy.held=false;toy.drop=0;yield* P3.arm([0,-24,-26,FREE],200);yield* P3.arm([0,30,30,FREE],110);yield* until(1,()=>toy.rodM[14]<=8)
 say('A push from behind and the lid falls shut. The string is out of reach.');yield* P3.arm([24,30,14,20],130);lidA.push=true;yield* P3.arm([-16,30,14,20],70);yield* until(2,()=>lidA.a<=0);lidA.push=false
 yield* P3.arm([20,70,20,20],150);yield* down4();const e=cs(sim.pose[2]);yield* P3.walk([sim.pose[0]-e[0]*170,sim.pose[1]-e[1]*170,sim.pose[2]],55,8,5);return true
}
function boxes_(dt){
 if(toy.where==='box'&&toy.rodM){const M=toy.rodM,z=at(M,[ROD[1],0,12])[2],y=at(M,[ROD[0],0,12])[2];toy.drop+=9810*dt;const d=Math.min(toy.drop*dt,Math.max(0,Math.min(z,y)-9));M[14]-=d;if(M[14]>8&&d<=0)M[14]=M[14]}
 if(lidA.push&&sim.arm){const c=clawAt(),x=TOYBOX.hi[0]-c[0]+9;const need=Math.atan2(Math.max(30,c[2]-60),x-0)/D;if(x>4&&need<lidA.a)lidA.a=need}
 if(lidA.a<74){lidA.v+=520*dt*Math.cos(Math.max(0,lidA.a)*D);lidA.a=Math.max(0,lidA.a-lidA.v*dt);if(lidA.a===0)lidA.v=0}
}
/** Whatever was going on: wand on its back (or away), four feet on the floor. */
function* recover(){sim.order=[0,0,0];if(sim.arm){if(toy.held)yield* storeWand();else yield* down4()}else if(sim.leanAim)yield* P3.lean(null);if(treat.held){treat.held=false;treats[0]=true}}
function* halt(){state.what='Stopping';toy.stow=toy.where==='box';lidA.push=false;yield* recover();state.busy=false;state.what='Stopped';phase(-1);say('Stopped, standing on four feet.'+(toy.where==='back'?' The wand is back on the robot. Put it away yourself if you leave now: string is dangerous for a cat that is alone with it.':lidA.a>5?' The wand is in its box, but the lid is still open. Please close it.':''))}

// ---- another day
const SPOTS=[[1150,-1500],[1800,-1250],[2350,-1500],[1700,-2050],[2500,-2050],[900,-2150]]
const FIRST=7919                                         // the first cat to be seen: always the same one
const COATS=[['#d08a4a','#a35c26','#f3ece0'],['#8f8d88','#55534f','#ecebe6'],['#6b5a4a','#3b3029','#e6dccd'],['#3c3b3d','#29282a','#f1efea']]
function deal(s){
 seed=s??Math.floor(Math.random()*1e9);rects.length=0;rects.push(SOFA,TOYBOX)
 const sp=SPOTS.slice().sort(()=>rnd()-.5),bx=sp[0],w=rnd()<.5?[230,170]:[170,230];rects.push({lo:[bx[0]-w[0],bx[1]-w[1]],hi:[bx[0]+w[0],bx[1]+w[1]],h:310,k:'carton'})
 for(const [k,r,h] of [['chair',330,420],['pouf',210,330]]){const q=sp.slice(1).find(p=>rects.every(o=>!inRect(o,p[0],p[1],r+400))&&far(p,BED)>r+650&&p[0]<XE-r-520);if(q&&(k==='chair'||rnd()<.6))rects.push({lo:[q[0]-r,q[1]-r],hi:[q[0]+r,q[1]+r],h,k})}
 state.coat=Math.floor(rnd()*COATS.length)
 const m=(()=>{const r=rnd();return MOODS[r<.32?0:r<.5?1:r<.68?2:r<.9?3:4]})();Object.assign(mind,{s:'watch',t:0,timer:1,interest:.05,arousal:span(.03,.2),wind:m.wind*span(.85,1.1),play:m.play*span(.85,1.15),edgy:m.edgy*span(.85,1.15),mood:m.n,seen:false,leaps:0,catches:0,misses:0,over:false,treat:null,ate:false,path:null,bored:0,quit:false,eating:false,asleep:rnd()<.1})
 for(let n=0;n<300;n++){cat.p=mind.asleep||rnd()<.2?BED.slice():[span(300,XE-600),span(YS+300,-250)];if(clear(cat.p[0],cat.p[1],190)||cat.p[0]===BED[0])break}
 Object.assign(cat,{a:cat.p[0]===BED[0]?-38:span(-180,180),v:0,z:0,air:null,reach:null,pose:mind.asleep?'sleep':'sit',bend:0,head:[0,-6],ears:0,eyes:1});if(mind.asleep)to_('sleep');settle()
 let r=null;for(let n=0;n<300;n++){const p=[span(300,XE-300),span(YS+250,-250)];if(free4(...p)&&far(p,cat.p)>1100&&far(p,BED)>800&&way(p,[2900,-2300],RAD)){r=p;break}}r=r||[3000,-2300]
 Object.assign(toy,{where:'back',held:false,stow:false,rodM:null,pin:null});Object.assign(lidA,{a:78,v:0,push:false});treats[0]=treats[1]=true;treat.at=null;treat.held=false
 pace('walk');P3.teleport(r[0],r[1],dir(cat.p,r)+span(-30,30));sim.arm=null;sim.leanAim=null;sim.order=[0,0,0];hang();for(let k=0;k<240;k++)string(TICK)
 Object.assign(state,{busy:false,end:null,time:0,what:'Waiting',near:1e9,calms:0,bouts:0,log:[]});P3.run(null);phase(-1);if(live)furnish()
}
app.tick=dt=>{think(dt);posture(dt);string(dt);boxes_(dt);if(state.busy){state.time+=dt;const d=far(sim.pose,cat.p);if(d<state.near){state.near=d;state.nearIn=state.what+' / '+mind.s}}if(audit.on)check_()}
const audit={on:false,n:0,joints:0,notes:[],wall:0,catWall:0}
function check_(){if(++audit.n%12)return;if(sim.q.some((q,i)=>!allowed(i,q))||sim.bad.some(b=>b)){audit.joints++;if(audit.notes.length<9)audit.notes.push(['joint',state.what,sim.q.map(q=>q.map(Math.round)).join('|')])}
 for(const f of sim.feet)if(rects.some(o=>inRect(o,f[0],f[1],-4))||f[0]>XE||f[1]>0){audit.wall++;if(audit.notes.length<9)audit.notes.push(['foot in',state.what,f.map(Math.round).join(),sim.pose.map(Math.round).join()])}
 if(rects.some(o=>o.h>100&&inRect(o,cat.p[0],cat.p[1],0))){audit.catWall++;if(audit.notes.length<9)audit.notes.push(['cat in furniture',mind.s])}}
const report=()=>({end:state.end,t:Math.round(state.time),play:Math.round(state.playT),mood:mind.mood,bouts:state.bouts,leaps:mind.leaps,catches:mind.catches,calms:state.calms,ate:mind.ate,wind:+mind.wind.toFixed(2),ar:+mind.arousal.toFixed(2),what:state.what,near:Math.round(state.near)+' '+state.nearIn,lid:Math.round(lidA.a),toy:toy.where,joints:audit.joints,wall:audit.wall,catWall:audit.catWall,log:state.log})

//PAGE ---- the room and the cat to look at
const look={things:{},t:0,route:null,rt:0}
const blob=(c,rad,n=14)=>cushion(c,rad,1,1,n)
const coat=k=>COATS[state.coat||0][k]
function earMesh(w,h,t,fwd){                                 // a pointed shell, open towards the front
 const P=[],I=[],n=10,m=7;for(let k=0;k<=m;k++){const u=k/m,a=w*Math.pow(1-u,.72)+.4,b=t*Math.pow(1-u,.6)+.3;for(let j=0;j<n;j++){const q=j/n*2*Math.PI,x=Math.cos(q)*b,y=Math.sin(q)*a;P.push(x*(x>0?.35:1)+fwd-u*u*5,y-u*2,u*h)}}
 for(let k=0;k<m;k++)for(let j=0;j<n;j++){const a=k*n+j,b=k*n+(j+1)%n;I.push(a,b,a+n,b,b+n,a+n)}return {p:P,n:P3.normals(P,I),i:I}
}
function lidMesh(r){const P=[],N=[],I=[],n=14,m=8;for(let k=0;k<=m;k++)for(let j=0;j<=n;j++){const a=k/m*Math.PI/1.85,b=j/n*2*Math.PI,v=[Math.cos(a),Math.sin(a)*Math.cos(b),Math.sin(a)*Math.sin(b)];P.push(v[0]*r,v[1]*r,v[2]*r);N.push(...v)}for(let k=0;k<m;k++)for(let j=0;j<n;j++){const a=k*(n+1)+j;I.push(a,a+n+1,a+1,a+1,a+n+1,a+n+2)}return {p:P,n:N,i:I}}
function catBuild(){
 look.skin=skin.parts.map(i=>put({p:skin.p,n:skin.n,uv:skin.uv,i},{color:'#fff',dynamic:true,mat:'fur',scale:.62}))
 look.head=[]
 const H=(g,o)=>{const m=put(g,o);look.head.push(m);return m}
 const K=DECOR_STUDY;look.face=K.catHead().map(g=>H(g,{color:'#fff',mat:'fur',scale:.5}));{const g=K.catPaw();look.paws=[0,1,2,3].map(()=>put(g,{color:'#fff',mat:'fur',scale:.5}))}
 H(merge([blob([53.4,0,-5.4],[3.6,5.6,3]),blob([53,0,-8],[3,3.2,2.8])]),{color:'#c98079',mat:'leather',rough:.4});H(merge([tube(K.curve([[54.6,0,-9.5],[54.8,0,-12.5],[53.2,4.6,-16.6],[48,10.5,-17.2]],4),.75,6),tube(K.curve([[54.8,0,-12.5],[53.2,-4.6,-16.6],[48,-10.5,-17.2]],4),.75,6)]),{color:'#5b3f3a',mat:'leather',cast:false})
 const w=[];for(const s of [1,-1]){for(let k=0;k<5;k++)w.push(tube(K.curve([[46,s*(12+k%2*3),-9-k*1.9],[52,s*38,-5-k*6+5],[44,s*(72-k*3),-9-k*11+7]],4),.38,4));for(let k=0;k<2;k++)w.push(tube(K.curve([[29,s*(15+k*4),19],[38,s*(22+k*6),36],[36,s*(30+k*9),50-k*6]],4),.32,4))}H(merge(w),{color:'#fbf9f4',mat:'plastic',cast:false})
 const tuft=[];for(let k=0;k<9;k++)tuft.push(DECOR.leaf([1,-9+k*2.2,2+Math.abs(k-4)*.6],P3.norm([.32,(k-4)*.07,1]),17+((k*7)%5)*2.2,2.6,.1,.1,3))
 look.ears=[1,-1].map(s=>[s,put(earMesh(22,46,9,0),{color:'#fff',mat:'fur',scale:.5}),put(earMesh(16,37,5,3.6),{color:'#dba79a',mat:'velvet',cast:false}),put(merge(tuft),{color:'#f6efe2',mat:'wool',cast:false})])
 // eyes: a coloured ball in a dark, almond-shaped rim, a slit that widens, a lid
 const rim=o=>[...Array(33)].map((_,k)=>{const a=k/32*2*Math.PI,u=Math.cos(a)*10.6,w=7.9*Math.sin(a)*Math.abs(Math.sin(a)),c=Math.cos(12*D),t=Math.sin(12*D),y=(u*c-w*t)*o,z=w*c+u*t;return [Math.sqrt(13*13-y*y-z*z),y,z]})
 look.eyes=[1,-1].map(s=>[s,put(blob([0,0,0],[12,12,12],18),{color:'#c9b23f',mat:'glass',rough:.08,cast:false}),put(blob([0,0,0],[1,1,1],14),{color:'#0d0d0c',mat:'glass',rough:.05,cast:false}),put(lidMesh(12.7),{color:'#fff',mat:'fur',scale:.5,cast:false}),put(blob([0,0,0],[1.5,1.5,1.5],8),{color:'#ffffff',mat:'flat',emit:.9,cast:false}),put(tube(rim(s),1.0,7,true),{color:'#2c2320',mat:'leather',cast:false})])
}
const paint=(m,c)=>{if(m.paint&&live)m.paint(c);m.color=c}
const spinY=a=>{const c=Math.cos(a*D),s=Math.sin(a*D);return [c,0,-s,0,0,1,0,0,s,0,c,0,0,0,0,1]},spinX=a=>{const c=Math.cos(a*D),s=Math.sin(a*D);return [1,0,0,0,0,c,s,0,0,-s,c,0,0,0,0,1]},size=(x,y,z)=>[x,0,0,0,0,y,0,0,0,0,z,0,0,0,0,1]
function catShow(){
 const S=poseNow();let M=flex(S)[4];look.paws.forEach((m,k)=>{const f=S.feet[k];m.model=mul(move(f[0],f[1],f[2]-9),mul(turnZ(cat.a+(k%2?-1:1)*(k>1?9:4)),spinY(cat.air?-26:-Math.min(24,f[2]-9-cat.z))))});for(const m of look.skin)refresh(m.mesh,skin.partsMesh||{p:skin.p,n:skin.n})
 M=mul(M,size(1.08,1.08,1.08));for(const m of look.head)m.model=M
 for(const [s,a,b,t] of look.ears){const back_=clamp(cat.ears,0,1.1),T=mul(M,mul(move(-3-back_*7,s*23,27-back_*3),mul(mul(turnZ(s*(18+back_*95)),spinX(-s*(20+back_*8))),spinY(back_*-46))));a.model=T;b.model=T;t.model=T}
 const shut=1-clamp(cat.eyes,0,1)
 for(const [s,e,p,l,g,o] of look.eyes){const T=mul(M,mul(move(25,s*16.8,6.5),mul(turnZ(s*21),spinY(-6))));e.model=o.model=T;p.model=mul(T,mul(move(7.6,0,0),size(4.9,1.3+cat.pupil*6.2,8.4)));g.model=mul(T,move(11.4,-2.9,4));g.visible=shut<.5;l.model=mul(T,spinY(-150+shut*138))}
}
/** A sunny room with a sofa and what a cat needs. Floor: large pale tiles. */
function room(){
 const Q=DECOR,K=DECOR_STUDY,M=Q.M,WALL='#ecd8b9',s0=seed,nh=e=>e[1]>0,eh=e=>e[0]>XE,wh=e=>e[0]<-1350,OAK='#c79a66',SEA='#7fa09a';seed=11
 Q.tiles({x0:-1350,y0:-4400,x1:XE+2000,y1:0,w:596,h:596,color:'#d5c6ae',grout:'#a99b86',gap:5,vary:.03,mat:'stone'})
 const w={color:WALL,h:2450};Q.wall({...w,from:[XE,0],to:[-1350,0]});Q.wall({...w,from:[XE,-4400],to:[XE,0],openings:[{a:4400-2520,b:4400-1080,z0:620,z1:2080}]});Q.wall({...w,from:[-1350,0],to:[-1350,-4400],color:'#dca982'})
 // the sofa, pictures and a lamp
 const [x0,y0]=SOFA.lo,[x1,y1]=SOFA.hi,mx=(x0+x1)/2;Q.sofa({at:[mx,(y0+y1)/2,0],w:x1-x0,d:y1-y0,seat:SOFA.h,back:TALL.sofa,arm:590,armW:140,fabric:SEA,pillows:['#e8b04c','#f3ead8'],legs:OAK})
 Q.picture({at:[1330,0,1560],w:420,h:560,art:'abstract',frame:OAK,colors:['#e08a5a','#e8b04c','#7fa09a','#3f5b63'],hide:nh});Q.picture({at:[1860,0,1690],w:380,h:300,art:'hills',frame:OAK,hide:nh});Q.picture({at:[1860,0,1310],w:380,h:300,art:'leaf',frame:OAK,hide:nh});Q.picture({at:[2290,0,1560],w:320,h:560,art:'lines',frame:OAK,colors:['#e08a5a','#7fa09a','#e8b04c','#3f5b63'],hide:nh})
 K.curtained({at:[XE,-1800,620],turn:-90,w:1440,h:1460,view:'garden',curtains:'#fbf4e4',drop:-40,closed:.06,rod:OAK,hide:eh});K.wallLamp({at:[2790,0,1480],on:false,hide:nh})
 // a shelf for the cat on the wall, out of reach of the robot; plants above the floor
 for(const [x,z] of [[330,1000],[760,1420]]){put(roundBox([x-190,-250,z],[x+190,0,z+24],6,2),{...Q.wood(OAK,Q.X),hide:nh});put(roundBox([x-170,-236,z+22],[x+170,-20,z+36],7,3),{color:'#efe4cf',mat:'fur',hide:nh});put(merge([x-130,x+130].map(q=>tube([[q,-4,z-130],[q,-4,z-2],[q,-200,z-2]],5,8))),{...M.iron,hide:nh})}
 Q.plant({at:[330,-120,1036],scale:.8,h:300,r:62,kind:'trailing',color:'#fbf6ea',potMat:'ceramic',trail:120,hide:nh})
 // a rug, lying flat: thin enough to walk over
 Q.rug({x0:720,y0:-2200,x1:2680,y1:-920,t:3.8,style:'diamonds',c:['#efe5d0','#d98a5c','#7fa09a','#e8b04c'],fringe:false})
 // the cat's own place, its water, its food, its tree
 K.catBed({at:[BED[0],BED[1],0],r:330,rim:46,z:10,open:[-125,35],color:'#b8875c',pad:'#f1e7d4'});K.catBowl({at:[180,-1050,0],r:78,h:39,color:'#f5efe2',water:true});K.catBowl({at:[-90,-1050,0],r:72,h:37,color:'#f5efe2',water:false,band:'#d98a5c'})
 K.catTree({at:[-620,-420,0],turn:16});K.toyMouse({at:[-230,-700,0],turn:40});K.toyMouse({at:[-476,-379,868],turn:200,color:'#c98f5a'});K.toyBall({at:[-360,-860,0],r:34,c:['#e2674f','#f3ead8','#e8b04c','#7fa09a']});Q.basket({at:[-1130,-360,0],r:150,h:260,color:'#c08f55'});K.yarn({at:[-1130,-360,0],r:128,h:240})
 Q.cabinet({at:[-1130,-1500,0],turn:90,w:1100,d:380,h:720,color:OAK,legs:140});Q.plant({at:[-1130,-1250,720],h:460,r:80,kind:'fern',color:'#fbf6ea',potMat:'ceramic'});Q.bookStack({at:[-1130,-1750,720],turn:80,n:4});Q.picture({at:[-1350,-1500,1520],turn:90,w:700,h:520,art:'hills',frame:OAK,hide:wh});Q.plant({at:[-1080,-2650,0],h:1550,kind:'monstera',r:160,color:'#d98a5c'})
 // the toy box: long and low, its lid leaning back open against the wall
 {const [x0,y0]=TOYBOX.lo,[x1,y1]=TOYBOX.hi,h=TOYBOX.h,t=7,W=Q.wood('#c98f55',Q.Y);put(merge([box([x0+2,y0+2,0],[x1-2,y1-2,6]),roundBox([x0,y0,0],[x0+t,y1,h],1.6,1),roundBox([x1-t,y0,0],[x1,y1,h],1.6,1),roundBox([x0+t,y0,0],[x1-t,y0+t,h],1.6,1),roundBox([x0+t,y1-t,0],[x1-t,y1,h],1.6,1)]),W);put(roundBox([x0+t,y0+t,6],[x1-t,y1-t,8],.8,1),{color:'#e8dcc4',mat:'velvet'})
  look.lid=[put(merge([roundBox([-(x1-x0),y0,0],[0,y1,6],2,1)]),{...Q.wood('#d49b61',Q.Y)}),put(merge([roundBox([-(x1-x0)-10,-1400,0],[-(x1-x0)+1,-1350,8],2,1)]),{color:'#ff6a00',mat:'plastic'}),put(merge([y0+50,y1-50].map(y=>cylinder([1,y-16,3],[1,y+16,3],3.4,10))),{...M.brass})]}
 Q.sunbeam({at:[1700,-1500],u:0,z:560,w:1700,h:1500,far:2600,k:.7})
 seed=s0
 // things that move from day to day
 const T=look.things
 {const g=[],e=[],F=(m,w,l)=>{g.push(P3.moved(roundBox([0,-w,0],[l,w,4],1.2,1),m));for(let y=-w+3;y<w-3;y+=6)e.push(P3.moved(box([l-.4,y,1.1],[l+.25,y+3,2.9]),m))},W=(a,b)=>g.push(roundBox(a,b,1.4,1));W([-230,-170,0],[230,170,5]);W([-230,-170,0],[-225,170,310]);W([225,-170,0],[230,170,310]);W([-230,165,0],[230,170,310]);W([-230,-170,0],[230,-165,310]);F(mul(move(230,0,308),spinY(28)),168,150);F(mul(mul(move(-230,0,308),turnZ(180)),spinY(12)),168,150);F(mul(mul(move(0,170,308),turnZ(90)),spinY(40)),226,150);F(mul(mul(move(0,-170,308),turnZ(-90)),spinY(52)),226,150)
  const ink=[];for(const s of [-1,1]){const S=mul(move(120,s*170.5,70),turnX(s<0?90:-90)),up=s<0?1:-1;for(const x of [0,34])ink.push(P3.moved(merge([box([x-2,up>0?0:-34,0],[x+2,up>0?34:0,.2]),P3.moved(DECOR.disc(0,0,.1,8,3),mul(move(x,up*36,0),turnZ(up>0?90:-90)))]),S));ink.push(P3.moved(box([-10,up>0?-8:4,0],[44,up>0?-4:8,.2]),S))}
  const hole=[-1,1].map(s=>roundBox([s*230.2-1,-42,212],[s*230.2+1,42,240],.9,3));T.carton=[put(merge(g),{color:'#c0925f',mat:'paper'}),put(merge([...e,...ink]),{color:'#7d5936',mat:'paper',cast:false}),put(merge([roundBox([-231,-28,20],[-229,28,306],.6,1),roundBox([229,-28,20],[231,28,306],.6,1)]),{color:'#dcc592',mat:'plastic',rough:.3,cast:false}),put(merge(hole),{color:'#4a3522',mat:'paper',cast:false}),put(DECOR.puff([-205,-150,5],[205,150,46],18,16,5,1.5),{color:'#7fa09a',mat:'fur'})]}
 T.chair=Q.armchair({w:656,d:656,seat:420,back:738,arm:560,armW:112,fabric:'#4a6670',pillows:['#e8b04c'],legs:OAK});T.pouf=K.pouf({r:206,h:330,color:'#e0a94a'})
}
function furnish(){
 for(const [k,list] of Object.entries(look.things)){const o=rects.find(t=>t.k===k);for(const m of list){m.visible=!!o;if(o){const w=(o.hi[0]-o.lo[0])/2,wide=w>(o.hi[1]-o.lo[1])/2;m.model=mul(move((o.lo[0]+o.hi[0])/2,(o.lo[1]+o.hi[1])/2,0),turnZ(k==='carton'&&!wide?90:k==='chair'?(o.lo[0]>2000?-50*0:0):0))}}}
 skin.parts.forEach((_,k)=>paint(look.skin[k],coat(k)));look.face.forEach((m,k)=>paint(m,coat(k)));for(const m of look.paws)paint(m,coat(2));for(const [,a] of look.ears)paint(a,coat(0));for(const e of look.eyes){paint(e[3],coat(0));paint(e[1],['#b9a53a','#8fae4a','#c98f35','#d6b83c'][state.coat||0])}
}
const stringMesh=()=>tube(toy.x.length?toy.x:[...Array(NS)].map((_,k)=>[k,0,0]),1.05,5)
function plume(l,w,bend){const P=[],I=[],n=34;for(let k=0;k<=n;k++){const u=k/n,h=w*Math.pow(Math.sin(Math.PI*Math.pow(u,.62)),.8)*(1-.20*(k%2)-.12*(k%5===0)),c=bend*u*u;P.push(l*u,-h,c+h*.25,l*u,0,c,l*u,h,c+h*.25)}for(let k=0;k<n;k++)for(const j of [0,1]){const a=3*k+j;I.push(a,a+1,a+4,a,a+4,a+3,a,a+4,a+1,a,a+3,a+4)}const N=[];for(let k=0;k<P.length/3;k++)N.push(0,0,1);return {p:P,n:N,i:I}}
function toyBuild(){
 look.rod=[put(cylinder([ROD[0]+24,0,12],[ROD[1],0,12],2.1,12),{color:'#e8d9b8',mat:'oak'}),put(cylinder([ROD[0],0,12],[ROD[0]+30,0,12],4.6,14),{color:'#ff6a00',mat:'plastic'})]
 look.string=put(stringMesh(),{color:'#f4f1ea',dynamic:true,mat:'cotton'})
 look.feather=[[0,'#2f8fb3',88,15],[34,'#e2483d',74,13],[-34,'#f2b632',78,13]].map(([a,c,l,w])=>[a,put(plume(l,w,10),{color:c,mat:'leaf'})]);look.bead=put(blob([0,0,0],[8,8,8],12),{color:'#ff6a00',mat:'plastic'})
 // the holder for the wand and the little cup of treats, both standing on the tray
 const g=[],p=x=>at(PARKM,[x,0,12]);for(const x of [88,150]){const a=p(x),f=[clamp(a[0],-70,45),clamp(a[1],-40,40)];g.push(tube([[...f,59],[f[0],f[1],80],[a[0],a[1],a[2]-6]],3.2,10),cylinder([...f,58],[...f,62],9,14));for(const s of [1,-1])g.push(tube([[a[0],a[1],a[2]-6],[a[0]+s*.8,a[1]+s*5.5,a[2]-3],[a[0]+s*1.4,a[1]+s*6,a[2]+6]],1.8,8))}
 const c=TREATP;g.push(tube([[clamp(c[0],-70,46),c[1]-6,59],[c[0],c[1],c[2]-14]],3,10),ring([c[0],c[1],c[2]-2],12,1.6,[0,0,1],24),cylinder([c[0],c[1],c[2]-14],[c[0],c[1],c[2]-12],12,22));for(let k=0;k<7;k++){const a=k/7*2*Math.PI;g.push(tube([[c[0]+12*Math.cos(a),c[1]+12*Math.sin(a),c[2]-13],[c[0]+12*Math.cos(a),c[1]+12*Math.sin(a),c[2]-2]],1.4,6))}
 look.holder=put(merge(g),{color:'#2b2f33',mat:'plastic'});look.treats=[0,1].map(k=>put(cushion([0,0,0],[7,5,5],.6,.6,10),{color:'#9a5b34',mat:'soil'}))
}
function toyShow(){
 const R=P3.robotBase(),W=wandM();for(const m of look.rod)m.model=W
 refresh(look.string.mesh,stringMesh());const f=feather(),d0=norm(sub(f,toy.x[NS-2])),d=norm([d0[0],d0[1],f[2]<16?Math.max(-.05,d0[2]*.1):d0[2]]),l=Math.abs(d[2])>.95?[0,1,0]:norm(cross([0,0,1],d)),u=cross(d,l),B=[...d,0,...l,0,...u,0,...f,1]
 look.bead.model=move(...f);look.bead.visible=true;for(const [a,m] of look.feather)m.model=mul(B,mul(turnZ(a*.55),lift(f[2]<16?0:0)))
 look.holder.model=R;look.treats.forEach((m,k)=>{const n=k===0;m.visible=n?treats[0]||treat.held||!!treat.at&&!(mind.ate&&mind.t>2.4||mind.ate&&mind.s!=='eat'):treats[1];const p=n&&treat.held?clawAt():n&&treat.at?[...treat.at,5]:at(R,add(TREATP,[n?3:-4,n?-3:4,-6]));m.model=move(...p)})
 const a=lidA.a,c=Math.cos(a*D),s=Math.sin(a*D);for(const m of look.lid)m.model=[c,0,-s,0,0,1,0,0,s,0,c,0,TOYBOX.hi[0],0,TOYBOX.h,1]
}

// ---- the page
const VIEWS={Room:{az:-73,el:23,dist:5150,at:[1740,-1230,330]},'By the floor':{az:-104,el:8,dist:3300,at:[1800,-1500,170]},'From above':{az:-90,el:87,dist:5600,at:[1750,-1350,0]},'Toy box':{az:-160,el:32,dist:1150,at:[3330,-1330,60]}}
const cam={mode:null,auto:true,shown:0}
function marks(){
 $('#pause').textContent=app.paused?'Play':'Pause';$('#follow').setAttribute('aria-pressed',cam.mode==='robot');$('#labels').setAttribute('aria-pressed',scene.showLabels);$('#over').setAttribute('aria-pressed',state.overdo)
 document.querySelectorAll('#speeds button').forEach(b=>b.setAttribute('aria-pressed',b.textContent==='×'+app.speed));document.querySelectorAll('#colors button').forEach((b,k)=>b.setAttribute('aria-pressed',k===P3.finish))
 document.querySelectorAll('#views button').forEach(b=>b.setAttribute('aria-pressed',b.textContent==='Follow the cat'&&cam.mode==='cat'))
}
const follow=m=>{cam.mode=m;cam.auto=true;if(m==='robot'){view.dist=Math.min(view.dist,2100);view.el=24}if(m==='cat'){view.dist=1050;view.el=18}marks()}
const HELLO='Press Play with the cat. The cat decides whether there is a game.'
function page(){
 P3.buttons('#views',[...Object.keys(VIEWS),'Follow the cat'],n=>{if(VIEWS[n]){Object.assign(view,VIEWS[n],{at:VIEWS[n].at.slice()});cam.mode=null;marks()}else follow('cat')})
 P3.buttons('#speeds',['×1','×2','×4'],n=>{app.speed=+n.slice(1);marks()});P3.buttons('#colors',['Clay','Sage','Graphite'],n=>{P3.finish=['Clay','Sage','Graphite'].indexOf(n);marks()})
 $('#steps').innerHTML=STEPS.map(s=>'<li>'+s+'</li>').join('')
 $('#pause').onclick=()=>{app.paused=!app.paused;marks()}
 $('#follow').onclick=()=>{cam.mode==='robot'?(cam.mode=null,marks()):follow('robot')}
 $('#labels').onclick=()=>{scene.showLabels=!scene.showLabels;marks()};$('#plus').onclick=()=>P3.zoom(1/1.2);$('#minus').onclick=()=>P3.zoom(1.2)
 $('#over').onclick=()=>{state.overdo=!state.overdo;marks();say(state.overdo?'It will now ignore the signs: fast, without pauses, and it keeps snatching the feather away.':'Back to watching the ears and the tail.')}
 $('#go').onclick=()=>{if(state.busy)return;if(toy.where==='box'||state.end&&state.end!=='asleep')deal();app.paused=false;if(!cam.mode)follow('robot');marks();P3.run(job)}
 $('#stop').onclick=()=>{if(state.busy)P3.run(halt)}
 $('#new').onclick=()=>{deal();say('Another day, another mood. '+HELLO);marks()}
 stage.addEventListener('pointermove',e=>{if(e.buttons)cam.auto=false})
 scene.labels=[{p:()=>toy.where==='back'?toy.tip:null,text:'Light wand, about 12 g, with 26 cm of string',dx:40,dy:-60},{p:()=>feather(),text:'Feather',dx:50,dy:-30},{p:()=>at(P3.robotBase(),TREATP),text:'A small cup with treats',dx:-210,dy:-70},{p:[TOYBOX.lo[0],-1375,60],text:'Box with a lid for the wand: string is dangerous for cats',dx:-330,dy:-90},{p:[BED[0],BED[1],40],text:'The cat’s own place. The way there stays open',dx:-40,dy:-90},{p:()=>[...cat.p,cat.now.cz+120],text:()=>'The cat',dx:40,dy:-60}]
 for(const l of scene.labels){if(typeof l.text==='function')l.text=l.text();const p=l.p;l.p=()=>{const w=typeof p==='function'?p():p,q=w&&P3.project(w);return q&&q[0]>0&&q[0]<stage.clientWidth&&q[1]>0&&q[1]<stage.clientHeight?w:null}}
 app.speed=1;marks();say(HELLO)
}
const DOES={aside:'Moving over',sleep:'Asleep',watch:'Watching',laze:'Lying down',stalk:'Stalking',ready:'About to pounce',leap:'In the air',hold:'Has caught it',miss:'Missed',chase:'Chasing',bat:'Batting at it',huff:'Has had enough!',off:'Walking off',rest:'On its cushion',eat:'Eating a treat'}
function route(){                                          // the cat's way out, looked up twice a second
 if(far(cat.p,BED)<350)return [];const d=far(cat.p,sim.pose);return way(cat.p,BED,112,{p:sim.pose,r:Math.min(ROBOTR,Math.max(160,d-25))})}
const TALL={sofa:830,chair:740,carton:420,pouf:340,toybox:70}
/** Whether furniture is in the way between the camera and a point. */
function hidden(p,az,el,d){const c=cs(az),e=cs(el),n=26;for(let k=1;k<=n;k++){const t=d*k/n,x=p[0]+c[0]*e[0]*t,y=p[1]+c[1]*e[0]*t,z=p[2]+e[1]*t;if(rects.some(o=>z<TALL[o.k]&&inRect(o,x,y,o.k==='carton'?130:40)))return true}return false}
function aim(ps,base,d){let best=null;for(const el of [23,36,50])for(let a=-170;a<=-10;a+=16){const s=ps.reduce((v,p)=>v+(hidden(p,a,el,d)?90:0),0)+Math.abs(wrap(a-base))*.28+Math.abs(wrap(a-view.az))*.22+(el-23)*.9;if(!best||s<best.s)best={s,a,el}}return best}
app.frame=dt=>{
 catShow();toyShow()
 const b=at(P3.robotBase(),[0,0,30]),c=[...cat.p,cat.now.cz*.7+cat.z],k=1-Math.exp(-dt/.45),d=far(b,c)
 if(cam.mode){
  const pair=d<2300&&!mind.asleep&&state.stage<5&&(state.busy||state.end),to=cam.mode==='cat'?c:pair?mix(b,c,.48):state.stage===5&&toy.held?mix(b,[TOYBOX.lo[0]+50,-1375,40],.45):b;view.at=mix(view.at,to,k)
  if(cam.auto){const s=1-Math.exp(-dt/1.1),want=cam.mode==='cat'?1050:pair?clamp(d*1.15+620,1150,3200):state.stage===5?1250:1700;view.dist+=(want-view.dist)*s
   if(performance.now()-(cam.aimed||0)>300){cam.aimed=performance.now();const box_=state.stage===5&&sim.pose[0]>2700&&cam.mode==='robot',f=feather();cam.to=aim(cam.mode==='cat'?[c]:box_?[b,[TOYBOX.lo[0],-1375,60]]:pair?[b,c,[f[0],f[1],15]]:[b],box_?-150:-112,want)}
   view.el+=(cam.to.el-view.el)*s;view.az=wrap(view.az);view.az+=clamp(wrap(cam.to.a-view.az),-60,60)*s*.8}
 }
 scene.centre=view.at.slice();scene.radius=clamp(view.dist*.72,420,2900)
 if(performance.now()-cam.shown>200){cam.shown=performance.now();if((look.rt=(look.rt+1)%3)===0){look.route=route();state.free=!!look.route}
  P3.stats([['The cat',DOES[mind.s]],['How excited it is',Math.round(mind.arousal*100)+' %'],['Its interest',Math.round(mind.interest*100)+' %'],['Catches',mind.catches+' ('+mind.leaps+(mind.leaps===1?' leap)':' leaps)')],['Its way out',far(cat.p,BED)<350?'At its cushion':state.free?'Open':'Blocked'],['Time',clock(state.time)],['Now',state.what]])}
}
app.overlay=fg=>{
 if(!scene.showLabels||!look.route||look.route.length<2)return
 fg.save();fg.setLineDash([7,6]);fg.lineWidth=2.4;fg.strokeStyle='#2f8f63';fg.beginPath();let on=false;for(const w of look.route){const q=P3.project([w[0],w[1],5]);if(!q){on=false;continue}on?fg.lineTo(q[0],q[1]):fg.moveTo(q[0],q[1]);on=true}fg.stroke();fg.restore()
}
if(live){room();catBuild();toyBuild();scene.sky='#e6e6df';scene.sun=P3.norm([.45,-.55,.95])}
deal(typeof location!=='undefined'&&/seed=(\d+)/.test(location.search||'')?+RegExp.$1:FIRST)
Object.assign(view,VIEWS.Room,{at:VIEWS.Room.at.slice(),min:260,max:9000})
if(live){page();P3.start()}
return {cat,mind,toy,state,rects,audit,deal,job,halt,report,poseNow,flex,skin,bonesOf,BIND,HOME,TREATP,TREATQ,PARKQ,FQ,way,feather,lidA,treat,treats,giveTreat,string,follow,to_,look,settle,BED,route,sight}
})()
if(typeof module!=='undefined')module.exports=CATPLAY
