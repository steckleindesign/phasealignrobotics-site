'use strict'
// A new mosaic every morning, and another when you come home: the pictures, the stock of small loose tiles, and a small robot that lays
// them one by one. Loaded after play3d.js; runs in Node without a screen too (module.exports). mm, degrees, x east, y north, z up.
// Worked out here: the layout of every picture (rows of tiles that follow the shapes), which tiles are left, where the robot stands for each
// handful, how the arm's joints get there, how far each tile ends up from its place, what it touches, and how long all of it takes.
const MOSAIC=(()=>{
const {box,roundBox,cushion,cylinder,ring,tube,merge,moved,view,scene,app,bot,TICK,mix,wrap}=P3
const live=!!gl,shown={mat:true,bins:true}
let seed=1
const rnd=()=>{seed=seed+0x6D2B79F5|0;let t=Math.imul(seed^seed>>>15,1|seed);t=t+Math.imul(t^t>>>7,61|t)^t;return ((t^t>>>14)>>>0)/4294967296}
const between=(a,b)=>a+(b-a)*rnd(),chance=p=>rnd()<p,pick=a=>a[Math.floor(rnd()*a.length)]
// ================= the picture: shapes first, then rows of tiles that follow them =================
const W_=384,H_=288,S_=10,GAP=1.5,MINGAP=.7                   // the picture (mm), a whole tile, the gap aimed at and the least one allowed
const KIND={S:[S_,S_],H:[S_,4.9],Q:[4.9,4.9],T:[S_,S_]}       // whole, half and quarter tiles and corners (a whole one cut from corner to corner): length along the row, depth across it
const PAL={                                                   // the colours in the tray
 white:'#f4f1e8',cream:'#ecd9ae',sand:'#cfa873',yellow:'#efb92f',orange:'#e07b28',red:'#bb3a2b',rose:'#dd8f8b',plum:'#6e3a5c',
 ice:'#bcd9e0',sky:'#6fa9cf',blue:'#2c6aa8',navy:'#1d2f57',teal:'#1f8482',lime:'#a3b647',green:'#4d8443',pine:'#1f4a3a',brown:'#6f4529',grey:'#8f959b',black:'#24262b'}
const COLOURS=Object.keys(PAL)
const hyp=Math.hypot,TAU=2*Math.PI,lerp=(a,b,t)=>a+(b-a)*t
// ---- shapes: how far a point is from the edge, minus inside
const circ=(x0,y0,r)=>(x,y)=>hyp(x-x0,y-y0)-r
const ell=(x0,y0,a,b,t=0)=>{const c=Math.cos(t*D),s=Math.sin(t*D);return (x,y)=>{const X=c*(x-x0)+s*(y-y0),Y=-s*(x-x0)+c*(y-y0),k=hyp(X/a,Y/b),g=hyp(X/(a*a),Y/(b*b));return k<1e-6?-Math.min(a,b):k*(k-1)/g}}
/** A bar from a to b, thickness r0 at a and r1 at b. */
const bar_=(a,b,r0,r1=r0)=>{const dx=b[0]-a[0],dy=b[1]-a[1],l=dx*dx+dy*dy||1;return (x,y)=>{let t=((x-a[0])*dx+(y-a[1])*dy)/l;t=t<0?0:t>1?1:t;return hyp(x-a[0]-dx*t,y-a[1]-dy*t)-lerp(r0,r1,t)}}
const chain=(pts,r0,r1=r0)=>{const f=[];for(let k=1;k<pts.length;k++)f.push(bar_(pts[k-1],pts[k],lerp(r0,r1,(k-1)/(pts.length-1)),lerp(r0,r1,k/(pts.length-1))));return any(...f)}
const any=(...f)=>(x,y)=>{let d=1e9;for(const g of f){const v=g(x,y);if(v<d)d=v}return d}
const both=(...f)=>(x,y)=>{let d=-1e9;for(const g of f){const v=g(x,y);if(v>d)d=v}return d}
const less=(f,g)=>(x,y)=>Math.max(f(x,y),-g(x,y))
const melt=(k,...f)=>(x,y)=>{let d=1e9;for(const g of f){const v=g(x,y),h=Math.max(k-Math.abs(d-v),0)/k;d=Math.min(d,v)-h*h*k*.25}return d}
const poly=P=>(x,y)=>{let d=1e18,s=1;for(let i=0,j=P.length-1;i<P.length;j=i++){const [ax,ay]=P[i],[bx,by]=P[j],ex=bx-ax,ey=by-ay,wx=x-ax,wy=y-ay,u=(wx*ex+wy*ey)/(ex*ex+ey*ey||1),t=u<0?0:u>1?1:u,qx=wx-ex*t,qy=wy-ey*t;d=Math.min(d,qx*qx+qy*qy);const c1=y>=ay,c2=y<by,c3=ex*wy>ey*wx;if(c1&&c2&&c3||!c1&&!c2&&!c3)s=-s}return s*Math.sqrt(d)}
const under=h=>(x,y)=>(y-h(x))*.94                            // all that lies below a skyline
/** A smooth curve through points. */
function curve(P,n=8){const o=[];for(let k=0;k<P.length-1;k++){const a=P[Math.max(0,k-1)],b=P[k],c=P[k+1],d=P[Math.min(P.length-1,k+2)];for(let j=0;j<n;j++){const t=j/n;o.push([0,1].map(i=>.5*(2*b[i]+(c[i]-a[i])*t+(2*a[i]-5*b[i]+4*c[i]-d[i])*t*t+(3*b[i]-a[i]-3*c[i]+d[i])*t*t*t)))}}o.push(P[P.length-1].slice());return o}
/** A closed smooth outline. */
const blob=(P,n=7)=>{const m=P.length,o=[];for(let k=0;k<m;k++){const [a,b,c,d]=[-1,0,1,2].map(j=>P[(k+j+m)%m]);for(let j=0;j<n;j++){const t=j/n;o.push([0,1].map(i=>.5*(2*b[i]+(c[i]-a[i])*t+(2*a[i]-5*b[i]+4*c[i]-d[i])*t*t+(3*b[i]-a[i]-3*c[i]+d[i])*t*t*t)))}}return poly(o)}
/** A leaf or petal: pointed at both ends (sharp 1) or rounder. */
const leaf=(x0,y0,l,w,t)=>{const c=Math.cos(t*D),s=Math.sin(t*D),R=(l*l/4+w*w/4)/w,o=R-w/2;return (x,y)=>{const X=c*(x-x0)+s*(y-y0)-l/2,Y=-s*(x-x0)+c*(y-y0);return Math.max(hyp(X,Y+o)-R,hyp(X,Y-o)-R)}}
const wavy=(...w)=>x=>w.reduce((s,[a,l,p])=>s+a*Math.sin(x/l*TAU+p),0)

// ---- the grid: 1 mm cells, for "which shape is here" and for the distance to things
const NX=W_+1,NY=H_+1
/** Distance of every cell to the nearest one where on(k) holds (two sweeps of the exact squared-distance transform). */
function distance(on){
 const INF=1e9,f=new Float64Array(NX*NY);for(let k=0;k<f.length;k++)f[k]=on(k)?0:INF
 const n=Math.max(NX,NY),v=new Int32Array(n),z=new Float64Array(n+1),g=new Float64Array(n)
 const line=(o,st,m)=>{let k=0;for(let q=0;q<m;q++)g[q]=f[o+q*st];v[0]=0;z[0]=-INF;z[1]=INF
  for(let q=1;q<m;q++){let s;for(;;){s=((g[q]+q*q)-(g[v[k]]+v[k]*v[k]))/(2*q-2*v[k]);if(s<=z[k]&&k>0)k--;else break}if(s>z[k]){k++;v[k]=q;z[k]=s;z[k+1]=INF}else{v[k]=q}}
  k=0;for(let q=0;q<m;q++){while(z[k+1]<q)k++;const d=q-v[k];f[o+q*st]=d*d+g[v[k]]}}
 for(let y=0;y<NY;y++)line(y*NX,1,NX);for(let x=0;x<NX;x++)line(x,NX,NY)
 for(let k=0;k<f.length;k++)f[k]=Math.sqrt(f[k]);return f
}
function blur(f,r){const o=new Float64Array(f.length),go=(a,b,n,m,s,t)=>{for(let j=0;j<m;j++){let q=0;const at=k=>a[j*t+clamp(k,0,n-1)*s];for(let k=-r;k<=r;k++)q+=at(k);for(let k=0;k<n;k++){b[j*t+k*s]=q/(2*r+1);q+=at(k+r+1)-at(k-r)}}};go(f,o,NX,NY,1,NX);const p=new Float64Array(f.length);go(o,p,NY,NX,NX,1);return p}
const sample=(f,x,y)=>{x=clamp(x,0,NX-1.001);y=clamp(y,0,NY-1.001);const i=x|0,j=y|0,u=x-i,v=y-j,k=j*NX+i;return (f[k]*(1-u)+f[k+1]*u)*(1-v)+(f[k+NX]*(1-u)+f[k+NX+1]*u)*v}

// ---- tiles as corner points. x, y is the middle (of the weight, for a corner piece)
const SHAPES={S:[[-1,-1],[1,-1],[1,1],[-1,1]],T:[[-2/3,-2/3],[4/3,-2/3],[-2/3,4/3]]}
const corners=(t,m=0)=>{const c=Math.cos(t.a),s=Math.sin(t.a),a=t.w/2,b=t.h/2;return (t.kind==='T'?SHAPES.T:SHAPES.S).map(([p,q])=>{let u=p*a,v=q*b;if(m){const l=t.kind==='T'?m*1.6:m;u+=Math.sign(p)*l;v+=Math.sign(q)*l}return [t.x+c*u-s*v,t.y+s*u+c*v]})}
const sides=t=>{const c=Math.cos(t.a),s=Math.sin(t.a);return t.kind==='T'?[[-c,-s],[s,-c],[(c-s)*Math.SQRT1_2,(s+c)*Math.SQRT1_2]]:[[c,s],[-s,c],[-c,-s],[s,-c]]}
/** How deep two tiles overlap once both are made m larger all round, and which way out of p. Null if they are clear of each other. */
function overlap(p,q,m=0){
 const dx=q.x-p.x,dy=q.y-p.y;if(dx*dx+dy*dy>(p.rad+q.rad+2*m)**2)return null
 let best=1e9,n=null
 if(p.kind!=='T'&&q.kind!=='T'){for(let k=0;k<2;k++){const t=k?q:p,o=k?p:q,c=Math.cos(t.a),s=Math.sin(t.a),co=Math.cos(o.a),so=Math.sin(o.a);for(let j=0;j<2;j++){const ux=j?-s:c,uy=j?c:s,e=(j?t.h:t.w)/2,r=Math.abs(co*ux+so*uy)*o.w/2+Math.abs(-so*ux+co*uy)*o.h/2,d=dx*ux+dy*uy,g=e+r+2*m-Math.abs(d);if(g<=0)return null;if(g<best){best=g;n=d<0?[-ux,-uy]:[ux,uy]}}}return {deep:best,n}}
 const P=corners(p),Q=corners(q);for(const [N,A,B,sg] of [[sides(p),P,Q,1],[sides(q),Q,P,-1]])for(const [ux,uy] of N){let a=-1e9,b=1e9;for(const [x,y] of A)a=Math.max(a,x*ux+y*uy);for(const [x,y] of B)b=Math.min(b,x*ux+y*uy);const g=a-b+2*m;if(g<=0)return null;if(g<best){best=g;n=[ux*sg,uy*sg]}}
 return {deep:best,n}
}
const tileOf=(x,y,a,kind,turned)=>{const [l,d]=KIND[kind],t={x,y,a,kind,w:turned?d:l,h:turned?l:d};t.rad=kind==='T'?S_*.75:hyp(t.w,t.h)/2;return t}
const areaOf=t=>t.w*t.h*(t.kind==='T'?.5:1)

/** Lays the rows. scene: {lines:[...], parts:[...]}; parts are painted in order, the last is on top. */
function* layTiles(sc){
 const P=sc.parts,label=new Int16Array(NX*NY).fill(-1),tiles=[],bins=new Map(),BS=16
 // most points are far from the edge of a shape: the distance says how many can be passed over at once
 P.forEach((p,n)=>{for(let y=0;y<NY;y++)for(let x=0;x<NX;){const v=p.d(x,y),m=Math.max(1,Math.floor(Math.abs(v)*.85));if(v<=0)label.fill(n,y*NX+x,y*NX+Math.min(NX,x+m));x+=m}});yield
 const key=(i,j)=>i*64+j,close=(t,r)=>{const o=[];for(let i=Math.floor((t.x-r)/BS);i<=Math.floor((t.x+r)/BS);i++)for(let j=Math.floor((t.y-r)/BS);j<=Math.floor((t.y+r)/BS);j++){const l=bins.get(key(i,j));if(l)for(const q of l)o.push(q)}return o}
 const add=t=>{const k=key(Math.floor(t.x/BS),Math.floor(t.y/BS));if(!bins.has(k))bins.set(k,[]);bins.get(k).push(t);tiles.push(t)}
 const free=(t,m)=>!close(t,18).some(q=>overlap(t,q,m/2))
 const EDGE_=1
 const within=t=>corners(t).every(([x,y])=>x>=EDGE_&&y>=EDGE_&&x<=W_-EDGE_&&y<=H_-EDGE_)
 const inside=(t,n,slack)=>{if((t.x<9||t.y<9||t.x>W_-9||t.y>H_-9)&&!within(t))return false;const e=corners(t,-slack);for(const [x,y] of e)if(x<EDGE_||y<EDGE_||x>W_-EDGE_||y>H_-EDGE_)return false
  const pts=[[t.x,t.y],...e,...e.map((q,k)=>[(q[0]+e[(k+1)%e.length][0])/2,(q[1]+e[(k+1)%e.length][1])/2])];return pts.every(([x,y])=>label[Math.round(y)*NX+Math.round(x)]===n)}
 const tint=(t,p,n)=>{t.part=n;t.want=typeof p.c==='function'?p.c(t.x,t.y,t):p.c;return t}
 // single tiles and lines come first: eyes, beaks, stems, stars. Everything else has to fit round them.
 for(const l of sc.lines||[]){
  if(l.at){const t=tileOf(l.at[0],l.at[1],(l.a||0)*D,l.kind||'Q');t.line=true;t.want=l.c;if(within(t)&&free(t,MINGAP))add(t);continue}
  const q=l.pts,len=[0];for(let k=1;k<q.length;k++)len.push(len[k-1]+hyp(q[k][0]-q[k-1][0],q[k][1]-q[k-1][1]))
  const at_=s=>{let k=1;while(k<len.length-1&&len[k]<s)k++;const u=(s-len[k-1])/(len[k]-len[k-1]||1);return [lerp(q[k-1][0],q[k][0],u),lerp(q[k-1][1],q[k][1],u),Math.atan2(q[k][1]-q[k-1][1],q[k][0]-q[k-1][0])]}
  const total=len[len.length-1],w=KIND[l.kind||'H'][0]+(l.gap??GAP),n=Math.max(1,Math.round(total/w));for(let k=0;k<n;k++){const c=(k+.5)/n*total,a0=at_(Math.max(0,c-4)),a1=at_(Math.min(total,c+4)),m=at_(c),t=tileOf(m[0],m[1],Math.atan2(a1[1]-a0[1],a1[0]-a0[0]),l.kind||'H');t.line=true;t.want=typeof l.c==='function'?l.c(t.x,t.y,k/n):l.c;if(within(t)&&free(t,MINGAP))add(t)}
 }
 const order=P.map((_,n)=>n).reverse()
 for(const n of order){
  const p=P[n];let x0=NX,x1=-1,y0=NY,y1=-1;for(let k=0;k<label.length;k++)if(label[k]===n){const x=k%NX,y=k/NX|0;if(x<x0)x0=x;if(x>x1)x1=x;if(y<y0)y0=y;if(y>y1)y1=y}if(x1<0)continue
  x0=Math.max(0,x0-8);y0=Math.max(0,y0-8);x1=Math.min(W_,x1+8);y1=Math.min(H_,y1+8)
  // the field: its lines of equal value are the rows
  let F;if(typeof p.rows==='function'){F=new Float64Array(NX*NY);for(let y=y0;y<=y1;y++)for(let x=x0;x<=x1;x++)F[y*NX+x]=p.rows(x,y)}
  else if(p.rows==='round'){const L=label;F=distance(k=>L[k]>n);F=blur(F,2)}                  // rows round whatever stands in front
  else{F=new Float64Array(NX*NY);for(let y=y0;y<=y1;y++)for(let x=x0;x<=x1;x++)F[y*NX+x]=-p.d(x,y);if(p.soft)F=blur(F,p.soft)}   // rows along its own edge
  const grad=(x,y)=>{const e=1.5,gx=(sample(F,x+e,y)-sample(F,x-e,y))/(2*e),gy=(sample(F,x,y+e)-sample(F,x,y-e))/(2*e);return [gx,gy]}
  const slack=p.slack??1.1,here=(x,y)=>x>=0&&y>=0&&x<=W_&&y<=H_&&label[Math.round(y)*NX+Math.round(x)]===n
  const kind=p.kind||'S',depth=KIND[kind][1],pitch=depth+GAP,used=new Uint8Array(NX*NY)
  let base=0
  const snap=(x,y,v)=>{for(let k=0;k<3;k++){const g=grad(x,y),m=g[0]*g[0]+g[1]*g[1];if(m<.05)return null;const e=clamp((v-sample(F,x,y))/m,-3,3);x+=g[0]*e;y+=g[1]*e}return [x,y]}
  let lo=1e9,hi=-1e9;for(let k=0;k<label.length;k++)if(label[k]===n){if(F[k]<lo)lo=F[k];if(F[k]>hi)hi=F[k]}
  const first=(p.first??0)+depth/2+(p.rows&&p.rows!=='round'?GAP/2:GAP/2),rows=[];for(let v=(p.rows&&p.rows!=='round')?Math.floor(lo/pitch)*pitch+first:first;v<hi+pitch;v+=pitch)rows.push(v)
  if(p.back)rows.reverse()
  yield;const byRow=rows.map(()=>[]);for(let k=0;k<label.length;k++)if(label[k]===n){const j=Math.round((F[k]-Math.min(...[rows[0],rows[rows.length-1]]))/pitch),q=p.back?rows.length-1-j:j;if(q>=0&&q<rows.length&&Math.abs(F[k]-rows[q])<=.6)byRow[q].push(k)}
  for(const [ri,v] of rows.entries()){yield
   for(const k0 of byRow[ri]){
    if(used[k0])continue
    const s0=snap(k0%NX,Math.floor(k0/NX),v);if(!s0||!here(...s0)){used[k0]=1;continue}
    // follow the row both ways, 1 mm at a time
    const go=sgn=>{const o=[];let x=s0[0],y=s0[1],pg=null;for(let c=0;c<2200;c++){const g=grad(x,y),l=hyp(g[0],g[1]);if(l<.2)break;const q=snap(x-g[1]/l*sgn,y+g[0]/l*sgn,v);if(!q||!here(...q))break;if(pg&&pg[0]*g[0]+pg[1]*g[1]<.35*l*hyp(...pg))break;pg=g;x=q[0];y=q[1];o.push([x,y]);if(c>8&&hyp(x-s0[0],y-s0[1])<1.01){o.closed=true;break}}return o}
    const f=go(1);let path,closed=!!f.closed;if(closed)path=[s0,...f];else path=[...go(-1).reverse(),s0,...f]
    for(const [x,y] of path)for(let a=-1;a<=1;a++)for(let b=-1;b<=1;b++){const i=Math.round(x)+a,j=Math.round(y)+b;if(i>=0&&j>=0&&i<NX&&j<NY)used[j*NX+i]=1}
    if(path.length<3){continue}
    placeRow(path,closed,p,n,kind,slack,grad,Math.round((v-rows[p.back?rows.length-1:0])/pitch))
   }
  }
 }
 /** Tiles along one row: as many as go in, the gaps shared out evenly. */
 function placeRow(path,closed,p,n,kind,slack,grad,row){
  const make=(s,k,turned)=>{const m=path[clamp(Math.round(s),0,path.length-1)],g=grad(m[0],m[1]);return tileOf(m[0],m[1],Math.atan2(g[1],g[0])-Math.PI/2,k,turned)}
  const ok=(t,extra)=>t&&inside(t,n,slack)&&free(t,MINGAP)&&!(extra&&extra.some(q=>overlap(t,q,MINGAP/2)))
  // pieces of the row that are free, then fill each
  let s=0;const L=path.length-1
  while(s<=L){
   // the first place from here where a tile fits
   let t=null,st=s;for(;st<=L;st+=1){t=make(st,kind);if(ok(t))break;t=null}
   if(!t)break
   const run=[[st,t]];let q=st
   for(;;){let u=null,r=q+t.w+MINGAP-1;const end=q+t.w+GAP+3;for(;r<=Math.min(L,end);r+=.5){u=make(r,kind);if(ok(u,[run[run.length-1][1]].concat(closed?[run[0][1]]:[])))break;u=null}if(!u)break;run.push([r,u]);q=r}
   // how much further could the last one go? share that out
   let more=0;for(let e=.5;e<t.w&&q+e<=L;e+=.5){const u=make(q+e,kind);if(!inside(u,n,slack)||!free(u,MINGAP)||closed&&run.length>1&&overlap(u,run[0][1],MINGAP/2))break;more=e}
   if(run.length>1){const f=Math.min(more/(run.length-1),closed?9:1.4);const moved=run.map(([r],k)=>make(r+f*k,kind));if(moved.every((u,k)=>ok(u,k?[moved[k-1]]:null)))moved.forEach((u,k)=>{run[k]=[run[k][0]+f*k,u]})}
   for(const [,u] of run){u.row=row;add(tint(u,p,n))}
   s=run[run.length-1][0]+t.w*.5
  }
 }
 // smaller ones into what is still open: corners and halves, then quarters, turned the way the rows run there
 const cover=new Uint8Array(NX*NY),mark=t=>{const r=t.rad+1,N=sides(t),e=corners(t).slice(0,1)[0],lim=N.map(([a,b])=>Math.max(...corners(t).map(([x,y])=>x*a+y*b))+.6);for(let y=Math.max(0,Math.floor(t.y-r));y<=Math.min(H_,t.y+r);y++)for(let x=Math.max(0,Math.floor(t.x-r));x<=Math.min(W_,t.x+r);x++)if(N.every(([a,b],k)=>x*a+y*b<=lim[k]))cover[y*NX+x]=1}
 tiles.forEach(mark)
 for(const [kind,need,only] of [['S',4.6],['T',2.8,1],['H',2.7],['T',3],['Q',2.6]]){
  const room=distance(k=>cover[k]===1||k%NX===0||k%NX===W_||k<NX||k>=NX*H_),spots=[],tried=new Uint8Array(NX*NY);for(let k=0;k<room.length;k++)if(room[k]>=need&&label[k]>=0)spots.push(k);spots.sort((a,b)=>room[b]-room[a])
  yield;let count=0;for(const k of spots){if(cover[k]||tried[k])continue;if(++count%25===0)yield;const x=k%NX,y=Math.floor(k/NX),p=P[label[k]];if(only&&!p.tips)continue;let nb=null,nd=1e9;for(const q of close({x,y},17)){const d=hyp(q.x-x,q.y-y);if(d<nd){nd=d;nb=q}}
   const a=nb?nb.a:0;let done=null;for(const da of kind==='T'?[0,90,180,270,45,135,225,315]:kind==='H'?[0,90,45,20,-20,70,110]:[0,45,20,-20]){for(const [ox,oy] of [[0,0],[.8,0],[-.8,0],[0,.8],[0,-.8]]){const t=tileOf(x+ox,y+oy,a+da*D,kind);if(inside(t,label[k],1.6)&&free(t,MINGAP)){done=t;break}}if(done)break}
   if(done){add(tint(done,p,label[k]));done.fill=true;mark(done)}else for(const [i,j] of [[0,0],[1,0],[-1,0],[0,1],[0,-1]])tried[clamp(k+i+j*NX,0,NX*NY-1)]=1}
 }
 return tiles
}
// ================= the subjects. Every one is put together anew, with its own places, sizes and colours =================
const ramp=(names,v,noise=.5)=>names[clamp(Math.round(v*(names.length-1)+(rnd()-.5)*2*noise),0,names.length-1)]
const some=(...a)=>{let r=rnd()*a.reduce((s,[,w])=>s+w,0);for(const [n,w] of a)if((r-=w)<0)return n;return a[0][0]}
const flip=()=>rnd()<.5?-1:1
const ALL=()=>-1e3
const mirror=(f,on)=>on?(x,y)=>f(W_-x,y):f,mx=(p,on)=>on?p.map(([x,y])=>[W_-x,y]):p
/** A corner tile whose right angle points along t. */
const tip=(x,y,t,c)=>({at:[x,y],a:t-225,kind:'T',c})
const leafTip=(o,l,t,c)=>tip(o[0]+Math.cos(t*D)*(l-5.5),o[1]+Math.sin(t*D)*(l-5.5),t,c)
const SUBJECTS={
 'Moon over the sea'(){
  const x=between(95,290),y=between(196,222),r=between(29,38),h=between(88,118),side=x>W_/2?-1:1,sky=pick([['ice','sky','blue','blue','navy','navy'],['rose','rose','plum','navy','navy','navy'],['ice','teal','blue','navy','navy']]),far=hyp(Math.max(x,W_-x),y-h)
  const w=wavy([2.6,between(80,120),between(0,TAU)],[1.2,43,between(0,TAU)]),hill=wavy([9,between(170,240),between(0,TAU)],[5,90,between(0,TAU)]),land=chance(.6),bx=side>0?between(250,320):between(65,135),by=h-between(18,30),sail=pick(['red','white','orange'])
  const parts=[{d:ALL,rows:circ(x,y,r),c:(a,b)=>ramp(sky,Math.pow(clamp((hyp(a-x,b-y)-r)/(far*.62),0,1),.8),.42)}]
  if(land)parts.push({d:under(a=>h+16+hill(a)),c:()=>some(['pine',3],['teal',1]),soft:3})
  parts.push({d:under(()=>h),rows:(a,b)=>b+w(a)*clamp((h-b)/30,0,1),back:true,c:(a,b)=>{const u=(h-b)/h,wide=r*(.55+u*1.0);return Math.abs(a-x+w(b*3)*2)<wide&&rnd()<.72-.25*u?some(['cream',3],['yellow',1.4],['white',1.2]):ramp(['sky','blue','teal','navy'],u*.85+.12,.45)}})
  parts.push({d:circ(x,y,r),c:()=>some(['white',4],['cream',2.4])})
  parts.push({d:poly([[bx-31,by+9],[bx+31,by+9],[bx+19,by-8],[bx-20,by-8]]),rows:(a,b)=>b-by,first:-4,c:'brown'},{d:poly([[bx+3,by+13],[bx+3,by+72],[bx+31,by+13]]),rows:(a,b)=>b-by-13,c:sail},{d:poly([[bx-3,by+13],[bx-3,by+60],[bx-25,by+13]]),rows:(a,b)=>b-by-13,c:sail==='white'?'cream':'white'})
  const lines=[];for(let n=0;n<11;n++){const a=between(14,W_-14),b=between(h+45,H_-12);if(hyp(a-x,b-y)>r+22&&Math.abs(a-bx)>44)lines.push({at:[a,b],a:rnd()*90,c:some(['white',2],['yellow',1])})}
  return {parts,lines}
 },
 'Sun behind the hills'(){
  const x=between(110,275),y=between(118,150),r=between(30,42),pal=pick([['yellow','orange','orange','rose','rose','plum'],['cream','yellow','orange','red','plum','plum'],['cream','yellow','rose','sky','blue','blue'],['yellow','cream','ice','sky','sky','blue']]),far=hyp(Math.max(x,W_-x),H_-y)
  const p=()=>between(0,TAU),h1=wavy([14,between(210,300),p()],[5,90,p()]),h2=wavy([13,between(180,260),p()],[4,80,p()]),h3=wavy([10,between(200,320),p()],[4,110,p()]),cool=chance(.5)
  const parts=[{d:ALL,rows:circ(x,y,r),c:(a,b)=>ramp(pal,Math.pow(clamp((hyp(a-x,b-y)-r)/(far*.85),0,1),.9),.45)},{d:circ(x,y,r),c:()=>some(['white',1],['cream',2.5],['yellow',pal[0]==='cream'?2.5:.4])}]
  const hills=cool?[['blue','teal'],['teal','pine'],['pine','navy']]:[['lime','sand'],['green','lime'],['pine','green']]
  ;[[h1,118],[h2,82],[h3,42]].forEach(([h,b],k)=>parts.push({d:under(a=>b+h(a)),soft:3,c:()=>some([hills[k][0],2.6],[hills[k][1],1])}))
  const lines=[],n=2+Math.floor(rnd()*3),tx=rnd()<.5?between(28,60):between(260,300);for(let k=0;k<n;k++){const a=tx+k*between(24,30),b=44+h3(a)-10,l=between(52,88);parts.push({d:poly([[a-13,b],[a+13,b],[a+2,b+l+6],[a-2,b+l+6]]),c:()=>some(...(cool?[['navy',3],['pine',1]]:[['pine',4],['green',1]])),rows:(u,v)=>v-b,slack:2})}
  for(let k=0,m=2+Math.floor(rnd()*3),bx=x>W_/2?between(40,110):between(240,300);k<m;k++){const a=bx+k*28+between(-5,5),b=between(222,262);lines.push({at:[a-4.6,b+1.4],a:-28,kind:'H',c:'black'},{at:[a+5.2,b+1.4],a:28,kind:'H',c:'black'})}
  return {parts,lines}
 },
 'Bird on a branch'(){
  const f=chance(.5),coat=pick([['blue','blue','orange','cream'],['red','red','cream','white'],['teal','teal','yellow','cream'],['yellow','orange','cream','white'],['navy','blue','red','cream'],['plum','plum','rose','cream'],['green','lime','yellow','cream']]),X=between(172,200),Y=between(134,150),warm=['blue','teal','navy','green','plum'].includes(coat[0]),sky=warm?pick([['cream','white'],['white','cream'],['ice','white'],['cream','sand']]):pick([['ice','white'],['sky','ice'],['teal','sky'],['ice','sky']]),berry=coat[0]==='red'?'orange':pick(['red','orange']),T=between(-4,10)
  const rot=(u,v)=>{const c=Math.cos(T*D),s=Math.sin(T*D);return [X+c*u-s*v,Y+s*u+c*v]},un=(a,b)=>{const u=(f?W_-a:a)-X,v=b-Y,c=Math.cos(T*D),s=Math.sin(T*D);return [c*u+s*v,-s*u+c*v]},head=rot(50,54),tail=[rot(-46,-12),rot(-138,-50)]
  const body=melt(26,ell(...rot(0,6),62,45,24+T),circ(...head,31)),B=fn=>mirror(fn,f)
  const br=curve([[6,Y-76],[90,Y-56],[X+10,Y-51],[290,Y-62],[378,Y-40]],10),br2=curve([[262,Y-60],[312,Y-90],[350,Y-112]],8)
  const parts=[{d:ALL,rows:'round',c:(a,b,t)=>t.row===0?sky[0]:some([sky[0],5],[sky[1],1.6])}]
  parts.push({d:B(chain(br,8,5)),rows:B((a,b)=>chain(br,0)(a,b)),first:-5.75,c:()=>some(['brown',5],['sand',.5])})
  const across=(a,b)=>{const [p,q]=tail;return ((a-p[0])*(q[1]-p[1])-(b-p[1])*(q[0]-p[0]))/hyp(q[0]-p[0],q[1]-p[1])};parts.push({d:B(both(bar_(...tail,30,30),(a,b)=>Math.abs(across(a,b))-11.6)),rows:B(across),first:0,slack:2,c:(a,b,t)=>t.row%2?coat[1]:coat[0]})
  parts.push({d:B(body),c:(a,b)=>{const [u,v]=un(a,b);return u*.8-v*.6>12&&hyp(u-50,v-54)>25?coat[2]:u*.8-v*.6>39?coat[3]:some([coat[0],5],[coat[1],1])}})
  const feather=leaf(...rot(26,26),104,52,206+T);parts.push({d:B(feather),c:(a,b,t)=>t.row===0?(coat[0]==='navy'?'sky':'navy'):t.row===1?coat[2]:coat[3]})
  const eye=rot(58,62),dark=['navy','blue','plum','red','teal','green'].includes(coat[0]),lines=[{at:eye,c:dark?'white':'black',kind:'Q',a:45+T},{at:rot(86,53),c:coat[0]==='yellow'||coat[2]==='orange'?'red':'orange',kind:'T',a:-45+T-6,beak:true}]
  lines.push({pts:[rot(4,-40),rot(5,-58)],c:'brown'},{pts:[rot(22,-36),rot(23,-56)],c:'brown'})
  for(const [i,s] of [[6,1],[15,-1],[33,1],[36,-1]]){const p=br[i];if(!p||chance(.15))continue;const t=s*between(38,72),l=between(50,62),g=leaf(p[0],p[1]+s*6,l,25,t);parts.push({d:B(g),rows:B((u,v)=>-(u-p[0])*Math.sin(t*D)+(v-p[1]-s*6)*Math.cos(t*D)),slack:1.8,c:(a,b,q)=>q.row%2?'lime':'green'});lines.push({...leafTip([p[0],p[1]+s*6],l,t,'green'),leaf:t})}
  const bs=[];for(let k=0;k<4;k++){const p=br2[Math.floor(lerp(7,15,k/3))];if(p)bs.push([p[0]+(k%2?13:-13),p[1]-(k%2?4:14)])}
  for(const l of lines)if(l.at){l.at=mx([l.at],f)[0];if(f)l.a=l.leaf!==undefined?180-l.leaf-225:-l.a}else l.pts=mx(l.pts,f)
  if(f)lines[1].a=180-T+6+(-45)
  lines.push({pts:mx(br2,f),c:'brown'});for(const q of bs)for(const [a,b] of [[0,0]])lines.push({at:mx([[q[0]+a,q[1]+b]],f)[0],a:rnd()*90,kind:'S',c:berry});return {parts,lines}
 },
 Fish(){
  const f=chance(.5),n=chance(.45)?2:1,parts=[],lines=[],light=chance(.5),water=light?pick([['ice','sky','blue'],['ice','sky','teal'],['white','ice','sky']]):pick([['blue','navy','navy'],['teal','blue','navy'],['sky','blue','navy']]),w=wavy([3.4,between(120,170),between(0,TAU)],[1.2,61,between(0,TAU)])
  parts.push({d:ALL,rows:(a,b)=>b+w(a),c:(a,b)=>ramp(water,1-b/H_,.42)})
  const bed=wavy([6,190,between(0,TAU)],[2,60,1]);parts.push({d:under(a=>24+bed(a)),c:()=>some(['sand',4],['cream',1.4])})
  const wx=chance(.5)?between(28,46):between(338,356);for(let k=0;k<3;k++){const a=wx+(k-1)*22,l=between(60,130),p=between(0,TAU),pts=Array.from({length:12},(_,j)=>[a+6*Math.sin(j*.7+p),20+j/11*l]);parts.push({d:chain(pts,5.9,5.9),rows:(u,v)=>u-a-6*Math.sin((v-20)/l*11*.7+p),first:-5.75,slack:1.8,c:k%2?'green':light?'pine':'lime'})}
  const pals=[['orange','white','red','orange'],['red','cream','yellow','red'],['yellow','plum','orange','yellow'],['rose','plum','cream','plum'],['yellow','orange','red','red'],['white','orange','red','orange'],['orange','yellow','plum','plum']].sort(()=>rnd()-.5)
  const one=(X,Y,s,c,m,t)=>{
   const q=Math.cos(t*D),r=Math.sin(t*D),M=(a,b)=>{const u=(a-X)*m,v=b-Y;return [(q*u+r*v)/s,(-r*u+q*v)/s]},S=g=>(a,b)=>g(...M(a,b))*s,out=(u,v)=>[X+(q*u-r*v)*s*m,Y+(r*u+q*v)*s]
   const bodyD=melt(8,leaf(-82,0,172,104,0),ell(24,0,58,46)),tailD=poly([[-58,6],[-122,52],[-106,0],[-122,-52],[-58,-6]]),dorsal=poly(curve([[-44,30],[-30,68],[22,62],[46,34]],6)),fin2=poly([[-18,-38],[-40,-74],[22,-46]]),arcs=(u,v)=>hyp(u-150,v)
   parts.push({tips:1,d:S(tailD),rows:S((u,v)=>hyp(u+40,v)),c:c[3]},{d:S(dorsal),rows:S((u,v)=>hyp(u-2,v+30)),c:c[3]},{tips:1,d:S(fin2),rows:S((u,v)=>-v),c:c[3]})
   const way=pick(['bands','belly','scales','bands']),k0=Math.floor(rnd()*4);parts.push({d:S(bodyD),rows:S(arcs),c:(a,b,o)=>{const v=M(a,b)[1];return way==='bands'?((o.row+k0)%4<2?c[0]:c[1]):way==='belly'?(v<-12?c[1]:o.row%3===0?c[2]:c[0]):(o.row%2?c[0]:some([c[0],2],[c[1],2]))}})
   parts.push({d:S(both(bodyD,(u,v)=>arcs(u,v)-94)),rows:S(arcs),back:true,c:c[0]==='white'?'orange':c[0]},{d:S(both(bodyD,(u,v)=>Math.abs(arcs(u,v)-100)-6)),rows:S((u,v)=>arcs(u,v)-94),first:0,slack:2,c:c[2]})
   parts.push({d:S(leaf(18,-10,50,26,200)),c:c[2],rows:S((u,v)=>v+16)})
   const e=out(70,12);lines.push({at:e,c:'black',a:0,kind:'Q'});for(let k=0;k<6;k++)lines.push({at:[e[0]+8*Math.cos(k*60*D),e[1]+8*Math.sin(k*60*D)],a:k*60,kind:'Q',c:c[0]==='white'?'yellow':'white'})
   return out(98,14)}
  const m=f?-1:1;let mouth
  if(n===1)mouth=one(W_/2+m*4,between(146,160),between(1.14,1.28),pals[0],m,between(-4,10));else{mouth=one(W_/2+m*between(40,58),between(200,208),.84,pals[0],m,between(-4,6));one(W_/2-m*between(44,62),between(94,100),.8,pals[1],chance(.7)?m:-m,between(-4,6))}
  for(let k=0;k<5;k++)lines.push({at:[mouth[0]+m*(10+k*4+between(0,10)),mouth[1]+10+k*16],c:light?'white':'ice',a:between(0,90),kind:k%2?'S':'Q'})
  return {parts,lines}
 },
 'Flowers in a vase'(){
  const X=between(172,212),table=pick([47,35.5]),parts=[],lines=[]
  const [wall,pals,vase]=pick([[['ice','white'],['red','orange','yellow'],['blue','white','navy']],[['cream','white'],['red','plum','rose'],['teal','white','pine']],[['navy','blue'],['yellow','white','rose'],['white','blue','ice']],[['cream','sand'],['blue','plum','red'],['red','cream','plum']],[['teal','blue'],['white','yellow','orange'],['cream','red','sand']],[['ice','sky'],['rose','plum','white'],['plum','rose','cream']],[['pine','teal'],['rose','white','yellow'],['yellow','orange','cream']]]),tab=pick([['brown','sand'],['sand','brown']])
  parts.push({d:ALL,rows:'round',c:(a,b,t)=>t.row===0?wall[0]:some([wall[0],5],[wall[1],1.5])},{d:under(()=>table),rows:(a,b)=>-b+table,first:-.75,c:()=>some([tab[0],4],[tab[1],1])})
  const vh=between(80,90),v0=table-15,wf=between(.94,1.08),wd=curve([[0,22],[.18,35],[.45,42],[.72,31],[.88,20],[1,25]].map(([t,w])=>[w*wf,v0+t*vh]),6),V=poly([...wd.map(([w,y])=>[X+w,y]),...wd.slice().reverse().map(([w,y])=>[X-w,y])]),bands=Math.round(between(2,4))
  const N=pick([3,4,5,5]),heads=[],top=v0+vh
  for(let k=0;k<900&&heads.length<N;k++){const a=lerp(170,10,rnd()),l=between(72,136)*(a>40&&a<140?1:.9),p=[X+Math.cos(a*D)*l*1.15,top+4+Math.sin(a*D)*l*.98],r=pick(N>4?[24,29.5,29.5]:[29.5,35,35]);if(p[0]<r+7||p[0]>W_-r-7||p[1]>H_-r-6||p[1]<top+r*.8||heads.some(h=>hyp(h.p[0]-p[0],h.p[1]-p[1])<h.r+r+7))continue;heads.push({p,r,a})}
  heads.forEach(h=>{const q=curve([[X+(h.p[0]-X)*.08,top-4],[X+(h.p[0]-X)*.4,lerp(top,h.p[1],.55)],h.p],10),st=['pine','teal'].includes(wall[0])?'lime':'green';lines.push({pts:q.slice(0,-2),c:st,kind:'H'});const m=q[Math.floor(q.length*.42)],s=h.p[0]>X?-1:1,t=90+s*between(44,74),l=between(40,54);if(chance(.75))parts.push({d:leaf(m[0]+s*-4,m[1],l,25,t),rows:(u,v)=>-(u-m[0]+s*4)*Math.sin(t*D)+(v-m[1])*Math.cos(t*D),slack:1.8,c:(a,b,o)=>o.row%2?st:'lime'===st?'green':'lime'}),lines.push(leafTip([m[0]-s*4,m[1]],l,t,st))})
  heads.forEach((h,k)=>{const c=pals[k%3],c2=pals[(k+1)%3],mid=c==='yellow'||c2==='yellow'?'brown':'yellow',[x,y]=h.p
   if(k%3===1&&h.r>25){const m=h.r>32?9:7,t0=rnd()*60;for(let j=0;j<m;j++){const t=t0+j*360/m;for(const [q,kd,e] of [[h.r-17,'S',0],[h.r-5.2,'S',0]])lines.unshift({at:[x+Math.cos(t*D)*q,y+Math.sin(t*D)*q],a:t+e,kind:kd,c})}parts.push({d:circ(x,y,h.r-23),c:mid,slack:3})}
   else{parts.push({d:circ(x,y,h.r),c:(a,b,o)=>o.row===0?c:o.row===1?c2:mid});}})
  parts.push({d:V,rows:(a,b)=>b-v0,c:(a,b,o)=>o.row===bands?vase[1]:Math.abs(o.row-bands)===1?vase[2]:vase[0]})
  return {parts,lines}
 },
 'Snowy hills'(){
  const p=()=>between(0,TAU),day=chance(.35),sky=day?pick([['ice','sky','sky'],['cream','rose','sky']]):pick([['blue','navy','navy'],['plum','navy','navy'],['teal','navy','navy']]),h1=wavy([12,between(200,280),p()],[4,80,p()]),h2=wavy([12,between(200,280),p()],[4,90,p()]),h3=wavy([7,between(220,320),p()],[3,100,p()]),mxx=between(60,320),my=between(222,246)
  const parts=[{d:ALL,rows:circ(mxx,my,18),c:(a,b)=>ramp(sky,clamp(hyp(a-mxx,b-my)/230,0,1),.45)},{d:circ(mxx,my,between(16,22)),c:day?'yellow':()=>some(['cream',2],['white',1])}],lines=[]
  parts.push({d:under(a=>146+h1(a)),soft:3,c:()=>some(['ice',5],['sky',.8])})
  const tree=(a,b,s,snow)=>{for(let k=0;k<3;k++){const y=b+k*19*s,w=(25-k*6.5)*s;parts.push({tips:1,d:poly([[a-w,y],[a+w,y],[a,y+30*s]]),rows:(u,v)=>v-y,slack:1.8,c:(u,v,o)=>snow&&o.row===0&&k?'white':'pine'})}lines.push({at:[a,b-5.5],a:90,kind:'H',c:'brown'},tip(a,b+68*s-6,90,snow?'white':'pine'))}
  const hx=between(110,270),far=[between(24,70),between(310,360)];for(const a of far)if(chance(.8))tree(a,140+h1(a),.8,true)
  parts.push({d:under(a=>100+h2(a)),soft:3,c:()=>some(['white',5],['ice',1.5])})
  const y0=96+h2(hx)-8,s=between(.95,1.15);parts.push({d:poly([[hx-29*s,y0],[hx+29*s,y0],[hx+29*s,y0+35*s],[hx-29*s,y0+35*s]]),rows:(a,b)=>b-y0,c:pick(['red','sand','brown'])},{d:poly([[hx-39*s,y0+35*s],[hx+39*s,y0+35*s],[hx+18*s,y0+61*s],[hx-18*s,y0+61*s]]),rows:(a,b)=>b-y0-35*s,c:()=>some(['white',4],['ice',1])},{d:poly([[hx+12*s,y0+52*s],[hx+23*s,y0+52*s],[hx+23*s,y0+76*s],[hx+12*s,y0+76*s]]),c:'brown'})
  for(const q of [-15,15])lines.push({at:[hx+q*s,y0+20*s],a:0,kind:'S',c:'yellow'});lines.push({at:[hx,y0+7],a:90,kind:'H',c:'black'})
  const ts=[between(26,60),between(66,100),between(296,330),between(340,362)];for(const a of ts)if(Math.abs(a-hx)>62&&chance(.85))tree(a,84+h2(a),between(1,1.35),chance(.5))
  parts.push({d:under(a=>46+h3(a)),soft:3,c:()=>some(['white',4],['ice',2],['sky',.5])})
  for(let n=0;n<14;n++){const a=between(10,W_-10),b=between(165,H_-10);if(hyp(a-mxx,b-my)>34)lines.push({at:[a,b],a:rnd()*90,c:'white'})}
  return {parts,lines}
 },
 Fox(){
  const X=W_/2+between(-8,8),Y=between(136,146),bg=pick([['pine','green'],['navy','blue'],['ice','white'],['teal','pine'],['cream','sand'],['blue','navy']]),fur=pick([['orange','orange'],['orange','red'],['red','orange']]),night=bg[0]==='navy'||bg[0]==='blue',P=[],L=[],k=between(.96,1.06),S=g=>(a,b)=>g(Math.abs(a-X)/k,(b-Y)/k)*k
  P.push({d:ALL,rows:'round',c:(a,b,t)=>t.row===0?bg[0]:some([bg[0],5],[bg[1],1.4])})
  const ear=poly([[14,52],[76,116],[88,20]]),inner=poly([[38,56],[69,92],[74,40]]),face=poly(curve([[0,62],[42,58],[84,26],[104,-16],[62,-52],[22,-88],[0,-98]],6).concat([[-40,-98],[-40,62]])),cheek=poly(curve([[104,-16],[64,-4],[34,-22],[14,-56],[8,-72]],6).concat([[22,-90],[62,-56],[108,-20]]))
  P.push({tips:1,d:S(ear),c:(a,b,t)=>t.row===0?fur[1]:fur[0]},{d:S(inner),c:night||bg[0]==='pine'||bg[0]==='teal'?'black':'brown'})
  P.push({d:S(face),c:(a,b,t)=>some([fur[0],6],[fur[1],1]),rows:S((u,v)=>hyp(u,v+98))},{d:S(both(cheek,face)),rows:S((u,v)=>-both(cheek,face)(u,v)),c:()=>some(['white',5],['cream',1])})
  const shut=chance(.5);for(const s of [-1,1]){if(shut)L.push({pts:curve([[X+s*28*k,Y+6*k],[X+s*41*k,Y-1*k],[X+s*54*k,Y+7*k]],6),c:'black'});else L.push({at:[X+s*39*k,Y+5*k],a:s*18,kind:'S',c:'black'},{at:[X+s*49*k,Y+9*k],a:s*18,kind:'H',c:'black'})}
  L.push({at:[X-5.3,Y-86*k],a:0,kind:'S',c:'black'},{at:[X+5.3,Y-86*k],a:0,kind:'S',c:'black'},{at:[X,Y-96*k],a:0,kind:'H',c:'black'})
  const n=8+Math.floor(rnd()*7);if(night)for(let j=0;j<n;j++){const a=between(12,W_-12),b=between(40,H_-10);if(hyp(a-X,(b-Y)*1.05)>138)L.push({at:[a,b],a:rnd()*90,c:some(['white',1],['yellow',1])})}
  else for(let j=0;j<7;j++){const a=j<4?between(16,60):between(W_-60,W_-16),b=between(24,H_-24),t=between(20,160),g=leaf(a-14*Math.cos(t*D),b-14*Math.sin(t*D),40,18,t),c=bg[0]==='pine'||bg[0]==='teal'?'lime':bg[0]==='ice'?'green':'red';P.splice(1,0,{d:g,rows:(u,v)=>-(u-a)*Math.sin(t*D)+(v-b)*Math.cos(t*D),first:-5.75,slack:2,c})}
  return {parts:P,lines:L}
 },
 'Fruit on a branch'(){
  const [kind,bg]=pick([[['yellow','orange','cream'],['blue','navy']],[['yellow','orange','cream'],['teal','pine']],[['yellow','orange','cream'],['ice','white']],[['orange','red','yellow'],['navy','blue']],[['orange','red','yellow'],['ice','sky']],[['red','plum','rose'],['cream','white']],[['plum','navy','rose'],['cream','sand']],[['yellow','orange','cream'],['sky','ice']]]),f=chance(.5),B=g=>mirror(g,f),P=[{d:ALL,rows:'round',c:(a,b,t)=>t.row===0?bg[0]:some([bg[0],6],[bg[1],1.3])}],L=[],lemon=kind[0]==='yellow'
  const br=curve([[4,between(222,240)],[110,between(228,242)],[220,between(206,226)],[330,between(222,238)],[382,between(200,214)]],10),n=pick([2,3,3]),spots=(n===3?[74,186,296]:[116,262]).map(a=>a+between(-10,10)),big=n===2?1.3:1.08;P.push({d:B(chain(br,6.2,5.6)),rows:B(chain(br,0)),first:-5.75,slack:1.8,c:'brown'})
  const at_=a=>br.reduce((m,p)=>Math.abs(p[0]-a)<Math.abs(m[0]-a)?p:m),fruit=[]
  for(const a of spots){const p=at_(a),s=big*between(.96,1.1),l=between(18,p[1]-92*s),q=[a+between(-8,8),p[1]-l-38*s];fruit.push([q,s]);L.push({pts:mx([[p[0],p[1]-8],[q[0],q[1]+40*s]],f),c:'brown'})}
  const dark=['ice','cream','sky'].includes(bg[0]);for(const [i,s] of [[4,1],[8,-1],[13,1],[17,-1],[22,1],[26,-1],[32,1],[36,-1]]){const p=br[i];if(!p)continue;const t=s*between(36,66),l=between(58,76),w=between(25,34),o=[p[0],p[1]+s*7],g=leaf(...o,l,w,t);if(s<0&&fruit.some(([q,z])=>hyp(o[0]+Math.cos(t*D)*l*.6-q[0],o[1]+Math.sin(t*D)*l*.6-q[1])<44*z))continue;P.push({d:B(g),rows:B((u,v)=>-(u-o[0])*Math.sin(t*D)+(v-o[1])*Math.cos(t*D)),slack:1.8,c:(a,b,q)=>q.row%2?(dark?'green':'lime'):dark?'pine':'green'});{const e=leafTip(o,l,f?180-t:t,dark?'pine':'green'),z=[o[0]+Math.cos(t*D)*(l-5.5),o[1]+Math.sin(t*D)*(l-5.5)];e.at=mx([z],f)[0];L.push(e)}}
  for(const [q,s] of fruit){const t=between(-18,18),c=Math.cos(t*D),n_=Math.sin(t*D),body=lemon?melt(14,ell(q[0],q[1],30*s,37*s,t),circ(q[0]+n_*41*s,q[1]-c*41*s,6*s)):circ(q[0],q[1],35*s);P.push({d:B(body),c:(a,b)=>{const u=(f?W_-a:a)-q[0],v=b-q[1];return u-v*.7>21*s?kind[1]:hyp(u+11*s,v-13*s)<10?kind[2]:kind[0]}})}
  return {parts:P,lines:L}
 },
 'Butterfly'(){
  const X=W_/2+between(-10,10),Y=H_/2+between(-4,4),T=between(-16,16),pal=pick([['orange','yellow','navy'],['blue','sky','navy'],['plum','rose','navy'],['red','orange','plum'],['teal','lime','navy'],['yellow','white','brown']]),bg=pick([['ice','white','sky'],['cream','white','cream'],['lime','green','lime'],['rose','cream','rose']]),k1=between(.94,1.06)
  const M=(a,b)=>{const c=Math.cos(T*D),s=Math.sin(T*D),u=a-X,v=b-Y;return [c*u+s*v,-s*u+c*v]},O=(u,v)=>{const c=Math.cos(T*D),s=Math.sin(T*D);return [X+c*u-s*v,Y+s*u+c*v]},S=g=>(a,b)=>{const [u,v]=M(a,b);return g(Math.abs(u),v)}
  const up_=blob([[7,10],[44,62],[98,92],[134,78],[128,38],[84,8],[30,0]].map(([u,v])=>[u*k1,v])),lo_=blob([[7,-4],[50,-2],[92,-24],[94,-64],[62,-92],[34,-70],[12,-34]].map(([u,v])=>[u*k1,v])),P=[{d:ALL,rows:'round',c:()=>some([bg[0],4],[bg[1],2],[bg[2],.8])}],L=[]
  for(const [g,c,r] of [[lo_,[62,-46],17],[up_,[88,50],18]]){P.push({d:S(g),c:(a,b)=>{const q=M(a,b),e=-g(Math.abs(q[0]),q[1]);return e<11?some([pal[2],6],[pal[0],.3]):e<23?some([pal[0],5],[pal[1],.5]):some([pal[1],3],[pal[0],1.4])}});P.push({d:S(circ(...c,r)),c:pal[2]},{d:S(circ(c[0],c[1],r-10.5)),c:pal[1]==='white'?'orange':'white',slack:3})}
  P.push({d:(a,b)=>{const [u,v]=M(a,b);return bar_([0,-44],[0,34],5.2,6.4)(u,v)},rows:(a,b)=>M(a,b)[0],first:-5.75,c:'brown'},{d:(a,b)=>{const [u,v]=M(a,b);return circ(0,44,7.6)(u,v)},c:'brown',slack:3})
  for(const s of [-1,1])L.push({pts:curve([[4*s,53],[14*s,78],[33*s,98]],8).map(q=>O(...q)),c:pal[2]})
  return {parts:P,lines:L}
 },
 'Sailing boat'(){
  const p=()=>between(0,TAU),h=between(96,112),sky=pick([['white','ice','sky'],['cream','rose','sky'],['ice','sky','sky'],['cream','yellow','orange'],['cream','rose','plum']]),w=wavy([3,between(90,130),p()],[1.2,41,p()]),X=between(140,244),m=flip(),sun=X>W_/2?between(48,84):between(300,336),sy=between(206,240),P=[{d:ALL,rows:circ(sun,sy,19),c:(a,b)=>ramp(sky,clamp((hyp(a-sun,b-sy)-20)/250,0,1),.42)}],L=[]
  P.push({d:circ(sun,sy,between(17,24)),c:sky.includes('orange')?'white':'yellow'})
  if(chance(.7)){const q=wavy([9,150,p()],[4,60,p()]);P.push({d:both(under(a=>h+20+q(a)),chance(.5)?a=>a-X+30:a=>X-a),c:()=>some(['green',3],['pine',1])})}
  P.push({d:under(()=>h),rows:(a,b)=>b+w(a)*clamp((h-b)/24,0,1),back:true,c:(a,b)=>ramp(['sky','teal','blue','navy'],(h-b)/h,.45)})
  const boat=(X,y,s,m,c,hull)=>{const R=(u,v)=>[X+m*u*s,y+v*s],along=(a,b)=>(a-X)*m/s;P.push({tips:1,d:poly([R(4,24),R(4,140),R(64,24)]),rows:(a,b)=>b-y-24*s,slack:1.6,c:(a,b,o)=>o.row%4<2?c[0]:c[1]},{tips:1,d:poly([R(-5,24),R(-5,116),R(-46,24)]),rows:(a,b)=>b-y-24*s,slack:1.6,c:c[2]},{tips:1,d:poly([R(-60,17),R(70,20),R(48,-12),R(-44,-12)]),rows:(a,b)=>-(b-y-17*s),c:(a,b,o)=>o.row===0?c[0]==='white'?'white':'cream':hull});L.push(tip(...R(9,143),90,c[1]))}
  const light=sky[0]==='white'||sky[0]==='ice',cs=light?[['red','white','orange'],['orange','yellow','red'],['white','navy','red']]:[['white','red','cream'],['white','teal','white'],['red','cream','white']];const c=pick(cs);boat(X,h-between(34,44),between(1.02,1.12),m,c,pick(['brown','red','navy']))
  if(chance(.5)){const x2=X>W_/2?between(50,72):between(312,334);boat(x2,h-6,.44,m,['white','white','white'],'brown')}
  const bx=clamp(X+(X>W_/2?-1:1)*between(110,140),30,330);for(let k=0;k<3;k++){const a=bx+k*25-12,b=between(222,268);if(hyp(a-sun,b-sy)>42)L.push({at:[a-4.6,b+1.4],a:-26,kind:'H',c:'black'},{at:[a+5.2,b+1.4],a:26,kind:'H',c:'black'})}
  return {parts:P,lines:L}
 }
}


const NAMES=Object.keys(SUBJECTS)
// ================= the stock: so many of each colour and size, for two pictures at a time =================
const BULK={white:210,cream:200,sand:120,yellow:110,orange:130,red:110,rose:140,plum:110,ice:180,sky:180,blue:200,navy:210,teal:170,lime:90,green:130,pine:140,brown:90,black:30}
const SMALL={H:.2,T:.12,Q:.22},HAVE={};for(const c in BULK)HAVE[c]={S:BULK[c],H:Math.max(14,Math.round(BULK[c]*SMALL.H)),T:Math.max(6,Math.round(BULK[c]*SMALL.T)),Q:Math.max(14,Math.round(BULK[c]*SMALL.Q))}
const KINDS=['S','H','T','Q']
/** What to take when a colour runs out, the most alike first. */
const NEAR={white:['cream','ice'],cream:['white','sand','ice'],sand:['cream','rose','brown'],yellow:['orange','cream','sand'],orange:['yellow','red','sand'],red:['orange','plum','brown'],rose:['cream','sand','plum'],plum:['navy','red','blue'],ice:['white','sky','cream'],sky:['ice','blue','teal'],blue:['navy','sky','teal'],navy:['blue','plum','pine'],teal:['blue','pine','sky'],lime:['green','yellow','teal'],green:['pine','lime','teal'],pine:['green','teal','navy'],brown:['sand','plum','red'],black:['navy','brown','pine']}
/** Gives every tile a colour that is still there. have[colour][kind] is what may be used. Returns how many had to change, and how much that hurts. */
function giveColours(tiles,have,parts){
 let changed=0,hurt=0;const left={};for(const c in have)left[c]={...have[c]};const size=parts.map((_,n)=>tiles.reduce((s,t)=>s+(t.part===n),0)),over=[]
 // the shapes choose first, the wide backgrounds last, from the subject outwards
 const rank=t=>t.line?0:size[t.part]<150?1:2+(t.row??3)*.05+rnd()*.06
 for(const t of tiles.map(t=>[rank(t),t]).sort((a,b)=>a[0]-b[0]).map(q=>q[1])){if(left[t.want][t.kind]>0){left[t.want][t.kind]--;t.col=t.want}else over.push(t)}
 for(const t of over){const seen=new Set([t.want]);let ring=[t.want],depth=0;t.col=null;while(!t.col&&ring.length){depth++;const next=[];for(const c of ring)for(const d of NEAR[c])if(!seen.has(d)){seen.add(d);next.push(d)}for(const c of next)if(left[c][t.kind]>0){left[c][t.kind]--;t.col=c;break}ring=next}changed++;hurt+=t.col?(depth-1)*(t.line||size[t.part]<150?3:1)+(t.line||size[t.part]<150?1:.05):50}
 return {changed,hurt}
}
// ================= where things are: two mats side by side, one tray in front of them. mm, x east, y north, z up =================
const THICK=2.5,ORX=[-277-W_/2,277-W_/2],OY=18,MARGIN=18       // tile thickness; where each picture starts; the bare edge of a mat
const TY0=-350,TDEEP=40,TWALL=27                              // the tray: its near edge, how deep the bins are inside, how high its walls are
const PLATE=[610,-150,180]                                    // the charging plate at the end of the walkway
const SYM={S:90,H:180,Q:90,T:360}                             // turn a whole tile by 90 degrees and it looks the same
const gauss=s=>s*Math.sqrt(-2*Math.log(1-rnd()))*Math.cos(TAU*rnd()),near0=(a,m)=>a-m*Math.round(a/m)
const ERR=.6,TURN=1.3,PLATE_TURN=1.6,BADLY=.03,MISS=.04,SLIP=.004,MIXUP=.004   // the assumed hand: see the notes on the page
const EYE_ERR=.25,OFF=1.5,CROOKED=6                           // what the camera adds; from here on it lays a tile again (mm, degrees)
// ---- the tray: one bin for each colour, whole tiles on one side, small ones on the other
const ORDER=['white','cream','yellow','orange','sand','brown','red','rose','plum','black','navy','blue','sky','ice','teal','pine','green','lime'],BINS={}
const VOL={S:1,H:.49,T:.5,Q:.24},volume=n=>KINDS.reduce((s,k)=>s+n[k]*VOL[k],0)
let TLEN=0;{const w=ORDER.map(c=>Math.max(30,volume(HAVE[c])*.198));let x=-(w.reduce((s,v)=>s+v+2,0))/2;TLEN=-2*x+4;ORDER.forEach((c,k)=>{const cut=x+w[k]*.62;BINS[c]={c,x0:x,x1:x+w[k],cut,n:{S:0,H:0,T:0,Q:0},top:[],odd:[],full:volume(HAVE[c])};x+=w[k]+2})}
const level=b=>4+21*clamp(volume(b.n)/b.full/.86,0,1)
/** Which tiles lie on top of a bin: a chance sample of what is in it, each turned as it fell. */
function dress(b,part){
 const many={S:clamp(Math.floor((b.cut-b.x0)*TDEEP/175),2,12),small:clamp(Math.floor((b.x1-b.cut)*TDEEP/95),3,9)}
 for(const p of part?[part]:['S','small']){
  b.top=b.top.filter(t=>(t.kind==='S'?'S':'small')!==p);const left=p==='S'?{S:b.n.S}:{H:b.n.H,T:b.n.T,Q:b.n.Q},lo=p==='S'?b.x0:b.cut,hi=p==='S'?b.cut:b.x1,z=level(b)
  for(let n=0;n<many[p];n++){const all=Object.values(left).reduce((s,v)=>s+v,0);if(!all)break;let r=rnd()*all,k;for(k in left)if((r-=left[k])<0)break;left[k]--;let best=null;for(let j=0;j<8;j++){const q=[between(lo+6,hi-6),between(TY0-3-TDEEP+6,TY0-9)],d=Math.min(40,...b.top.map(t=>hyp(t.x-q[0],t.y-q[1])));if(!best||d>best[2])best=[...q,d]}b.top.push(tileIn(b,k,best[0],best[1],z+between(-1.2,.8)))}
 }
 shown.bins=true
}
const tileIn=(b,k,x,y,z)=>{const t=tileOf(x,y,rnd()*TAU,k);t.z=z;t.lean=[gauss(.09),gauss(.09)];t.col=b.c;t.look=b.c;t.shade=between(-1,1);const o=b.odd.findIndex(q=>q.kind===k);if(o>=0&&rnd()<1/Math.max(1,b.n[k])*6){t.look=b.odd[o].look;t.oddOne=true}return t}
/** One tile out of a bin, and another comes to light in its place. */
function takeFrom(b,t){b.n[t.kind]--;if(t.oddOne)b.odd.splice(b.odd.findIndex(q=>q.kind===t.kind),1);b.top.splice(b.top.indexOf(t),1);const p=t.kind==='S'?{S:b.n.S}:{H:b.n.H,T:b.n.T,Q:b.n.Q};for(const k in p)p[k]-=b.top.filter(q=>q.kind===k).length;const all=Object.values(p).reduce((s,v)=>s+Math.max(0,v),0);if(all>0){let r=rnd()*all,k;for(k in p)if((r-=Math.max(0,p[k]))<0)break;b.top.push(tileIn(b,k,t.x+between(-3,3),clamp(t.y+between(-3,3),TY0-3-TDEEP+6,TY0-9),level(b)))}shown.bins=true}
function putIn(b,t){b.n[t.kind]++;if(t.look!==b.c)b.odd.push({kind:t.kind,look:t.look});const w=b.top.filter(q=>(q.kind==='S')===(t.kind==='S'));if(w.length>(t.kind==='S'?13:9)||w.length>4&&rnd()<.6)b.top.splice(b.top.indexOf(pick(w)),1);const q=tileIn(b,t.kind,clamp(t.x+gauss(4),(t.kind==='S'?b.x0:b.cut)+6,(t.kind==='S'?b.cut:b.x1)-6),clamp(t.y+gauss(4),TY0-3-TDEEP+6,TY0-9),level(b));q.look=t.look;q.shade=t.shade;q.oddOne=t.look!==b.c;b.top.push(q);shown.bins=true}

// ---- the two pictures
const mats=[0,1].map(k=>({k,x:ORX[k],y:OY,tiles:[],name:'',plan:null}))
const nearTiles=(m,t,r=16)=>m.tiles.filter(q=>q!==t&&Math.abs(q.x-t.x)<r&&Math.abs(q.y-t.y)<r)
/** Where to aim: the planned place, moved a little if a neighbour already lies in the way. */
function aimAt(m,t){
 const a={...t.plan,kind:t.kind,w:t.w,h:t.h,rad:t.rad},nb=nearTiles(m,t,19);for(let n=0;n<8;n++){let any_=false;for(const q of nb){const o=overlap(a,q,.17);if(o){any_=true;a.x-=o.n[0]*o.deep*.8;a.y-=o.n[1]*o.deep*.8}}if(!any_)break}
 const d=hyp(a.x-t.plan.x,a.y-t.plan.y);if(d>2.4){a.x=t.plan.x+(a.x-t.plan.x)*2.4/d;a.y=t.plan.y+(a.y-t.plan.y)*2.4/d}return a
}
/** A tile comes down at x, y, a. Tiles are solid: it pushes a neighbour it touches, or ends up lying on it. */
function land(m,t,x,y,a){
 t.x=x;t.y=y;t.a=a;t.z=0;t.ride=false;t.lean=[gauss(.006),gauss(.006)];const nb=nearTiles(m,t,17);let worst=0;for(const q of nb){const o=overlap(t,q);if(o&&o.deep>worst)worst=o.deep}
 if(worst>1.15){t.ride=true;t.z=THICK*.6;t.lean=[gauss(.16),gauss(.16)];return 0}
 let moved=new Set();if(worst>0){let act=[t];for(let n=0;n<6&&act.length;n++){const next=new Set();for(const p of act)for(const q of nearTiles(m,p)){const o=overlap(p,q);if(!o||q.ride||p.ride)continue;const s=p===t?.55:.5;p.x-=o.n[0]*o.deep*(1-s);p.y-=o.n[1]*o.deep*(1-s);q.x+=o.n[0]*(o.deep*s+.05);q.y+=o.n[1]*(o.deep*s+.05);q.a+=gauss(.01);if(q!==t)moved.add(q);next.add(q);next.add(p)}act=[...next]}}
 return moved.size
}
const offBy=t=>[hyp(t.x-t.aim.x,t.y-t.aim.y),Math.abs(near0((t.a-t.aim.a)/D,SYM[t.kind]))]
/** The hand is not exact, and now and then it is a good deal off. */
const handErr=turned=>{const b=rnd()<BADLY?3.2:1;return [gauss(ERR)*b,gauss(ERR)*b,(gauss(TURN)+(turned?gauss(PLATE_TURN):0))*b*D]}

// ================= the robot =================
const H0=40,LEAN=[-6,-30],TIP=[98,0,-28],SHUT=15,HI=42            // height it stands at; how it leans on three feet; the tool's cup; height for carrying
const HIP=[C.HX+LEAN[0],C.HY+LEAN[1]],STRIP=H_/10,BATCH=9
const Q_OPEN=[40,112,-72,24],Q_CRADLE=[40,112,-72,SHUT],Q_LIFT=[40,100,-60,SHUT]
const SLOTS=[...[63.5,71.3,79.1,86.9,94.5].map(a=>[a,104]),...[65,74.5,84,93.5].map(a=>[a,88])],SHELF=33,SPIN=[48,108]
const spotOf=([a,r])=>[C.HX+Math.cos(a*D)*r,C.HY+Math.sin(a*D)*r]
const st={},job_={}
const say=t=>{if(st.said!==t){st.said=t;const e=live&&$('#task');if(e)e.textContent=t}}
const fast=()=>st.pace!=='real'
const hipNow=()=>{const p=at(P3.robotBase(),[C.HX,C.HY,0]);return [p[0],p[1]]}
const azTo=(h,p)=>Math.atan2(p[1]-h[1],p[0]-h[0])
const ik=(p,z)=>P3.reach(0,back(P3.robotBase(),[p[0],p[1],z]),TIP,SHUT,-58,-116,-27)
const tipNow=()=>at(mul(P3.robotBase(),frames(0,sim.arm?sim.arm.q:sim.q[0])[2]),TIP)
const armTime=(a,q,rate)=>Math.max(.12,...a.map((v,k)=>Math.abs(q[k]-v)/(k===3?260:rate)))
const BODY=[[[-69,-76,0],[66.5,76,54]],[[-59,-53,41],[59,53,58.8]],[[54.5,-12.5,41.6],[70,12.5,64.6]]]
const pointBox=(p,lo,hi)=>hyp(...[0,1,2].map(k=>Math.max(lo[k]-p[k],0,p[k]-hi[k])))
/** Is the arm with the tool clear of the robot's own body, the little shelf and the floor? */
function armOK(q){const f=frames(0,q)[2],p=at(f,TIP),b=at(f,[72,0,5]);if(p[2]<-sim.h-1||b[2]<10-sim.h)return false;const r=hyp(p[0]-C.HX,p[1]-C.HY),y=Math.atan2(p[1]-C.HY,p[0]-C.HX)/D;if(y>37&&r>76&&p[2]<SHELF-sim.h-1)return false;for(const w of [p,b,mix(p,b,.5)])for(const [lo,hi] of BODY)if(pointBox(w,lo,hi)<3)return false;return true}
function* armTo(q,rate=130){if(fast()){st.clock+=armTime(sim.arm.q,q,rate);sim.arm={...sim.arm,q:q.slice()};return}yield* P3.arm(q,rate)}
function* swing(o,rate=150){
 const a=sim.arm.q;if(fast()){yield* armTo(o,rate);return}
 const ok=(u,v)=>{const n=Math.ceil(Math.max(...u.map((x,k)=>Math.abs(v[k]-x)))/3)||1;for(let i=1;i<n;i++){const q=mix(u,v,i/n);if(!allowed(0,q)||!armOK(q))return false}return true}
 if(ok(a,o)){yield* P3.arm(o,rate);return}
 for(const v of [[a[0],70,-30],[o[0],70,-30],[45,70,-30],[45,95,-50],[a[0],40,-20],[o[0],40,-20],[60,60,0]]){const w=[...v,o[3]];if(ok(a,w)&&ok(w,o)){yield* P3.arm(w,rate);yield* P3.arm(o,rate);return}}
 st.forced++;yield* P3.armVia(o,rate)
}
const pause=function*(s){if(fast())st.clock+=s;else yield* P3.wait(s)}
/** In time-lapse a picture is held for a moment after every step; when skipping ahead nothing is held. */
const hold=function*(n){if(st.pace==='lapse')for(let k=0;k<n;k++)yield;else if(st.pace==='skip')yield}
/** Out along the arm's own direction to where it can be held high. */
const outward=(p,r)=>{const h=hipNow(),d=hyp(p[0]-h[0],p[1]-h[1]);return d>=r?p:[h[0]+(p[0]-h[0])*r/d,h[1]+(p[1]-h[1])*r/d]}
/** Carry the cup over to p and down to height z. */
function* goTo(p,z,slow=70){
 const t=tipNow(),far=hyp(t[0]-p[0],t[1]-p[1])>48||t[2]>30,hi=far?HI:Math.max(z,3)+11
 if(t[2]<hi-3){const q=ik(outward(t,far?90:66),hi);if(q)yield* swing(q,170)}
 const a=ik(outward(p,far?90:66),hi+(z>20?4:0));if(a)yield* swing(a,190)
 const q=ik(p,z);if(!q){st.noReach++;return false}yield* swing(q,slow);return true
}
function* up(h=11){const t=tipNow(),q=ik(outward(t,t[2]+h>24?89:64),t[2]+h);if(q)yield* armTo(q,140)}

// ---- standing and walking
function standAt(p,arm){                                    // put it there at once (time-lapse)
 sim.pose=p.slice();sim.v=[0,0,0];sim.order=[0,0,0];sim.air=[false,false,false,false];sim.moving=false;sim.h=H0;sim.feet=legs.map((_,i)=>[...toWorld(p,home(i)),0]);sim.from=sim.feet.map(f=>f.slice());bot.z=0
 if(arm){sim.lean=LEAN.slice();sim.leanAim=LEAN.slice();sim.arm=sim.arm||{leg:0,q:Q_LIFT.slice(),from:place(0,[...home(0),-H0])}}else{sim.lean=[0,0];sim.leanAim=null;sim.arm=null}
}
const layStand=(x,y)=>[x-28+33.8,y-79-73,90],trayStand=x=>[x+24-33.8,TY0+143,-90]
/** From where it is to a stand: first back out of the way of the tiles, then turn, then straight in. */
function route(to){
 const a=sim.pose,out=[],mat=p=>p[2]>0,turn=mat(a)!==mat(to)||hyp(a[0]-to[0],a[1]-to[1])>60
 if(turn){const lane=p=>[p[0],TY0+192,p[2]];if(Math.abs(a[1]-TY0-192)>25)out.push(lane(a));out.push(lane(to))}   // turn only on the free floor between the tray and the mats
 out.push(to);return out
}
function* walkTo(to){const t0_=st.clock;yield* walkTo_(to);tm.walkTo=(tm.walkTo||0)+st.clock-t0_;tm.n_walkTo=(tm.n_walkTo||0)+1}
function* walkTo_(to){
 if(sim.arm)yield* putDown();const pts=route(to)
 if(fast()){let a=sim.pose;for(const p of pts){const d=hyp(p[0]-a[0],p[1]-a[1]);st.clock+=Math.max(d/56,Math.abs(wrap(p[2]-a[2]))/30)+.7;st.walked+=d;a=p}st.clock+=.9;standAt(to,false);return}
 for(const [k,p] of pts.entries()){const last=k===pts.length-1;if(!last)yield* P3.walk(p,62,14,8);else yield* settle(p);st.walked+=0}
}
function* settle(to){for(let n=0;n<240*25;n++){const e=toBody(sim.pose,to),d=hyp(e[0],e[1]),a=wrap(to[2]-sim.pose[2]);if(d<.8&&Math.abs(a)<.6)break;const v=Math.min(58,d*1.9+1)/(d||1);sim.order=P3.rein([e[0]*v,e[1]*v,clamp(a*1.9,-30,30)]);yield}sim.order=[0,0,0];while(!P3.still())yield}
/** Weight onto three feet, the tool out of its rest and into the claw. */
function* pickUp(){const t0_=st.clock;yield* pickUp_();tm.pickUp=(tm.pickUp||0)+st.clock-t0_;tm.n_pickUp=(tm.n_pickUp||0)+1}
function* pickUp_(){
 if(fast()){st.clock+=1.75;standAt(sim.pose,true);st.tool='claw';sim.arm.q=Q_LIFT.slice();return}
 sim.order=[0,0,0];while(!P3.still())yield;sim.arm={leg:0,q:sim.q[0].slice(),from:sim.q[0].slice()};yield* P3.lean(LEAN)
 yield* P3.armVia(Q_OPEN,190);yield* P3.arm(Q_CRADLE,120);st.tool='claw';yield* P3.arm(Q_LIFT,160)
}
function* putDown(){const t0_=st.clock;yield* putDown_();tm.putDown=(tm.putDown||0)+st.clock-t0_;tm.n_putDown=(tm.n_putDown||0)+1}
function* putDown_(){
 if(fast()){st.clock+=2.85;st.tool='cradle';sim.arm=null;sim.leanAim=null;sim.lean=[0,0];return}
 if(st.tool==='claw'){if(st.held)return;const t=tipNow();if(t[2]<30){const q=ik(outward(t,88),HI);if(q)yield* swing(q,140)}yield* swing(Q_LIFT,170);yield* P3.arm(Q_CRADLE,130);st.tool='cradle';yield* P3.arm(Q_OPEN,150)}
 yield* P3.plantLeg()
}

// ---- one tile
const tileWorldInSlot=k=>{const p=at(P3.robotBase(),[...spotOf(SLOTS[k]),SHELF-sim.h]);return p}
/** Take hold of a tile at p. It does not always hold: then again. */
function* grab(p,z,then){
 for(let n=0;n<5;n++){if(!(yield* goTo(p,z+THICK,60)))return false;yield* pause(.35);if(n<4&&rnd()<MISS){st.missed++;yield* up(8);continue}then();yield* up(z>20?9:12);return true}
}
function* toSlot(t,k){const p=tileWorldInSlot(k);yield* goTo([p[0],p[1]],SHELF+THICK+.6,80);yield* pause(.2);t.slot=k;t.where='slot';st.held=null;st.slots[k]=t;yield* up(8)}
function* fromSlot(k){const p=tileWorldInSlot(k),t=st.slots[k];yield* grab([p[0],p[1]],SHELF,()=>{t.where='claw';st.held=t;st.slots[k]=null});return t}
const armAz=()=>{const h=hipNow(),t=tipNow();return azTo(h,t)}
/** Out of the bin: of the tiles on top, the one that already lies nearly the right way round. The arm has no wrist. */
function* pickFor(t){
 if(BINS[t.col].n[t.kind]<=0){const o=NEAR[t.col].concat(ORDER).find(c=>BINS[c].n[t.kind]>0);if(!o)return false;t.col=o;st.swapped++;return 'moved'}
 const b=BINS[t.col];let c=null,diff=0
 for(let n=0;n<7&&!c;n++){
  const h=hipNow(),want=t.relWant;let best=1e9;for(const q of b.top){if(q.kind!==t.kind||!ik([q.x,q.y],q.z+THICK))continue;const d=near0((want-(q.a-azTo(h,[q.x,q.y])))/D,SYM[t.kind]);if(Math.abs(d)<best){best=Math.abs(d);c=q;diff=d}}
  if(!c){if(b.n[t.kind]<=0)return false;st.stirs++;st.what='Stirring the bin';yield* goTo([(t.kind==='S'?b.x0+b.cut:b.cut+b.x1)/2,TY0-3-TDEEP/2],level(b)+2);yield* pause(1.2);dress(b,t.kind==='S'?'S':'small');if(n>4&&!b.top.some(q=>q.kind===t.kind&&ik([q.x,q.y],q.z+THICK))){const s=b.top.find(q=>(q.kind==='S')===(t.kind==='S'))||b.top[0];if(s){const u=tileIn(b,t.kind,s.x,s.y,s.z);b.top.push(u)}}}
 }
 if(!c)return false
 const ok=yield* grab([c.x,c.y],c.z,()=>{const h=hipNow();t.rel=c.a-azTo(h,[c.x,c.y]);t.look=c.look;t.shade=c.shade;t.where='claw';t.lean=[0,0];st.held=t;takeFrom(b,c)});if(!ok)return false
 t.turn=Math.abs(diff)>5?diff:0;return true
}
/** The little turning plate on the shelf: put the tile on it, push the rim round, take the tile again. It cannot see it there, it counts the degrees. */
function* turnTile(t,deg){
 st.what='Turning it on the plate';st.turned++;const c=at(P3.robotBase(),[...spotOf(SPIN),0]);yield* goTo([c[0],c[1]],SHELF+THICK+1,80);yield* pause(.15);t.where='plate';st.held=null;st.plate=t;const rel0=t.rel;let left=deg
 yield* up(5);const sgn=Math.sign(deg)
 while(Math.abs(left)>.5){const s=sgn*Math.min(90,Math.abs(left)),a0=azTo(hipNow(),c)-Math.PI/2*sgn*.0+Math.PI*.5-sgn*Math.abs(s)/2*D,pt=a=>[c[0]+Math.cos(a)*10.5,c[1]+Math.sin(a)*10.5];const q0=ik(pt(a0),SHELF+5);if(q0)yield* armTo(q0,120);const q1=ik(pt(a0),SHELF+1);if(q1)yield* armTo(q1,90)
  const n=Math.max(2,Math.ceil(Math.abs(s)/12));for(let k=1;k<=n;k++){const q=ik(pt(a0+s*D*k/n),SHELF+1);if(q)yield* armTo(q,60);t.rel=rel0+(deg-left+s*k/n)*D}left-=s;yield* up(4)}
 t.rel=rel0+deg*D;yield* grab([c[0],c[1]],SHELF,()=>{t.where='claw';st.held=t;st.plate=null})
}
/** Set it down, look, and lay it again if it is off. */
function* lay(m,t){
 t.aim=aimAt(m,t);let wasTurned=!!t.turn;if(t.turn){yield* turnTile(t,t.turn);t.turn=0}
 for(let n=0;n<3;n++){
  // what is still missing after the walk: the feet never stand exactly where they were meant to
  const h=hipNow(),need=near0((t.aim.a-t.rel-azTo(h,[t.aim.x,t.aim.y]))/D,SYM[t.kind]);if(Math.abs(need)>5.5&&n<2){yield* turnTile(t,need);wasTurned=true}
  if(rnd()<SLIP){                                          // it comes off on the way
   st.dropped++;st.what='Dropped one';const p=[t.aim.x+gauss(12),t.aim.y-between(16,30)];t.where='mat';t.x=p[0];t.y=p[1];t.z=0;t.a=rnd()*TAU;t.lean=[0,0];st.held=null;m.tiles.push(t);shown.mat=true;yield* pause(.8);yield* grab(p,0,()=>{t.rel=t.a-armAz();t.where='claw';st.held=t;m.tiles.splice(m.tiles.indexOf(t),1);shown.mat=true});if(t.where!=='claw'){m.tiles.splice(m.tiles.indexOf(t),1);t.where='claw';st.held=t;t.rel=t.a-armAz()}n--;continue}
  st.what='Setting it down';if(!(yield* goTo([t.aim.x,t.aim.y],THICK+.4,55))){t.where='gone';st.held=null;return false}
  const e=handErr(wasTurned);yield* pause(.3);t.where='mat';st.held=null;const az=azTo(hipNow(),[t.aim.x,t.aim.y]);m.tiles.push(t);st.pushed+=land(m,t,t.aim.x+e[0],t.aim.y+e[1],az+t.rel+e[2]);shown.mat=true
  yield* up(12);st.what='Looking at it';yield* pause(.55);yield* hold(st.beat)
  const [d,a]=offBy(t),seen=t.ride?rnd()<.95:d+gauss(EYE_ERR)>OFF||a+gauss(.8)>CROOKED;if(!seen||n===2)break
  st.again++;st.what='Laying it again';if(!(yield* grab([t.x,t.y],t.z,()=>{t.rel=t.a-azTo(hipNow(),[t.x,t.y]);t.where='claw';st.held=t;m.tiles.splice(m.tiles.indexOf(t),1);shown.mat=true})))break
  t.aim=aimAt(m,t)
 }
 return true
}

// ---- the night's work
/** Cuts a set of tiles into handfuls that can be reached from one stand: strips from side to side, nine at a time. */
function handfuls(list,y0=OY){
 const rows=new Map();for(const t of list){const k=Math.floor((t.y-y0)/STRIP);if(!rows.has(k))rows.set(k,[]);rows.get(k).push(t)}
 const out=[];for(const [k,l] of [...rows].sort((a,b)=>b[0]-a[0])){l.sort((a,b)=>a.x-b.x);let g=[];const end=()=>{if(g.length){const x=(g[0].x+g[g.length-1].x)/2;out.push({k,y:y0+(k+.5)*STRIP,x,list:g})}g=[]};for(const t of l){if(g.length>=BATCH||g.length&&t.x-g[0].x>52)end();g.push(t)}end()}
 return out
}
const tm={}
const probe=()=>{standAt(layStand(0,100),true);const o=[];for(const [a,R] of [...SLOTS,SPIN])o.push([a,R,...[33,35.5,38,42,44,46].map(z=>{const h=hipNow(),y=(a+90)*D,p=[h[0]+Math.cos(y)*R,h[1]+Math.sin(y)*R];return ik(p,z)?1:0}),armOK(ik(at(P3.robotBase(),[...spotOf([a,R]),0]),35.5)||Q_LIFT)?'ok':'X'].join());return o}
const audit={on:false,steps:0,joints:0,n:0,log:[]}
/** Shall the next piece be shown at its real pace? Now and then, so that one sees how it really moves. */
function pacing(n){if(st.pace==='skip'||!st.lapse){if(st.pace!=='skip')st.pace='real';return}st.pace=n%40===3?'real':'lapse'}
function* charge(){
 if(st.clock-st.lastCharge<CHARGE_EVERY)return;st.what='Charging';say('Back on its charging plate for a while.');if(sim.arm)yield* putDown();const p=st.pace;if(p==='real'&&st.lapse)st.pace='lapse'
 yield* walkTo(PLATE);const T=CHARGE_FOR;if(fast()){for(let k=0;k<20;k++){st.clock+=T/20;yield* hold(7)}}else yield* P3.wait(T);st.charged+=T;st.lastCharge=st.clock
}
const CHARGE_EVERY=80*60,CHARGE_FOR=15*60
/** Yesterday's picture back into the bins, nearest strip first. */
function* clear(m){
 st.stage=0;steps();st.t0=st.clock;let n=0
 while(m.tiles.length||st.slots.some(Boolean)){
  yield* charge();pacing(n);n++;const g=handfuls(m.tiles).pop();if(!g&&!st.slots.some(Boolean))break
  if(g&&!st.slots.some(Boolean)){
   const list=g.list.filter(t=>t.where==='mat');if(!list.length)continue
   st.what='Walking';say('Taking the older picture apart, nine tiles at a time.');yield* walkTo(layStand(g.x,g.y));yield* pickUp();st.what='Picking up'
   list.sort((a,b)=>a.y-b.y);for(const t of list){const k=st.slots.indexOf(null);if(k<0)break;const ok=ik([t.x,t.y],t.z+THICK)&&(yield* grab([t.x,t.y],t.z,()=>{t.rel=t.a-azTo(hipNow(),[t.x,t.y]);t.where='claw';t.lean=[0,0];st.held=t;m.tiles.splice(m.tiles.indexOf(t),1);shown.mat=true}));if(!ok){t.tries=(t.tries||0)+1;if(t.tries>4){m.tiles.splice(m.tiles.indexOf(t),1);putIn(BINS[t.col],t);st.lostOnes++}continue}yield* toSlot(t,k);if(st.pace==='real'&&st.lapse&&k>=2)st.pace='lapse';yield* hold(st.beat)}
   yield* putDown()
  }
  // to the tray, each into the bin of its colour
  const full=()=>st.slots.map((t,k)=>t&&{t,k}).filter(Boolean),bx=t=>{const b=BINS[t.put];return t.kind==='S'?(b.x0+b.cut)/2:(b.cut+b.x1)/2}
  for(const {t} of full())if(!t.put){t.put=t.look;if(rnd()<MIXUP){t.put=NEAR[t.look][0];st.mixed++}}
  st.what='To the tray';say('Sorting: each tile into the bin of its colour.')
  while(full().length){const l=full().sort((a,b)=>bx(a.t)-bx(b.t)),x0=bx(l[0].t),near_=l.filter(q=>bx(q.t)-x0<52);yield* walkTo(trayStand((x0+bx(near_[near_.length-1].t))/2));yield* pickUp();st.what='Sorting'
   for(const {k} of near_){const t=yield* fromSlot(k),b=BINS[t.put],p=[clamp(bx(t)+gauss(3),b.x0+5,b.x1-5),TY0-3-TDEEP/2];yield* goTo(p,TWALL+4,120);yield* pause(.15);t.x=p[0];t.y=p[1];st.held=null;t.col=t.put;t.put=null;putIn(b,t);t.where='bin';st.sorted++;yield* up(4);yield* hold(3)}
   yield* putDown()}
  st.clearedShare=1-m.tiles.length/st.toClear
 }
 st.tClear+=st.clock-st.t0
}
/** The new picture, far side first, walking backwards off the mat. */
function* build(m){
 st.stage=2;steps();st.t0=st.clock;const spot=t=>Object.assign(t,{x:t.plan.x,y:t.plan.y}),todo=[...handfuls(st.slots.filter(Boolean).map(spot)),...handfuls(m.plan.filter(t=>t.where==='plan').map(spot))];let n=0
 for(const g of todo){
  yield* charge();pacing(n);const stand=layStand(g.x,g.y),h=toWorld(stand,HIP);for(const t of g.list)t.relWant=t.plan.a-azTo(h,[t.plan.x,t.plan.y])
  const real=st.pace==='real';if(real&&n%80!==3&&st.lapse)st.pace='lapse'                    // sometimes the picking is shown, sometimes the laying
  const mid_=t=>{const b=BINS[t.col];return t.kind==='S'?(b.x0+b.cut)/2:(b.cut+b.x1)/2};let rest=g.list.filter(t=>t.where==='plan');say('Fetching nine tiles: '+[...new Set(rest.map(t=>t.col))].join(', ')+'.')
  while(rest.length&&st.slots.includes(null)){rest.sort((a,b)=>mid_(a)-mid_(b));const x0=mid_(rest[0]),here=rest.filter(t=>mid_(t)-x0<52);rest=rest.filter(t=>!here.includes(t));st.what='To the tray';yield* walkTo(trayStand((x0+mid_(here[here.length-1]))/2));yield* pickUp()
   for(const t of here){st.what='Choosing a tile';const k=st.slots.indexOf(null);const got=k>=0&&(yield* pickFor(t));if(got==='moved'){rest.push(t);continue}if(!got){t.where='gone';st.none++;continue}yield* toSlot(t,k);if(st.pace==='real'&&st.lapse&&st.slots.filter(Boolean).length>2)st.pace='lapse';yield* hold(3)}
   yield* putDown()}
  if(real&&st.pace!=='skip')st.pace='real'
  if(st.stage!==3){st.stage=3;steps()}say('Laying: far side first, and it walks backwards off the mat, like a tiler.');st.what='To the mat';yield* walkTo(stand);yield* pickUp()
  for(const {t,k} of st.slots.map((t,k)=>({t,k})).filter(o=>o.t).sort((a,b)=>b.t.plan.y-a.t.plan.y)){st.what='Taking the next one';const q=yield* fromSlot(k);if(q)yield* lay(m,q);st.laid=m.tiles.length;if(st.pace==='real'&&st.lapse&&t.plan&&g.list.filter(u=>u.where==='mat').length>2)st.pace='lapse'}
  yield* putDown();n++
 }
 st.tLay+=st.clock-st.t0
}
/** From wherever it was stopped: tiles in the claw go back to the shelf, the tool to its rest, four feet down. */
function* recover(){
 sim.order=[0,0,0];while(!P3.still())yield
 if(st.plate){const t=st.plate;t.where='slot';const k=st.slots.indexOf(null);t.slot=k;st.slots[k]=t;st.plate=null}
 if(st.held){const t=st.held,k=st.slots.indexOf(null);if(sim.arm&&k>=0)yield* toSlot(t,k);else{t.where='slot';t.slot=Math.max(0,k);st.slots[Math.max(0,k)]=t;st.held=null}}
 if(sim.arm)yield* putDown();else if(sim.leanAim)yield* P3.lean(null);sim.feet.forEach(f=>{f[2]=0})
}

// ---- making up the next picture: with what is left in the bins and what comes back from the older picture
let planner=null
const drain=g=>{let r;do r=g.next();while(!r.done);return r.value}
function* invent(have,name,x,y,once){
 const names=NAMES.filter(n=>!st.recent.includes(n)),tries=once?1:name?2:3;let best=null
 for(let k=0;k<tries;k++){const n=name||pick(names),sc=SUBJECTS[n](),tiles=yield* layTiles(sc),r={name:n,tiles,...giveColours(tiles,have,sc.parts)};yield;if(!best||r.hurt<best.hurt)best=r;if(best.hurt<(name?25:14))break}
 for(const t of best.tiles){t.plan={x:x+t.x,y:y+t.y,a:t.a};t.where='plan';t.look=t.col;t.shade=0;t.z=0;t.lean=[0,0]}
 best.tiles=best.tiles.filter(t=>t.col);return best
}
const available=m=>{const h={};for(const c of ORDER)h[c]={...BINS[c].n};for(const t of [...m.tiles,...st.slots.filter(Boolean)])h[t.col][t.kind]++;return h}
function think(m){planner=invent(available(m),st.wish,m.x,m.y);st.next=null}
/** A few milliseconds of making up the picture. */
function ponder(ms){if(!planner)return;const t=performance.now();do{const r=planner.next();if(r.done){planner=null;st.next=r.value;st.recent=[r.value.name,...st.recent].slice(0,5);break}}while(performance.now()-t<ms)}

const NIGHT=7.5*3600,DAY=10*3600                             // 23:00 to 06:30; 08:00 to 18:00
const STEPS=['Take the older picture apart, near side first','Sort the tiles back into the bins by colour','Make up a new picture from the tiles there are','Fetch nine tiles at a time, turned as they will lie','Lay them far side first, walking backwards off the mat','Look it over and go back to the charging plate']
function* work(){
 const m=mats[st.work];st.pace=st.pace==='skip'?'skip':'real';st.run=true;yield* recover()
 if(!st.began){st.began=true;st.clock=0;st.limit=st.when==='night'?NIGHT:DAY;st.lastCharge=0;st.toClear=Math.max(1,m.tiles.length);think(m)}
 if(st.job==='clear'){yield* clear(m);st.job='plan'}
 if(st.job==='plan'){st.stage=1;st.what='Making up a picture';while(planner){if(!live||st.pace==='skip')ponder(12);yield}m.plan=st.next.tiles;m.name=st.next.name;st.total=m.plan.length;st.changed=st.next.changed;st.job='build'}
 yield* build(m)
 st.stage=4;steps();st.what='Looking it over';st.pace=st.pace==='skip'?'skip':st.lapse?'lapse':'real';count(m)
 yield* walkTo(PLATE);finish()
}
/** What an honest look at the finished picture finds. */
function count(m){let off=0,ride=0,sum=0;for(const t of m.tiles){const d=hyp(t.x-t.plan.x,t.y-t.plan.y),a=Math.abs(near0((t.a-t.plan.a)/D,SYM[t.kind]));sum+=d;if(t.ride)ride++;else if(d>2||a>8)off++}
 let open=0;for(const t of m.plan)if(t.where!=='mat')open++;m.report={off,ride,open,mean:sum/m.tiles.length,n:m.tiles.length,wrong:m.tiles.filter(t=>t.look!==t.col).length}}
const hm=s=>{const m=Math.round(s/60);return Math.floor(m/60)+' h '+String(m%60).padStart(2,'0')+' min'}
function finish(){
 const m=mats[st.work];st.run=false;st.what='Done';st.stage=-1;st.took=st.clock;st.done=true;st.pace='real';const r=m.report,late=st.clock>st.limit
 st.history.push({name:m.name,n:r.n,took:st.clock,clear:st.tClear,lay:st.tLay,missed:st.missed,again:st.again,dropped:st.dropped,off:r.off+r.ride,open:r.open,late})
 say(m.name+': '+r.n+' tiles, '+hm(st.clock)+(late?', later than planned':'')+'. It laid '+st.again+' of them again; '+(r.off+r.ride?(r.off+r.ride)+(r.off+r.ride>1?' still lie':' still lies')+' a little crooked':'none looks crooked')+(r.open?', and '+r.open+(r.open>1?' places are':' place is')+' empty':'')+'.')
 if(live)onDone()
}
function* halt(){st.pace='real';if(st.began&&st.t0!==undefined){if(st.job==='clear')st.tClear+=st.clock-st.t0;else if(st.job==='build')st.tLay+=st.clock-st.t0}st.t0=undefined;st.what='Stopping';yield* recover();st.run=false;st.what='Stopped';say('Stopped. The tool is in its rest, the tiles it was carrying are on its shelf, and all four feet are down. Press Go on.');if(live)marks()}

const ZERO={run:false,began:false,done:false,job:'clear',clock:0,stage:-1,what:'Waiting',missed:0,again:0,dropped:0,pushed:0,turned:0,stirs:0,mixed:0,none:0,swapped:0,sorted:0,laid:0,total:0,tClear:0,tLay:0,charged:0,lastCharge:0,walked:0,forced:0,noReach:0,lostOnes:0,changed:0,clearedShare:0}
/** The next stretch of work: the mat with the older picture is done over. */
function nextShift(when,mat){Object.assign(st,ZERO,{when,work:mat,held:null,plate:null,slots:SLOTS.map(()=>null),tool:'cradle',pace:'real'})}
/** A new home, a new evening: two pictures are there already, the older one a little disturbed. The page puts these two down itself, with the hand's usual errors. */
function* dealing(s){
 st.seed=seed=(s??Math.floor(Math.random()*1e9))|0;for(let k=0;k<5;k++)rnd();Object.assign(st,{recent:[],wish:null,history:[],said:'',beat:9,lapse:st.lapse??true,days:0,next:null});planner=null
 nextShift('night',0);for(const c of ORDER){BINS[c].n={...HAVE[c]};BINS[c].top=[];BINS[c].odd=[]}
 for(const m of mats){m.tiles=[];m.report=null;m.name='';m.plan=[]}shown.mat=shown.bins=true;app.job=null;P3.teleport(...PLATE);sim.h=H0
 for(const m of mats){const p=yield* invent(available(m),null,m.x,m.y,true);st.recent=[p.name,...st.recent];m.plan=p.tiles;m.name=p.name;for(const t of p.tiles){BINS[t.col].n[t.kind]--;t.shade=between(-1,1);t.aim=t.plan;const e=handErr(false).map(v=>v*.6);t.where='mat';m.tiles.push(t);land(m,t,t.plan.x+e[0],t.plan.y+e[1],t.plan.a+e[2])}m.report=null}
 // the older one: somebody's foot, or the cat
 disturb(mats[0],Math.floor(between(1,4)));for(const c of ORDER)dress(BINS[c]);set.gait='Trot';set.rate=1.7;set.step=14;set.height=H0;set.stance=0;app.job=null;P3.teleport(...PLATE);sim.h=H0;shown.mat=true
}
const deal=s=>drain(dealing(s))
/** A foot drags across a picture: tiles are pushed along and turned, some end up on others. */
function disturb(m,times,from){let hit=0
 for(let n=0;n<times;n++){const a=from?from.slice():[m.x+between(20,W_-20),m.y+between(-10,H_*.6)],dir=between(0,TAU),l=between(35,75),b=[a[0]+Math.cos(dir)*l,a[1]+Math.sin(dir)*l],r=between(20,30)
  for(const t of m.tiles){const u=clamp(((t.x-a[0])*(b[0]-a[0])+(t.y-a[1])*(b[1]-a[1]))/(l*l),0,1),d=hyp(t.x-a[0]-(b[0]-a[0])*u,t.y-a[1]-(b[1]-a[1])*u);if(d>r)continue;const s=(1-d/r)*(1-u)*l*between(.5,1);t.x=clamp(t.x+Math.cos(dir)*s+gauss(2),m.x-14,m.x+W_+14);t.y=clamp(t.y+Math.sin(dir)*s+gauss(2),m.y-14,m.y+H_+14);t.a+=gauss(.5);if(rnd()<.35){t.z=THICK*between(.4,1);t.ride=true;t.lean=[gauss(.2),gauss(.2)]}hit++}}
 shown.mat=true;return hit}
let tick=0
app.tick=dt=>{
 if(st.run&&st.pace==='real'&&app.job)st.clock+=dt
 if(audit.on&&++tick%6===0&&st.pace==='real'&&st.run){audit.n++
  for(const [i,q] of sim.q.entries())if(sim.bad[i]||!allowed(i,q)){audit.joints++;if(audit.log.length<12)audit.log.push(['joint',i,st.what,q.map(v=>v.toFixed(0)).join(),sim.pose.map(v=>v.toFixed(0)).join()].join(' '))}
  for(const [i,f] of sim.feet.entries())if(!(sim.arm&&i===0)&&f[2]<3){const h=toWorld(sim.pose,[SX[i]*C.HX,SY[i]*C.HY]),l=hyp(h[0]-f[0],h[1]-f[1]),p=[f[0]+(h[0]-f[0])/l*8,f[1]+(h[1]-f[1])/l*8];for(const m of mats)for(const t of m.tiles)if(hyp(t.x-p[0],t.y-p[1])<13+4.5&&!t.ride){audit.steps++;if(audit.log.length<12)audit.log.push(['step',i,st.what,sim.pose.map(v=>v.toFixed(0)).join(),'tile',t.x.toFixed(0),t.y.toFixed(0),'foot',f.map(v=>v.toFixed(0)).join()].join(' '));break}}
  }
}
// ================= the picture on the screen: its own renderer, because one mesh holds all tiles and the light goes from night to morning =================
const {norm,sub,add,mulS,dot:dot3,cross}=P3
// Things are made with P3.put (so they have its materials) and then kept in a list of this page's own. adopt: takes over what the DECOR pieces have put into the scene.
const mine=[],put=(g,color,o={})=>{const q=P3.put(g,{shine:.06,...o,color});scene.objects.pop();mine.push(q);return q},adopt=()=>{const l=scene.objects.splice(0);mine.push(...l);return l}
const srgb=h=>[1,3,5].map(k=>parseInt(h.slice(k,k+2),16)/255)
const persp_=(tx,ty,n,f)=>[1/tx,0,0,0,0,1/ty,0,0,0,0,(f+n)/(n-f),-1,0,0,2*f*n/(n-f),0],ortho_=(rx,ry,n,f)=>[1/rx,0,0,0,0,1/ry,0,0,0,0,-2/(f-n),0,0,0,-(f+n)/(f-n),1]
const look_=(e,t,u_)=>{const f=norm(sub(t,e)),s=norm(cross(f,u_)),u=cross(s,f);return [s[0],u[0],-f[0],0,s[1],u[1],-f[1],0,s[2],u[2],-f[2],0,-dot3(s,e),-dot3(u,e),dot3(f,e),1]}
const LAMP=[590,455,1240],SUN=norm([-.80,-.12,.62])
/** Four kinds of light. amb: from above and from below, key: moon or sun through the window, lamp: the floor lamp, bot: the robot's own small light. */
const LIGHTS={
 night:{hi:[.105,.125,.20],lo:[.06,.06,.085],key:[.13,.19,.34],lamp:[.80,.52,.27],bot:.85,sky:'#141c33',glass:'#233a6b',glow:.9},
 morning:{hi:[.56,.55,.54],lo:[.36,.31,.27],key:[1.12,.92,.66],lamp:[0,0,0],bot:0,sky:'#efe2cf',glass:'#fff1d6',glow:.05},
 day:{hi:[.62,.64,.66],lo:[.38,.36,.33],key:[.42,.42,.40],lamp:[0,0,0],bot:.15,sky:'#dfe5e4',glass:'#eef4f7',glow:.05},
 home:{hi:[.34,.32,.36],lo:[.17,.14,.14],key:[.20,.15,.20],lamp:[1.02,.76,.48],bot:0,sky:'#3a3550',glass:'#5a5688',glow:1}
}
const light=JSON.parse(JSON.stringify(LIGHTS.home));light.skyN=srgb(light.sky);light.glassN=srgb(light.glass)
let mood='home'
function shine(dt){const to=LIGHTS[mood],k=1-Math.exp(-dt/.9),go=(a,b)=>a.map((v,j)=>v+(b[j]-v)*k);for(const n of ['hi','lo','key','lamp'])light[n]=go(light[n],to[n]);light.bot+=(to.bot-light.bot)*k;light.glow+=(to.glow-light.glow)*k;light.skyN=go(light.skyN,srgb(to.sky));light.glassN=go(light.glassN,srgb(to.glass))}
let pMain,pDepth,bodyParts;const maps={}
function prog(vs,fs){const p=gl.createProgram();for(const [type,src] of [[gl.VERTEX_SHADER,vs],[gl.FRAGMENT_SHADER,fs]]){const s=gl.createShader(type);gl.shaderSource(s,'#version 300 es\n'+src);gl.compileShader(s);if(!gl.getShaderParameter(s,gl.COMPILE_STATUS))throw Error(gl.getShaderInfoLog(s));gl.attachShader(p,s)}gl.linkProgram(p);if(!gl.getProgramParameter(p,gl.LINK_STATUS))throw Error(gl.getProgramInfoLog(p));const u={};return {p,u:n=>u[n]??(u[n]=gl.getUniformLocation(p,n))}}
function initLight(){
 pMain=prog(`layout(location=0) in vec3 vertex; layout(location=1) in vec3 normal; layout(location=2) in vec2 uv; layout(location=3) in vec3 tint;
 uniform mat4 model,vp; uniform float unit,tiles; out vec3 p,n,o,no; out vec2 t; out vec3 c0; flat out float id;
 void main(){o=vertex*unit;vec4 w=model*vec4(o,1.);p=w.xyz;n=mat3(model)*normal;no=normal;t=uv;c0=tint;id=tiles>.5?float(gl_VertexID/12):0.;gl_Position=vp*w;}`,`precision highp float; precision highp sampler2DShadow;
 in vec3 p,n,o,no,c0; in vec2 t; flat in float id; out vec4 pixel;
 uniform vec3 color,eyepos,sun,grain,hi,lo,keyC,lampC,lampP,botP,botD; uniform float smoothed,emit,botL,tiles,byuv; uniform vec4 mA,mB; uniform vec2 screen; uniform mat4 sunM,lampM; uniform sampler2DShadow sunS,lampS; uniform sampler2D noises,ao;
 const vec2 DISC[12]=vec2[](vec2(-.326,-.406),vec2(-.840,-.074),vec2(-.696,.457),vec2(-.203,.621),vec2(.962,-.195),vec2(.473,-.480),vec2(.519,.767),vec2(.185,-.893),vec2(.507,.064),vec2(.896,.412),vec2(-.322,-.933),vec2(-.792,-.598));
 vec4 N4(vec2 q){return texture(noises,q);}
 float seen(sampler2DShadow s,mat4 m,vec3 q,float e,float b){vec4 l=m*vec4(q,1.);if(l.w<=0.)return 1.;vec3 c=l.xyz/l.w*.5+.5;if(c.x<0.||c.x>1.||c.y<0.||c.y>1.||c.z>1.)return 1.;
  float an=6.283*fract(52.9829*fract(dot(gl_FragCoord.xy,vec2(.06711,.00584)))),v=0.;mat2 R=mat2(cos(an),sin(an),-sin(an),cos(an));for(int i=0;i<12;i++)v+=texture(s,vec3(c.xy+R*DISC[i]*e,c.z-b));return v/12.;}
 vec3 room(vec3 R,float r){                                  // what a glaze mirrors: floor, walls, ceiling, the window, and the lamp as a warm spot
  vec3 c=mix(lo*.75,mix(lo,hi,.7),smoothstep(-.25,.2,R.z));c=mix(c,hi*1.2,smoothstep(.25,.95,R.z));
  float w=.05+r*.55,win=smoothstep(.55+w,.55-w,abs(R.y+.15))*smoothstep(.40+w,.40-w,abs(R.z-.42))*step(R.x,0.);win*=1.-smoothstep(.03,.0,abs(R.y+.15))*(1.-r)*.8;return c+(keyC*1.3+hi*.8)*win*(1.-.75*r);}
 float ggx(vec3 N,vec3 V,vec3 L,float r,float nv){vec3 H=normalize(L+V);float al=r*r,nh=max(dot(N,H),0.),d=nh*nh*(al*al-1.)+1.,D=al*al/(3.1416*d*d+1e-5);return min(D*.25/mix(nv*max(dot(N,L),0.)+.02,1.,al*.5+.3),24.);}
 void main(){
  vec3 V=normalize(eyepos-p),N=smoothed>.5?normalize(n):normalize(cross(dFdx(p),dFdy(p)));if(dot(N,V)<0.)N=-N;
${P3.SURFACE}  if(tiles>.5){                                            // glazed clay: every tile a little differently tilted and fired, the glaze pooled and thin at the edges
   vec4 q=N4(vec2(id*.137+.21,id*.0713)),g=N4(p.xy/34.+id*.37);c=pow(c0,vec3(2.2));float flat_=smoothstep(.75,.98,Ng.z);c*=.86+.20*q.a+.10*(g.r-.5);c=mix(c*vec3(.80,.77,.74),c,.35+.65*flat_);c+=.018*g.a;
   N=normalize(Ng+flat_*vec3((q.r-.5)*.10+(N4(p.xy/21.).r-.5)*.09,(q.g-.5)*.10+(N4(p.yx/21.+.4).r-.5)*.09,0.));rough=.10+.14*q.b*q.b+.05*g.g;cav=1.;}
  float occ=texture(ao,gl_FragCoord.xy/screen).r,metal=mB.x,sheen=mB.y,nv=max(dot(N,V),.001);rough=clamp(rough,.05,1.);
  vec3 up=mix(lo,hi,.5+.5*N.z),F0=mix(vec3(tiles>.5?.05:.04),c,metal),F=F0+(max(vec3(1.-rough),F0)-F0)*pow(1.-nv,5.);vec3 aoc=mix(vec3(occ),pow(vec3(occ),vec3(1.)-c*.45),.8);
  float fg=max(dot(Ng,sun),0.),k1=max(dot(N,sun),0.);if(fg>0.)k1*=seen(sunS,sunM,p+Ng*3.,2.2/2048.,.0009);else k1=0.;
  vec3 dif=up*aoc*cav+keyC*k1*1.12*mix(1.,occ,.35),spec=room(reflect(-V,N),rough)*F*mix(1.,occ,.8)*(1.-.55*rough)+keyC*k1*ggx(N,V,sun,rough,nv)*F;
  vec3 d=lampP-p;float r=length(d);d/=r;float a1=max(dot(N,d),0.)*(.28+.72*smoothstep(.12,.62,d.z));if(a1>0.)a1*=seen(lampS,lampM,p+Ng*3.,2.2/1024.,.00035);
  vec3 L=lampC*a1*1.75e6/(r*r+4.5e5);dif+=L*mix(1.,occ,.3);spec+=L*ggx(N,V,d,max(rough,.16),nv)*F*(tiles>.5?2.6:.9);
  d=botP-p;r=length(d);d/=r;a1=max(dot(N,d),0.)*smoothstep(.45,.9,dot(-d,botD))*botL*9e3/(r*r+4e3);dif+=vec3(1.,.86,.66)*a1;spec+=vec3(1.,.86,.66)*a1*ggx(N,V,d,max(rough,.2),nv)*F*.5;
  vec3 l=c*(1.-metal*.92)*dif+spec+c*emit;l+=sheen*c*pow(1.-nv,3.)*(up*occ+keyC*k1*.6)*.9;
  float Y=dot(l,vec3(.2126,.7152,.0722));l=max(mix(vec3(Y),l,.96),0.);l=mix(l,.55+.45*(1.-exp(-(l-.55)/.45)),step(.55,l));l=mix(l,l*l*(3.-2.*l),.18*step(l,vec3(1.)));
  pixel=vec4(pow(max(l,0.),vec3(1./2.2))+(fract(52.9829*fract(dot(gl_FragCoord.xy,vec2(.06711,.00584))))-.5)/255.,1.);}`)
 // soft darkness where things meet, from a depth picture of the scene (as in play3d.js)
 const quad='out vec2 q; void main(){q=vec2(gl_VertexID&1,gl_VertexID>>1)*2.;gl_Position=vec4(q*2.-1.,0.,1.);}'
 maps.ao=prog(quad,`precision highp float; in vec2 q; uniform sampler2D z; uniform vec4 pr; uniform float radius; out vec4 o; float far(float d){return pr.w/(d*2.-1.+pr.z);} vec3 P(vec2 u){float d=far(texture(z,u).r);return vec3((u*2.-1.)*pr.xy*d,-d);}
 void main(){float raw=texture(z,q).r;if(raw>=1.){o=vec4(1);return;}vec2 px=1./vec2(textureSize(z,0));vec3 p=P(q),l=P(q-vec2(px.x,0)),r=P(q+vec2(px.x,0)),b=P(q-vec2(0,px.y)),t=P(q+vec2(0,px.y)),dx=abs(l.z-p.z)<abs(r.z-p.z)?p-l:r-p,dy=abs(b.z-p.z)<abs(t.z-p.z)?p-b:t-p,N=normalize(cross(dx,dy));
  float an=6.283*fract(52.9829*fract(dot(gl_FragCoord.xy,vec2(.06711,.00584)))),s=0.;for(int k=0;k<2;k++){float R=k==0?radius:radius*.2,sr=R/(-p.z)/pr.y*.5;for(int i=0;i<9;i++){float f=(float(i)+.5)/9.,g=an+float(i)*2.4+float(k);vec2 u=q+vec2(cos(g)*pr.y/pr.x,sin(g))*sr*f;vec3 v=P(u)-p;float d2=dot(v,v),vn=dot(v,N);s+=max(vn-.00024*-p.z-R*.02,0.)/(sqrt(d2)+1e-3)*smoothstep(R*R,0.,d2)*(k==0?1.:.8);}}
  o=vec4(pow(clamp(1.-s/18.*4.2,0.,1.),1.5));}`)
 maps.blur=prog(quad,`precision highp float; in vec2 q; uniform sampler2D z,a; uniform vec4 pr; out vec4 o; float far(float d){return pr.w/(d*2.-1.+pr.z);}
 void main(){vec2 px=1./vec2(textureSize(a,0));float d=far(texture(z,q).r),s=0.,w=0.;for(int x=-2;x<=2;x++)for(int y=-2;y<=2;y++){vec2 u=q+vec2(x,y)*px;float e=exp(-abs(far(texture(z,u).r)-d)/(d*.006+1.));s+=texture(a,u).r*e;w+=e;}o=vec4(s/w);}`)
 maps.none=gl.createVertexArray()
 pDepth=prog(`layout(location=0) in vec3 vertex; uniform mat4 model,vp; uniform float unit; void main(){gl_Position=vp*model*vec4(vertex*unit,1.);}`,`precision highp float; void main(){}`)
 for(const [k,s] of [['sun',2048],['lamp',1024]]){const t=gl.createTexture();gl.bindTexture(gl.TEXTURE_2D,t);gl.texStorage2D(gl.TEXTURE_2D,1,gl.DEPTH_COMPONENT24,s,s);for(const [a,b] of [[gl.TEXTURE_MIN_FILTER,gl.LINEAR],[gl.TEXTURE_MAG_FILTER,gl.LINEAR],[gl.TEXTURE_WRAP_S,gl.CLAMP_TO_EDGE],[gl.TEXTURE_WRAP_T,gl.CLAMP_TO_EDGE],[gl.TEXTURE_COMPARE_MODE,gl.COMPARE_REF_TO_TEXTURE],[gl.TEXTURE_COMPARE_FUNC,gl.LEQUAL]])gl.texParameteri(gl.TEXTURE_2D,a,b)
  const f=gl.createFramebuffer();gl.bindFramebuffer(gl.FRAMEBUFFER,f);gl.framebufferTexture2D(gl.FRAMEBUFFER,gl.DEPTH_ATTACHMENT,gl.TEXTURE_2D,t,0);gl.drawBuffers([gl.NONE]);gl.readBuffer(gl.NONE);maps[k]={t,f,s}}
 gl.bindFramebuffer(gl.FRAMEBUFFER,null)
 const graphite={'#bd7558':'#41464b','#484644':'#303439','#e6cfaf':'#595f65','#b04a29':'#697077'};bodyParts=robot.meshes.map(([name,c,s],i)=>{const m=P3.upload({p:cpu[i].v,i:cpu[i].f});m.colors=[c,s,graphite[c]??c].map(P3.lin);m.surface=/hip|knee|foot|micro|cam_tool|chip/.test(name)?[[4,.2,.12,.40],[0,0,1,0]]:/rim|horn/.test(name)?[[0,1,0,.30],[1,0,1,0]]:/shoe|boot|fpad/.test(name)?[[4,.3,.6,.92],[0,0,1,0]]:/lens/.test(name)?[[0,1,0,.06],[0,0,1,0]]:[[4,.28,.55,.72],[0,.1,1,0]];return m})
}
const NO=[0,0,0],brick=robot.meshes.findIndex(m=>m[0]==='brick')
/** Pictures of the size of the canvas for the soft darkness: depth, and two at half size. */
function sized(w,h){
 if(maps.w===w&&maps.h===h)return;for(const n of ['dt','a0','a1'])if(maps[n])gl.deleteTexture(maps[n]);for(const n of ['df','f0','f1'])if(maps[n])gl.deleteFramebuffer(maps[n]);maps.w=w;maps.h=h;maps.hw=Math.ceil(w/2);maps.hh=Math.ceil(h/2)
 const tex=(f,W,H)=>{const t=gl.createTexture();gl.bindTexture(gl.TEXTURE_2D,t);gl.texStorage2D(gl.TEXTURE_2D,1,f,W,H);const s=f===gl.RGBA8?gl.LINEAR:gl.NEAREST;for(const [a,b] of [[gl.TEXTURE_MIN_FILTER,s],[gl.TEXTURE_MAG_FILTER,s],[gl.TEXTURE_WRAP_S,gl.CLAMP_TO_EDGE],[gl.TEXTURE_WRAP_T,gl.CLAMP_TO_EDGE]])gl.texParameteri(gl.TEXTURE_2D,a,b);return t},buf=(at_,t)=>{const f=gl.createFramebuffer();gl.bindFramebuffer(gl.FRAMEBUFFER,f);gl.framebufferTexture2D(gl.FRAMEBUFFER,at_,gl.TEXTURE_2D,t,0);if(at_===gl.DEPTH_ATTACHMENT){gl.drawBuffers([gl.NONE]);gl.readBuffer(gl.NONE)}return f}
 maps.dt=tex(gl.DEPTH_COMPONENT24,w,h);maps.a0=tex(gl.RGBA8,maps.hw,maps.hh);maps.a1=tex(gl.RGBA8,maps.hw,maps.hh);maps.df=buf(gl.DEPTH_ATTACHMENT,maps.dt);maps.f0=buf(gl.COLOR_ATTACHMENT0,maps.a0);maps.f1=buf(gl.COLOR_ATTACHMENT0,maps.a1);gl.bindFramebuffer(gl.FRAMEBUFFER,null)
}
function passN(q,which,eye_){
 const one=(m,model,o,rgb_)=>{gl.uniformMatrix4fv(q.u('model'),false,model);gl.uniform1f(q.u('unit'),m.unit??1);if(q===pMain){gl.uniform3fv(q.u('color'),rgb_);gl.uniform1f(q.u('smoothed'),m.smooth?1:0);gl.uniform3fv(q.u('grain'),o?o.grain:NO);gl.uniform1f(q.u('emit'),o?o.emit:0);gl.uniform1f(q.u('byuv'),o&&o.byuv?1:0);const S=o?o.surface:m.surface;gl.uniform4fv(q.u('mA'),S[0]);gl.uniform4fv(q.u('mB'),S[1])}gl.bindVertexArray(m.vao);gl.drawElements(gl.TRIANGLES,m.count,m.type,0)}
 for(const o of mine){if(!o.visible||(which&&which!=='eye'?!o.cast||(o.only&&o.only!==which):o.only||(o.hide&&o.hide(eye_))))continue;one(o.mesh,o.model,o,o.rgb)}
 const base=P3.robotBase(),f=sim.q.map((j,i)=>frames(i,j));for(const [id,i,g] of robot.rig)if(id!==brick)one(bodyParts[id],i<0?base:mul(base,f[i][g]),null,bodyParts[id].colors[P3.finish])
 if(which==='eye')one(bed.mesh,P3.ONE,null,NO);if(q===pMain){gl.uniform1f(q.u('tiles'),1);one(bed.mesh,P3.ONE,{grain:NO,emit:0,surface:[[0,1,0,.12],[0,0,1,0]]},NO);gl.uniform1f(q.u('tiles'),0)}                    // tiles are too thin to throw a shadow this shadow map could hold
}
function render(){
 const W=stage.clientWidth,H=stage.clientHeight,a=view.az*D,e=clamp(view.el,2,88)*D,eye_=add(view.at,mulS([Math.cos(e)*Math.cos(a),Math.cos(e)*Math.sin(a),Math.sin(e)],view.dist)),t=Math.tan(view.fov*D/2)
 const VP=mul(persp_(t*W/H,t,Math.max(20,view.dist/40),view.dist*4+8000),look_(eye_,view.at,[0,0,1])),mid=[-150,-50,300],SM=mul(ortho_(1750,1500,10,7000),look_(add(mid,mulS(SUN,3400)),mid,[0,0,1])),LM=mul(persp_(1.15,1.15,60,2600),look_([LAMP[0],LAMP[1],LAMP[2]-60],[40,-60,0],[0,0,1]))
 gl.disable(gl.BLEND);gl.enable(gl.DEPTH_TEST);gl.useProgram(pDepth.p);gl.enable(gl.POLYGON_OFFSET_FILL);gl.polygonOffset(1.5,3)
 for(const [k,M,on] of [['sun',SM,1],['lamp',LM,light.lamp[0]>.02]])if(on){const m=maps[k];gl.bindFramebuffer(gl.FRAMEBUFFER,m.f);gl.viewport(0,0,m.s,m.s);gl.clear(gl.DEPTH_BUFFER_BIT);gl.uniformMatrix4fv(pDepth.u('vp'),false,M);passN(pDepth,k)}
 gl.disable(gl.POLYGON_OFFSET_FILL)
 {const n=Math.max(20,view.dist/40),f=view.dist*4+8000,pr=[t*W/H,t,-(f+n)/(f-n),-2*f*n/(f-n)],T=(k,x)=>{gl.activeTexture(gl.TEXTURE0+k);gl.bindTexture(gl.TEXTURE_2D,x)};sized(canvas.width,canvas.height);gl.bindFramebuffer(gl.FRAMEBUFFER,maps.df);gl.viewport(0,0,maps.w,maps.h);gl.clear(gl.DEPTH_BUFFER_BIT);gl.uniformMatrix4fv(pDepth.u('vp'),false,VP);passN(pDepth,'eye',eye_)
  gl.disable(gl.DEPTH_TEST);gl.bindVertexArray(maps.none);gl.viewport(0,0,maps.hw,maps.hh);gl.useProgram(maps.ao.p);T(0,maps.dt);gl.uniform1i(maps.ao.u('z'),0);gl.uniform4fv(maps.ao.u('pr'),pr);gl.uniform1f(maps.ao.u('radius'),clamp(view.dist*.045,14,130));gl.bindFramebuffer(gl.FRAMEBUFFER,maps.f0);gl.drawArrays(gl.TRIANGLES,0,3)
  gl.useProgram(maps.blur.p);T(1,maps.a0);gl.uniform1i(maps.blur.u('z'),0);gl.uniform1i(maps.blur.u('a'),1);gl.uniform4fv(maps.blur.u('pr'),pr);gl.bindFramebuffer(gl.FRAMEBUFFER,maps.f1);gl.drawArrays(gl.TRIANGLES,0,3);gl.enable(gl.DEPTH_TEST);gl.activeTexture(gl.TEXTURE0)}
 gl.bindFramebuffer(gl.FRAMEBUFFER,null);gl.viewport(0,0,canvas.width,canvas.height);gl.clearColor(...light.skyN,1);gl.clear(gl.COLOR_BUFFER_BIT|gl.DEPTH_BUFFER_BIT)
 const q=pMain,B=P3.robotBase(),bp=at(B,[72,0,50]),bd=norm(sub(at(B,[172,6,-60]),bp));gl.useProgram(q.p);gl.uniformMatrix4fv(q.u('vp'),false,VP);gl.uniformMatrix4fv(q.u('sunM'),false,SM);gl.uniformMatrix4fv(q.u('lampM'),false,LM)
 for(const [n,v] of [['eyepos',eye_],['sun',SUN],['hi',light.hi],['lo',light.lo],['keyC',light.key],['lampC',light.lamp],['lampP',LAMP],['botP',bp],['botD',bd]])gl.uniform3fv(q.u(n),v)
 gl.uniform1f(q.u('botL'),st.run?light.bot:0);gl.uniform1f(q.u('tiles'),0);[['sunS','sun'],['lampS','lamp']].forEach(([u,k],n)=>{gl.activeTexture(gl.TEXTURE0+n);gl.bindTexture(gl.TEXTURE_2D,maps[k].t);gl.uniform1i(q.u(u),n)});gl.activeTexture(gl.TEXTURE2);gl.bindTexture(gl.TEXTURE_2D,maps.a1);gl.uniform1i(q.u('ao'),2);gl.activeTexture(gl.TEXTURE3);gl.bindTexture(gl.TEXTURE_2D,P3.noises);gl.uniform1i(q.u('noises'),3);gl.uniform2f(q.u('screen'),canvas.width,canvas.height);passN(q,null,eye_);for(const k of [2,1,0]){gl.activeTexture(gl.TEXTURE0+k);gl.bindTexture(gl.TEXTURE_2D,null)}gl.bindVertexArray(null)
}
// ---- all tiles in one mesh. Every tile has room for twelve points: its face, the edge of its face, its foot.
const bed={},PART={mat0:0,mat1:950,bins:1900,held:2330},ROOM_T=2350
function makeBed(){
 bed.p=new Float32Array(ROOM_T*36);bed.c=new Uint8Array(ROOM_T*48);const I=new Uint16Array(ROOM_T*54);const F=[0,1,2,0,2,3];for(let k=0;k<4;k++){const j=(k+1)%4;F.push(k,4+k,4+j,k,4+j,j,4+k,8+k,8+j,4+k,8+j,4+j)}
 for(let n=0;n<ROOM_T;n++)for(let k=0;k<54;k++)I[n*54+k]=n*12+F[k]
 const vao=gl.createVertexArray();gl.bindVertexArray(vao);bed.pb=gl.createBuffer();gl.bindBuffer(gl.ARRAY_BUFFER,bed.pb);gl.bufferData(gl.ARRAY_BUFFER,bed.p,gl.DYNAMIC_DRAW);gl.enableVertexAttribArray(0);gl.vertexAttribPointer(0,3,gl.FLOAT,false,0,0)
 bed.cb=gl.createBuffer();gl.bindBuffer(gl.ARRAY_BUFFER,bed.cb);gl.bufferData(gl.ARRAY_BUFFER,bed.c,gl.DYNAMIC_DRAW);gl.enableVertexAttribArray(3);gl.vertexAttribPointer(3,3,gl.UNSIGNED_BYTE,true,4,0)
 const ib=gl.createBuffer();gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER,ib);gl.bufferData(gl.ELEMENT_ARRAY_BUFFER,I,gl.STATIC_DRAW);gl.bindVertexArray(null);bed.mesh={vao,count:ROOM_T*54,type:gl.UNSIGNED_SHORT,smooth:false,unit:1}
}
const TONE={};for(const c in PAL)TONE[c]=[1,3,5].map(k=>parseInt(PAL[c].slice(k,k+2),16))
function setTile(n,t,thick=THICK,rgb_){
 const P=bed.p,o=n*36,c=Math.cos(t.a),s=Math.sin(t.a),K=t.kind==='T'?[[-2/3,-2/3],[4/3,-2/3],[-2/3,4/3],[-2/3,4/3]]:SHAPES.S,e=.45,lx=(t.lean||NO)[0],ly=(t.lean||NO)[1]
 for(let k=0;k<4;k++){const u=K[k][0]*t.w/2,v=K[k][1]*t.h/2,L=Math.max(.01,hyp(u,v)),f=1-(t.kind==='T'?1.5:1.35)*e/L,j1=1+Math.sin((t.shade||0)*917+k*2.4)*.012,j2=1+Math.sin((t.shade||0)*613+k*4.1)*.012;for(const [r,g,z] of [[0,f,thick],[4,1,thick-.42],[8,1,0]]){const a=u*g*j1,b=v*g*j2,i=o+(r+k)*3;             // hand-cut: the corners are off by a tenth of a millimetre
  P[i]=t.x+c*a-s*b;P[i+1]=t.y+s*a+c*b;P[i+2]=(t.z||0)+z+a*lx+b*ly}}
 const q=rgb_||TONE[t.look||t.col],h=1+(t.shade||0)*.10,w=(t.shade||0)*5;for(let k=0;k<12;k++){const i=n*48+k*4;bed.c[i]=clamp(q[0]*h+w,0,255);bed.c[i+1]=clamp(q[1]*h,0,255);bed.c[i+2]=clamp(q[2]*h-w,0,255)}
}
function fill(name,list){
 const from=PART[name],keys=Object.keys(PART),end=PART[keys[keys.indexOf(name)+1]]||ROOM_T;bed.p.fill(0,from*36,end*36);list.slice(0,end-from).forEach((t,k)=>setTile(from+k,t,t.thick,t.rgb))
 gl.bindBuffer(gl.ARRAY_BUFFER,bed.pb);gl.bufferSubData(gl.ARRAY_BUFFER,from*144,bed.p,from*36,(end-from)*36);gl.bindBuffer(gl.ARRAY_BUFFER,bed.cb);gl.bufferSubData(gl.ARRAY_BUFFER,from*48,bed.c,from*48,(end-from)*48);gl.bindBuffer(gl.ARRAY_BUFFER,null)
}
function showTiles(){
 if(shown.mat){shown.mat=false;for(const m of mats)fill('mat'+m.k,m.tiles)}
 if(shown.bins){shown.bins=false;const l=[];for(const c of ORDER){const b=BINS[c],z=level(b);for(const [x0,x1,ks] of [[b.x0,b.cut-1,['S']],[b.cut+1,b.x1,['H','T','Q']]])if(ks.some(k=>b.n[k]>0))l.push({x:(x0+x1)/2,y:TY0-3-TDEEP/2,a:0,w:x1-x0,h:TDEEP,z:.5,thick:Math.max(1,z-1),kind:'S',rgb:TONE[c].map(v=>v*.62)});l.push(...b.top)}fill('bins',l)}
 const B=P3.robotBase(),h=sim.pose[2]*D,l=[];st.slots.forEach((t,k)=>{if(t){const p=at(B,[...spotOf(SLOTS[k]),SHELF-sim.h]);l.push({...t,x:p[0],y:p[1],z:p[2],a:h+SLOTS[k][0]*D+t.rel,lean:NO})}})
 if(st.held&&sim.arm){const p=tipNow(),q=hipNow();l.push({...st.held,x:p[0],y:p[1],z:p[2]-THICK,a:azTo(q,p)+st.held.rel,lean:NO})}
 if(st.plate){const p=at(B,[...spotOf(SPIN),SHELF-sim.h]);l.push({...st.plate,x:p[0],y:p[1],z:p[2],a:h+SPIN[0]*D+st.plate.rel,lean:NO})}
 if(l.length||bed.had)fill('held',l);bed.had=l.length
}
// ---- the room: a corner with a wide window, a floor lamp, an armchair, a low shelf, a plant, and the wall where the sketches hang
const WX=-1130,NYW=640,WIN=[-820,300,90,2050]
function room(){
 const T=DECOR_TABLE,K=DECOR,{X,Y,Z,M,wood,shade}=K,north={hide:e=>e[1]>NYW-4},west={hide:e=>e[0]<WX+4},EX=2300,SY_=-1900,WALL='#c3c6b4'
 K.planks({x0:WX,x1:EX,y0:SY_,y1:NYW,w:118,l:1300,color:'#b39d80',vary:.10})
 K.wall({from:[EX,NYW],to:[WX,NYW],color:WALL,crown:false});K.wall({from:[WX,NYW],to:[WX,SY_],color:shade(WALL,.06),crown:false,openings:[{a:NYW-WIN[1],b:NYW-WIN[0],z0:WIN[2],z1:WIN[3]}]});K.wall({from:[WX,SY_],to:[EX,SY_],color:shade(WALL,.05),crown:false});K.wall({from:[EX,SY_],to:[EX,NYW],color:shade(WALL,.03),crown:false})
 // what keeps the sun out everywhere but in the window: seen by the sun only
 for(const [p,q,c,d] of [[-1900,WIN[0],0,2500],[WIN[1],NYW,0,2500],[WIN[0],WIN[1],0,WIN[2]],[WIN[0],WIN[1],WIN[3],2500]])put(box([WX-100,p,c],[WX,q,d]),WALL,{only:'sun'})
 put(box([WX-100,-3000,2500],[2300,NYW+80,2560]),WALL,{only:'sun'});put(box([WX-100,-3000,0],[WX,-1900,2500]),WALL,{only:'sun'})
 // the window, what is seen through it, the curtains
 const w=WIN[1]-WIN[0],wy=(WIN[0]+WIN[1])/2,gx=WX-86,sheer=(pts,x,k)=>{const o=put(moved(K.plate(pts,0,1),[0,1,0,0, 0,0,1,0, 1,0,0,0, x,0,0,1]),'#ffffff',{mat:'flat',cast:false,emit:.75,...west});o.dim=k;(part.view=part.view||[]).push(o)}
 part.glass=put(box([gx-6,WIN[0]-60,WIN[2]-60],[gx,WIN[1]+60,WIN[3]+60]),'#ffffff',{mat:'flat',cast:false,...west});part.moon=put(cylinder([gx+1,wy+210,1720],[gx+3,wy+210,1720],56,36),'#f7efd0',{cast:false,emit:.9,mat:'flat',...west})
 const blob=(cx,cz,rx,rz,s)=>Array.from({length:22},(_,k)=>{const q=k/22*TAU;return [clamp(cx+rx*Math.cos(q)*(1+.07*Math.sin(q*5+s)),WIN[0]-40,WIN[1]+40),clamp(cz+rz*Math.sin(q)*(1+.07*Math.cos(q*4+s)),WIN[2]-40,WIN[3])]})
 sheer(blob(wy-200,WIN[2],900,620,1),gx+4,[.72,.80,.72]);sheer(blob(wy+420,WIN[2],520,520,3),gx+6,[.62,.73,.62]);for(const [y,z,r,s] of [[wy-420,820,190,1],[wy-300,700,170,4],[wy+330,640,150,2],[wy+440,760,170,5]])sheer(blob(y,z,r,r*1.15,s),gx+10+s*.4,[.38,.52,.36]);sheer([[WIN[0]-40,WIN[2]-40],[WIN[1]+40,WIN[2]-40],[WIN[1]+40,330],[WIN[0]-40,360]],gx+18,[.46,.60,.40])
 K.piece({cast:true,...west},to=>{const s=M.trim,b=(y0,y1,z0,z1,x0=WX-60,x1=WX-14)=>to(s,roundBox([x0,y0,z0],[x1,y1,z1],4,1));b(WIN[0]-2,WIN[0]+46,WIN[2],WIN[3]);b(WIN[1]-46,WIN[1]+2,WIN[2],WIN[3]);b(wy-26,wy+26,WIN[2],WIN[3]);b(WIN[0],WIN[1],WIN[2],WIN[2]+70);b(WIN[0],WIN[1],WIN[3]-48,WIN[3]+2);for(const z of [700,1160,1620])b(WIN[0]+40,WIN[1]-40,z-10,z+10,WX-52,WX-24)})
 K.piece({cast:false,...west},to=>{const s=M.trim,q=80;to(s,roundBox([WX,WIN[0]-q,WIN[2]-60],[WX+22,WIN[0],WIN[3]+q],4,1),roundBox([WX,WIN[1],WIN[2]-60],[WX+22,WIN[1]+q,WIN[3]+q],4,1),roundBox([WX,WIN[0]-q-14,WIN[3]],[WX+28,WIN[1]+q+14,WIN[3]+q],4,1),roundBox([WX-60,WIN[0]-q-14,WIN[2]-26],[WX+74,WIN[1]+q+14,WIN[2]],6,2));to(M.brass,...[wy-26,wy+26].map(y=>roundBox([WX-14,y-7,980],[WX+4,y+7,1100],4,2)))
  const fold=(y0,side)=>K.sheet(96,16,(u,v)=>{const y=y0+side*(u*250-46),g=Math.sin(u*47+Math.sin(v*3)*.35)*.8+Math.sin(u*23+1)*.35;return [WX+66+g*(12+12*Math.min(1,v*2)),y+Math.sin(v*2.4)*4,2262-v*2244]});to({color:'#b9a27a',mat:'linen'},fold(WIN[1]+36,1),fold(WIN[0]-36,-1));to(M.brass,cylinder([WX+66,WIN[0]-310,2278],[WX+66,WIN[1]+310,2278],10,14),cushion([WX+66,WIN[0]-322,2278],[20,20,20],1,1,10),cushion([WX+66,WIN[1]+322,2278],[20,20,20],1,1,10),...[[WIN[1]+36,1],[WIN[0]-36,-1]].flatMap(([y,s])=>[0,1,2,3,4,5,6].map(k=>P3.ring([WX+66,y+s*(k*38-40),2272],17,2.2,[0,1,0],14))))})
 // the floor lamp: its light comes from LAMP
 K.piece({at:[LAMP[0],LAMP[1]+30,0],cast:false},to=>{to(M.iron,K.lathe(0,0,[[0,0],[122,0],[126,5],[122,14],[30,22],[14,34],[9,48],[9,1130]],40));to(M.brass,K.lathe(0,0,[[9,560],[15,566],[15,590],[9,596]],20),K.lathe(0,0,[[9,1110],[20,1118],[20,1160],[12,1170],[0,1170]],24),cylinder([0,0,1160],[0,0,1424],3,8),cushion([0,0,1430],[8,8,10],1,1,10),tube([[34,-20,1130],[34,-20,1010]],1.4,5),cushion([34,-20,1004],[7,7,9],1,1,8))})
 part.shade=put(moved((()=>{const P=[],I=[],N=96,R=[[194,1120],[188,1122],[92,1402],[98,1404],[196,1122],[194,1120]];for(const [r,z] of R)for(let j=0;j<N;j++){const g=j/N*TAU,q=r+(j%2?1.8:-1.8);P.push(q*Math.cos(g),q*Math.sin(g),z)}for(let k=0;k<R.length-1;k++)for(let j=0;j<N;j++){const c=k*N+j,d=k*N+(j+1)%N;I.push(c,d,d+N,c,d+N,c+N)}return {p:P,i:I,n:P3.normals(P,I)}})(),move(LAMP[0],LAMP[1]+30,0)),'#f0d7a2',{cast:false,emit:.8,mat:'linen'});part.bulb=put(cushion([LAMP[0],LAMP[1]+30,1215],[34,34,42],1,1,16),'#fff0c8',{cast:false,mat:'flat',emit:2})
 // the armchair with a throw, and a stack of books beside it
 T.armchair({at:[1010,330,0],turn:-38,w:800,d:780,fabric:'#3f6670',legs:'#5b3d26',pillow:'#d9a24b'});K.bookStack({at:[1420,60,0],turn:24,n:4});K.mug({at:[1420,60,96],color:'#d9785f',r:36,h:80,drink:'#4a2f1f'})
 // the low shelf: books, boxes of tiles, a vase; on top the tools of the trade
 const sx=[-560,250],sy=[NYW-250,NYW-16],sw=wood('#a5774c',X)
 K.piece({},to=>{to(sw,roundBox([sx[0]-10,sy[0]-8,384],[sx[1]+10,sy[1],406],5,2),roundBox([sx[0]+18,sy[0],34],[sx[1]-18,sy[1],52],2,1),box([sx[0]+18,sy[1]-8,50],[sx[1]-18,sy[1]-2,386]));to(wood('#a5774c',Z),...[sx[0],sx[1]-20,-165].map(x=>roundBox([x,sy[0],0],[x+20,sy[1],386],3,1)));K.books(to,sx[0]+30,sy[0]+190,52,360,{h:270,d:160});K.books(to,-20,sy[0]+190,52,180,{h:250,d:160,seed:9})
  const pal=['teal','orange','ice','red'];pal.forEach((c,k)=>{const x=-128+(k%2)*56,z=52+(k>>1)*78;to(wood(k%2?'#c39a6b':'#b98a56',X,'pine'),T.slab(50,150,5,z,z+66,1.5,0,x,sy[0]+96));to({color:PAL[c],mat:'ceramic',cast:false},roundBox([x-13,sy[0]+19,z+22],[x+13,sy[0]+22,z+48],1,1))})
  // jars of tiles sorted by colour, brushes, tweezers, a small sample panel leaning on the wall
  ;[['red',.85],['yellow',.62],['blue',.92],['green',.5]].forEach(([c,h],k)=>{const x=-500+k*82,y=NYW-120+(k%2)*26,q=K.randoms(k+3),g=[];to({color:'#cfdcd8',mat:'glass'},K.lathe(x,y,[[0,406],[31,406],[33,409],[33,412]],32));for(let j=0;j<120;j++){const a=q()*TAU,r=32*Math.sqrt(.55+.45*q()),z=410+q()*88*h;g.push(moved(box([-5,-5,-1.2],[5,5,1.2]),mul(mul(move(x+r*Math.cos(a),y+r*Math.sin(a),z),turnZ(a/D)),mul(turnY_(60+q()*50),turnX(q()*90)))))}g.push(K.lathe(x,y,[[29,408],[29.5,410+86*h],[0,412+88*h]],20));for(let j=0;j<26;j++){const a=q()*TAU,r=26*Math.sqrt(q());g.push(moved(box([-5,-5,-1.2],[5,5,1.2]),mul(move(x+r*Math.cos(a),y+r*Math.sin(a),413+88*h),mul(turnZ(q()*90),turnX(q()*50-25)))))}to({color:PAL[c],mat:'ceramic'},g);to({color:'#e3ecea',mat:'glass'},K.lathe(x,y,[[33.4,496],[34.4,498],[34.4,504],[33.4,506]],32));to(wood('#c08a52',X),K.lathe(x,y,[[30,503],[33.6,503],[33.6,516],[31,519],[0,519]],32))})
  const jx=-150,jy=NYW-128;to({color:'#c9785a',mat:'ceramic'},K.lathe(jx,jy,[[0,406],[34,406],[37,412],[38,500],[34,500],[33,420],[0,416]],36));[[8,6,0],[-10,14,1],[-5,-14,2],[14,-9,3],[2,0,4]].forEach(([a,b2,k])=>{const m=mul(mul(move(jx+a*.5,jy+b2*.4,422),turnY_(a)),turnX(b2));to(wood(['#c98d4e','#3f6670','#a34a3c','#e0c48c','#c98d4e'][k],Z),moved(K.lathe(0,0,[[2.4,0],[3.4,70],[4.6,120],[3,146]],10),m));to(M.steel,moved(K.lathe(0,0,[[4.4,144],[4.8,146],[4.8,164]],12),m));to({color:'#3b2c22',mat:'fur'},moved(K.lathe(0,0,[[4.8,163],[6,176],[4,192],[0,198]],12),m))})
 })
 K.plant({at:[180,NYW-120,406],kind:'trailing',h:250,r:58,color:'#e3d8c2',potMat:'ceramic',seed:4});K.plant({at:[-880,430,0],kind:'fig',h:1250,r:138,color:'#b9785a',seed:6})
 // on the wall above: a board with sketches, colour strips and a finished small panel
 K.piece({...north,cast:false},to=>{const y=NYW,x0=-430,x1=170,z0=760,z1=1330;to({color:'#b98f61',mat:'stone'},box([x0,y-12,z0],[x1,y-2,z1]));to(wood('#8a6242',X),roundBox([x0-18,y-20,z0-18],[x1+18,y,z0+4],3,1),roundBox([x0-18,y-20,z1-4],[x1+18,y,z1+18],3,1));to(wood('#8a6242',Z),roundBox([x0-18,y-20,z0-18],[x0+4,y,z1+18],3,1),roundBox([x1-4,y-20,z0-18],[x1+18,y,z1+18],3,1))
  const F=(x,z,a=0)=>mul(mul(move(x,y-13,z),turnX(90)),turnZ(a)),sketch=(x,z,W,H,a,f)=>{const m=F(x,z,a),v=T.via(to,m);v({color:'#f2ecdd',mat:'paper'},{p:[-W/2,-H/2,.6,W/2,-H/2,.6,W/2,H/2,.6,-W/2,H/2,1.8],i:[0,1,2,0,2,3]});f(v);v({color:'#c43d2f',mat:'gloss'},cushion([0,H/2-9,5],[6,6,5],1,1,10))},cells=(v,W,H,s,g)=>{const B={};for(let i=0;i<Math.floor(W/s);i++)for(let j=0;j<Math.floor(H/s);j++){const u=(i+.5)*s-W/2,k=(j+.5)*s-H/2,c=g(u/W*2,k/H*2);if(c)(B[c]=B[c]||[]).push({p:[u-s*.43,k-s*.43,2.2,u+s*.43,k-s*.43,2.2,u+s*.43,k+s*.43,2.2,u-s*.43,k+s*.43,2.2],i:[0,1,2,0,2,3]})}for(const c in B)v({color:PAL[c],mat:'print'},B[c])}
  sketch(-270,1140,210,260,-2,v=>cells(v,186,226,9,(a,b)=>{const r=Math.hypot(a,b*1.1-.25);return r<.34?'yellow':r<.62&&Math.cos(Math.atan2(b-.2,a)*9)>-.1?'orange':b<-.45&&Math.abs(a)<.06?'green':b<-.72?'pine':null}))
  sketch(-40,1190,190,150,3,v=>cells(v,170,126,9,(a,b)=>b<Math.sin(a*5)*.16-.35?'navy':b<Math.sin(a*4+1)*.16?'blue':b<Math.sin(a*5+2)*.14+.35?'sky':Math.hypot(a-.5,b-.68)<.22?'yellow':null));sketch(-60,930,150,210,-1.5,v=>v({color:'#4a5a66',mat:'flat'},T.ribbon([Array.from({length:40},(_,k)=>{const g=k/39*TAU;return [48*Math.sin(g),58*Math.cos(g)*(1+.12*Math.cos(g*6))-6]}),Array.from({length:30},(_,k)=>{const g=k/29*TAU;return [22*Math.sin(g),26*Math.cos(g)-6]}),[[-60,-92],[60,-92]],[[-60,-86],[20,-86]]],1.3,2.2)))
  sketch(105,1080,86,300,1,v=>ORDER.forEach((c,k)=>v({color:PAL[c],mat:'print'},{p:[-32,-138+k*15.4,2.2,32,-138+k*15.4,2.2,32,-126+k*15.4,2.2,-32,-126+k*15.4,2.2],i:[0,1,2,0,2,3]})));sketch(-300,880,170,110,4,v=>v({color:'#6b7780',mat:'flat'},T.ribbon([[[-70,30],[60,30]],[[-70,16],[40,16]],[[-70,2],[66,2]],[[-70,-12],[20,-12]]],1.6,2.2)))})
 K.piece({at:[1010,NYW,1180],...north,cast:false},to=>{const v=T.via(to,turnX(90)),q=K.randoms(8);to(wood('#5b3d26',X,'walnut'),roundBox([-216,-26,-216],[216,0,-196],4,1),roundBox([-216,-26,196],[216,0,216],4,1));to(wood('#5b3d26',Z,'walnut'),roundBox([-216,-26,-216],[-196,0,216],4,1),roundBox([196,-26,-216],[216,0,216],4,1));to({color:'#d9d0bd',mat:'concrete'},box([-198,-12,-198],[198,-2,198]));const B={};for(let r=0;r<9;r++){const R=9+r*20.5,n=r?Math.floor(TAU*R/22):1;for(let k=0;k<n;k++){const a=(k+(r%2)*.5)/n*TAU,c=r<2?'yellow':r<5?(Math.cos(a*8)>.1?'orange':'cream'):r<7?'teal':q()<.5?'navy':'blue';if(R>190)continue;(B[c]=B[c]||[]).push(moved(roundBox([-8.6,-8.6,12],[8.6,8.6,16],1,1),mul(move(R*Math.cos(a)*(r?1:0),R*Math.sin(a)*(r?1:0),0),turnZ(a/D+(q()-.5)*7))))}}for(const c in B)v({color:PAL[c],mat:'ceramic'},B[c])})
 // the far side of the room
 K.door({at:[900,SY_,0],turn:180,color:'#e6dcc8',hide:e=>e[1]<SY_+4});K.cabinet({at:[EX-215,-500,0],turn:-90,w:1300,h:820,d:400,color:'#a5774c',rows:[['d','d','d'],['c','c','c']],hide:e=>e[0]>EX-4});K.picture({at:[EX,-500,1500],turn:-90,w:640,h:480,art:'hills',hide:e=>e[0]>EX-4,cast:false})
 // the mats: felt with a sewn edge
 for(const m of mats){const W=W_+2*MARGIN,H=H_+2*MARGIN,cx=m.x+W_/2,cy=m.y+H_/2;K.piece({cast:false},to=>{to({color:'#4b4640',mat:'wool'},T.slab(W,H,8,-1,.15,.1,0,cx,cy));const l=s=>T.rrect(W-2*s,H-2*s,8-s*.6,6,cx,cy);to({color:'#8d7f6b',mat:'cloth'},T.loops([[l(0),-.5],[l(0),.55],[l(1),.8],[l(5),.8],[l(5.6),.2]]));const L=l(2.9),d=[];L.push(L[0]);for(let k=0;k<L.length-1;k++){const [p,q]=[L[k],L[k+1]],D_=Math.hypot(q[0]-p[0],q[1]-p[1]),n=Math.max(1,Math.round(D_/6));for(let j=0;j<n;j++){const e=f=>[p[0]+(q[0]-p[0])*f,p[1]+(q[1]-p[1])*f];d.push([e((j+.2)/n),e((j+.8)/n)])}}to({color:'#e3d6b8',mat:'flat'},T.ribbon(d,.8,.95))})}
 // the tray: planed beech, a wall round it and between the bins; on its front a chip of the colour that belongs in each
 K.piece({},to=>{const y0=TY0-TDEEP-6,y1=TY0,h=TLEN/2,w1=wood('#cfa571',X),w2=wood('#c69a65',Y);to(w1,box([-h,y0,0],[h,y1,1]),roundBox([-h-1,y1-3,0],[h+1,y1,TWALL],.9,2),roundBox([-h-1,y0,0],[h+1,y0+3,TWALL],.9,2));to(w2,roundBox([-h-1,y0,0],[-h+2,y1,TWALL],.9,2),roundBox([h-2,y0,0],[h+1,y1,TWALL],.9,2));for(const c of ORDER){const b=BINS[c];to(w2,roundBox([b.x1,y0+2,.5],[b.x1+2,y1-2,TWALL-.4],.7,1),roundBox([b.cut-.6,y0+2,.5],[b.cut+.6,y1-2,TWALL-6],.5,1));const x=(b.x0+b.x1)/2;to({color:'#f2ecdd',mat:'paper',cast:false},roundBox([x-10,y0-.5,7],[x+10,y0+.3,20],.4,1));to({color:PAL[c],mat:'ceramic',cast:false},roundBox([x-4,y0-2,9.5],[x+4,y0,17.5],.7,1))}
  to(M.brass,...[-1,1].map(s=>tube([[s*(h+1),y0+12,18],[s*(h+9),y0+14,20],[s*(h+9),y1-14,20],[s*(h+1),y1-12,18]],1.7,8)))})
 // the charging plate
 K.piece({at:[PLATE[0],PLATE[1],0],cast:false},to=>{to({color:'#e4dfd2',mat:'plastic'},T.slab(260,240,22,0,3,1.2));to({color:'#3f6670',mat:'rubber'},T.loops([[T.rrect(214,196,16),3.04],[T.rrect(210,192,14),3.2]],{hi:true}));to({color:'#cfd8d4',mat:'flat'},T.ribbon([[14,-30],[-10,2],[4,2],[-14,30]].map((p,k,l)=>k<3?[p,l[k+1]]:null).filter(Boolean),4,3.3));to({color:'#2f3336',mat:'rubber'},tube([[128,0,3],[210,20,3],[330,160,3],[440,250,3],[700,470,3]],3,8))});part.led=put(roundBox([PLATE[0]+112,PLATE[1]-4,2.6],[PLATE[0]+122,PLATE[1]+4,4.2],.7,2),'#9ad3b4',{cast:false,emit:.8,mat:'flat'})
 adopt()
}
const turnY_=a=>DECOR.turnY(a)
const part={}
function makeTools(){
 const a=[Math.sin(58*D),0,-Math.cos(58*D)],neck=add(TIP,mulS(a,-9)),DARK='#2b2f33'
 part.tool=[put(merge([tube([[46,0,5],[72,0,5],[82,0,-3],neck],3.1,10),cylinder([60,-12,5],[60,12,5],3.3,10)]),DARK,{mat:'plastic'}),put(cushion([49,0,5],[11,7.5,7.5],1,1,12),'#ef6a2a',{mat:'rubber'}),put(merge([cylinder(neck,add(TIP,mulS(a,-4)),2.6,12),cylinder(add(TIP,mulS(a,-4.5)),TIP,3.6,14)]),'#ef6a2a',{mat:'rubber'})]
 part.rest=frames(0,Q_CRADLE)[2];const posts=[56,74].map(x=>{const p=at(part.rest,[x,0,5]);return box([p[0]-3.5,p[1]-3.5,58.8],[p[0]+3.5,p[1]+3.5,p[2]-3.2])})
 part.fixed=[put(merge([roundBox([-50,42,58.8],[50,64,66],3,2),...posts]),DARK,{mat:'plastic'})]
 // the little shelf: a dish for each of nine tiles, and a plate that turns
 const z=SHELF-H0,P=[],I=[],N=20,a0=58,a1=99;for(const h of [z-3,z-.6])for(let k=0;k<=N;k++)for(const r of [79,113]){const t=(a0+(a1-a0)*k/N)*D;P.push(C.HX+Math.cos(t)*r,C.HY+Math.sin(t)*r,h)}const s=(N+1)*2;for(let k=0;k<N;k++){const q=s+2*k;I.push(q,q+1,q+2,q+1,q+3,q+2);for(const o of [0,1])I.push(2*k+o,s+2*k+o,2*k+2+o,s+2*k+o,s+2*k+2+o,2*k+2+o)}for(const k of [0,2*N])I.push(k,k+1,s+k,k+1,s+k+1,s+k)
 const c=spotOf(SPIN),b0=[C.HX+Math.cos(97*D)*84,C.HY+Math.sin(97*D)*84,z-2]
 part.fixed.push(put({p:P,i:I},'#f3efe4',{mat:'plastic'}),put(merge(SLOTS.map(q=>P3.ring([...spotOf(q),z-.4],7.6,.8,[0,0,1],18))),'#d8d1bf'),put(merge([tube([[46,60,20],[48,84,z+10],[56,108,z-2],b0],3.4,8),tube([[C.HX+Math.cos(60*D)*108,C.HY+Math.sin(60*D)*108,z-2],[c[0],c[1],z-2.6]],1.6,8)]),DARK,{mat:'plastic'}))
 part.spin=[put(cylinder([0,0,-2.4],[0,0,0],13,28),'#ef6a2a',{mat:'plastic'}),put(merge([0,1,2,3].map(k=>box([9,-1,0],[12.4,1,.3]).p?moved(box([9.4,-.8,0],[12.6,.8,.35]),turnZ(k*90)):null)),'#ffffff',{cast:false})]
}
function showTools(){
 const B=P3.robotBase(),claw=st.tool==='claw'&&sim.arm,m=mul(B,claw?frames(0,sim.q[0])[2]:part.rest);for(const o of part.tool)o.model=m;for(const o of part.fixed)o.model=B
 const c=spotOf(SPIN),t=mul(mul(B,move(c[0],c[1],SHELF-H0)),turnZ(st.plate?SPIN[0]+st.plate.rel/D:part.spinA||0));if(st.plate)part.spinA=SPIN[0]+st.plate.rel/D;for(const o of part.spin)o.model=t
 part.shade.emit=.1+light.glow*.95;if(part.bulb)part.bulb.emit=light.glow*2.4;{const g=light.glassN.map(v=>Math.pow(v,2.2));part.glass.rgb=g;(part.view||[]).forEach(o=>{o.rgb=g.map((v,k)=>v*o.dim[k])})}part.glass.emit=.85;part.moon.visible=mood==='night'
}
// ================= the page =================
const VIEWS={'The room':{az:-54,el:24,dist:2700,at:[20,130,160]},'Both pictures':{az:-90,el:60,dist:2050,at:[70,-50,0]},'From above':{el:86,az:-90,dist:0,pic:true},'Close up':{az:-62,el:33,dist:430,pic:true},'The tray':{az:-96,el:50,dist:920,at:[0,TY0-10,0]}}
const cam={follow:false,shown:0,stock:0,goal:null,view:'The room'}
const small=()=>innerWidth<700
const picNow=()=>st.run||!st.done?(st.run?mats[st.work]:mats[1-st.work]):mats[st.work]
/** How far away the camera must be for the whole picture to fill the frame. */
const fitDist=()=>{const t=Math.tan(view.fov*D/2),a=stage.clientWidth/stage.clientHeight;return Math.max((H_+84)/2/t,(W_+84)/2/t/a)}
function setView(n,soft){const v=VIEWS[n],m=picNow(),g={az:v.az,el:v.el,dist:v.dist||fitDist(),at:v.pic?[m.x+W_/2,m.y+H_/2,0]:v.at.slice()};if(small()&&v.at)g.dist*=1.3;cam.view=n;cam.follow=false;if(soft)cam.goal=g;else{cam.goal=null;Object.assign(view,g)}marks()}
const isNight=()=>st.when==='night'
const clockText=()=>{const s=(isNight()?23:8)*3600+(st.began?st.clock:0),m=Math.floor(s/60)%1440;return String(Math.floor(m/60)).padStart(2,'0')+':'+String(m%60).padStart(2,'0')}
function marks(){
 $('#pause').textContent=app.paused?'Play':'Pause';$('#follow').setAttribute('aria-pressed',cam.follow);$('#labels').setAttribute('aria-pressed',scene.showLabels);$('#lapse').setAttribute('aria-pressed',st.lapse);
 document.querySelectorAll('#speeds button').forEach(b=>b.setAttribute('aria-pressed',b.textContent==='×'+app.speed));document.querySelectorAll('#colors button').forEach((b,k)=>b.setAttribute('aria-pressed',k===P3.finish));document.querySelectorAll('#views button').forEach(b=>b.setAttribute('aria-pressed',!cam.follow&&b.textContent===cam.view))
 document.querySelectorAll('#subjects button').forEach(b=>b.setAttribute('aria-pressed',b.textContent===(st.wish||'Surprise me')))
 const next=st.done?(isNight()?'day':'night'):st.when,busy=(st.began||st.run)&&!st.done
 $('#go').textContent=busy?(st.run?'Working…':'Go on'):next==='night'?'Start the night':'Go to work: it starts the next one';$('#go').disabled=st.run
 $('#skip').disabled=next!=='night';$('#home').disabled=next!=='day';$('#stop').disabled=!st.run
}
function steps(){document.querySelectorAll('#steps li').forEach((l,k)=>{const s=st.stage<0?-1:[0,2,4,5][st.stage]??-1,now=st.stage===0?[0,1]:st.stage===1?[2]:st.stage===2?[3]:st.stage===3?[3,4]:st.stage===4?[5]:[];l.className=now.includes(k)?'now':now.length&&k<now[0]?'done':''})}
/** Start the next stretch of work, or go on with the one that was stopped. */
function begin(skip){
 if(cam.loading){cam.queued=skip?'skip':'go';say('One moment: the pictures of the last two days are being put down first.');return}
 app.paused=false
 if(st.done)nextShift(isNight()?'day':'night',1-st.work)
 if(!st.run){mood=isNight()?'night':'day';P3.run(work);st.run=true}
 if(skip)st.pace='skip';else if(!cam.follow&&cam.view!=='The room'){setView('Both pictures',true)}else if(!cam.touched)setView('Both pictures',true)
 if(skip)say(isNight()?'You sleep. It works.':'You are at work. So is it.')
 marks()
}
function onDone(){
 mood=isNight()?'morning':'home';steps();const h=st.history[st.history.length-1],l=document.createElement('li'),i=document.createElement('span');l.textContent=(isNight()?'Overnight: ':'While you were out: ')+h.name+'. '+h.n+' tiles in '+hm(h.took)+', '+h.again+' laid again, '+h.off+' still crooked'+(h.open?', '+h.open+' missing':'')+(h.late?'. Later than planned':'')+'.';$('#log').prepend(l);setView('From above',true)
}
function newEvening(){P3.run(null);mood='home';st.run=false;st.began=st.done=false;cam.loading=dealing(wants!==undefined&&!cam.dealt?wants:undefined);cam.queued=null;cam.dealt=true;say('Setting out the pictures of the last two days.')}
function loadMore(){
 const t=performance.now(),ms=clamp((t-(cam.last||t))*.5,14,120);cam.last=t;while(performance.now()-t<ms){if(cam.loading.next().done){cam.loading=null;say('Evening. Two pictures lie on their mats: '+mats[1].name.toLowerCase()+', and an older one that somebody has walked into. Tonight it makes a new one out of the older one. Press Start the night.');marks();steps();const q=cam.queued;cam.queued=null;if(q)begin(q==='skip');break}}
}
let wants
function stockList(){$('#stock').innerHTML=ORDER.map(c=>{const n=BINS[c].n,a=n.S+n.H+n.T+n.Q,h=HAVE[c],b=h.S+h.H+h.T+h.Q;return '<div title="'+c+'"><i style="background:'+PAL[c]+'"></i><span>'+c+'</span><b>'+a+'</b><u style="width:'+Math.round(a/b*100)+'%;background:'+PAL[c]+'"></u></div>'}).join('')}
function page(){
 P3.buttons('#views',Object.keys(VIEWS),n=>{cam.touched=true;setView(n)});P3.buttons('#speeds',['×1','×2','×4'],n=>{app.speed=+n.slice(1);marks()});P3.buttons('#colors',['Clay','Sage','Graphite'],n=>{P3.finish=['Clay','Sage','Graphite'].indexOf(n);marks()})
 P3.buttons('#subjects',['Surprise me',...NAMES],n=>{st.wish=n==='Surprise me'?null:n;const early=st.began&&!st.done&&st.job==='clear';if(early)think(mats[st.work]);say(st.wish?(early||!st.began||st.done?'The next picture: ':'This one is planned already. The one after it: ')+st.wish.toLowerCase()+'.':'It chooses the next picture itself.');marks()})
 $('#steps').innerHTML=STEPS.map(s=>'<li>'+s+'</li>').join('')
 $('#pause').onclick=()=>{app.paused=!app.paused;marks()};$('#labels').onclick=()=>{scene.showLabels=!scene.showLabels;marks()}
 $('#follow').onclick=()=>{cam.follow=!cam.follow;cam.goal=null;cam.auto=true;cam.was=null;marks()}
 $('#lapse').onclick=()=>{st.lapse=!st.lapse;if(st.lapse&&st.run&&st.pace==='real')say('Time-lapse again, as soon as this handful is done.');marks()}
 $('#plus').onclick=()=>{cam.goal=null;P3.zoom(1/1.2)};$('#minus').onclick=()=>{cam.goal=null;P3.zoom(1.2)}
 $('#go').onclick=()=>begin(false);$('#skip').onclick=()=>begin(true);$('#home').onclick=()=>begin(true)
 $('#stop').onclick=()=>{if(st.run)P3.run(halt)};$('#again').onclick=()=>{$('#log').innerHTML='';newEvening();setView('The room');marks()}
 $('#bump').onclick=()=>{if(cam.loading)return;const m=st.run?mats[1-st.work]:picNow(),n=disturb(m,1);say('Somebody walked into the picture “'+m.name+'”. '+n+' tiles moved. Nothing is glued. It does not mend a picture: this one stays as it is until it is taken apart.')}
 stage.addEventListener('pointerdown',()=>{cam.auto=false;cam.goal=null;cam.touched=true});stage.addEventListener('wheel',()=>{cam.goal=null},{passive:true})
 const l=(p,text,dx,dy)=>({p,text,dx,dy}),B=q=>()=>at(P3.robotBase(),q)
 scene.labels=[l([mats[0].x+30,mats[0].y+H_,0],'Mat 1',-60,-40),l([mats[1].x+W_-30,mats[1].y+H_,0],'Mat 2',30,-40),l([-TLEN/2+60,TY0-20,28],'Tray: a bin for each colour',-60,60),l([PLATE[0]+60,PLATE[1]+60,3],'Charging plate',30,-40),l(()=>sim.arm?at(mul(P3.robotBase(),frames(0,sim.q[0])[2]),TIP):null,'Small rubber suction cup',50,-60),l(()=>{const c=spotOf([80,96]);return at(P3.robotBase(),[c[0],c[1],SHELF-H0])},'Shelf for nine tiles',-150,-70),l(()=>{const c=spotOf(SPIN);return at(P3.robotBase(),[c[0],c[1],SHELF-H0])},'Turning plate',40,50)]
}
app.frame=dt=>{
 if(cam.loading)loadMore()
 else if(st.pace==='skip'&&st.run&&!app.paused){const t=performance.now(),ms=clamp((t-(cam.last||t))*.55,24,260);while(performance.now()-t<ms&&app.job&&st.pace==='skip'){if(app.job.next().done)app.job=null;P3.stepRobot(TICK)}cam.last=performance.now()}
 else if(planner)ponder(5)
 shine(dt*Math.min(2,app.speed));showTiles();showTools()
 if(cam.goal){const k=1-Math.exp(-dt/.55),g=cam.goal;view.az+=wrap(g.az-view.az)*k;view.el+=(g.el-view.el)*k;view.dist*=Math.exp(Math.log(g.dist/view.dist)*k);view.at=view.at.map((v,j)=>v+(g.at[j]-v)*k);if(Math.abs(g.dist/view.dist-1)<.002&&Math.abs(g.el-view.el)<.1&&Math.abs(wrap(g.az-view.az))<.2&&hyp(g.at[0]-view.at[0],g.at[1]-view.at[1])<1)cam.goal=null}
 else if(cam.follow){const slow=st.pace!=='real'&&st.run,m=mats[st.work],to=slow?[m.x+W_/2,(m.y+TY0)/2+90,20]:at(P3.robotBase(),[60,20,0]),k=1-Math.exp(-dt/(slow?1.2:.45));view.at=view.at.map((v,j)=>v+((j===2?25:to[j])-v)*k);const d=slow?1500:small()?820:640;if(cam.was!==slow){cam.was=slow;cam.d=d}if(cam.auto){const az=slow?-68:sim.pose[2]>0&&sim.pose[1]>-120?197:sim.pose[2]+(sim.arm?48:62),e=slow?46:sim.arm?33:26,q=1-Math.exp(-dt/1.3);view.az+=wrap(az-view.az)*q;view.el+=(e-view.el)*q}if(cam.d){view.dist+=(cam.d-view.dist)*(1-Math.exp(-dt/.9));if(Math.abs(cam.d-view.dist)<20)cam.d=null}}
 const now=performance.now();if(now-cam.stock>450){cam.stock=now;if(BINS.white.n)stockList()}
 if(now-cam.shown>150){cam.shown=now;const m=mats[st.work],total=st.job==='build'||st.done?m.plan.length:0,each=st.done&&total?st.took/Math.max(1,m.tiles.length):0
  P3.stats([[isNight()?'Night':'Working day',st.began?clockText():'not started'],['Taken apart',st.began?Math.round((1-(st.job==='clear'?m.tiles.length/st.toClear:0))*100)+' %':'–'],['Tiles laid',total?m.tiles.length+' of '+total:'–'],['Laid again',st.again],['Did not hold',st.missed],['Pushed a neighbour',st.pushed],['Picture',(st.job==='build'||st.done)&&m.name?m.name:st.wish||'a surprise'],['Now',st.what]])}
}
app.overlay=fg=>{
 render();const W=stage.clientWidth;fg.textAlign='left';fg.textBaseline='middle';fg.font='600 16px system-ui'
 const m=mats[st.work],t=cam.loading?'Evening':st.done?(isNight()?'Good morning':'Welcome home')+' · '+m.name+', '+m.tiles.length+' tiles':st.began?clockText()+(st.run?st.pace==='real'?(st.lapse?' · real pace':''):st.pace==='lapse'?' · time-lapse':' · skipping ahead':' · stopped'):isNight()?'Evening':'Morning'
 fg.fillStyle='#0b100fc8';fg.beginPath();fg.roundRect(12,12,fg.measureText(t).width+24,32,8);fg.fill();fg.fillStyle=st.run&&st.pace!=='real'?'#ffd98a':'#eef5f2';fg.fillText(t,24,29)
 if(st.run){const u=clamp(st.clock/st.limit,0,1),w=Math.min(220,W*.4);fg.fillStyle='#0b100fa0';fg.fillRect(12,49,w,5);fg.fillStyle='#9ad3b4';fg.fillRect(12,49,w*u,5)}
}
if(live){
 const q=new URLSearchParams(location.search).get('seed');if(q)wants=+q
 nextShift('night',0);st.lapse=true;st.said='';st.pace='real';st.history=[];initLight();makeBed();room();makeTools();bot.visible=false;scene.sky='#2a2838';scene.objects.length=0;Object.assign(view,{min:200,max:6000})
 page();app.speed=2;newEvening();setView('The room');marks();steps();P3.start()
}
return {st,mats,mine,BINS,deal,work,halt,nextShift,audit,disturb,HAVE,TLEN,PAL,W_,H_,NAMES,think,cam,begin,setView,VIEWS,light,get mood(){return mood},set mood(v){mood=v}}
})()
if(typeof module!=='undefined'&&module)module.exports=MOSAIC
