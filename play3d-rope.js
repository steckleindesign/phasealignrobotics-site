'use strict'
// Ropes, leads, cords and hoses for the playground pages: chains of points that lie on the floor, over each other and round
// things, and that tell how hard they are being pulled. No drawing and no browser here; it also runs in Node (module.exports).
// Units: mm, seconds, kg, newtons. z is up, the floor is z = 0.
//
//   const R=makeRope({
//     ropes:[{name:'charger',length:1500,s:20,r:2,mass:.03,bend:40,place:d=>[x,y,z]},…],   // see below
//     boxes:[{lo,hi}],posts:[{x,y,r,h}],                                                    // things that stand still
//   })
//   R.step()                       one step of R.DT seconds (1/240): call it from P3's app.tick
//   R.hold(i,[x,y,z])              hold point i there; call again to move it. o: {name, limit: N at which it slips out by itself}
//   R.free(i)                      let it go
//   R.pull(i)                      how hard the rope pulls on held point i, in N, smoothed over about 0.1 s (R.pullVec(i): as an arrow)
//   R.pick(ray), R.crossings(a,b), R.lengthWhere(k,test), R.node(k,mm), R.along(i), R.pos(i)      questions about where the ropes are
//   const g=R.mesh(k)              {p,n,i} for P3.put(g,{dynamic:true}); later P3.refresh(obj.mesh,R.mesh(k)) (cheap; skip it while R.ropes[k].asleep)
//
// One rope: { length, s (distance between points, default 20), r (half thickness), mass (kg per metre), bend (the tightest radius it
//   takes without a fight), stretch (N for 100 % longer, default 600), place(d) -> [x,y,z] where the point d mm along it starts,
//   lumps:[{at, len, r, mass, stiff}] thicker or heavier stretches such as a plug or a power brick (mass of the whole lump in kg; stiff: straight) }
// World: floorS, floorK (friction sticking and sliding on the floor), rub (between ropes), boxes (also a rug or a strip: the top is
//   something to lie on), posts (upright round bars, h: height), feet [{x,y,z,r}] things that move and push ropes aside while near the
//   floor, below feetZ (kept by reference: change them every step), dt, iters.
//
// How it works. Position-based dynamics. The links of a rope are solved all together (one tridiagonal system per rope and pass), so
// a rope of a hundred points does not stretch like elastic, and what the links needed to stay the same length IS the tension: that is where pull()
// comes from. Friction on the floor and between ropes is limited by how hard the things press on each other, so a rope with
// others lying on it is harder to draw out. Rope against rope is tested piece against piece, not point against point, and each
// touching pair remembers which side it was on, so ropes do not slip through each other at the speeds of a small robot or a hand.
// Ropes that have come to rest are put to sleep and cost almost nothing until something moves them.
// Left out: twist, curls the rope remembers from being wound up, and stretch that lasts.
function makeRope(o){
 const DT=o.dt||1/240,ITERS=o.iters||7,G=9810,MUS=o.floorS??.45,MUK=o.floorK??.38,RUB=o.rub??.3
 const FEETZ=o.feetZ??4
 const defs=o.ropes||[o],boxes=o.boxes||[],posts=o.posts||[],feet=o.feet||[]
 const ropes=[];let n=0
 for(const d of defs){const s0=d.s||20,links=Math.max(3,Math.round(d.length/s0)),s=d.length/links;ropes.push({name:d.name,def:d,a:n,n:links+1,s,length:d.length,r:d.r||3,asleep:false,quiet:0,speed:0,moved:true});n+=links+1}
 const X=new Float64Array(3*n),P=new Float64Array(3*n),V=new Float64Array(3*n),m=new Float64Array(n),w=new Float64Array(n),R=new Float64Array(n),of=new Int16Array(n)
 const L=new Float64Array(n),lam=new Float64Array(n),cu=new Float64Array(n),bmax=new Float64Array(n),bk=new Float64Array(n),alpha=new Float64Array(n)   // link i joins points i and i+1
 const nx=new Float64Array(n),ny=new Float64Array(n),nz=new Float64Array(n),dl=new Float64Array(n),cp=new Float64Array(n)
 const press=new Float64Array(n),fx=new Float64Array(n),fy=new Float64Array(n),lies=new Uint8Array(n),ten=new Float64Array(n)
 ropes.forEach((q,k)=>{
  const d=q.def,ml=(d.mass??.04)*q.s*.001,EA=(d.stretch||600)*1000,rad=d.bend||35
  for(let j=0;j<q.n;j++){
   const i=q.a+j;of[i]=k;m[i]=j===0||j===q.n-1?ml/2:ml;R[i]=q.r;L[i]=j<q.n-1?q.s:0;alpha[i]=q.s/EA/(DT*DT)      // softness of a link: EA in mN
   bmax[i]=q.s*q.s/2/rad;bk[i]=j>0&&j<q.n-1?.5:0
  }
  for(const u of d.lumps||[]){
   const a=Math.max(0,Math.round(u.at/q.s)),b=Math.min(q.n-1,Math.round((u.at+u.len)/q.s))
   for(let j=a;j<=b;j++){const i=q.a+j;m[i]+=(u.mass||0)/(b-a+1);R[i]=Math.max(R[i],u.r||0);if(u.stiff&&j>a&&j<b){bmax[i]=0;bk[i]=.9}}
  }
 })
 function lay(k,f){const q=ropes[k];for(let j=0;j<q.n;j++){const p=f(j*q.s,j);for(let c=0;c<3;c++){X[3*(q.a+j)+c]=P[3*(q.a+j)+c]=p[c];V[3*(q.a+j)+c]=0}}wake(k);side.clear()}
 const pins=new Map(),side=new Map(),st={t:0,awake:0,contacts:0}
 const wake=k=>{for(const q of k===undefined?ropes:[ropes[k]]){q.asleep=false;q.quiet=0}}

 // ---- links
 function links(q){
  const a=q.a,e=q.a+q.n-1
  for(let i=a;i<e;i++){
   const A=3*i,x=X[A+3]-X[A],y=X[A+4]-X[A+1],z=X[A+5]-X[A+2],d=Math.sqrt(x*x+y*y+z*z)+1e-9
   nx[i]=x/d;ny[i]=y/d;nz[i]=z/d
   const c=d-L[i],al=alpha[i];let dg=w[i]+w[i+1]+al,rhs=-c-al*lam[i]
   if(i>a){const off=-w[i]*(nx[i-1]*nx[i]+ny[i-1]*ny[i]+nz[i-1]*nz[i]);dg-=off*cp[i-1];rhs-=off*dl[i-1];cu[i-1]=off}
   // cp[i] needs the coupling to the next link, which is not known yet: it is worked out from its own direction below
   if(i<e-1){const B=A+3,x2=X[B+3]-X[B],y2=X[B+4]-X[B+1],z2=X[B+5]-X[B+2],d2=Math.sqrt(x2*x2+y2*y2+z2*z2)+1e-9;cp[i]=-w[i+1]*(nx[i]*x2+ny[i]*y2+nz[i]*z2)/d2/dg}else cp[i]=0
   dl[i]=rhs/dg
  }
  for(let i=e-2;i>=a;i--)dl[i]-=cp[i]*dl[i+1]
  for(let i=a;i<e;i++){
   const l=dl[i],A=3*i,u=w[i]*l,v=w[i+1]*l;lam[i]+=l
   X[A]-=nx[i]*u;X[A+1]-=ny[i]*u;X[A+2]-=nz[i]*u;X[A+3]+=nx[i]*v;X[A+4]+=ny[i]*v;X[A+5]+=nz[i]*v
  }
 }
 /** Straightens a point that is bent tighter than the rope likes. */
 function bends(q,back){
  for(let j=1;j<q.n-1;j++){
   const i=q.a+(back?q.n-1-j:j),A=3*i,wa=w[i-1],wb=w[i],wc=w[i+1],W=wb+.25*(wa+wc);if(!W)continue
   const x=X[A]-.5*(X[A-3]+X[A+3]),y=X[A+1]-.5*(X[A-2]+X[A+4]),z=X[A+2]-.5*(X[A-1]+X[A+5]),b=Math.sqrt(x*x+y*y+z*z);if(b<=bmax[i]||b<1e-9)continue
   const k=bk[i]*(b-bmax[i])/b/W,ka=.5*k*wa,kb=k*wb,kc=.5*k*wc
   X[A]-=x*kb;X[A+1]-=y*kb;X[A+2]-=z*kb;X[A-3]+=x*ka;X[A-2]+=y*ka;X[A-1]+=z*ka;X[A+3]+=x*kc;X[A+4]+=y*kc;X[A+5]+=z*kc
  }
 }

 // ---- the floor and things. Friction: what a point has been held back by so far in this step is kept, and may not exceed what presses it down.
 function grip(i,A){
  const wantx=fx[i]+P[A]-X[A],wanty=fy[i]+P[A+1]-X[A+1],d=Math.sqrt(wantx*wantx+wanty*wanty),lim=MUS*press[i]
  let k=1;if(d>lim)k=MUK*press[i]/d
  const gx=wantx*k,gy=wanty*k;X[A]+=gx-fx[i];X[A+1]+=gy-fy[i];fx[i]=gx;fy[i]=gy
 }
 function things(q){
  for(let i=q.a;i<q.a+q.n;i++){
   if(!w[i])continue
   const A=3*i,r=R[i]
   if(X[A+2]<r){press[i]+=r-X[A+2];X[A+2]=r;lies[i]=1;grip(i,A)}else if(press[i]>0&&X[A+2]<r+.05)grip(i,A)
   for(let b=0;b<q.boxes.length;b++){
    const B=q.boxes[b],px=Math.min(X[A]-B.lo[0],B.hi[0]-X[A])+r;if(px<=0)continue
    const py=Math.min(X[A+1]-B.lo[1],B.hi[1]-X[A+1])+r;if(py<=0)continue
    const pz=B.hi[2]+r-X[A+2];if(pz<=0||X[A+2]<B.lo[2]-r)continue
    if(pz<=px&&pz<=py){press[i]+=pz;X[A+2]+=pz;lies[i]=1;grip(i,A)}
    else if(px<=py)X[A]+=X[A]>(B.lo[0]+B.hi[0])/2?px:-px
    else X[A+1]+=X[A+1]>(B.lo[1]+B.hi[1])/2?py:-py
   }
  }
  for(const b of q.posts)round(q,b.x,b.y,b.r,b.h??1e9,true)
  for(const f of q.feet)round(q,f.x,f.y,f.r,f.z+16,false)
 }
 /** Which things a rope could touch in this step: only those are looked at. */
 function around(q){
  let x0=1e9,x1=-1e9,y0=1e9,y1=-1e9;for(let i=q.a;i<q.a+q.n;i++){const x=X[3*i],y=X[3*i+1];if(x<x0)x0=x;if(x>x1)x1=x;if(y<y0)y0=y;if(y>y1)y1=y}
  const m=28;x0-=m;x1+=m;y0-=m;y1+=m;const by=b=>b.x+b.r>x0&&b.x-b.r<x1&&b.y+b.r>y0&&b.y-b.r<y1
  q.boxes=boxes.filter(b=>b.hi[0]>x0&&b.lo[0]<x1&&b.hi[1]>y0&&b.lo[1]<y1);q.posts=posts.filter(by);q.feet=feet.filter(f=>f.z<FEETZ&&by(f))
 }
 /** Keeps the pieces of a rope out of an upright bar. */
 function round(q,cx,cy,cr,h,rub){
  const e=q.a+q.n-1
  for(let i=q.a;i<e;i++){
   const A=3*i,ax=X[A]-cx,ay=X[A+1]-cy,far=cr+R[i]+L[i];if(ax>far||ax<-far||ay>far||ay<-far||X[A+2]>h)continue
   const bx=X[A+3]-cx,by=X[A+4]-cy,ux=bx-ax,uy=by-ay,uu=ux*ux+uy*uy;let t=uu>1e-6?-(ax*ux+ay*uy)/uu:0;t=t<0?0:t>1?1:t
   const dx=ax+ux*t,dy=ay+uy*t,d=Math.sqrt(dx*dx+dy*dy),gap=cr+R[i]-d;if(gap<=0||d<1e-6)continue
   const wa=w[i]*(1-t),wb=w[i+1]*t,W=wa*(1-t)+wb*t;if(W<1e-9)continue
   const k=gap/d/W;X[A]+=dx*k*wa;X[A+1]+=dy*k*wa;X[A+3]+=dx*k*wb;X[A+4]+=dy*k*wb
   if(rub){                                                 // a rope drawn round a bar rubs on it: some of its sliding is taken back
    const tx=-dy/d,ty=dx/d,sl=((X[A]-P[A])*tx+(X[A+1]-P[A+1])*ty)*(1-t)+((X[A+3]-P[A+3])*tx+(X[A+4]-P[A+4])*ty)*t,lim=RUB*gap,g=sl>lim?lim:sl<-lim?-lim:sl
    X[A]-=tx*g*wa/W;X[A+1]-=ty*g*wa/W;X[A+3]-=tx*g*wb/W;X[A+4]-=ty*g*wb/W
   }
  }
 }

 // ---- rope against rope, piece against piece
 const CELL=48,TS=1<<12,head=new Int32Array(TS+1),order=new Int32Array(n),cell=new Int32Array(n),MARGIN=14
 const key=(a,b)=>((a*73856093)^(b*19349663))&(TS-1)
 let pairs=[],age=99
 function near(){
  head.fill(0)
  for(let i=0;i<n;i++){if(!L[i]){cell[i]=-1;continue}cell[i]=key(Math.floor((X[3*i]+X[3*i+3])/2/CELL),Math.floor((X[3*i+1]+X[3*i+4])/2/CELL));head[cell[i]+1]++}
  for(let k=0;k<TS;k++)head[k+1]+=head[k]
  const fill=head.slice(0,TS);for(let i=0;i<n;i++)if(cell[i]>=0)order[fill[cell[i]]++]=i
  pairs=[]
  for(let i=0;i<n;i++){
   if(cell[i]<0)continue
   const cx=Math.floor((X[3*i]+X[3*i+3])/2/CELL),cy=Math.floor((X[3*i+1]+X[3*i+4])/2/CELL),qi=ropes[of[i]]
   for(let ex=-1;ex<=1;ex++)for(let ey=-1;ey<=1;ey++){
    const h=key(cx+ex,cy+ey)
    for(let t=head[h];t<head[h+1];t++){
     const j=order[t];if(j<=i)continue
     const qj=ropes[of[j]];if(qi.asleep&&qj.asleep)continue
     const rs=R[i]+R[j];if(qi===qj&&(j-i)*qi.s<rs+3*qi.s)continue
     const x=(X[3*i]+X[3*i+3]-X[3*j]-X[3*j+3])/2,y=(X[3*i+1]+X[3*i+4]-X[3*j+1]-X[3*j+4])/2,z=(X[3*i+2]+X[3*i+5]-X[3*j+2]-X[3*j+5])/2,reach=(L[i]+L[j])/2+rs+MARGIN
     if(x*x+y*y+z*z>reach*reach)continue
     pairs.push(i,j)
    }
   }
  }
  age=0
 }
 const MAXC=4000,CI=new Int32Array(MAXC),CJ=new Int32Array(MAXC),CS=new Float64Array(MAXC),CT=new Float64Array(MAXC),CX=new Float64Array(MAXC),CY=new Float64Array(MAXC),CZ=new Float64Array(MAXC),CP=new Float64Array(MAXC),FX=new Float64Array(MAXC),FY=new Float64Array(MAXC),FZ=new Float64Array(MAXC)
 let nc=0
 function touching(){
  nc=0;const seen=new Set()
  for(let k=0;k<pairs.length&&nc<MAXC;k+=2){
   const i=pairs[k],j=pairs[k+1],A=3*i,B=3*j
   // the closest points of the two pieces, before this step's movement
   const ux=P[A+3]-P[A],uy=P[A+4]-P[A+1],uz=P[A+5]-P[A+2],vx=P[B+3]-P[B],vy=P[B+4]-P[B+1],vz=P[B+5]-P[B+2],rx=P[A]-P[B],ry=P[A+1]-P[B+1],rz=P[A+2]-P[B+2]
   const a=ux*ux+uy*uy+uz*uz+1e-9,e=vx*vx+vy*vy+vz*vz+1e-9,b=ux*vx+uy*vy+uz*vz,c=ux*rx+uy*ry+uz*rz,f=vx*rx+vy*ry+vz*rz,den=a*e-b*b
   let s=den>1e-4*a*e?(b*f-c*e)/den:.5;s=s<0?0:s>1?1:s;let t=(b*s+f)/e;if(t<0){t=0;s=-c/a;s=s<0?0:s>1?1:s}else if(t>1){t=1;s=(b-c)/a;s=s<0?0:s>1?1:s}
   const dx=rx+ux*s-vx*t,dy=ry+uy*s-vy*t,dz=rz+uz*s-vz*t,d=Math.sqrt(dx*dx+dy*dy+dz*dz),rs=R[i]+R[j];if(d>rs+8)continue
   const id=i*n+j,old=side.get(id);seen.add(id)
   let x=0,y=0,z=1;if(d>.3){x=dx/d;y=dy/d;z=dz/d}
   if(old){if(d<=.3||x*old[0]+y*old[1]+z*old[2]<-.2){x=old[0];y=old[1];z=old[2]}else{old[0]=x;old[1]=y;old[2]=z}}else side.set(id,[x,y,z])
   CI[nc]=i;CJ[nc]=j;CS[nc]=s;CT[nc]=t;CX[nc]=x;CY[nc]=y;CZ[nc]=z;CP[nc]=FX[nc]=FY[nc]=FZ[nc]=0;nc++
  }
  if(st.steps%60===0)for(const id of side.keys())if(!seen.has(id))side.delete(id)
 }
 function contacts(){
  for(let c=0;c<nc;c++){
   const i=CI[c],j=CJ[c],A=3*i,B=3*j,s=CS[c],t=CT[c],x=CX[c],y=CY[c],z=CZ[c]
   const wa=w[i]*(1-s),wb=w[i+1]*s,wc=w[j]*(1-t),wd=w[j+1]*t,W=wa*(1-s)+wb*s+wc*(1-t)+wd*t;if(W<1e-9)continue
   let gx=X[A]*(1-s)+X[A+3]*s-X[B]*(1-t)-X[B+3]*t,gy=X[A+1]*(1-s)+X[A+4]*s-X[B+1]*(1-t)-X[B+4]*t,gz=X[A+2]*(1-s)+X[A+5]*s-X[B+2]*(1-t)-X[B+5]*t
   const gap=R[i]+R[j]-(gx*x+gy*y+gz*z);if(gap<=0&&CP[c]<=0)continue
   const add=gap>0?Math.min(gap,3):Math.max(gap,-CP[c]);CP[c]+=add                                            // pushes only, and takes back what turned out to be too much
   // friction between the two, limited by how hard they press
   gx-=P[A]*(1-s)+P[A+3]*s-P[B]*(1-t)-P[B+3]*t;gy-=P[A+1]*(1-s)+P[A+4]*s-P[B+1]*(1-t)-P[B+4]*t;gz-=P[A+2]*(1-s)+P[A+5]*s-P[B+2]*(1-t)-P[B+5]*t
   const nn=gx*x+gy*y+gz*z;let hx=FX[c]-(gx-nn*x),hy=FY[c]-(gy-nn*y),hz=FZ[c]-(gz-nn*z);const h=Math.sqrt(hx*hx+hy*hy+hz*hz),lim=RUB*CP[c];if(h>lim){const k=lim/h;hx*=k;hy*=k;hz*=k}
   const mx=(x*add+hx-FX[c])/W,my=(y*add+hy-FY[c])/W,mz=(z*add+hz-FZ[c])/W;FX[c]=hx;FY[c]=hy;FZ[c]=hz
   X[A]+=mx*wa;X[A+1]+=my*wa;X[A+2]+=mz*wa;X[A+3]+=mx*wb;X[A+4]+=my*wb;X[A+5]+=mz*wb;X[B]-=mx*wc;X[B+1]-=my*wc;X[B+2]-=mz*wc;X[B+3]-=mx*wd;X[B+4]-=my*wd;X[B+5]-=mz*wd
  }
 }

 // ---- one step
 const DAMP=Math.pow(.99,DT*240),SOFTT=1-Math.exp(-DT/.1)
 function step(){
  st.t+=DT;st.steps=(st.steps||0)+1
  // something that moves into a sleeping rope wakes it
  for(const f of feet)if(f.z<FEETZ)for(const q of ropes)if(q.asleep)for(let i=q.a;i<q.a+q.n;i++)if(Math.abs(X[3*i]-f.x)<f.r+R[i]+12&&Math.abs(X[3*i+1]-f.y)<f.r+R[i]+12&&Math.hypot(X[3*i]-f.x,X[3*i+1]-f.y)<f.r+R[i]-.5){q.asleep=false;q.quiet=0;break}
  const up=ropes.filter(q=>!q.asleep);st.awake=up.length;if(!up.length)return
  for(let i=0;i<n;i++)w[i]=ropes[of[i]].asleep?0:1/m[i]
  for(const i of pins.keys())w[i]=0
  P.set(X);press.fill(0);fx.fill(0);fy.fill(0);lies.fill(0);lam.fill(0)
  for(const q of up)for(let i=q.a;i<q.a+q.n;i++){
   if(!w[i])continue
   const A=3*i;V[A+2]-=G*DT;V[A]*=DAMP;V[A+1]*=DAMP;V[A+2]*=DAMP
   const v=Math.sqrt(V[A]*V[A]+V[A+1]*V[A+1]+V[A+2]*V[A+2]);if(v>1500){const k=1500/v;V[A]*=k;V[A+1]*=k;V[A+2]*=k}
   X[A]+=V[A]*DT;X[A+1]+=V[A+1]*DT;X[A+2]+=V[A+2]*DT
  }
  for(const [i,p] of pins)if(!ropes[of[i]].asleep){X[3*i]=p.p[0];X[3*i+1]=p.p[1];X[3*i+2]=p.p[2]}
  for(const q of up)around(q)
  if(++age>5||st.far)near()
  touching()
  for(let it=0;it<ITERS;it++){
   for(const q of up){bends(q,it&1);links(q)}
   contacts()
   for(const q of up)things(q)
  }
  let quick=0
  for(const q of up){
   let fast=0
   for(let i=q.a;i<q.a+q.n;i++){
    const A=3*i;let x=(X[A]-P[A])/DT,y=(X[A+1]-P[A+1])/DT,z=(X[A+2]-P[A+2])/DT,v=Math.sqrt(x*x+y*y+z*z)
    if(w[i]&&lies[i]){const k=v/(v+3);x*=k;y*=k;z*=z>0?.3:1;v*=k}                             // on the floor slow creeping dies out, and nothing bounces
    V[A]=x;V[A+1]=y;V[A+2]=z;if(v>fast)fast=v
    ten[i]+=(-lam[i]/(DT*DT)*.001-ten[i])*SOFTT
   }
   q.speed=fast;q.moved=true;if(fast>quick)quick=fast
   if(fast<9&&![...pins].some(([i,p])=>of[i]===of[q.a]&&p.busy>st.t-.3)){q.quiet+=DT;if(q.quiet>.5){q.asleep=true;for(let i=q.a;i<q.a+q.n;i++)V[3*i]=V[3*i+1]=V[3*i+2]=0}}else q.quiet=0
  }
  st.far=quick*DT*5>MARGIN/2;st.contacts=nc
  // a rope that is moved under or over a sleeping one wakes it
  for(let c=0;c<nc;c++)if(CP[c]>0){const a=ropes[of[CI[c]]],b=ropes[of[CJ[c]]];if(a.asleep!==b.asleep){const v=a.asleep?CJ[c]:CI[c];if(Math.hypot(V[3*v],V[3*v+1],V[3*v+2])>12){a.asleep=b.asleep=false;a.quiet=b.quiet=0}}}
  for(const [i,p] of pins)if(p.limit&&pull(i)>p.limit){p.over=(p.over||0)+DT*(pull(i)>1.1*p.limit?8:1);if(p.over>.08){pins.delete(i);if(p.slip)p.slip(i)}}else p.over=0
 }

 // ---- handles
 /** Hold point i at p. Call every step while moving it. o: {name, limit, slip(i)}: above `limit` newtons for 0.08 s, or 10 % above it for 0.01 s, it slips out and slip is called. */
 function hold(i,p,o={}){
  const old=pins.get(i);if(old&&Math.abs(old.p[0]-p[0])+Math.abs(old.p[1]-p[1])+Math.abs(old.p[2]-p[2])<1e-4){Object.assign(old,o);return}
  pins.set(i,{...(old||{}),...o,p:[p[0],p[1],p[2]],busy:old||o.set===undefined?st.t:-9});wake(of[i])
 }
 const free=i=>{if(pins.delete(i))wake(of[i])}
 /** What the rope pulls on held point i with, in N: the tensions of the links on either side, as arrows, added up. */
 const pull=i=>{const f=pullVec(i);return Math.sqrt(f[0]*f[0]+f[1]*f[1]+f[2]*f[2])}
 /** The same as an arrow [x, y, z]: the way the rope pulls whatever is holding the point. */
 function pullVec(i){
  const q=ropes[of[i]];let x=0,y=0,z=0
  for(const [k,s] of [[i,1],[i-1,-1]])if(k>=q.a&&k<q.a+q.n-1){x+=nx[k]*ten[k]*s;y+=ny[k]*ten[k]*s;z+=nz[k]*ten[k]*s}
  return [x,y,z]
 }
 const pos=i=>[X[3*i],X[3*i+1],X[3*i+2]]
 /** The point of rope k that is d mm along it. */
 const node=(k,d)=>{const q=ropes[k];return q.a+Math.max(0,Math.min(q.n-1,Math.round(d/q.s)))}
 const along=i=>(i-ropes[of[i]].a)*ropes[of[i]].s
 /** The point nearest to a line of sight {from, dir}: {i, k, d (distance from the line), t}, or null when none is within `within` mm. */
 function pick(ray,within=20){
  let best=null
  for(let i=0;i<n;i++){const x=X[3*i]-ray.from[0],y=X[3*i+1]-ray.from[1],z=X[3*i+2]-ray.from[2],t=x*ray.dir[0]+y*ray.dir[1]+z*ray.dir[2];if(t<0)continue;const d=Math.sqrt(Math.max(0,x*x+y*y+z*z-t*t));if(d<within&&(!best||d<best.d))best={i,k:of[i],d,t}}
  return best
 }
 /** Every place where rope a crosses rope b seen from above: [{i, j, x, y, over}] with over = true where a lies on top. */
 function crossings(a,b){
  const out=[],p=ropes[a],q=ropes[b]
  for(let i=p.a;i<p.a+p.n-1;i++){
   const x=X[3*i],y=X[3*i+1],ux=X[3*i+3]-x,uy=X[3*i+4]-y
   for(let j=q.a;j<q.a+q.n-1;j++){
    if(a===b&&j<i+2)continue
    const rx=X[3*j]-x,ry=X[3*j+1]-y;if(rx>50||rx<-50||ry>50||ry<-50)continue
    const vx=X[3*j+3]-X[3*j],vy=X[3*j+4]-X[3*j+1],den=ux*vy-uy*vx;if(Math.abs(den)<1e-6)continue
    const s=(rx*vy-ry*vx)/den,t=(rx*uy-ry*ux)/den;if(s<0||s>=1||t<0||t>=1)continue
    out.push({i,j,x:x+ux*s,y:y+uy*s,over:X[3*i+2]+(X[3*i+5]-X[3*i+2])*s>X[3*j+2]+(X[3*j+5]-X[3*j+2])*t})
   }
  }
  return out
 }
 /** Length of rope k for which test(x, y, z) is true, in mm. */
 function lengthWhere(k,test){const q=ropes[k];let s=0;for(let i=q.a;i<q.a+q.n-1;i++)if(test((X[3*i]+X[3*i+3])/2,(X[3*i+1]+X[3*i+4])/2,(X[3*i+2]+X[3*i+5])/2))s+=L[i];return s}

 // ---- the shape to draw: a round bar through the points, rounded off between them
 const SEG=7,cosA=[],sinA=[];for(let j=0;j<SEG;j++){cosA.push(Math.cos(j/SEG*2*Math.PI));sinA.push(Math.sin(j/SEG*2*Math.PI))}
 const made=[]
 function mesh(k){
  const q=ropes[k],N=2*(q.n-1)+1
  if(!made[k]){const I=[];for(let a=0;a<N-1;a++)for(let j=0;j<SEG;j++){const p=a*SEG+j,r=a*SEG+(j+1)%SEG;I.push(p,p+SEG,r,r,p+SEG,r+SEG)}made[k]={p:new Float32Array(3*N*SEG),n:new Float32Array(3*N*SEG),i0:I,c:new Float64Array(3*N)}}
  const g=made[k],c=g.c,first=!g.sent
  for(let a=0;a<q.n;a++)for(let d=0;d<3;d++)c[6*a+d]=X[3*(q.a+a)+d]
  for(let a=0;a<q.n-1;a++)for(let d=0;d<3;d++){const p1=c[6*a+d],p2=c[6*a+6+d],p0=a?c[6*a-6+d]:p1,p3=a<q.n-2?c[6*a+12+d]:p2;c[6*a+3+d]=(9*(p1+p2)-p0-p3)/16}
  let ux=0,uy=0,uz=1
  for(let a=0;a<N;a++){
   const f=3*Math.min(N-1,a+1),b=3*Math.max(0,a-1);let tx=c[f]-c[b],ty=c[f+1]-c[b+1],tz=c[f+2]-c[b+2],l=Math.sqrt(tx*tx+ty*ty+tz*tz)||1;tx/=l;ty/=l;tz/=l
   if(!a&&Math.abs(tz)>.9){ux=1;uz=0}
   let e=ux*tx+uy*ty+uz*tz;ux-=e*tx;uy-=e*ty;uz-=e*tz;l=Math.sqrt(ux*ux+uy*uy+uz*uz);if(l<1e-6){ux=ty;uy=-tx;uz=0;l=Math.sqrt(ux*ux+uy*uy)||1};ux/=l;uy/=l;uz/=l
   const vx=ty*uz-tz*uy,vy=tz*ux-tx*uz,vz=tx*uy-ty*ux
   for(let j=0;j<SEG;j++){const t=3*(a*SEG+j),x=ux*cosA[j]+vx*sinA[j],y=uy*cosA[j]+vy*sinA[j],z=uz*cosA[j]+vz*sinA[j];g.n[t]=x;g.n[t+1]=y;g.n[t+2]=z;g.p[t]=c[3*a]+x*q.r;g.p[t+1]=c[3*a+1]+y*q.r;g.p[t+2]=c[3*a+2]+z*q.r}
  }
  q.moved=false;g.sent=true
  return first?{p:g.p,n:g.n,i:g.i0}:{p:g.p,n:g.n}                                             // the triangles only the first time: they never change
 }
 defs.forEach((d,k)=>{if(d.place)lay(k,d.place)})
 return {DT,n,X,V,P,R,m,L,of,ropes,pins,st,boxes,posts,feet,step,lay,hold,free,pull,pullVec,pos,node,along,pick,crossings,lengthWhere,mesh,wake,tension:i=>ten[i]}
}
if(typeof module!=='undefined')module.exports={makeRope}
