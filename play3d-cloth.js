'use strict'
// Cloth for the bed scene: a grid of points held together by links (position-based dynamics), with thickness,
// friction on what it lies on, and contact with itself. No drawing here; bed.js draws it.
// Units mm and seconds, z up.
/**
 * o: nx, ny (points across and along), s (spacing), th (half thickness), mass (kg), dt, iters,
 *    boxes [{lo, hi, open, cut}] solid blocks (open: a side to leave out, 'x+' etc.; ramp: true slopes its top up towards +y), wallY (a wall across the head end, above wallZ),
 *    pillows [{c, r, yaw}] (kept by reference: move them and the cloth follows), place(i, j) -> [x, y, z] where each point starts.
 */
function makeCloth(o){
 const {nx,ny,s,th}=o,n=nx*ny,DT=o.dt||1/240,ITERS=o.iters||8,G=9810,MU_S=o.grip??.55,MU_K=o.slide??.45,m=(o.mass||1.6)/n
 const X=new Float64Array(3*n),P=new Float64Array(3*n),V=new Float64Array(3*n),w=new Float64Array(n).fill(1),onTop=new Uint8Array(n),load=new Float32Array(n),was=new Float32Array(n),under=new Uint8Array(n),now=new Uint8Array(n),SOFT=o.soft??.3,RUB=o.rub??.5
 const id=(i,j)=>i*nx+j
 const lay=()=>{for(let i=0;i<ny;i++)for(let j=0;j<nx;j++)X.set(o.place(i,j),3*id(i,j))}
 lay()
 // links: along the weave, across the squares (so it does not shear freely), and over two squares (so it does not fold too sharply)
 const A=[],B=[],L=[],K=[]
 for(const [di,dj,k] of [[0,1,1],[1,0,1],[1,1,.6],[1,-1,.6],[0,2,.25],[2,0,.25]])
  for(let i=0;i+di<ny;i++)for(let j=Math.max(0,-dj);j+dj<nx&&j<nx;j++){A.push(id(i,j));B.push(id(i+di,j+dj));L.push(s*Math.hypot(di,dj));K.push(k)}
 const LA=Int32Array.from(A),LB=Int32Array.from(B),LL=Float64Array.from(L),LK=Float64Array.from(K),NL=LA.length
 const pins=new Map()                                        // point -> [x, y, z] it is held at
 const st={t:0,asleep:false,quiet:0,pull:0,work:0,speed:0}
 const boxes=o.boxes||[],pillows=o.pillows||[]

 const pc=[]
 const api={plough:null}
 function collide(){
  for(let q=0;q<pillows.length;q++){const p=pillows[q];pc[q]=[Math.cos(p.yaw*Math.PI/180),Math.sin(p.yaw*Math.PI/180),Math.max(p.r[0],p.r[1])+th]}
  for(let i=0;i<n;i++){
   if(!w[i])continue
   const a=3*i;let x=X[a],y=X[a+1],z=X[a+2]
   for(let q=0;q<boxes.length;q++){const b=boxes[q]
    const px=Math.min(x-b.lo[0],b.hi[0]-x)+th,py=Math.min(y-b.lo[1],b.hi[1]-y)+th,pz=b.hi[2]+th-z
    if(px<=0||py<=0||pz<=0||z<b.lo[2]-th)continue
    if(b.ramp){                                              // a ramp: its top slopes up from the -y end (lo z) to the +y end (hi z); smooth, so cloth dragged along it rides up
     const ly=b.hi[1]-b.lo[1],lz=b.hi[2]-b.lo[2],r=Math.sqrt(ly*ly+lz*lz),u=((z-b.lo[2])*ly-(y-b.lo[1])*lz)/r-th
     if(u>=0)continue
     if(px<-u){const side=x>(b.lo[0]+b.hi[0])/2?1:-1;x+=side*px}else{y+=u*lz/r;z-=u*ly/r}
     continue
    }
    if(pz<=px&&pz<=py){                                      // on top: lifted out, and held by friction
     z+=pz;onTop[i]=1
     const dx=x-P[a],dy=y-P[a+1],d=Math.sqrt(dx*dx+dy*dy),press=pz+load[i]*G*DT*DT       // what lies on this point presses it down too
     if(d<MU_S*press){x=P[a];y=P[a+1]}else{const k=Math.max(0,1-MU_K*press/d);x=P[a]+dx*k;y=P[a+1]+dy*k}
    }else if(px<=py){
     const side=x>(b.lo[0]+b.hi[0])/2?1:-1;if(b.open===(side>0?'x+':'x-'))continue
     x+=side*px;z=P[a+2]+(z-P[a+2])*.6                        // hanging down the side: it drags a little
    }else{
     const side=y>(b.lo[1]+b.hi[1])/2?1:-1;if(b.open===(side>0?'y+':'y-'))continue
     y+=side*py
    }
   }
   if(api.plough&&z>api.plough.z){                             // something pushing the upper layers along: {x, y, c, s (its heading), back, front, hw, z, cols, rows (which columns and rows of the cloth it moves)}
    const g=api.plough,dx=x-g.x,dy=y-g.y,u=dx*g.c+dy*g.s,j=i%nx,r=(i-j)/nx;if(j>=g.cols[0]&&j<=g.cols[1]&&r>=g.rows[0]&&r<=g.rows[1]&&u>g.back&&u<g.front&&Math.abs(dy*g.c-dx*g.s)<g.hw){x+=(g.front-u)*g.c;y+=(g.front-u)*g.s}
   }
   if(o.wallY!==undefined&&y>o.wallY-th&&z>o.wallZ)y=o.wallY-th
   if(z<th){z=th;x=P[a]+(x-P[a])*.3;y=P[a+1]+(y-P[a+1])*.3}
   for(let e=0;e<pillows.length;e++){
    const p=pillows[e],dx=x-p.c[0],dy=y-p.c[1],dz=z-p.c[2],far=pc[e][2];if(dx>far||dx<-far||dy>far||dy<-far||dz>p.r[2]+th||dz<-p.r[2]-th)continue
    const c=pc[e][0],sn=pc[e][1],u=(c*dx+sn*dy)/(p.r[0]+th),v=(-sn*dx+c*dy)/(p.r[1]+th),q=dz/(p.r[2]+th),k=Math.sqrt(u*u+v*v+q*q)
    if(k<1&&k>1e-6){const U=u/k*(p.r[0]+th),W=v/k*(p.r[1]+th);x=p.c[0]+c*U-sn*W;y=p.c[1]+sn*U+c*W;z=p.c[2]+q/k*(p.r[2]+th)}
   }
   X[a]=x;X[a+1]=y;X[a+2]=z
  }
 }
 // contact with itself: points closer than the cloth is thick are pushed apart, unless they are neighbours in the weave
 const TS=1<<14,head=new Int32Array(TS+1),order=new Int32Array(n),cell=new Int32Array(n),DMIN=2*th
 const key=(a,b,c)=>((a*73856093)^(b*19349663)^(c*83492791))&(TS-1)
 function selfCollide(){
  head.fill(0);was.set(load);under.set(now);now.fill(0);load.fill(0);touching=0
  for(let i=0;i<n;i++){cell[i]=key(Math.floor(X[3*i]/DMIN),Math.floor(X[3*i+1]/DMIN),Math.floor(X[3*i+2]/DMIN));head[cell[i]+1]++}
  for(let k=0;k<TS;k++)head[k+1]+=head[k]
  const fill=head.slice(0,TS)
  for(let i=0;i<n;i++)order[fill[cell[i]]++]=i
  for(let i=0;i<n;i++){
   const a=3*i,cx=Math.floor(X[a]/DMIN),cy=Math.floor(X[a+1]/DMIN),cz=Math.floor(X[a+2]/DMIN),ii=(i/nx)|0,ij=i%nx
   for(let ex=-1;ex<=1;ex++)for(let ey=-1;ey<=1;ey++)for(let ez=-1;ez<=1;ez++){
    const h=key(cx+ex,cy+ey,cz+ez)
    for(let t=head[h];t<head[h+1];t++){
     const j=order[t];if(j<=i)continue
     const ji=(j/nx)|0,jj=j%nx;if(Math.abs(ji-ii)<=2&&Math.abs(jj-ij)<=2)continue
     const b=3*j,dx=X[a]-X[b],dy=X[a+1]-X[b+1],dz=X[a+2]-X[b+2],d2=dx*dx+dy*dy+dz*dz
     if(d2>=DMIN*DMIN||d2<1e-9)continue
     const d=Math.sqrt(d2),wa=w[i],wb=w[j];if(!(wa+wb))continue
     const c=.7*(DMIN-d)/d/(wa+wb)
     if(touching<PAIRS){pair[2*touching]=i;pair[2*touching+1]=j;touching++}
     X[a]+=dx*c*wa;X[a+1]+=dy*c*wa;X[a+2]+=dz*c*wa;X[b]-=dx*c*wb;X[b+1]-=dy*c*wb;X[b+2]-=dz*c*wb
     // layers rub: part of their sliding over each other in this step is taken back, and the upper one's weight goes onto the lower
     const rx=X[a]-P[a]-X[b]+P[b],ry=X[a+1]-P[a+1]-X[b+1]+P[b+1],rz=X[a+2]-P[a+2]-X[b+2]+P[b+2],rn=(rx*dx+ry*dy+rz*dz)/d2,f=RUB/(wa+wb)
     X[a]-=(rx-rn*dx)*f*wa;X[a+1]-=(ry-rn*dy)*f*wa;X[a+2]-=(rz-rn*dz)*f*wa;X[b]+=(rx-rn*dx)*f*wb;X[b+1]+=(ry-rn*dy)*f*wb;X[b+2]+=(rz-rn*dz)*f*wb
     // the upper point's weight, and what it carries, is shared out over the points it rests on (counted in the step before)
     const up=dz>0?i:j,lo=dz>0?j:i,nz=Math.abs(dz)/d;let share=0
     if(nz>.6){share=Math.min(8,1+was[up])/Math.max(1,under[up]);now[up]++;load[lo]+=share}      // only what lies on top weighs on it, not what leans against it
     rubbed+=Math.sqrt(Math.max(0,rx*rx+ry*ry+rz*rz-rn*rn*d2))*Math.max(share,.25)
    }
   }
  }
 }
 let rubbed=0,touching=0
 const PAIRS=24000,pair=new Int32Array(2*PAIRS),lying=new Uint8Array(n),CALM=o.calm??(typeof process!=='undefined'&&+process.env.CALM||120)
 const DAMP=Math.pow(.992,DT*240)
 const hold=()=>{for(const [i,p] of pins){X[3*i]=p[0];X[3*i+1]=p[1];X[3*i+2]=p[2]}}
 /** One step of DT. reeled: how far the cord was wound in during this step (for the estimate of the pull on it). */
 function step(reeled=0){
  if(st.asleep&&!pins.size)return
  st.asleep=false;P.set(X);w.fill(1);for(const i of pins.keys())w[i]=0
  for(let i=0;i<n;i++){if(!w[i])continue;const a=3*i;V[a+2]-=G*DT;V[a]*=DAMP;V[a+1]*=DAMP;V[a+2]*=DAMP;X[a]+=V[a]*DT;X[a+1]+=V[a+1]*DT;X[a+2]+=V[a+2]*DT}
  hold();onTop.fill(0)
  for(let it=0;it<ITERS;it++){
   const fwd=it%2===0
   for(let q=0;q<NL;q++){
    const c=fwd?q:NL-1-q,i=LA[c],j=LB[c],wa=w[i],wb=w[j];if(!(wa+wb))continue
    const a=3*i,b=3*j,dx=X[b]-X[a],dy=X[b+1]-X[a+1],dz=X[b+2]-X[a+2],d=Math.sqrt(dx*dx+dy*dy+dz*dz)+1e-9,k=LK[c]*(d<LL[c]&&LK[c]>.3?SOFT:1)*(d-LL[c])/d/(wa+wb)
    X[a]+=dx*k*wa;X[a+1]+=dy*k*wa;X[a+2]+=dz*k*wa;X[b]-=dx*k*wb;X[b+1]-=dy*k*wb;X[b+2]-=dz*k*wb
   }
   collide()
  }
  rubbed=0;selfCollide();collide();hold()
  let fast=0,busy=0,work=MU_K*m*9.81*rubbed*.001                     // layers sliding over each other
  for(let i=0;i<n;i++){
   const a=3*i,dx=X[a]-P[a],dy=X[a+1]-P[a+1],dz=X[a+2]-P[a+2];V[a]=dx/DT;V[a+1]=dy/DT;V[a+2]=dz/DT
   const v2=V[a]*V[a]+V[a+1]*V[a+1]+V[a+2]*V[a+2];if(v2>fast)fast=v2;if(v2>900)busy++
   work+=m*9.81*dz*.001+(onTop[i]?MU_K*m*9.81*(1+load[i])*Math.sqrt(dx*dx+dy*dy)*.001:0)      // joules: lifting, and sliding on the sheet
  }
  // layers that touch do not bounce off each other: most of the speed at which they part or close is taken out
  for(let t=0;t<touching;t++){
   const i=pair[2*t],j=pair[2*t+1],a=3*i,b=3*j,wa=w[i],wb=w[j],dx=X[a]-X[b],dy=X[a+1]-X[b+1],dz=X[a+2]-X[b+2],d2=dx*dx+dy*dy+dz*dz+1e-9
   const k=.8*((V[a]-V[b])*dx+(V[a+1]-V[b+1])*dy+(V[a+2]-V[b+2])*dz)/d2/(wa+wb)
   V[a]-=dx*k*wa;V[a+1]-=dy*k*wa;V[a+2]-=dz*k*wa;V[b]+=dx*k*wb;V[b+1]+=dy*k*wb;V[b+2]+=dz*k*wb
  }
  // cloth that lies on something does not keep creeping and twitching: slow movement dies out, fast movement is hardly touched
  busy=0
  for(let t=0;t<touching;t++){lying[pair[2*t]]=1;lying[pair[2*t+1]]=1}
  for(let i=0;i<n;i++){
   const a=3*i,v=Math.sqrt(V[a]*V[a]+V[a+1]*V[a+1]+V[a+2]*V[a+2])
   if(lying[i]||onTop[i]){const k=v/(v+CALM);V[a]*=k;V[a+1]*=k;V[a+2]*=k;if(v*k>30)busy++;lying[i]=0}else if(v>30)busy++
  }
  // what the cord must be doing: the work done on the duvet in this step over the length wound in
  const e=1-Math.exp(-DT/.3)
  if(reeled>1e-6){st.pull+=(Math.max(0,work)/(reeled*.001)-st.pull)*e}else st.pull+=(0-st.pull)*e
  st.speed=Math.sqrt(fast);st.t+=DT;dirty=true
  st.busy=busy/n                                             // share of the cloth moving faster than 30 mm/s
  if(st.busy<.012&&!pins.size){st.quiet+=DT;if(st.quiet>.6){st.asleep=true;V.fill(0)}}else st.quiet=0
 }
 const wake=()=>{st.asleep=false;st.quiet=0}
 /** Lay the cloth out again as it started. */
 const reset=()=>{lay();V.fill(0);pins.clear();load.fill(0);wake();dirty=true;st.t+=DT}
 /** Put every point somewhere new: f(i, j) gives [x, y, z]. Nothing is moving or held afterwards. */
 const layout=f=>{for(let i=0;i<ny;i++)for(let j=0;j<nx;j++)X.set(f(i,j),3*id(i,j));P.set(X);V.fill(0);pins.clear();load.fill(0);wake();dirty=true;st.t+=DT}
 const pos=i=>[X[3*i],X[3*i+1],X[3*i+2]]
 /** The points within r squares of (i, j). */
 function patch(i,j,r=1){const out=[];for(let a=Math.max(0,i-r);a<=Math.min(ny-1,i+r);a++)for(let b=Math.max(0,j-r);b<=Math.min(nx-1,j+r);b++)out.push(id(a,b));return out}
 /** Hold a group of points where they are, shifted by d. Call every step while holding; release() lets go. */
 function shift(cells,d){wake();for(const i of cells){const p=pins.get(i)||pos(i);pins.set(i,[p[0]+d[0],p[1]+d[1],p[2]+d[2]])}}
 function release(cells){if(cells)for(const i of cells)pins.delete(i);else pins.clear();wake()}
 // the height of the cloth's upper side over the floor plan, for whatever stands or lies on it
 const CS=40,GX=Math.ceil(3600/CS),GY=Math.ceil(4000/CS),top=new Float32Array(GX*GY);let dirty=true
 function topAt(x,y){
  if(dirty){top.fill(-1);for(let i=0;i<n;i++){const a=Math.floor((X[3*i]+1800)/CS),b=Math.floor((X[3*i+1]+2000)/CS);if(a<0||b<0||a>=GX||b>=GY)continue;const k=b*GX+a,z=X[3*i+2]+th;if(z>top[k])top[k]=z};dirty=false}
  const a=Math.floor((x+1800)/CS),b=Math.floor((y+2000)/CS);let z=-1
  for(let u=a-1;u<=a+1;u++)for(let v=b-1;v<=b+1;v++)if(u>=0&&v>=0&&u<GX&&v<GY&&top[v*GX+u]>z)z=top[v*GX+u]
  return z
 }
 /** Share of a rectangle of the floor plan [x0, x1, y0, y1] that has cloth over it above height z. */
 function cover(r,z){
  const c=30,gx=Math.ceil((r[1]-r[0])/c),gy=Math.ceil((r[3]-r[2])/c),g=new Uint8Array(gx*gy)
  for(let i=0;i<n;i++){
   if(X[3*i+2]<z)continue
   const a=Math.floor((X[3*i]-r[0])/c),b=Math.floor((X[3*i+1]-r[2])/c)
   for(let u=a-1;u<=a+1;u++)for(let v=b-1;v<=b+1;v++)if(u>=0&&v>=0&&u<gx&&v<gy)g[v*gx+u]=1
  }
  let k=0;for(let q=0;q<g.length;q++)k+=g[q];return k/g.length
 }
 return Object.assign(api,{nx,ny,n,s,th,X,V,P,pins,st,DT,id,pos,patch,shift,release,step,wake,reset,layout,topAt,cover,pillows,boxes})
}
if(typeof module!=='undefined')module.exports={makeCloth}
