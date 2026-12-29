'use strict'
// Tying a shoe: the robot lies on its shell beside the shoe and works with both front claws. Loaded after play3d.js and play3d-person.js.
// mm, seconds, newtons, degrees. x: from the robot to the shoe, y: towards the toes, z up.
// The two lace ends are chains of points with thickness, stiffness, contact and friction (makeLaces). A claw holds one point of a lace; nothing else holds a knot together.
const TIE=(()=>{
// two lace ends as chains of points. mm, s, N (1 N = 1e3 kg mm/s2 ... see U)
function makeLaces(o){
 const n=o.n||44,S=o.s||6,R=o.r||2,N=2*n,H=o.h||1/960,ITER=o.iter||3,MU=o.mu||.35,G=9810*(o.gk||.4),MASS=(o.mass||.05)*S*.001,U=MASS*.001/(H*H)   // U: newtons per mm of correction
 const X=new Float64Array(3*N),P=new Float64Array(3*N),V=new Float64Array(3*N),w=new Float64Array(N).fill(1),L=new Float64Array(N).fill(S)
 const lam=new Float64Array(N),nx=new Float64Array(N),ny=new Float64Array(N),nz=new Float64Array(N),dl=new Float64Array(N),cp=new Float64Array(N),ten=new Float64Array(N)
 const start=[0,n],end=[n-1,2*n-1],pins=new Map(),rods=o.rods||[],A3=[0,0,0]
 const AL=S*U/(o.EA||300)
 const flex=new Uint8Array(N+4),st={steps:0,contacts:0,over:0},BMAX=S*S/2/(o.bend||6),BK=o.bk||.3,SOFT=o.soft??.002
 const RODMAX=5/U,LACEMAX=30/U,SETMAX=(o.set??.8)/U,SETK=o.setk??.7,SETMIN=1.2/U
 const strand=i=>i<n?0:1
 // links: one direct solve per strand
 function links(k){
  const a=start[k],e=end[k]
  for(let i=a;i<e;i++){const A=3*i,x=X[A+3]-X[A],y=X[A+4]-X[A+1],z=X[A+5]-X[A+2],d=Math.sqrt(x*x+y*y+z*z)+1e-9;nx[i]=x/d;ny[i]=y/d;nz[i]=z/d;dl[i]=d-L[i]}
  let pc=0,pd=0
  for(let i=a;i<e;i++){
   let dg=w[i]+w[i+1]+AL,rhs=-dl[i]-AL*lam[i],off=0
   if(i>a){off=-w[i]*(nx[i-1]*nx[i]+ny[i-1]*ny[i]+nz[i-1]*nz[i]);dg-=off*pc;rhs-=off*pd}
   pc=i<e-1?-w[i+1]*(nx[i]*nx[i+1]+ny[i]*ny[i+1]+nz[i]*nz[i+1])/dg:0;pd=rhs/dg;cp[i]=pc;dl[i]=pd
  }
  for(let i=e-2;i>=a;i--)dl[i]-=cp[i]*dl[i+1]
  for(let i=a;i<e;i++){const l=dl[i],A=3*i,u=w[i]*l,v=w[i+1]*l;lam[i]+=l;X[A]-=nx[i]*u;X[A+1]-=ny[i]*u;X[A+2]-=nz[i]*u;X[A+3]+=nx[i]*v;X[A+4]+=ny[i]*v;X[A+5]+=nz[i]*v}
 }
 function bends(k){
  const a=start[k],e=end[k]
  for(let i=a+1;i<e;i++){
   if(flex[i])continue;const A=3*i,wa=w[i-1],wb=w[i],wc=w[i+1],W=wb+.25*(wa+wc);if(!W)continue
   const x=X[A]-.5*(X[A-3]+X[A+3]),y=X[A+1]-.5*(X[A-2]+X[A+4]),z=X[A+2]-.5*(X[A-1]+X[A+5]),b=Math.sqrt(x*x+y*y+z*z);if(b<1e-6)continue
   const stiff=i>e-3?.5:0,q=((b>BMAX?BK*(b-BMAX)/b:0)+SOFT+stiff)/W,ka=.5*q*wa,kb=q*wb,kc=.5*q*wc
   X[A]-=x*kb;X[A+1]-=y*kb;X[A+2]-=z*kb;X[A-3]+=x*ka;X[A-2]+=y*ka;X[A-1]+=z*ka;X[A+3]+=x*kc;X[A+4]+=y*kc;X[A+5]+=z*kc
  }
 }
 // contacts between pieces (j>=0) or a piece and a rod (j=-1-rod). kept between steps with their force and which side they were on
 const M=1500,CI=new Int32Array(M),CJ=new Int32Array(M),CS=new Float64Array(M),CT=new Float64Array(M),NX=new Float64Array(M),NY=new Float64Array(M),NZ=new Float64Array(M),LN=new Float64Array(M),TX=new Float64Array(M),TY=new Float64Array(M),TZ=new Float64Array(M),DX=new Float64Array(M),DY=new Float64Array(M),DZ=new Float64Array(M),RS=new Float64Array(M),CM=new Float64Array(M),CR=new Array(M)
 let nc=0,pairs=[],age=99;const mem=new Map()
 function near(){
  pairs.length=0;const reach=(S*2.2+2*R+7)**2
  for(let k=0;k<2;k++)for(let i=start[k];i<end[k];i++){
   const A=3*i,x=X[A]+X[A+3],y=X[A+1]+X[A+4],z=X[A+2]+X[A+5]
   for(let j=i+3;j<end[1];j++){if(j===end[0]){j=start[1]-1;continue}if(j<start[1]&&j>end[0])continue
    const B=3*j,dx=.5*(x-X[B]-X[B+3]),dy=.5*(y-X[B+1]-X[B+4]);if(dx*dx+dy*dy>reach)continue;const dz=.5*(z-X[B+2]-X[B+5]);if(dx*dx+dy*dy+dz*dz<reach)pairs.push(i,j)}
  }
  age=0
 }
 function touch(i,j,q,rod){
  // closest points of piece i and piece j (or a rod with ends q.a, q.b), before this step's movement
  const A=3*i,B=3*j;let bx,by,bz,vx,vy,vz
  if(rod){bx=q.a0[0];by=q.a0[1];bz=q.a0[2];vx=q.b0[0]-bx;vy=q.b0[1]-by;vz=q.b0[2]-bz}else{bx=P[B];by=P[B+1];bz=P[B+2];vx=P[B+3]-bx;vy=P[B+4]-by;vz=P[B+5]-bz}
  const ux=P[A+3]-P[A],uy=P[A+4]-P[A+1],uz=P[A+5]-P[A+2],rx=P[A]-bx,ry=P[A+1]-by,rz=P[A+2]-bz
  const a=ux*ux+uy*uy+uz*uz+1e-9,e=vx*vx+vy*vy+vz*vz+1e-9,b=ux*vx+uy*vy+uz*vz,c=ux*rx+uy*ry+uz*rz,f=vx*rx+vy*ry+vz*rz,den=a*e-b*b
  let s=den>1e-3*a*e?(b*f-c*e)/den:.5;s=s<0?0:s>1?1:s;let t=(b*s+f)/e;if(t<0){t=0;s=-c/a;s=s<0?0:s>1?1:s}else if(t>1){t=1;s=(b-c)/a;s=s<0?0:s>1?1:s}
  const dx=rx+ux*s-vx*t,dy=ry+uy*s-vy*t,dz=rz+uz*s-vz*t,d=Math.sqrt(dx*dx+dy*dy+dz*dz),rs=R+(rod?q.r:R);if(rod&&q.rel>=0&&Math.abs(i+.5-q.rel)<5){if(d<rs+.3)q.relT=st.steps;return};if(d>rs+2.5||nc>=M)return
  const id=rod?1e6+q.id*1000+i:i*N+j;let m=mem.get(id),x=0,y=0,z=1;if(d>.05){x=dx/d;y=dy/d;z=dz/d}
  if(m&&m.t>=st.steps-2){if(d<=.05||x*m.x+y*m.y+z*m.z<-.3){x=m.x;y=m.y;z=m.z}}else{m={x,y,z,l:0,tx:0,ty:0,tz:0,ex:0,ey:0,ez:0,pk:0,t:0};mem.set(id,m)}
  m.x=x;m.y=y;m.z=z;m.t=st.steps
  CI[nc]=i;CJ[nc]=rod?-1:j;CS[nc]=s;CT[nc]=t;NX[nc]=x;NY[nc]=y;NZ[nc]=z;RS[nc]=rs;CM[nc]=rod?q.mu??.25:MU;CR[nc]=m
  // where the other side's touching point ends this step (rods), and the slip kept from before
  if(rod){DX[nc]=q.a[0]+(q.b[0]-q.a[0])*t;DY[nc]=q.a[1]+(q.b[1]-q.a[1])*t;DZ[nc]=q.a[2]+(q.b[2]-q.a[2])*t}
  const W=o.wc??.9;LN[nc]=m.l*W;TX[nc]=m.tx*W;TY[nc]=m.ty*W;TZ[nc]=m.tz*W
  if(LN[nc]>0)push(nc,x*LN[nc]+TX[nc],y*LN[nc]+TY[nc],z*LN[nc]+TZ[nc])
  nc++
 }
 function push(c,x,y,z){                                       // moves both sides by a correction (per unit of 1/mass)
  const i=CI[c],A=3*i,s=CS[c],wa=w[i]*(1-s),wb=w[i+1]*s
  X[A]+=x*wa;X[A+1]+=y*wa;X[A+2]+=z*wa;X[A+3]+=x*wb;X[A+4]+=y*wb;X[A+5]+=z*wb
  if(CJ[c]>=0){const j=CJ[c],B=3*j,t=CT[c],wc=w[j]*(1-t),wd=w[j+1]*t;X[B]-=x*wc;X[B+1]-=y*wc;X[B+2]-=z*wc;X[B+3]-=x*wd;X[B+4]-=y*wd;X[B+5]-=z*wd}
 }
 const Q0=new Float64Array(3*M)
 function contacts(last){
  for(let c=0;c<nc;c++){
   const i=CI[c],j=CJ[c],A=3*i,s=CS[c],t=CT[c],x=NX[c],y=NY[c],z=NZ[c]
   let W=w[i]*(1-s)*(1-s)+w[i+1]*s*s,gx=X[A]*(1-s)+X[A+3]*s,gy=X[A+1]*(1-s)+X[A+4]*s,gz=X[A+2]*(1-s)+X[A+5]*s
   if(j>=0){const B=3*j;W+=w[j]*(1-t)*(1-t)+w[j+1]*t*t;gx-=X[B]*(1-t)+X[B+3]*t;gy-=X[B+1]*(1-t)+X[B+4]*t;gz-=X[B+2]*(1-t)+X[B+5]*t}else{gx-=DX[c];gy-=DY[c];gz-=DZ[c]}
   if(W<1e-6)continue
   const gap=RS[c]-(gx*x+gy*y+gz*z),e=CR[c],set=j>=0&&gap>-.5?(e.pk<SETMIN?0:Math.min(SETMAX,(e.pk-SETMIN)*SETK)):0;if(gap<=0&&LN[c]<=0&&!set)continue
   let add=(gap>.4?.4:gap)/W;if(add<-LN[c])add=-LN[c];else{const mx=j<0?RODMAX:LACEMAX;if(LN[c]+add>mx)add=mx-LN[c]}LN[c]+=add
   gx-=Q0[3*c]-e.ex;gy-=Q0[3*c+1]-e.ey;gz-=Q0[3*c+2]-e.ez;const nn=gx*x+gy*y+gz*z;gx-=nn*x;gy-=nn*y;gz-=nn*z
   let hx=TX[c]-gx/W,hy=TY[c]-gy/W,hz=TZ[c]-gz/W;const h=Math.sqrt(hx*hx+hy*hy+hz*hz),lim=CM[c]*LN[c]+set;if(h>lim){const k=lim/(h+1e-12);hx*=k;hy*=k;hz*=k}
   push(c,x*add+hx-TX[c],y*add+hy-TY[c],z*add+hz-TZ[c]);TX[c]=hx;TY[c]=hy;TZ[c]=hz
  }
 }
 function starts(){                                            // where the touching points were relative to each other before this step
  for(let c=0;c<nc;c++){const i=CI[c],j=CJ[c],A=3*i,s=CS[c],t=CT[c];let x=P[A]*(1-s)+P[A+3]*s,y=P[A+1]*(1-s)+P[A+4]*s,z=P[A+2]*(1-s)+P[A+5]*s
   if(j>=0){const B=3*j;x-=P[B]*(1-t)+P[B+3]*t;y-=P[B+1]*(1-t)+P[B+4]*t;z-=P[B+2]*(1-t)+P[B+5]*t}else{const q=CR[c].rod;x-=q.a0[0]+(q.b0[0]-q.a0[0])*t;y-=q.a0[1]+(q.b0[1]-q.a0[1])*t;z-=q.a0[2]+(q.b0[2]-q.a0[2])*t}
   Q0[3*c]=x;Q0[3*c+1]=y;Q0[3*c+2]=z}
 }
 function keep(){
  for(let c=0;c<nc;c++){
   const e=CR[c];e.l=LN[c];e.tx=TX[c];e.ty=TY[c];e.tz=TZ[c];e.pk+=(LN[c]-e.pk)*(LN[c]>e.pk?.05:0);if(LN[c]<=0&&e.pk<SETMIN){e.ex=e.ey=e.ez=0;continue}
   const i=CI[c],j=CJ[c],A=3*i,s=CS[c],t=CT[c];let gx=X[A]*(1-s)+X[A+3]*s,gy=X[A+1]*(1-s)+X[A+4]*s,gz=X[A+2]*(1-s)+X[A+5]*s
   if(j>=0){const B=3*j;gx-=X[B]*(1-t)+X[B+3]*t;gy-=X[B+1]*(1-t)+X[B+4]*t;gz-=X[B+2]*(1-t)+X[B+5]*t}else{gx-=DX[c];gy-=DY[c];gz-=DZ[c]}
   gx-=Q0[3*c]-e.ex;gy-=Q0[3*c+1]-e.ey;gz-=Q0[3*c+2]-e.ez;const nn=gx*NX[c]+gy*NY[c]+gz*NZ[c];gx-=nn*NX[c];gy-=nn*NY[c];gz-=nn*NZ[c]
   const h=Math.sqrt(gx*gx+gy*gy+gz*gz),k=h>.12?.12/h:1;e.ex=gx*k;e.ey=gy*k;e.ez=gz*k
  }
 }
 // the shoe, the leg and the floor: ground(x,y,z,out) -> depth>0 and out=[nx,ny,nz,mu]; the lace's radius is already counted
 const SL=new Float64Array(N),SX=new Float64Array(N),SY=new Float64Array(N),SZ=new Float64Array(N),SN=new Float64Array(3*N),SM=new Float64Array(N),SD=new Float64Array(N),out=[0,0,1,.4]
 function groundFind(){for(let k=0;k<2;k++)for(let i=start[k];i<=end[k];i++){SL[i]*=.0;SX[i]=SY[i]=SZ[i]=0;SD[i]=-9;if(!w[i])continue;const A=3*i,d=o.ground?o.ground(X[A],X[A+1],X[A+2],R,out,i):-9;if(d>-1.5){SD[i]=d-(0);SN[A]=out[0];SN[A+1]=out[1];SN[A+2]=out[2];SM[i]=out[3];SD[i]=d+X[A]*out[0]+X[A+1]*out[1]+X[A+2]*out[2]}else SD[i]=-1e9}}
 const shift=o.shift||(()=>null)                                // how the ground moved in this step (a restless foot)
 function grounds(){for(let k=0;k<2;k++)for(let i=start[k];i<=end[k];i++){
   if(SD[i]===-1e9||!w[i])continue;const A=3*i,x=SN[A],y=SN[A+1],z=SN[A+2],gap=SD[i]-(X[A]*x+X[A+1]*y+X[A+2]*z);if(gap<=0&&SL[i]<=0)continue
   const add=Math.max(gap,-SL[i]);SL[i]+=add;let gx=X[A]-P[A],gy=X[A+1]-P[A+1],gz=X[A+2]-P[A+2];const nn=gx*x+gy*y+gz*z;gx-=nn*x;gy-=nn*y;gz-=nn*z
   let hx=SX[i]-gx,hy=SY[i]-gy,hz=SZ[i]-gz;const h=Math.sqrt(hx*hx+hy*hy+hz*hz),lim=SM[i]*SL[i];if(h>lim){const q=lim/(h+1e-12);hx*=q;hy*=q;hz*=q}
   X[A]+=x*add+hx-SX[i];X[A+1]+=y*add+hy-SY[i];X[A+2]+=z*add+hz-SZ[i];SX[i]=hx;SY[i]=hy;SZ[i]=hz}}
 const DAMP=Math.exp(-H*(o.damp||5)),VM=o.vmax||900,SOFTT=1-Math.exp(-H/.03),CREEP=o.creep??2
 /** One small step. frac: rods are given with a0,b0 (before) and a,b (after). */
 function sub(){
  st.steps++;P.set(X)
  for(let k=0;k<2;k++)for(let i=start[k];i<=end[k];i++){const A=3*i;if(!w[i])continue;V[A+2]-=G*H;V[A]*=DAMP;V[A+1]*=DAMP;V[A+2]*=DAMP;const v=Math.sqrt(V[A]*V[A]+V[A+1]*V[A+1]+V[A+2]*V[A+2]);const q=v>VM?VM/v:1;X[A]+=V[A]*q*H;X[A+1]+=V[A+1]*q*H;X[A+2]+=V[A+2]*q*H}
  for(const [i,p] of pins){X[3*i]=p.p[0];X[3*i+1]=p.p[1];X[3*i+2]=p.p[2]}
  for(let k=0;k<2;k++)for(let i=start[k];i<end[k];i++){const A=3*i,l=lam[i]*(o.wl??.9),u=w[i]*l,v=w[i+1]*l;lam[i]=l;X[A]-=nx[i]*u;X[A+1]-=ny[i]*u;X[A+2]-=nz[i]*u;X[A+3]+=nx[i]*v;X[A+4]+=ny[i]*v;X[A+5]+=nz[i]*v}
  if(++age>6)near()
  nc=0
  for(let c=0;c<pairs.length;c+=2)touch(pairs[c],pairs[c+1],null,false)
  for(const q of rods){if(q.off)continue;const lx=Math.min(q.a[0],q.b[0])-q.r-10,hx=Math.max(q.a[0],q.b[0])+q.r+10,ly=Math.min(q.a[1],q.b[1])-q.r-10,hy=Math.max(q.a[1],q.b[1])+q.r+10
   for(let k=0;k<2;k++)for(let i=start[k];i<end[k];i++){const A=3*i;if(X[A]<lx||X[A]>hx||X[A+1]<ly||X[A+1]>hy)continue;if(q.held!==undefined&&q.held>=0&&Math.abs(i+.5-q.held)<(q.skip||2.6)&&strand(i)===strand(q.held))continue;const b=nc;touch(i,0,q,true);if(nc>b)CR[b].rod=q}}
  for(const q of rods)if(q.rel>=0&&!q.aim&&st.steps-(q.relT||0)>40)q.rel=-1
  starts();groundFind()
  for(let it=0;it<ITER;it++){bends(0);bends(1);contacts();grounds();links(0);links(1)}
  contacts();grounds();keep()
  for(let k=0;k<2;k++)for(let i=start[k];i<=end[k];i++){const A=3*i;let x=(X[A]-P[A])/H,y=(X[A+1]-P[A+1])/H,z=(X[A+2]-P[A+2])/H;const v=Math.sqrt(x*x+y*y+z*z),q=v/(v+CREEP);V[A]=x*q;V[A+1]=y*q;V[A+2]=z*q;if(i<end[k])ten[i]+=(-lam[i]*U-ten[i])*SOFTT}
  if(st.steps%400===0)for(const [id,m] of mem)if(m.t<st.steps-3)mem.delete(id)
  st.contacts=nc
 }
 const hold=(i,p)=>{pins.set(i,{p:[...p]});w[i]=0},free=i=>{pins.delete(i);w[i]=1}
 const pos=i=>[X[3*i],X[3*i+1],X[3*i+2]]
 function pull(i){const k=strand(i);let x=0,y=0,z=0;if(i<end[k]){x+=nx[i]*ten[i];y+=ny[i]*ten[i];z+=nz[i]*ten[i]}if(i>start[k]){x-=nx[i-1]*ten[i-1];y-=ny[i-1]*ten[i-1];z-=nz[i-1]*ten[i-1]}return [x,y,z]}
 function lay(k,f){for(let i=start[k];i<=end[k];i++){const p=f((i-start[k])*S,i);for(let c=0;c<3;c++){X[3*i+c]=P[3*i+c]=p[c];V[3*i+c]=0}}mem.clear();age=99;lam.fill(0)}
 function deepest(){let d=0;for(let c=0;c<nc;c++){const i=CI[c],j=CJ[c];if(j<0)continue;const s=CS[c],t=CT[c],g=[0,1,2].map(q=>X[3*i+q]*(1-s)+X[3*i+3+q]*s-X[3*j+q]*(1-t)-X[3*j+3+q]*t);d=Math.max(d,RS[c]-(g[0]*NX[c]+g[1]*NY[c]+g[2]*NZ[c]))}return d}
 const save=()=>({X:[...X],V:[...V],L:[...L],lam:[...lam],pins:[...pins].map(([i,p])=>[i,p.p.slice()]),mem:[...mem].map(([k,m])=>[k,{...m,rod:undefined,t:m.t-st.steps}])})
 const load=s=>{X.set(s.X);P.set(s.X);V.set(s.V);L.set(s.L);lam.set(s.lam);w.fill(1);pins.clear();for(const [i,p] of s.pins)hold(i,p);mem.clear();for(const [k,m] of s.mem)mem.set(k,{...m,t:m.t+st.steps});age=99}
 return {save,load,flex,now:i=>-lam[i]*U,n,N,S,R,H,X,P,V,L,w,start,end,pins,rods,st,ten,sub,hold,free,pos,pull,lay,strand,deepest,mem}
}
const cl=(v,a,b)=>Math.min(b,Math.max(a,v))
// job frame: robot lying at the origin, heading x; toes of the shoe point to +y
const SHX=178,SHY=-7,Ln=285,W=100,SOLE=26
const HW=[[-.5,0],[-.48,.15],[-.42,.27],[-.3,.33],[-.15,.33],[0,.37],[.18,.46],[.3,.45],[.4,.36],[.46,.24],[.49,.1],[.5,0]]
const hw=u=>{const t=u/Ln;if(t<=-.5||t>=.5)return 0;let i=1;while(HW[i][0]<t)i++;const [a,b]=[HW[i-1],HW[i]];return W*(b[1]*(t-a[0])+a[1]*(b[0]-t))/(b[0]-a[0])}
const ridge=u=>{const t=u/Ln;return t<-.02?90:90-38*Math.sin(cl((t+.02)/.4,0,1)*Math.PI/2)}
const hs=(u,v)=>{const w=hw(u);if(Math.abs(v)>=w)return 0;const q=Math.abs(v)/w,top=ridge(u);return SOLE+(top-SOLE)*Math.pow(1-Math.pow(q,2.4),.6)}
const GR=3,gx0=-160,gy0=-60,NX=108,NY=41,HG=new Float32Array(NX*NY);for(let i=0;i<NX;i++)for(let j=0;j<NY;j++)HG[i*NY+j]=hs(gx0+i*GR,gy0+j*GR)
const LEG={a:[SHX,SHY-80,60],b:[SHX,SHY-80-190,440],r:36}
const SH=[0,0,0]                                                // how far the shoe has moved (a restless foot)
function ground(x,y,z,r,out){
 let d=r-z;x-=SH[0];y-=SH[1];z-=SH[2];out[0]=out[1]=0;out[2]=1;out[3]=.45
 const u=y-SHY,v=x-SHX;if(z<-r-1);else if(z<SOLE+3){const w=hw(u);if(w>0){const s=(hw(u+3)-hw(u-3))/6,m=Math.sqrt(1+s*s),q=(w-Math.abs(v))/m+r;if(q>9||SH[2]>1&&q>r+.5&&z<8){if(SH[2]>2&&z<13&&z+r>d){d=Math.min(.5,z+r);out[0]=out[1]=0;out[2]=-1;out[3]=.3}}else if(q>d){d=Math.min(q,.7);out[0]=Math.sign(v)/m;out[1]=-s/m;out[2]=0;out[3]=.5}}}
 else{const fu=(u-gx0)/GR,fv=(v-gy0)/GR
 if(fu>0&&fv>0&&fu<NX-1.01&&fv<NY-1.01){const i=fu|0,j=fv|0,s=fu-i,t=fv-j,k=i*NY+j,a=HG[k],b=HG[k+1],c=HG[k+NY],e=HG[k+NY+1],h=(a*(1-t)+b*t)*(1-s)+(c*(1-t)+e*t)*s
  if(h>1&&z<h+r+3&&hw(u)>0){let hu=((c-a)*(1-t)+(e-b)*t)/GR,hv=((b-a)*(1-s)+(e-c)*s)/GR;const m=Math.sqrt(1+hu*hu+hv*hv),q=Math.min(4,(h-z)/m+r);if(q>d){d=q;out[0]=-hv/m;out[1]=-hu/m;out[2]=1/m;out[3]=.55}}}}
 {const dx=LEG.b[0]-LEG.a[0],dy=LEG.b[1]-LEG.a[1],dz=LEG.b[2]-LEG.a[2],ex=x-LEG.a[0],ey=y-LEG.a[1],ez=z-LEG.a[2],t=cl((ex*dx+ey*dy+ez*dz)/(dx*dx+dy*dy+dz*dz),0,1),px=ex-dx*t,py=ey-dy*t,pz=ez-dz*t,l=Math.sqrt(px*px+py*py+pz*pz)+1e-9,q=LEG.r+r-l;if(q>d){d=q;out[0]=px/l;out[1]=py/l;out[2]=pz/l;out[3]=.4}}
 return d}
const surf=(x,y)=>Math.max(0,hs(y-SHY,x-SHX))
const TIP=100,TR=3.2,PT=[TIP,0,3.8]
const makeJob=(o={})=>{
 const EY=o.ey||[[SHX-17,0,86],[SHX+17,0,86]];SH[0]=SH[1]=SH[2]=0
 const T=makeLaces({n:o.n||35,mass:.4,gk:.2,iter:o.iter||4,h:1/960,mu:o.mu||.35,ground,...o.lace})
 const claws=[0,1].map(i=>{const mk=(id,r)=>({id,r,a:[0,0,0],b:[0,0,0],a0:[0,0,0],b0:[0,0,0],mu:.2,held:-1});return {i,q:null,p:null,open:true,held:-1,tip:mk(2*i,TR),body:mk(2*i+1,12),bend:-1,bad:0}})
 for(const c of claws)T.rods.push(c.tip,c.body)
 const J={T,claws,t:0,log:[],EY,F:[0,0]}
 const line=(c,q)=>{const f=frames(c.i,q)[2];return [at(f,[60,0,3.8]),at(f,PT),at(f,[24,0,0]),at(f,[60,0,-2])]}
 J.ik=(i,p,bend)=>{let best=null;for(const b of [-1,1]){const q=solve(i,p,PT,b,0);if(q&&allowed(i,q)&&(bend===undefined||b===bend))best=best||q}return best}
 J.setq=(i,q,snap)=>{const c=claws[i],l=line(c,q);c.q=q;for(const [r,a,b] of [[c.tip,l[0],l[1]],[c.body,l[2],l[3]]]){r.a1=a;r.b1=b;if(snap){r.a=a;r.b=b;r.a0=a;r.b0=b}}c.p=l[1];if(snap)c.pp=l[1]}
 const SUB=4
 J.tick=()=>{                                                  // 1/240 s
  for(let s=1;s<=SUB;s++){for(const c of claws){if(!c.q)continue;for(const r of [c.tip,c.body]){r.a0=r.a;r.b0=r.b;const u=1/(SUB-s+1);r.a=r.a.map((v,k)=>v+(r.a1[k]-v)*u);r.b=r.b.map((v,k)=>v+(r.b1[k]-v)*u)}if(c.held>=0){for(let k=0;k<3;k++)c.off[k]*=.96;T.hold(c.held,c.tip.b.map((v,k)=>v+c.off[k]))}if(c.run&&c.held>=0)runs(c,T.H)}T.sub()}
  settleL();T.flex.fill(0);for(const c of claws)if(c.held>=0&&c.ran)for(let m=-1;m<2;m++)T.flex[c.held+m]=1;J.t+=1/240;for(const c of claws)if(c.held>=0){const f=Math.hypot(...T.pull(c.held));J.F[c.i]=f;if(f>(o.slip||6)){J.log.push('slip '+c.i+' '+f.toFixed(1));J.release(c.i)}}else J.F[c.i]=0
  }
 J.grab=(i,node)=>{const c=claws[i],oh=claws[1-i].held;if(node!==undefined&&(node===oh||Math.hypot(...T.pos(node).map((v,q)=>v-c.tip.b[q]))>9))node=undefined;if(node===undefined){let b=9;for(const s of [0,1])for(let k=T.start[s]+2;k<=T.end[s];k++){const d=Math.hypot(...T.pos(k).map((v,q)=>v-c.tip.b[q]));if(d<b&&Math.abs(k-oh)>0){b=d;node=k}}}
  if(node===undefined){J.log.push('missed '+i);return -1}for(const r of [c.tip,c.body]){r.rel=-1;r.aim=false}c.held=node;c.off=T.pos(node).map((v,k)=>v-c.tip.b[k]);c.tip.held=c.body.held=node;T.hold(node,T.pos(node));return node}
 J.release=i=>{const c=claws[i];c.run=null;c.ran=false;if(c.held>=0){T.free(c.held);for(const r of [c.tip,c.body]){r.rel=c.held;r.aim=false;r.relT=T.st.steps}c.held=-1}c.tip.held=c.body.held=-1}
 // moves are generators
 // Loosen the grip: the lace runs through the claw, like over a small wheel, when one side pulls `run` newtons harder than the other.
 J.loose=i=>{const c=claws[i];if(c.held>=0){c.run={s:0};c.ran=true}}
 J.tight=i=>{claws[i].run=null}
 const runs=(c,dt)=>{const p=c.held,k=T.strand(p),Lr=T.L;if(!c.run||p<=T.start[k]+1||p>=T.end[k]-1)return
  c.run.s+=(T.now(p-1)-T.now(p)-c.run.s)*.2;const df=c.run.s,v=cl((Math.abs(df)-.15)*150,0,300)*Math.sign(df)*dt;if(!v)return
  Lr[p-1]+=v;Lr[p]-=v;const far=v>0
  if(Lr[far?p:p-1]<.8){const q=far?p+1:p-1,o=T.pos(far?p-1:p+1),X=T.X;T.free(p);for(let m=0;m<3;m++){X[3*p+m]=(o[m]+c.tip.b[m])/2;T.V[3*p+m]=0}Lr[p-1]=Lr[p]=T.S;for(let m=0;m<3;m++)c.off[m]=X[3*q+m]-c.tip.b[m];c.held=q;c.tip.held=c.body.held=q;T.hold(q,T.pos(q))}}
 const settleL=()=>{for(let i=0;i<T.N-1;i++)if(i!==n_-1&&T.L[i]!==T.S&&!claws.some(c=>i===c.held||i===c.held-1))T.L[i]+=(T.S-T.L[i])*.012},n_=T.n
 J.aim=(i,node)=>{for(const r of [claws[i].tip,claws[i].body]){r.rel=node;r.aim=node>=0;r.relT=T.st.steps}}
 // every place the claw can be: a ring round its hip that depends on the height
 const HIP=[[79,63.8],[79,-63.8]],ZT=[0,10,40,60,80,95,110,120,130,145,160],R0=[104,104.5,112.5,112.5,110.5,105,97,89,83,75,70],R1=[144,145,151,151,149,145,141,135,129,119,105]
 const tab=(T_,z)=>{z=cl(z,0,159);let k=1;while(ZT[k]<z)k++;return T_[k-1]+(T_[k]-T_[k-1])*(z-ZT[k-1])/(ZT[k]-ZT[k-1])}
 J.cyl=(i,p)=>{const x=p[0]-HIP[i][0],y=p[1]-HIP[i][1];return [Math.atan2(y,x),Math.hypot(x,y),p[2]]}
 J.uncyl=(i,c)=>{const r=cl(c[1],tab(R0,c[2])+1,tab(R1,c[2])-1);return [HIP[i][0]+Math.cos(c[0])*r,HIP[i][1]+Math.sin(c[0])*r,c[2]]}
 J.fit=(i,p)=>J.uncyl(i,J.cyl(i,p))
 /** Straight up from p (as nearly as the ring allows): the points on the way, or null if the shoe or the leg is in the way. */
 J.shaft=(i,p,top=116)=>{const c=J.cyl(i,p),o=[];if(!J.ik(i,p,-1))return null;for(let z=p[2];z<top+7;z+=8){const q=J.uncyl(i,[c[0],c[1],Math.min(z,top)]);if(z>p[2]+4&&surf(q[0],q[1])>q[2]-3)return null;if(!J.ik(i,q,-1))return null;const l=Math.hypot(q[0]-LEG.a[0],q[1]-(LEG.a[1]+(LEG.b[1]-LEG.a[1])*(q[2]-60)/380));if(q[2]>70&&l<LEG.r+6)return null;o.push(q)}if(!o.length)o.push(p);return o}
 J.go=function*(i,p,v=90){const c=claws[i],a=c.p.slice(),d=Math.hypot(...p.map((x,k)=>x-a[k])),N=Math.max(1,Math.round(d/v*240));if(c.held>=0&&!c.run&&!J.full){const e=EY[T.strand(c.held)],m=.92*(c.held%T.n)*T.S,v_=p.map((x,k)=>x-e[k]),l=Math.hypot(...v_);if(l>m)p=e.map((x,k)=>x+v_[k]*m/l)}p=J.fit(i,p);let q0=c.q
  let ok=true;for(let k=1;k<=12&&ok;k++)if(!J.ik(i,a.map((x,m)=>x+(p[m]-x)*k/12),-1))ok=false
  const A=J.cyl(i,a),B=J.cyl(i,p)
  // the harder the lace pulls, the slower it goes; it stops when the pull reaches J.soft
  let stuck=0;const soft=J.soft??2
  for(let u=0;u<1;){const f=c.held>=0?J.F[i]:0,k_=f<.35*soft?1:cl((soft-f)/(.65*soft),0,1);if(k_<.12){if(++stuck>70){J.log.push('stopped, pull '+f.toFixed(1));return false}yield;continue}stuck=0
   u=Math.min(1,u+k_/N);const e=u*u*(3-2*u)*.6+u*.4,q=J.ik(i,ok?a.map((x,m)=>x+(p[m]-x)*e):J.uncyl(i,A.map((x,m)=>x+(B[m]-x)*e)),-1)
   if(!q){c.bad++;continue}for(;;){const j=Math.max(...q.slice(0,3).map((x,m)=>Math.abs(x-q0[m])));if(j<1.4){J.setq(i,q);q0=q;yield;break}q0=q0.map((x,m)=>x+(q[m]-x)*1.2/j);J.setq(i,q0);yield}}
  return true}
 J.up=function*(i,v=90,top){const s=J.shaft(i,claws[i].p,top);if(s)for(const p of s)yield* J.go(i,p,v);else yield* J.go(i,[claws[i].p[0],claws[i].p[1],116],v)}
 J.down=function*(i,p,v=90){const s=J.shaft(i,p);if(!s)return yield* J.go(i,p,v);s.reverse();yield* J.go(i,s[0],v);for(const q of s.slice(1))yield* J.go(i,q,v*.8)}
 /** Move to p with a loose grip and grip again when the lace has run out to d. */
 J.runTo=function*(i,p,d,v=70){J.loose(i);const g=J.go(i,p,v);let r=g.next();while(!r.done){yield;const h=claws[i].held;if(h<0)return false;if((h%T.n)*T.S>=d)break;r=g.next()}J.tight(i);return true}
 /** Both claws pull: each goes on along its line while its lace pulls less than `force`, and gives way when it pulls more. */
 J.pull=function*(ends,force,secs){const from=claws.map(c=>c.p.slice()),s=[0,0],len=ends.map((e,i)=>Math.hypot(...e.map((v,k)=>v-from[i][k])));J.peak=[0,0]
  for(let t=0;t<secs*240;t++){for(const i of [0,1]){if(claws[i].held<0)continue;const f=J.F[i];J.peak[i]=Math.max(J.peak[i],f);s[i]=cl(s[i]+(f<force?26*(1-f/force)+2:-40*Math.min(1,f-force))/240,0,len[i]);const p=from[i].map((v,k)=>v+(ends[i][k]-v)*(len[i]?s[i]/len[i]:0)),q=J.ik(i,J.fit(i,p),-1);if(q)J.setq(i,q)}yield}}
 J.path=function*(i,ps,v,bend){for(const p of ps)yield* J.go(i,p,v,bend)}
 J.wait=function*(s){for(let k=0;k<s*240;k++)yield}
 J.both=function*(a,b){let x=true,y=true;while(x||y){if(x)x=!a.next().done;if(y)y=!b.next().done;yield}}
 // rods against each other: the smallest gap between any part of the two claws
 J.gap=()=>{let g=1e9;for(const p of [claws[0].tip,claws[0].body])for(const q of [claws[1].tip,claws[1].body]){for(let i=0;i<=10;i++){const a=p.a.map((v,k)=>v+(p.b[k]-v)*i/10);const d=q.b.map((v,k)=>v-q.a[k]),e=a.map((v,k)=>v-q.a[k]),t=cl((d[0]*e[0]+d[1]*e[1]+d[2]*e[2])/(d[0]**2+d[1]**2+d[2]**2),0,1);g=Math.min(g,Math.hypot(...e.map((v,k)=>v-d[k]*t))-p.r-q.r)}}return g}
 J.save=()=>({T:T.save(),c:claws.map(c=>({q:c.q.slice(),held:c.held,off:c.off&&c.off.slice(),ran:c.ran}))})
 J.load=s=>{T.load(s.T);s.c.forEach((k,i)=>{const c=claws[i];J.setq(i,k.q,true);c.run=null;c.ran=k.ran;c.held=k.held;c.off=k.off||[0,0,0];for(const r of [c.tip,c.body]){r.held=k.held;r.rel=-1;r.aim=false}})}
 return J}

// what knot is it: closes the two laces (eyelets joined inside the shoe, the held points joined far above) and takes the determinant of the closed curve
// 1 = nothing, 3 = half knot, 9 = reef or granny
const knotOf=(T,ha,hb)=>{
 const n=T.n,A=[],B=[];for(let i=0;i<=ha;i++)A.push(T.pos(i));for(let i=n;i<=hb;i++)B.push(T.pos(i))
 const a=A[A.length-1],b=B[B.length-1],f=a[1]>b[1]?1:-1,P=[[A[0][0],A[0][1],10],...A,[a[0]+6,a[1]+300*f,a[2]+400],[a[0],0,3000],[b[0]+7,b[1]-300*f,b[2]+400],...B.reverse(),[B[B.length-1][0],B[B.length-1][1]+1,10]]
 const c=.6231,s=Math.sin(.6231),k=Math.cos(.6231),t=.171,Q=P.map(([x,y,z])=>{const u=x*k-y*s,v=x*s+y*k;return [u,v*Math.cos(t)-z*Math.sin(t),v*Math.sin(t)+z*Math.cos(t)]}),N=Q.length,X=[]
 for(let i=0;i<N;i++)for(let j=i+2;j<N;j++){if(i===0&&j===N-1)continue;const p=Q[i],q=Q[(i+1)%N],r=Q[j],w=Q[(j+1)%N],dx=q[0]-p[0],dy=q[1]-p[1],ex=w[0]-r[0],ey=w[1]-r[1],D=dx*ey-dy*ex;if(Math.abs(D)<1e-12)continue
  const u=((r[0]-p[0])*ey-(r[1]-p[1])*ex)/D,v=((r[0]-p[0])*dy-(r[1]-p[1])*dx)/D;if(u<0||u>=1||v<0||v>=1)continue
  const zi=p[2]+(q[2]-p[2])*u,zj=r[2]+(w[2]-r[2])*v;X.push(zi>zj?{o:i+u,u:j+v}:{o:j+v,u:i+u})}
 const m=X.length;if(m<3)return 1;X.sort((x,y)=>x.u-y.u);const arc=t=>{let k=0;while(k<m&&X[k].u<t)k++;return k%m}
 // rows: 2*over - under in - under out; determinant of a minor modulo a prime, taken as a small number
 const M=X.map((x,i)=>{const r=new Array(m).fill(0);r[arc(x.o)]+=2;r[i]-=1;r[(i+1)%m]-=1;return r}),R=M.slice(0,m-1).map(r=>r.slice(0,m-1)),K=m-1,pr=1000003;let det=1;const md=v=>((v%pr)+pr)%pr,pw=(b,e)=>{let r=1;b=md(b);while(e){if(e&1)r=r*b%pr;b=b*b%pr;e>>=1}return r}
 for(let i=0;i<K;i++){let p=i;while(p<K&&!md(R[p][i]))p++;if(p===K)return 0;if(p!==i){[R[p],R[i]]=[R[i],R[p]];det=-det}det=md(det*md(R[i][i]));const inv=pw(R[i][i],pr-2);for(let j=i+1;j<K;j++){const f=md(R[j][i])*inv%pr;if(f)for(let q=i;q<K;q++)R[j][q]=md(R[j][q]-f*md(R[i][q]))}}
 det=md(det);return Math.min(det,pr-det)}

// ---- how the bow is tied. L and R are the two front claws; lace 0 comes out of the near eyelet, lace 1 out of the far one
const LC=0,RC=1,HOMES=[[180,62,118],[151,-77,157]],topOf=(x,y,h=3)=>[x,y,surf(x,y)+h]
const curveOf=pts=>{const c=[0];for(let i=1;i<pts.length;i++)c.push(c[i-1]+Math.hypot(...pts[i].map((v,q)=>v-pts[i-1][q])));return d=>{let i=1;while(i<pts.length-1&&c[i]<d)i++;const t=(d-c[i-1])/(c[i]-c[i-1]);return pts[i].map((v,q)=>pts[i-1][q]+(v-pts[i-1][q])*t)}}
const makeBow=(J,say=()=>{})=>{
 const T=J.T,n=T.n,S=T.S,B={},held=i=>J.claws[i].held,dist=i=>held(i)<0?-1:(held(i)%n)*S,up=(p,h)=>[p[0],p[1],p[2]+h]
 const near=(i,k,d,lo=4)=>{const want=k*n+Math.round(d/S);let best=null;for(let j=k*n+lo;j<=k*n+n-2;j++){const p=T.pos(j);if(j===held(1-i)||!J.shaft(i,p))continue;const s=Math.abs(j-want);if(!best||s<best.s)best={s,j}}return best}
 /** One claw goes to lace k, about d mm from its eyelet, and takes hold. Looks again after a miss. */
 B.fetch=function*(i,k,d,v=110,tries=3){for(let q=0;q<tries;q++){const b=near(i,k,d);if(!b)return -1
   yield* J.up(i,v);J.aim(i,b.j);yield* J.down(i,T.pos(b.j),v);yield* J.go(i,T.pos(b.j),60)
   const g=J.grab(i,b.j);if(g>=0&&T.strand(g)===k)return (g%n)*S
   if(g>=0)J.release(i);J.aim(i,-1);say('miss');yield* J.wait(.1)}
  return -1}
 const CS=topOf(182,22)
 /** Hand over hand: lays the lace over the top of the shoe until the wanted place is in the wanted claw. */
 B.bring=function*(k,d,claw,tol=13,spot=CS){for(let q=0;q<7;q++){let i=claw,b=near(i,k,d);if(!b||b.s>2){const o=J.post?null:near(1-i,k,d);if(o&&(!b||o.s<b.s-1)&&held(1-i)<0){i=1-i;b=o}}
   if(!b)return false;if(!J.post&&held(1-i)<0)yield* J.go(1-i,i?[214,96,118]:HOMES[1],140);const g=yield* B.fetch(i,k,d);if(g<0)continue;if(i===claw&&Math.abs(g-d)<=tol)return true
   yield* J.up(i,80);if(held(1-i)<0&&!J.post)yield* J.go(1-i,i?[214,96,118]:HOMES[1],140);yield* J.go(i,up(CS,40),100);yield* J.down(i,up(spot,4),80);J.release(i);yield* J.wait(.15);yield* J.go(i,up(spot,34),90);if(i!==claw)yield* J.go(i,HOMES[i],140)}
  return false}
 /** Hands a lace from one claw to the other in the air. */
 B.pass=function*(from,to,at,side){yield* J.up(from,80);yield* J.go(from,at,90);const h=held(from);if(h<0)return false;const want=h+side;J.aim(to,want)
  for(let q=0;q<3;q++){const a=J.claws[from].p;yield* J.go(to,[a[0]+1,a[1]+(to?-14:14),a[2]+1],90);const p=T.pos(want);yield* J.go(to,[(a[0]+p[0])/2,(a[1]+p[1])/2+(to?-3:3),(a[2]+p[2])/2],50)
   const g=J.grab(to,want);if(g>=0&&T.strand(g)===T.strand(h)){J.release(from);return true}if(g>=0)J.release(to);J.aim(to,want)}
  J.aim(to,-1);return false}
 const fail=(why)=>{B.why=why;return false}
 const FAR=[[140,-105,157],[124,-126,153]]
 const M=B.mark=()=>{}
 const put=function*(i,x,y,h=4,v=100){yield* J.up(i,v);const t=topOf(x,y,h);yield* J.go(i,[t[0],t[1],Math.max(116,t[2]+24)],v);yield* J.down(i,t,v);J.release(i);yield* J.wait(.15);yield* J.up(i,v)}
 /** Both ends to the toe side: the near lace on the near side, the far lace over the top of the shoe. */
 B.gather=function*(lift=62){J.soft=1.5;J.post=false;let g
  say('gather A');if(!(yield* B.bring(0,156,LC,16)))return fail('could not lay the near lace ready')
  yield* put(LC,185,50);yield* J.go(LC,HOMES[0],120)
  say('gather B');for(let q=0;q<5;q++){const h=near(LC,1,lift),k=near(LC,1,165),e=k?T.pos(k.j):[0,0];if(h&&h.s<4&&q&&e[1]>30)break
   g=yield* B.fetch(LC,1,q?165:90);if(g<0)continue;yield* J.up(LC,90);yield* J.go(LC,[210,64,122],100);yield* put(LC,207,q?66:52);yield* J.go(LC,HOMES[0],120)}
  const h=near(LC,1,lift);return h&&h.s<6?true:fail('could not lay the far lace ready')}
 /** Claw Q holds lace B up, claw P puts its tip under it, B hangs over the tip. Q brings lace A over B to the tip, and P pulls A back underneath B.
     m: 1 when the left claw is P, -1 when it is the right one. d: how much of A is pulled through. */
 const over=function*(P,m,d,two){const Q=1-P;let g,q=yield* J.wait(.1)
  yield* J.path(P,two?[[180,-50,114],[165,2,103],[190,27,99]]:P?[[180,-50,112],[168,-8,101],[198,14,99]]:[[180,50,112],[166,4,98],[195,-18,97]],80);yield* J.go(P,two?[188,26,111]:P?[196,14,111]:[194,-18,109],60);J.post=true;B.mark('up');if(Q){yield* J.path(Q,[[189,-30,120]],70);yield* J.down(Q,topOf(191,-33,4),70)}else{yield* J.path(Q,[two?[174,48,118]:[184,46,112]],70);yield* J.down(Q,two?topOf(190,63,4):topOf(203,54,4),70)}J.release(Q);yield* J.wait(.1);yield* J.up(Q,90);yield* J.go(Q,Q?[160,-52,130]:[190,70,122],100);B.mark('draped')
  say('A over');g=yield* B.fetch(Q,0,d);if(g>=0&&g>d+24){J.release(Q);yield* J.wait(.1);g=yield* B.fetch(Q,0,d-6)}if(g<d-40)return fail('could not take the near lace')
  yield* J.up(Q,80);yield* J.go(Q,Q?[176,-44,124]:[186,44,124],90);if(!(yield* B.pass(Q,P,two?[187,41,112]:P?[195,28,112]:[195,-30,112],-1)))return fail('dropped it between the claws')
  say('through');yield* J.go(Q,[176,-44*m,126],90);J.soft=4;yield* J.path(P,[[168,16*m,108]],70);J.post=false;yield* J.go(P,[166,44*m,116],70);B.mark('back')
  return held(P)>=0||fail('the lace slipped out')}
 const taut=function*(i,p){const s=J.soft;J.soft=1;yield* J.go(i,p,70);J.full=true;yield* J.go(i,p,13);const a=J.claws[i].p,k=[SHX+(i?0:17),0,88],l=Math.hypot(a[0]-k[0],a[1]-k[1],a[2]-k[2]);J.soft=9;yield* J.go(i,a.map((v,q)=>v+(k[q]-v)*3/l),40);J.soft=s;J.full=false}
 B.half=function*(o={}){const lift=o.lift||62,d=o.d||165;if(!(yield* B.gather(lift)))return false;J.soft=2;let g
  say('lift B');g=yield* B.fetch(LC,1,lift);if(g<0)return fail('could not take the far lace');yield* J.up(LC,80);yield* J.go(LC,o.loop?[176,26,122]:[185,22,120],80);yield* taut(LC,o.loop?[166,48,157]:[178,42,157])
  if(!(yield* over(RC,-1,d,o.loop)))return false
  J.soft=2;yield* J.go(RC,HOMES[1],90);g=dist(RC);if(g<0)return fail('the lace slipped out')
  if(!o.loop&&g>126)yield* J.path(RC,FAR,90)
  g=yield* B.fetch(LC,1,o.loop?128:115);if(g<0)return fail('lost the far lace');yield* J.up(LC,80);yield* J.go(LC,[214,96,118],80)
  if(held(LC)<0||held(RC)<0)return fail('a lace slipped out')
  return true}
 /** Both claws pull against each other. Returns the pull reached on both sides. */
 B.tug=function*(force,secs,ends=[[222,100,118],[112,-136,150]]){yield* J.pull(ends,force,secs);return Math.min(J.F[0],J.F[1])}
 /** Gives a little: both claws move a short way back towards the knot. */
 B.ease=function*(by=14){const P0=J.claws.map(c=>c.p.slice()),K=[SHX,0,96];for(let k=1;k<=60;k++){J.claws.forEach((c,i)=>{const d=K.map((v,q)=>v-P0[i][q]),l=Math.hypot(...d),q=J.ik(i,J.fit(i,P0[i].map((v,m)=>v+d[m]/l*by*k/60)),-1);if(q)J.setq(i,q)});yield}yield* J.wait(.1)}
 /** Second half: the same again on top of the first, with a loop of A instead of its end. */
 B.bow=function*(){J.soft=2.5;yield* B.ease();say('second');yield* J.path(RC,[FAR[0],HOMES[1],[164,-46,124]],110);J.release(RC);yield* J.go(LC,[200,60,120],90);J.release(LC);yield* J.wait(.2);yield* J.go(RC,HOMES[1],110);yield* J.go(LC,HOMES[0],110)
  return yield* B.half({lift:90,d:114,loop:true})}
 return B}

const OLD=[1610,0,860,1627,29,909,1684,32,930,1722,-13,917,1699,-56,882,1650,-43,851,1647,11,825,1695,47,824,1748,62,848,1773,48,900,1767,19,952,1745,-20,991,1720,-74,997,1701,-127,975,1686,-178,946,1673,-231,922,1658,-288,910,1643,-345,918,1629,-397,945,1617,-439,986,1607,-475,1033,1599,-510,1081,1591,-549,1126,1585,-598,1160,1580,-656,1174,1580,-712,1152,1585,-736,1098,1592,-721,1040,1603,-689,990,1621,-656,944,1647,-615,909,1677,-563,901,1703,-511,912,1730,-457,916,1757,-404,919,1784,-350,923,1950,0,860,1895,-13,881,1841,-25,905,1788,-36,931,1734,-44,954,1677,-32,939,1666,4,891,1658,51,856,1669,98,820,1694,141,787,1728,184,762,1765,227,744,1803,272,731,1841,318,732,1876,364,750,1904,408,780,1929,451,812,1956,497,841,1986,547,856,2020,596,855,2056,639,835,2089,674,798,2112,697,748,2125,708,691,2124,705,631,2127,692,572,2160,675,525,2209,659,496,2250,634,460,2279,605,416,2294,578,364,2319,558,313,2354,544,267,2413,551,262,2473,557,257,2532,564,253]

// how the laces lie at the start: different every time
const startLaces=(J,rnd)=>{const T=J.T,n=T.n,[ea,eb]=J.EY,r=(a,b)=>a+(b-a)*rnd(),k=rnd(),kind=k<.28?'old bow':k<.48?'end under the shoe':'loose'
 T.hold(0,ea);T.hold(n,eb);J.setq(0,J.ik(0,HOMES[0],-1),true);J.setq(1,J.ik(1,HOMES[1],-1),true)
 if(kind==='old bow'){for(let i=0;i<2*n;i++)for(let q=0;q<3;q++)T.X[3*i+q]=OLD[3*i+q]/10;T.P.set(T.X);T.V.fill(0);return {kind,bow:true}}
 const s=rnd()<.6?1:-1,q=r(-6,10),w=r(4,30),v=r(-4,16);T.lay(0,curveOf([ea,[138,s*10,72],[126,s*15,40],[122,s*(25+w),3],[122-r(0,8),s*300,3]]));T.lay(1,curveOf([eb,[217,q,72],[232,q+6,40],[234+r(0,8),q+25,3],[234+v,q+300,3]]))
 if(kind!=='loose'){const u=Math.round(125/6);for(let i=0;i<n;i++){const d=i*6;let p=curveOf([eb,[217,q,72],[232,q+14,40],[236,q+34,4],[SHX+hw(q+46-SHY)+3,q+46,2.2],[SHX+hw(q+46-SHY)-60,q+64,2]])(d);for(let c=0;c<3;c++)T.X[3*(n+i)+c]=T.P[3*(n+i)+c]=p[c]}for(let i=9;i<n;i++){const p=T.pos(n+i);if(p[2]<8&&Math.abs(p[0]-SHX)<hw(p[1]-SHY)+2.5)T.hold(n+i,p)};return {kind,under:true}}
 return {kind}}

// ---- the whole job, from two loose ends to a tested bow
const TRIES=2,WANT=3.4
const makeFlow=(J,o)=>{                                          // o: rnd, say(text), ask(text), step(n), start
 const T=J.T,n=T.n,B=makeBow(J,k=>{F.now=k;if(o.mark)o.mark(k);if(NOTE[k])o.say(NOTE[k])})
 const NOTE={'gather A':'I bring the near lace over the shoe.','gather B':'Now the far lace.','lift B':'I hold the far lace up …','A over':'… lay the near lace over it …','through':'… and pull it back underneath.','miss':'Missed it. Again.'}
 const F={B,snug:o.snug??.12,pull:0,peak:0,tries:0,halves:0,bows:0,halfOk:0,drops:0,result:'',held:null,lock:false,test:0,hurt:false,now:'',sway:[0,0,0],tap:0,tied:false,give:0}
 B.mark=k=>o.mark&&o.mark(k)
 const rnd=o.rnd,W=J.wait
 // The lacing below the top holes is a rule: above 1.2 N the lace slides through the holes and the shoe closes, at 8 N it would be fully closed.
 const base=[J.EY[0].slice(),J.EY[1].slice()]
 let ph=rnd()*9
 let good=null,tk=0;F.glitch=0
 F.tick=()=>{if(++tk%60===0){let m=0;for(const v of T.ten)if(!(v<=m))m=v;if(!(m<60)){if(good){T.load(good);F.glitch++;for(const c of J.claws)if(c.held>=0){J.release(c.i)}}}else if(tk%240===0&&m<12)good=T.save()}
  const f=Math.min(J.F[0],J.F[1]),pulling=F.tugging;if(pulling){F.pull=f;F.peak=Math.max(F.peak,f);const to=cl((f-1.2)/6.8,0,1);if(to>F.snug)F.snug+=(to-F.snug)*.012}
  else{F.pull=0;if(!F.tied&&!F.lock&&F.snug>F.floor)F.snug-=(F.snug-F.floor)*.0004}
  ph+=1/240;const q=F.tap,s=.8*(1-q);F.sway[0]=s*Math.sin(ph*.7)+q*5*Math.sin(ph*9);F.sway[1]=s*.7*Math.sin(ph*.43+2)+q*3*Math.sin(ph*6.1);F.sway[2]=q*9*Math.max(0,Math.sin(ph*9+1))+(F.liftFoot||0)
  for(let k=0;k<3;k++)SH[k]+=(F.sway[k]-SH[k])*.08
  const g=4.5*(1-F.snug)+F.give;for(const i of [0,1])T.hold(i*n,[base[i][0]+(i?g:-g)+SH[0],base[i][1]+SH[1],base[i][2]+SH[2]])}
 F.floor=F.snug
 const knot=()=>{const h=J.claws.map(c=>c.held);if(h[0]<0||h[1]<0||(h[0]<n)===(h[1]<n))return 1;return knotOf(T,Math.min(...h),Math.max(...h))}
 const beneath=()=>{for(let i=n;i<2*n;i++){const p=T.pos(i);if(p[2]<20&&hw(p[1]-SHY)+1>Math.abs(p[0]-SHX))return true}return false}
 const homes=function*(){J.release(LC);J.release(RC);J.post=false;J.soft=3;yield* W(.15);yield* J.up(LC,90);yield* J.up(RC,90);yield* J.both(J.go(RC,HOMES[1],110),J.go(LC,HOMES[0],110))}
 const tug=function*(f,s){F.tugging=true;const r=yield* B.tug(f,s);F.tugging=false;return r}
 F.homes=homes
 /** The person moves the foot: the holes are pulled apart by up to 3 N, over and over. Does the knot stay? */
 F.testKnot=function*(){yield* homes();o.say('Please wiggle your foot. I keep my claws away.');F.tap=0;let worst=0;const g0=F.give
  for(let k=0;k<4.2*240;k++){F.tap=Math.min(1,k/120)*Math.min(1,(4.2*240-k)/120);const f=Math.max(T.ten[0],T.ten[n]),push=Math.sin(k/240*9)>-.3;F.testPull=f;worst=Math.max(worst,f);if(push&&f<3&&F.give<30)F.give+=.035;else if(f>3.4)F.give-=.02;if(F.give>22)break;yield}
  F.tap=0;const gave=2*(F.give-g0);F.gave=gave;yield* W(.4);return gave<26}
 F.close=function*(){o.step(5);yield* homes();o.say('I take both laces and pull once more.')
  let a=yield* B.fetch(RC,0,125),b=yield* B.fetch(LC,1,125);yield* J.up(LC,90);yield* J.up(RC,90)
  if(a>=0&&b>=0){J.soft=4;yield* J.go(LC,[205,86,118],80);yield* J.go(RC,HOMES[1],80);yield* tug(4,3)}
  J.soft=6;const was=F.snug;if(held(RC)>=0){J.release(RC);yield* W(.1)}F.lockHold=true
  yield* J.path(RC,[[168,-40,120],[176,-4,112],[178,-1,99]],80);yield* W(.3);F.lock=true;F.floor=F.snug;o.say('Click. The slide lock is closed.');yield* W(.5);yield* J.path(RC,[[170,-36,118],HOMES[1]],100);yield* homes()
  return F.snug>.2}
 const held=i=>J.claws[i].held
 F.run=function*(){
  o.step(1)
  if(o.start.under){o.say('One lace end is under your shoe. I pull very gently.');const g=yield* B.fetch(LC,1,100);if(g>=0){J.soft=1.4;yield* J.up(LC,70);yield* J.go(LC,[205,70,122],70)}yield* W(.4)
   o.say('It is stuck. Please lift your foot a little.');yield* W(.8);for(let k=0;k<160;k++){F.liftFoot=26*Math.min(1,k/90);if(k===40)for(const i of [...T.pins.keys()])if(i%n>5&&i!==held(0)&&i!==held(1))T.free(i);yield}
   o.start.under=false;F.freed=true;if(held(LC)>=0){J.soft=3;yield* J.go(LC,[214,92,146],80)}yield* W(.5);for(let q=0;q<3&&beneath();q++){if(held(LC)>=0){J.release(LC);yield* W(.2)}const g=yield* B.fetch(LC,1,110-q*20);if(g<0)break;J.soft=3;yield* J.up(LC,80);yield* J.go(LC,[214,92,146],80);yield* W(.4)}if(o.mark)o.mark('freed');o.say('Thank you. It is free.');for(let k=0;k<160;k++){F.liftFoot=26*Math.max(0,1-k/110);yield}F.liftFoot=0;yield* W(.3);if(held(LC)>=0){yield* J.go(LC,[194,58,122],80);yield* J.down(LC,topOf(194,58,4),80)}yield* homes()}
  if(o.start.bow){o.say('An old, loose bow. I pull its loop open by the end.');yield* B.fetch(RC,0,n*6-18);J.soft=5;yield* J.up(RC,80);yield* J.path(RC,[HOMES[1],[140,-105,157],[124,-126,153]],80);yield* W(.2);yield* homes()}
  o.step(2)
  // gather, then pull the shoe closed
  o.say('First I pull the shoe closed.');let ok=false
  for(let q=0;q<3&&!ok;q++){J.soft=2;const b=yield* B.bring(0,115,RC,42);if(!b){if(o.mark)o.mark('first pull: near lace');yield* homes();continue}yield* J.up(RC,90)
   const a=yield* B.fetch(LC,1,130);if(a<0||held(RC)<0){if(o.mark)o.mark('first pull: far lace '+a);yield* homes();continue}yield* J.up(LC,90);yield* J.go(LC,[206,84,120],90)
   J.soft=2.5;yield* J.go(RC,HOMES[1],90);o.step(3);o.say('Both claws pull, against each other.');yield* tug(4,4.5);ok=true
   o.ask('Tight enough?');yield* W(1.1);const a_=rnd();if(a_<.3){o.reply('A little more, please.');yield* W(.6);yield* tug(4.8,2.5);o.reply('That is fine.')}else if(a_<.42){o.reply('Ouch, that is enough!');F.hurt=true;yield* B.ease(20)}else o.reply('Yes, that is fine.');yield* W(.5)}
  if(o.mark)o.mark('pulled closed');F.floor=F.snug*.55;yield* homes();o.step(4);yield* F.tie();return F.result}
 F.tie=function*(){
  for(F.tries=1;F.tries<=TRIES;F.tries++){o.say(F.tries===1?'Now the bow. First a half knot.':'I try again. Try '+F.tries+' of '+TRIES+'.')
   let half=false;for(let q=0;q<2&&!half;q++){F.halves++;const r=yield* B.half();if(r){yield* tug(WANT,3);half=knot()===3;if(half){F.halfOk++;break}}F.drops++;o.say(r?'The laces only cross. That will not hold.':'Oh. '+(B.why[0].toUpperCase()+B.why.slice(1))+'.');yield* homes()}
   if(!half)continue
   o.say('The half knot sits. Now the loop.');F.bows++;const r=yield* B.bow()
   if(!r){F.drops++;o.say('Oh. '+(B.why[0].toUpperCase()+B.why.slice(1))+'.');yield* homes();continue}
   yield* tug(WANT,3.5);F.tied=true;const good=yield* F.testKnot();if(good){F.result='bow';F.held=true;return}
   F.tied=false;F.held=false;while(F.give>0){F.give=Math.max(0,F.give-.1);yield}F.drops++;o.say('It came loose. That was not a good knot.');yield* W(.5)}
  F.tries=TRIES;F.result=(yield* F.close())?'lock':'help'}
 return F}
// ---- the place: job frame = room frame. The robot ends up lying at the origin, looking along x; the shoe stands across in front of it, toes to +y
const {view,scene,bot,app,TICK,mix}=P3,live=!!gl,add3=P3.add,sub3=P3.sub
const put=live?P3.put:(g,o={})=>({model:P3.ONE,visible:true,...o,paint(){}}),fresh_=live?P3.refresh:()=>{}
const rnd=Math.random,ND=36
const state={run:false,what:'Waiting',lying:false,arms:0,fold:1,tally:{runs:0,bow:0,first:0,lock:0,help:0},done:false,said:'',you:''}
const say=t=>{state.said=t;const e=live&&$('#task');if(e)e.textContent=t}
const STEPS=['Walk up and lie down on its shell','Free the laces, open an old bow','Take one lace in each claw','Pull the shoe closed, ask “tight enough?”','Tie: half knot, then a loop','Test it, or close the slide lock']
let stepNow=-1
const stage=n=>{stepNow=n;if(live)[...document.querySelectorAll('#steps li')].forEach((l,k)=>{l.className=k<n?'done':k===n?'now':''})}

// ---- things to look at
const WOOD='#c9a67c',look={}
function sweep(rows){                                          // a skin through rows of points of equal length
 const p=[],i=[],m=rows[0].length;for(const r of rows)for(const q of r)p.push(...q)
 for(let a=0;a<rows.length-1;a++)for(let b=0;b<m-1;b++){const k=a*m+b;i.push(k,k+1,k+m,k+1,k+m+1,k+m)}
 return {p,i,n:P3.normals(p,i,true)}
}
const US=[];for(let k=0;k<=46;k++){const c=-Math.cos(k/46*Math.PI);US.push(c*Ln/2*.9995)}
/** The shoe's upper: the same height map that the laces lie on. */
const upper=()=>sweep(US.map(u=>{const w=hw(u),r=[];for(let k=0;k<=30;k++){const a=-Math.cos(k/30*Math.PI),v=a*w,top=ridge(u);r.push([SHX+v,SHY+u,SOLE-3+(Math.max(SOLE,top)-SOLE+3)*Math.pow(Math.max(0,1-Math.pow(Math.abs(a),2.4)),.6)])}return r}))
const sole=()=>{const side=(z0,z1,e)=>US.map(u=>{const w=hw(u)+e;return [[SHX-w,SHY+u*(1+e/140),z0],[SHX-w,SHY+u*(1+e/140),z1],[SHX+w,SHY+u*(1+e/140),z1],[SHX+w,SHY+u*(1+e/140),z0]]})
 const a=side(1,SOLE,1.5);const p=[],i=[];for(const r of a)for(const q of r)p.push(...q);for(let k=0;k<a.length-1;k++)for(const [b,c] of [[0,1],[1,2],[2,3],[3,0]]){const x=4*k+b,y=4*k+c;i.push(x,y,x+4,y,y+4,x+4)}return {p,i}}
const onTop=(x,y,h=1)=>[x,y,surf(x,y)+h]
const SHAFT=[0,-80]
function shoe(){
 const S=look.shoe=[],a=(g,o)=>{const q=put(g,o);S.push(q);return q}
 look.upper=a(upper(),{color:'#2f6670',shine:.05,grain:[.35,.35,.35]});a(sole(),{color:'#f3efe4',shine:.06})
 {const l=[];for(const s of [-1,1]){const p=[];for(let k=3;k<US.length-3;k++)p.push([SHX+s*(hw(US[k])+2.4),SHY+US[k],15]);l.push(P3.tube(p,1.3,5))}a(P3.merge(l),{color:'#c96a3c'})}
 // tongue, the two flaps' edges, toe cap, heel patch, collar
 const strip=(v0,v1,u0,u1,h,n=18)=>sweep(Array.from({length:n+1},(_,k)=>{const u=u0+(u1-u0)*k/n;return Array.from({length:7},(_,j)=>onTop(SHX+v0+(v1-v0)*j/6,SHY+u,h))}))
 a(strip(-12,12,-46,64,1.1),{color:'#9fc0bd',grain:[.5,.5,.5]})
 look.flaps=[-1,1].map(s=>a(P3.tube(Array.from({length:15},(_,k)=>onTop(SHX+s*(12.5-k*.12),SHY-44+k*7.6,1.2)),2.2,6),{color:'#234c54'}))
 a(sweep(Array.from({length:13},(_,k)=>{const u=88+k*4.4,w=hw(u)*.97;return Array.from({length:15},(_,j)=>onTop(SHX-w+2*w*j/14,SHY+u,.9))})),{color:'#f3efe4',shine:.1})
 const oval=(rx,ry,z,r)=>P3.tube(Array.from({length:36},(_,k)=>{const t=k/36*2*Math.PI;return [SHX+rx*Math.cos(t),SHY-84+ry*Math.sin(t),z+Math.sin(t)*3]}),r,8,true)
 a(oval(30,43,90,6.5),{color:'#234c54'});a(oval(29,42,86,8),{color:'#2f6670'})
 // eyelets and the lacing below the top holes
 look.eyes=[-1,1].map(s=>a(P3.merge([-6,-22,-38,-54].map((d,k)=>{const x=SHX+s*(17-k*.6),y=SHY+7-d-6-1;return P3.ring(k?onTop(x,y,1.4):[x,y,surf(x,y)+1.4],3.4,1.1,[s*.25,.1,1],16)})),{color:'#d9d2c0',shine:.5}))
 look.rungs=[0,1].map(k=>a(rung(k,.2),{color:k?LACE[1]:LACE[0],dynamic:true,shine:.03}))
 look.lock=[a(P3.roundBox([SHX-9,SHY+16,surf(SHX,SHY+20)+3],[SHX+9,SHY+27,surf(SHX,SHY+20)+12],3),{color:'#23272b',shine:.3}),a(P3.roundBox([SHX-4,SHY+18,surf(SHX,SHY+20)+11],[SHX+4,SHY+25,surf(SHX,SHY+20)+16],2),{color:'#94c04a',shine:.3})]
 // the sock and the shin that goes up into the trouser leg
 const L=t=>LEG.a.map((v,k)=>v+(LEG.b[k]-v)*t)
 a(P3.tube([[SHX,SHY-72,34],[SHX,SHY-78,60],L(.06),L(.2),L(.34),L(.5),L(.62)],33.5,22),{color:'#e7dcc6',grain:[.12,.12,.6]})
 a(P3.merge([P3.ring(L(.40),35,2.6,sub3(LEG.b,LEG.a)),P3.ring(L(.43),35,2.6,sub3(LEG.b,LEG.a))]),{color:'#c96a3c'})
}
const LACE=['#e8743b','#f6e7bb']
/** The criss-cross below the top holes: every row a little tighter when the shoe closes. */
function rung(k,snug){const g=4.5*(1-snug),l=[],s=k?1:-1,row=j=>SHY+7+j*16;for(let j=0;j<3;j++){const d=j%2?-s:s,x0=SHX+d*(17+g*.8-j*.6),x1=SHX-d*(17+g*.8-j*.6-.6),q=[];for(let m=0;m<=8;m++){const t=m/8,x=x0+(x1-x0)*t,y=row(j)+(row(j+1)-row(j))*t;q.push([x,y,surf(x,y)+2.2+(d>0?1.6:0)+Math.sin(t*Math.PI)*(1+3*(1-snug))])}l.push(P3.tube(q,2,7))}return P3.merge(l)}
const laceMesh=k=>{const T=J.T,b=k*T.n,p=[];for(let i=0;i<T.n-1;i++){const a=T.pos(b+Math.max(0,i-1)),c=T.pos(b+i),d=T.pos(b+i+1),e=T.pos(b+Math.min(T.n-1,i+2));for(let m=0;m<2;m++){const t=m/2;p.push([0,1,2].map(q=>.5*(2*c[q]+(d[q]-a[q])*t+(2*a[q]-5*c[q]+4*d[q]-e[q])*t*t+(3*c[q]-a[q]-3*d[q]+e[q])*t*t*t)))}}p.push(T.pos(b+T.n-1));return P3.tube(p,2.1,7)}
const tagMesh=k=>{const T=J.T,b=k*T.n+T.n-1,a=T.pos(b),c=T.pos(b-1),d=P3.norm(sub3(a,c));return P3.tube([add3(a,P3.mulS(d,-4)),add3(a,P3.mulS(d,9))],1.7,7)}
let person
function room(){
 bot.ground=()=>0;scene.centre=[150,-250,200];scene.radius=1500;scene.sky='#e6e4dd';scene.sun=P3.norm([-.25,.62,1])
 put(P3.box([-1500,-1450,-20],[1500,1300,0]),{color:WOOD,grain:[.0035,.05,.05],shine:.07,cast:false})
 {const g=[];for(let y=-1450;y<1300;y+=140){g.push(P3.box([-1500,y-1,.1],[1500,y+1,.5]));for(let x=-1500+((y*7)%600+600)%600;x<1500;x+=900)g.push(P3.box([x-1,y,.1],[x+1,y+140,.5]))}put(P3.merge(g),{color:'#9c7b55',cast:false})}
 const wall=(lo,hi,h)=>put(P3.box(lo,hi),{color:'#eee6d6',cast:false,shine:0,hide:h})
 wall([-1500,-1470,0],[1500,-1450,1700],e=>e[1]<-1450);wall([1500,-1470,0],[1520,1300,1700],e=>e[0]>1500);wall([-1520,-1470,0],[-1500,1300,1700],e=>e[0]<-1500)
 put(P3.box([-1500,-1450,0],[1500,-1436,90]),{color:'#fbf8f0',cast:false});put(P3.box([1486,-1450,0],[1500,1300,90]),{color:'#fbf8f0',cast:false,hide:e=>e[0]>1500})
 // the chair
 const cx=SHX+128,seat=430,y0=-990,y1=-560,wood='#8a5a38'
 for(const x of [cx-205,cx+205])for(const y of [y0+10,y1-25])put(P3.cylinder([x,y,0],[x*.94+cx*.06,y,seat-30],17),{color:wood})
 put(P3.roundBox([cx-230,y0-20,seat-48],[cx+230,y1,seat-22],10),{color:wood});put(P3.cushion([cx,(y0+y1)/2-5,seat-14],[222,214,22],.35,.8),{color:'#c98a63',grain:[.06,.06,.06]})
 for(const x of [cx-190,cx+190])put(P3.cylinder([x,y0+4,seat-30],[x,y0-62,seat+440],15),{color:wood});for(const z of [180,300,420])put(P3.roundBox([cx-190,y0-28-z*.09,seat+z-32],[cx+190,y0-10-z*.09,seat+z+18],8),{color:wood})
 // the person. The trouser legs are pulled up a little; feet and shins below them are drawn on their own
 const py=-745,J2=(y,z)=>[128,-(y-py),z-seat]
 person=makePerson({pose:'sitting',seat,at:[cx,py,seat],turn:180,shirt:'#d9c28f',trousers:'#5a6579',hair:'#4a3226',skin:'#c48d69',joints:{knee:J2(-277,447),ankle:J2(-190,281),toe:J2(-60,300),elbow:[232,-70,262],wrist:[150,-300,190],hand:[128,-385,172],head:[0,20,682],crown:[0,38,746],neck:[0,82,568]}})
 if(live){const r=person.build();r.feet.visible=false}
 // the other foot, in its sock
 const ox=SHX+256;put(P3.merge([P3.tube([[ox,-87,48],[ox,-104,110],[ox,-150,200],[ox,-210,320]],33.5,22),P3.cushion([ox,-30,33],[37,92,32],.9,.85),P3.cushion([ox,-84,42],[34,42,42],1,1)]),{color:'#e7dcc6',grain:[.1,.1,.1]})
 // rug under the chair, a plant, the second shoe further off, a small table
 put(P3.roundBox([cx-120,-1420,.2],[cx+560,-1050,6],3),{color:'#7d8f86',grain:[.04,.04,.04]})
 put(P3.cylinder([1180,-1150,0],[1180,-1150,210],120,26),{color:'#d9d2c4'});{const g=[];for(let k=0;k<13;k++){const a=k*2.4,r=90+k*17,h=430+((k*97)%260);g.push(P3.tube([[1180,-1150,200],[1180+Math.cos(a)*r*.4,-1150+Math.sin(a)*r*.4,h*.8],[1180+Math.cos(a)*r,-1150+Math.sin(a)*r,h]],7,6),P3.cushion([1180+Math.cos(a)*r,-1150+Math.sin(a)*r,h+20],[46,46,60],1,1,8))}put(P3.merge(g),{color:'#5f8a5d'})}
 shoe();look.laces=[0,1].map(k=>put(laceMesh(k),{color:LACE[k],dynamic:true,shine:.03}));look.tags=[0,1].map(k=>put(tagMesh(k),{color:'#6f7a80',dynamic:true,shine:.4}))
 // slim tips on both front claws: two prongs and a sleeve, in the shin's frame
 const prong=s=>P3.tube([[0,s*7,1],[14,s*6,1],[30,s*2.6+s*.6,0],[42,s*1.7,0]],1.9,8);look.tips=[0,1].map(()=>[-1,1].map(s=>put(prong(s),{color:'#e9e4d8',shine:.35})).concat(put(P3.roundBox([-13,-10,-5],[3,10,8],3),{color:'#d0501f',shine:.2})))
}
const rotY=a=>{const c=Math.cos(a),s=Math.sin(a);return [c,0,-s,0,0,1,0,0,s,0,c,0,0,0,0,1]}
let drawn={snug:-1,t:-1}
function show(){
 if(!live)return
 const m=move(SH[0],SH[1],SH[2]);for(const o of look.shoe)o.model=m
 if(Math.abs(drawn.snug-F.snug)>.004){drawn.snug=F.snug;look.rungs.forEach((o,k)=>P3.refresh(o.mesh,rung(k,F.snug)))}
 look.eyes.forEach((o,k)=>{o.model=move(SH[0]+(k?1:-1)*(4.5*(1-F.snug)+F.give),SH[1],SH[2])});look.flaps.forEach((o,k)=>{o.model=move(SH[0]+(k?1:-1)*(4.5*(1-F.snug)+F.give),SH[1],SH[2])})
 look.lock[1].model=move(SH[0],SH[1],SH[2]-(F.lock?3:0));look.lock[1].paint(F.lock?'#e0b33c':'#94c04a')
 look.laces.forEach((o,k)=>P3.refresh(o.mesh,laceMesh(k)));look.tags.forEach((o,k)=>P3.refresh(o.mesh,tagMesh(k)))
 const L=P3.legFrames();look.tips.forEach((t,i)=>{const open=state.lying&&J.claws[i].held>=0?0:3.2,f=mul(L[i][2],mul(move(58,0,3.8),rotY(state.fold*2.9)));t.forEach((o,k)=>{o.model=k<2?mul(f,move(0,(k?1:-1)*open*.45,0)):f;o.visible=true})})
}

// ---- lying down and getting up. Feet stay where they are; only the body moves
let J,F,start_
const LIE=[-20,0,0],LOWS=[0,1,2,3]
const floorQ=(i,x,h)=>{const p=[sim.feet[i][0]-x,sim.feet[i][1],-h];let q=null;for(const b of [-1,1]){const c=solve(i,p,foot[i].p,b);if(allowed(i,c)){q=c;break}}return q||(c=>allowed(i,c)?c:null)(place(i,p))}
const ez=u=>u*u*(3-2*u)
const manualStep_=()=>{if(!sim.manual)return;if(state.arms===2)for(const i of [0,1])sim.q[i]=J.claws[i].q.slice(0,3).concat(J.claws[i].held>=0?0:6)}
globalThis.manualStep=manualStep_
function* bodyTo(x,h,secs,which){const x0=sim.pose[0],h0=sim.h,q0=sim.q.map(q=>q.slice()),n=Math.round(secs*240);for(let k=1;k<=n;k++){const u=ez(k/n),X=x0+(x-x0)*u,H=h0+(h-h0)*u;for(const i of which){const q=floorQ(i,X,H);if(q)sim.q[i]=k<40?mix(q0[i],q,Math.min(1,k/40)).map((v,m)=>m===3?q[3]:v):q;else state.lost=(state.lost||0)+1}sim.pose=[X,0,0];sim.h=H;yield}}
const jointsTo=function*(qs,secs){const a=[0,1].map(i=>sim.q[i].slice()),n=Math.round(secs*240);for(let k=1;k<=n;k++){const u=ez(k/n);for(const i of [0,1])sim.q[i]=mix(a[i],qs[i],u);yield}}
const via=i=>[sim0[i][0]+20,70,-10,0]
let sim0=null
function* lieDown(){
 if(sim.manual)return
 state.what='Lying down';say('I lie down on my shell. Then no leg has to carry me.')
 sim.order=[0,0,0];sim.lean=[0,0];const p=sim.pose.slice();sim.manual={q:null,show:null};state.arms=1
 // the last few millimetres of the walk are taken out while the body sinks
 {const n=60,f=sim.feet.map(q=>[q[0],q[1]]);for(let k=1;k<=n;k++){const u=ez(k/n);sim.pose=[p[0]+(LIE[0]-p[0])*u,p[1]*(1-u),p[2]*(1-u)];for(const i of LOWS){const w=toBody(sim.pose,f[i]),q=solve(i,[...w,-sim.h],foot[i].p,-1),r=allowed(i,q)?q:place(i,[...w,-sim.h]);if(allowed(i,r))sim.q[i]=r}yield}}
 yield* bodyTo(LIE[0],0,1.8,LOWS);sim0=sim.q.map(q=>q.slice())
 say('My rear legs brace. The two front claws are free.');yield* jointsTo([via(0),via(1)],1);for(let k=0;k<=120;k++){state.fold=1-ez(k/120);yield}
 yield* bodyTo(0,0,.9,[2,3]);yield* jointsTo([0,1].map(i=>J.claws[i].q),.9);state.lying=true;state.arms=2
}
function* getUp(){
 if(!sim.manual)return
 state.what='Getting up';if(state.arms===2){if(J.claws.some(c=>c.held>=0))for(const i of [0,1])J.release(i);yield* F.homes();state.arms=1;state.lying=false}
 if(!sim0){yield* bodyTo(LIE[0],set.height,1.2,LOWS)}else{
 yield* jointsTo([via(0),via(1)],.9);yield* bodyTo(LIE[0],0,.9,[2,3]);for(let k=0;k<=120;k++){state.fold=ez(k/120);yield}
 yield* jointsTo([sim0[0],sim0[1]],1);yield* bodyTo(LIE[0],set.height,1.6,LOWS)}
 sim0=null;state.arms=0;state.fold=1;sim.manual=null;sim.v=[0,0,0];sim.order=[0,0,0];sim.lean=[0,0];sim.air=[false,false,false,false];sim.moving=false;yield* P3.wait(.2)
}

// ---- the job
const pick=a=>a[Math.floor(rnd()*a.length)]
function fresh(){
 J=makeJob({n:ND,trace:0});start_=startLaces(J,rnd);state.you='';state.done=false;state.run=false;state.what='Waiting';state.lying=false;state.arms=0;state.fold=1;state.tested=null;sim0=null
 F=makeFlow(J,{rnd,start:start_,say:t=>{state.you='';say(t)},ask:t=>{state.you='';say(t)},reply:t=>{state.you=t;say('Nanobot: Tight enough?  You: '+t)},step:n=>stage(n),mark:k=>{if(marks_)marks_(k)}});J.F0=F
 set.stance=20;set.height=34;const x=-430-260*rnd(),y=-60+420*rnd();P3.teleport(x,y,360*rnd()-180);drawn.snug=-1
 for(let k=0;k<200;k++){F.tick();J.tick()}J.t=0;stage(-1)
}
let marks_=null
const HELLO={'old bow':'Yesterday’s bow has come loose.','end under the shoe':'One lace end has got under the shoe.',loose:'The laces hang loose.'}
function* job(){
 state.run=true;stage(0);const n0=state.tally.runs
 if(!sim.manual){state.what='Walking';say(HELLO[start_.kind]+' I come over and tie them. Please keep that foot still.');sim.order=null
  if(Math.hypot(sim.pose[0]-LIE[0],sim.pose[1])>60){yield* P3.walk([-190,sim.pose[1]*.25,0],80,25,8)}yield* P3.walk(LIE,45,2.5,1.5);yield* P3.wait(.2)}
 yield* lieDown();state.what='Tying';if(app.close)app.close();if(state.tests)for(const k in F)void k
 yield* F.run()
 const r=F.result;state.tally.runs++;if(r==='bow'){state.tally.bow++;if(F.tries===1)state.tally.first++}else state.tally[r]++
 stage(6);yield* getUp()
 state.done=true;state.what='Done';state.run=false
 say(r==='bow'?'The bow held when you wiggled your foot. Please check it yourself before you walk.':r==='lock'?'I did not manage a bow that holds. The slide lock is closed and holds the shoe. The lace ends still hang down: please tuck them in or tie them before you walk.':'I could not do it this time. The shoe is not tied. Please tie it yourself, and mind the loose laces.')
 sim.order=null;yield* P3.walk([-190,0,0],60,20,8)
}
/** Stop: let go at once, get up, stand back. */
function* halt(why){
 state.run=true;F.tugging=false;F.tied=false;for(const i of [0,1])J.release(i);J.post=false;J.full=false;if(why)say(why)
 const a=F.tap,l=F.liftFoot||0;for(let k=1;k<=90;k++){F.tap=a*(1-k/90);F.liftFoot=l*(1-k/90);yield}
 if(why&&/moved/.test(why))for(let k=0;k<260;k++){F.tap=Math.min(1,k/30)*Math.min(1,(260-k)/60);yield}F.tap=0;while(F.give>0){F.give=Math.max(0,F.give-.1);yield}
 sim.order=[0,0,0];if(!sim.manual)while(!P3.still())yield;yield* getUp();say((why?why+' ':'')+(F.lock?'':'The laces are loose now: do not walk like that. ')+'Press Tie my shoe and I start again.');state.what='Stopped';state.run=false;stage(-1)
}
app.tick=()=>{F.tick();J.tick()}

// ---- the page
const VIEWS={Laces:{az:62,el:44,dist:560,at:[172,2,92]},'From the shin':{az:-62,el:52,dist:560,at:[172,0,92]},Robot:{az:118,el:30,dist:900,at:[90,0,70]},'The whole scene':{az:58,el:20,dist:3000,at:[120,-330,420]},'From above':{az:180,el:86,dist:760,at:[140,-10,60]}}
const cam={follow:false,own:false,shown:0}
const setView=(n,keep)=>{const v=VIEWS[n];cam.goal=null;const g={az:v.az,el:v.el,dist:v.dist*(innerWidth<700?1.25:1),at:v.at.slice()};cam.follow=false;if(keep)cam.goal=g;else Object.assign(view,g);marks()}
const report=()=>({what:state.what,result:F.result,tries:F.tries,halves:F.halves,halfOk:F.halfOk||0,bows:F.bows,snug:F.snug,peak:F.peak,gave:F.gave,glitch:F.glitch,kind:start_.kind,lost:state.lost||0,said:state.said,done:state.done,t:J.t})
function marks(){
 $('#pause').textContent=app.paused?'Play':'Pause';$('#follow').setAttribute('aria-pressed',cam.follow);$('#labels').setAttribute('aria-pressed',scene.showLabels)
 document.querySelectorAll('#speeds button').forEach(b=>b.setAttribute('aria-pressed',b.textContent==='×'+app.speed));document.querySelectorAll('#colors button').forEach((b,k)=>b.setAttribute('aria-pressed',k===P3.finish))
}
function page(){
 P3.buttons('#views',Object.keys(VIEWS),n=>{cam.own=true;setView(n)})
 P3.buttons('#speeds',['×1','×2','×4'],n=>{app.speed=+n.slice(1);marks()});P3.buttons('#colors',['Clay','Sage','Graphite'],n=>{P3.finish=['Clay','Sage','Graphite'].indexOf(n);marks()})
 $('#steps').innerHTML=STEPS.map(s=>'<li>'+s+'</li>').join('')
 $('#pause').onclick=()=>{app.paused=!app.paused;marks()};$('#follow').onclick=()=>{cam.follow=!cam.follow;cam.own=true;cam.goal=null;if(cam.follow)view.dist=Math.min(view.dist,1100);marks()}
 $('#labels').onclick=()=>{scene.showLabels=!scene.showLabels;marks()};$('#plus').onclick=()=>P3.zoom(1/1.2);$('#minus').onclick=()=>P3.zoom(1.2)
 const begin=()=>{app.paused=false;cam.own=false;marks()}
 $('#go').onclick=()=>{if(state.run)return;if(state.done){fresh();setView('The whole scene')}begin();P3.run(job)}
 $('#stop').onclick=()=>{if(state.run){app.paused=false;marks();P3.run(()=>halt('Stopped. I let go of the laces.'))}}
 $('#foot').onclick=()=>{if(state.run&&sim.manual){app.paused=false;marks();P3.run(()=>halt('You moved your foot. I let go at once.'))}else say('While I am tying, moving your foot makes me let go at once.')}
 $('#again').onclick=()=>{P3.run(null);sim.manual=null;fresh();setView('The whole scene');say(HELLO[start_.kind]+' Press Tie my shoe.')}
 const st=$('#stage');st.addEventListener('pointerdown',()=>{cam.own=true;cam.goal=null});st.addEventListener('wheel',()=>{cam.own=true;cam.goal=null})
 app.close=()=>{if(!cam.own)setView('Laces',true)}
 const q=k=>J.T.pos(k)
 scene.labels=[{p:()=>q(12),text:'Near lace',dx:-120,dy:-60},{p:()=>q(ND+12),text:'Far lace',dx:60,dy:-50},{p:()=>[SHX,SHY+22,88],text:'Slide lock (not built)',dx:70,dy:40},{p:()=>state.lying?J.claws[0].p:null,text:'Slim tips (not built)',dx:-60,dy:-80},{p:()=>at(P3.robotBase(),[-20,0,60]),text:'Lying on its shell',get dx(){return -40},dy:-60}]
 marks()
}
app.frame=dt=>{
 show()
 if(cam.goal){const g=cam.goal,k=1-Math.exp(-dt/.5);view.az+=P3.wrap(g.az-view.az)*k;view.el+=(g.el-view.el)*k;view.dist+=(g.dist-view.dist)*k;view.at=mix(view.at,g.at,k);if(Math.abs(g.dist-view.dist)<3)cam.goal=null}
 if(cam.follow){const b=P3.robotBase(),k=1-Math.exp(-dt/.4);view.at=mix(view.at,[b[12]+40,b[13],60],k)}
 const now=performance.now();if(now-cam.shown>150){cam.shown=now;const t=state.tally
  P3.stats([['Now',state.what],['Pull, left / right claw',J.F.map(f=>f.toFixed(1)).join(' / ')+' N'],['Shoe closed',Math.round(F.snug*100)+' %'],['Try',F.tries?Math.min(F.tries,2)+' of 2':'–'],['Half knots',(F.halfOk||0)+' of '+F.halves],['Loops tied over it',F.bows+(F.held===false?', came loose':F.held?', held':'')],['This visit: bows / slide lock / no luck',t.bow+' / '+t.lock+' / '+t.help]])}
}
scene.objects.length=0;fresh();room();fresh()
if(live){page();setView('The whole scene');Object.assign(view,{min:220,max:5200});app.speed=2;marks();say(HELLO[start_.kind]+' Press Tie my shoe.');P3.start()}

return {state,job,halt,fresh,report,get J(){return J},get F(){return F},start:()=>start_,knotOf,step(s){for(let t=0;t<s;t+=TICK){if(app.job){if(app.job.next().done)app.job=null}P3.stepRobot(TICK);app.tick(TICK)}}}
})()
if(typeof module!=='undefined'&&module)module.exports=TIE
