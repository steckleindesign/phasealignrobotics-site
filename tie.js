'use strict'
// Tying a shoe: the robot lies on its shell beside the shoe and works with both front claws. Loaded after play3d.js.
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
  for(let i=a;i<e;i++){if(!w[i]&&!w[i+1]){lam[i]=0;continue}const l=dl[i],A=3*i,u=w[i]*l,v=w[i+1]*l;lam[i]+=l;X[A]-=nx[i]*u;X[A+1]-=ny[i]*u;X[A+2]-=nz[i]*u;X[A+3]+=nx[i]*v;X[A+4]+=ny[i]*v;X[A+5]+=nz[i]*v}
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
 const J={T,claws,b:[0,0],org:null,t:0,log:[],EY,F:[0,0]}
 const line=(c,q)=>{const f=frames(c.i,q)[2];return [at(f,[60,0,3.8]),at(f,PT),at(f,[24,0,0]),at(f,[60,0,-2])]}
 J.ik=(i,p,bend)=>{let best=null;for(const b of [-1,1]){const q=solve(i,p,PT,b,0);if(q&&allowed(i,q)&&(bend===undefined||b===bend))best=best||q}return best}
 J.setq=(i,q,snap)=>{const c=claws[i];if(!snap&&c.q&&!allowed(i,q))return;const l=line(c,q);c.q=q;for(const [r,a,b] of [[c.tip,l[0],l[1]],[c.body,l[2],l[3]]]){r.a1=a;r.b1=b;if(snap){r.a=a;r.b=b;r.a0=a;r.b0=b}}c.p=l[1];if(snap)c.pp=l[1]}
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
 J.go=function*(i,p,v=90){const c=claws[i],a=c.p.slice(),d=Math.hypot(...p.map((x,k)=>x-a[k])),N=Math.max(1,Math.round(d/v*240));if(c.held>=0&&!c.run&&!J.full){const s_=T.strand(c.held),e=(J.org||EY)[s_],m=.92*(c.held%T.n-J.b[s_])*T.S,v_=p.map((x,k)=>x-e[k]),l=Math.hypot(...v_);if(l>m)p=e.map((x,k)=>x+v_[k]*m/l)}p=J.fit(i,p);let q0=c.q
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
 J.save=()=>({b:J.b.slice(),org:J.org&&J.org.map(v=>v.slice()),T:T.save(),c:claws.map(c=>({q:c.q.slice(),held:c.held,off:c.off&&c.off.slice(),ran:c.ran}))})
 J.load=s=>{T.load(s.T);J.b=s.b||[0,0];J.org=s.org||null;s.c.forEach((k,i)=>{const c=claws[i];J.setq(i,k.q,true);c.run=null;c.ran=k.ran;c.held=k.held;c.off=k.off||[0,0,0];for(const r of [c.tip,c.body]){r.held=k.held;r.rel=-1;r.aim=false}})}
 return J}

// what knot is it: closes the two laces (eyelets joined inside the shoe, the held points joined far above) and takes the determinant of the closed curve
// 1 = nothing, 3 = half knot, 9 = reef or granny
const knotOf=(T,ha,hb,C,o0=[0,0])=>{
 const n=T.n,A=[],B=[];for(let i=o0[0];i<=ha;i++)A.push(T.pos(i));for(let i=n+o0[1];i<=hb;i++)B.push(T.pos(i))
 const a=A[A.length-1],b=B[B.length-1],f=a[1]>b[1]?1:-1,out=(p,s,g)=>{if(!C)return [p[0]+s,p[1]+300*g,p[2]+400];const x=p[0]-C[0],y=p[1]-C[1],l=Math.hypot(x,y)+1e-6;return [p[0]+x/l*300+s,p[1]+y/l*300,p[2]+300]},P=[[A[0][0],A[0][1],10],...A,out(a,6,f),[a[0],0,3000],out(b,7,-f),...B.reverse(),[B[B.length-1][0],B[B.length-1][1]+1,10]]
 const c=.6231,s=Math.sin(.6231),k=Math.cos(.6231),t=.171,Q=P.map(([x,y,z])=>{const u=x*k-y*s,v=x*s+y*k;return [u,v*Math.cos(t)-z*Math.sin(t),v*Math.sin(t)+z*Math.cos(t)]}),N=Q.length,X=[]
 for(let i=0;i<N;i++)for(let j=i+2;j<N;j++){if(i===0&&j===N-1)continue;const p=Q[i],q=Q[(i+1)%N],r=Q[j],w=Q[(j+1)%N],dx=q[0]-p[0],dy=q[1]-p[1],ex=w[0]-r[0],ey=w[1]-r[1],D=dx*ey-dy*ex;if(Math.abs(D)<1e-12)continue
  const u=((r[0]-p[0])*ey-(r[1]-p[1])*ex)/D,v=((r[0]-p[0])*dy-(r[1]-p[1])*dx)/D;if(u<0||u>=1||v<0||v>=1)continue
  const zi=p[2]+(q[2]-p[2])*u,zj=r[2]+(w[2]-r[2])*v;X.push(zi>zj?{o:i+u,u:j+v}:{o:j+v,u:i+u})}
 const m=X.length;if(m<3)return 1;X.sort((x,y)=>x.u-y.u);const arc=t=>{let k=0;while(k<m&&X[k].u<t)k++;return k%m}
 // rows: 2*over - under in - under out; determinant of a minor modulo a prime, taken as a small number
 const M=X.map((x,i)=>{const r=new Array(m).fill(0);r[arc(x.o)]+=2;r[i]-=1;r[(i+1)%m]-=1;return r}),R=M.slice(0,m-1).map(r=>r.slice(0,m-1)),K=m-1,pr=1000003;let det=1;const md=v=>((v%pr)+pr)%pr,pw=(b,e)=>{let r=1;b=md(b);while(e){if(e&1)r=r*b%pr;b=b*b%pr;e>>=1}return r}
 for(let i=0;i<K;i++){let p=i;while(p<K&&!md(R[p][i]))p++;if(p===K)return 0;if(p!==i){[R[p],R[i]]=[R[i],R[p]];det=-det}det=md(det*md(R[i][i]));const inv=pw(R[i][i],pr-2);for(let j=i+1;j<K;j++){const f=md(R[j][i])*inv%pr;if(f)for(let q=i;q<K;q++)R[j][q]=md(R[j][q]-f*md(R[i][q]))}}
 det=md(det);return Math.min(det,pr-det)}

const QP=Object.assign({eas:34,r2:[155,-58,136],sf:3,far:122,d3:150,over:15,dt:192,Tl:[212,108],A3:[200,118],dA1:140,dr:104,R:[199,104],lift:62,dl:95,r1:[164,-46,118],eb:100,lift2:66,d2:130,A2:[184,74],B2:[214,46],dA:150,dB:110,S2:[208,14],e2:128,tail:180,T2:72,tip:[196,20,108],path:[[180,-50,112],[164,4,103],[197,20,99]],off:[184,46,112],lay:[190,62],A:[196,84],B:[207,52],up:[170,46,154]})
// ---- how the bow is tied. L and R are the two front claws; lace 0 comes out of the near eyelet, lace 1 out of the far one
const LC=0,RC=1,LOCK=[[166,2,98],[190,2,98]],SLOT=[[168,11,99],[188,11,99]],lockRod=(J,s=[0,0,0],u=1)=>{const z=90.8+s[2]-18*(1-u),a=[162+s[0],2+s[1],z],b=[194+s[0],2+s[1],z];let r=J.lockR;if(!r){r=J.lockR={id:9,r:5,mu:.25,held:-1,rel:-1,a,b,a0:a,b0:b,a1:a,b1:b};J.T.rods.push(r)}r.a0=r.a;r.b0=r.b;r.a=r.a1=a;r.b=r.b1=b;return r},HOMES=[[180,62,118],[151,-77,157]],topOf=(x,y,h=3)=>[x,y,surf(x,y)+h]
const curveOf=pts=>{const c=[0];for(let i=1;i<pts.length;i++)c.push(c[i-1]+Math.hypot(...pts[i].map((v,q)=>v-pts[i-1][q])));return d=>{let i=1;while(i<pts.length-1&&c[i]<d)i++;const t=(d-c[i-1])/(c[i]-c[i-1]);return pts[i].map((v,q)=>pts[i-1][q]+(v-pts[i-1][q])*t)}}
const makeBow=(J,say=()=>{})=>{
 const T=J.T,n=T.n,S=T.S,B={},held=i=>J.claws[i].held,dd=g=>(g%n-J.b[g<n?0:1])*S,dist=i=>held(i)<0?-1:dd(held(i)),up=(p,h)=>[p[0],p[1],p[2]+h]
 const near=(i,k,d,lo=4)=>{const o=k*n+J.b[k],want=o+Math.round(d/S);let best=null;for(let j=o+lo;j<=k*n+n-2;j++){const p=T.pos(j);if(j===held(1-i)||!J.shaft(i,p))continue;const s=Math.abs(j-want);if(!best||s<best.s)best={s,j}}return best}
 /** One claw goes to lace k, about d mm from its eyelet, and takes hold. Looks again after a miss. */
 B.fetch=function*(i,k,d,v=110,tries=3){for(let q=0;q<tries;q++){const b=near(i,k,d);if(!b)return -1
   yield* J.up(i,v);J.aim(i,b.j);yield* J.down(i,T.pos(b.j),v);yield* J.go(i,T.pos(b.j),60)
   const g=J.grab(i,b.j);if(g>=0&&T.strand(g)===k)return dd(g)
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
 B.gather=function*(lift=62,two){J.soft=1.5;J.post=false;const a=two?1:0,b=1-a
  if(!two){const p=T.pos(n+J.b[1]+13),q=T.pos(n+J.b[1]+22);if(p[0]<206||q[0]<200){say('aside');const g=yield* B.fetch(LC,1,90);if(g>=0){yield* J.up(LC,90);yield* J.go(LC,[212,56,122],100);yield* put(LC,214,50)}yield* J.go(LC,HOMES[0],120)}}
  say('gather A');if(!(yield* B.bring(a,two?QP.dA:B.dA||156,LC,16)))return fail('could not lay the near lace ready')
  yield* put(LC,...(two?QP.A2:B.dA?QP.A3:QP.A));yield* J.go(LC,HOMES[0],120)
  if(!two&&B.dA)for(let q=0;q<2;q++){const h=near(LC,0,QP.dt);if(!h||dd(h.j)<150)break;if(T.pos(n-2)[0]>206&&T.pos(n-2)[2]<40)break;const g=yield* B.fetch(LC,0,QP.dt);if(g<0)break;yield* J.up(LC,90);yield* put(LC,...QP.Tl);yield* J.go(LC,HOMES[0],120)}
  say('gather B');if(two){if(!(yield* B.bring(b,QP.dB,LC,24,topOf(...QP.S2))))return fail('could not bring the far lace over');yield* J.up(LC,90);yield* J.go(LC,[210,64,122],100);yield* put(LC,...QP.B2);yield* J.go(LC,HOMES[0],120)
   if(QP.tail){const g=yield* B.fetch(LC,b,QP.tail);if(g>=0){yield* J.up(LC,90);yield* J.go(LC,[212,70,122],100);yield* put(LC,QP.B2[0]-2,QP.T2)}yield* J.go(LC,HOMES[0],120)}}
  for(let q=0;q<5;q++){const h=near(LC,b,lift),k=near(LC,b,165),e=k?T.pos(k.j):[0,0];if(h&&h.s<4&&(two||q&&e[1]>30))break
   const g=yield* B.fetch(LC,b,B.dA&&q>1?100:q||two?165:90);if(g<0)continue;yield* J.up(LC,90);yield* J.go(LC,[210,64,122],100);yield* put(LC,(two?QP.B2:QP.B)[0],(two?QP.B2:QP.B)[1]+(q?14:0));yield* J.go(LC,HOMES[0],120)}
  const h=near(LC,b,lift);return h&&h.s<6?true:fail('could not lay the far lace ready')}
 /** Claw Q holds lace B up, claw P puts its tip under it, B hangs over the tip. Q brings lace A over B to the tip, and P pulls A back underneath B.
     m: 1 when the left claw is P, -1 when it is the right one. d: how much of A is pulled through. */
 const over=function*(P,m,d,two){const Q=1-P,a=two?1:0;let g,q=yield* J.wait(.1)
  yield* J.path(P,P?(two&&QP.path2||QP.path):[[180,50,112],[166,4,98],[195,-18,97]],80);yield* J.go(P,P?QP.tip:[194,-18,109],60);J.post=true;B.mark('up');if(Q){yield* J.path(Q,[[189,-30,120]],70);yield* J.down(Q,topOf(191,-33,4),70)}else{yield* J.path(Q,[QP.off],70);yield* J.down(Q,topOf(...QP.lay,4),70)}J.release(Q);yield* J.wait(.1);yield* J.up(Q,90);yield* J.go(Q,Q?[160,-52,130]:[190,70,122],100);B.mark('draped')
  say('A over');g=yield* B.fetch(Q,a,d);if(g>=0&&g>d+24){J.release(Q);yield* J.wait(.1);g=yield* B.fetch(Q,a,d-6)}for(let q_=0;q_<3&&B.dA&&g>d+QP.over;q_++){yield* put(Q,...line(g));g=yield* B.fetch(Q,a,d)}
  if(B.dA&&g>d+QP.over){J.release(Q);J.post=false;return (B.dbg='g'+g+' '+[10,12,14,16,18,20].map(m=>T.pos(J.b[0]+m).map(Math.round)+(J.shaft(Q,T.pos(J.b[0]+m))?'y':'n')).join(' ')+' b'+J.b,fail('too near the end for a loop'))}if(g<d-40){J.post=false;B.dbg='g'+g+' '+T.pos(Math.round(d/6)).map(Math.round);return fail('could not take the near lace')}
  yield* J.up(Q,80);yield* J.go(Q,Q?[176,-44,124]:[186,44,124],90);if(!(yield* B.pass(Q,P,P?[195,28,112]:[195,-30,112],-1)))return fail('dropped it between the claws')
  say('through');yield* J.go(Q,[176,-44*m,126],90);J.soft=B.dA?QP.sf:4;yield* J.path(P,[[168,16*m,108]],70);J.post=false;yield* J.go(P,[166,44*m,116],70);B.mark('back')
  return held(P)>=0||fail('the lace slipped out')}
 const taut=function*(i,p){const s=J.soft;J.soft=1;yield* J.go(i,p,70);J.full=true;yield* J.go(i,p,13);const a=J.claws[i].p,k=J.org?[SHX+(i?0:12),2,98]:[SHX+(i?0:17),0,88],l=Math.hypot(a[0]-k[0],a[1]-k[1],a[2]-k[2]);J.soft=9;yield* J.go(i,a.map((v,q)=>v+(k[q]-v)*3/l),40);J.soft=s;J.full=false}
 B.half=function*(o={}){const lift=o.lift||62,b=o.loop?0:1,d=o.d||165;if(!(yield* B.gather(lift,o.loop)))return false;J.soft=2;let g
  say('lift B');B.mark('ready');g=yield* B.fetch(LC,b,lift);if(g<0)return fail('could not take the far lace');yield* J.up(LC,80);yield* J.go(LC,[185,22,120],80);yield* taut(LC,QP.up)
  if(!(yield* over(RC,-1,d,o.loop)))return false
  J.soft=2;yield* J.go(RC,HOMES[1],90);g=dist(RC);if(g<0)return fail('the lace slipped out')
  if(!o.loop&&g>126)yield* J.path(RC,FAR,90)
  g=yield* B.fetch(LC,b,o.loop?QP.e2:115);if(g<0)return fail('lost the far lace');yield* J.up(LC,80);yield* J.go(LC,[214,96,118],80)
  if(held(LC)<0||held(RC)<0)return fail('a lace slipped out')
  return true}
 const line=g=>{const e=T.pos(J.b[0]),k=Math.min(QP.far,g*.98)/Math.hypot(QP.R[0]-e[0],QP.R[1]-e[1]);return [e[0]+(QP.R[0]-e[0])*k,e[1]+(QP.R[1]-e[1])*k]}
 const readyA=()=>{const h=near(LC,0,QP.dl);if(!h||h.s>3)return false;const p=T.pos(h.j);return p[1]>62&&p[0]<206&&p[2]>50}
 /** The bow on top of the lace lock: the same crossing, but with a loop of the near lace instead of its end. */
 B.loop=function*(){try{return yield* loop_()}finally{B.dA=0;J.post=false}}
 const loop_=function*(){B.dA=QP.dA1;const ok=yield* B.gather(QP.lift);if(!ok)return false;J.soft=2;let g
  for(let q=0;q<4;q++){if(readyA())break;if(q===3)return fail('could not lay the near lace ready');const g=yield* B.fetch(LC,0,QP.dr);if(g<0){yield* J.go(LC,HOMES[0],120);continue}yield* J.up(LC,90);yield* put(LC,...line(g))
   ;yield* J.go(LC,HOMES[0],120)}
  say('lift B');B.mark('ready');g=yield* B.fetch(LC,1,QP.lift);if(g<0)return fail('could not take the far lace');yield* J.up(LC,80);yield* J.go(LC,[185,22,120],80);yield* taut(LC,QP.up)
  if(!(yield* over(RC,-1,QP.dl)))return false
  B.g1=dist(RC);J.soft=1.2;yield* J.go(RC,QP.r1,70);if(held(RC)<0)return fail('the loop slipped out')
  g=yield* B.fetch(LC,1,QP.eb);if(g<0)return fail('lost the far lace');yield* J.up(LC,80);yield* J.go(LC,[206,76,118],80)
  if(held(LC)<0||held(RC)<0)return fail('a lace slipped out')
  return true}
 /** The half knot: first a loop goes through, then the claw takes the lace again further out and pulls the whole end through. */
 B.first=function*(){if(!(yield* B.loop()))return false
  for(let q=0;q<2;q++){J.release(RC);yield* J.wait(.15);yield* J.go(RC,HOMES[1],90);const g=yield* B.fetch(RC,0,QP.d3+q*40);if(g<0)return fail('lost the near lace');yield* J.up(RC,90);J.soft=2;yield* J.go(RC,HOMES[1],90);yield* J.path(RC,FAR,90);yield* J.wait(.2)
   if(B.through())return true}
  return fail('the end did not come through')}
 B.through=()=>held(LC)>=n&&held(RC)>=0&&knotOf(T,held(RC),held(LC),[SHX,SHY+9])===3&&knotOf(T,n-1,held(LC),[SHX,SHY+9])===3
 /** Both claws pull against each other. Returns the pull reached on both sides. */
 B.tug=function*(force,secs,ends=[[222,100,118],[112,-136,150]]){yield* J.pull(ends,force,secs);return Math.min(J.F[0],J.F[1])}
 /** Gives a little: both claws move a short way back towards the knot. */
 B.ease=function*(by=14){const P0=J.claws.map(c=>c.p.slice()),K=[SHX,0,96];for(let k=1;k<=60;k++){J.claws.forEach((c,i)=>{const d=K.map((v,q)=>v-P0[i][q]),l=Math.hypot(...d),q=J.ik(i,J.fit(i,P0[i].map((v,m)=>v+d[m]/l*by*k/60)),-1);if(q)J.setq(i,q)});yield}yield* J.wait(.1)}
 /** Second half: the same again on top of the first, with a loop of A instead of its end. */
 B.bow=function*(){J.soft=2.5;yield* B.ease();say('second');yield* J.path(RC,[FAR[0],HOMES[1],[164,-46,124]],110);J.release(RC);yield* J.go(LC,[200,60,120],90);J.release(LC);yield* J.wait(.2);yield* J.go(RC,HOMES[1],110);yield* J.go(LC,HOMES[0],110)
  return yield* B.half({lift:QP.lift2,d:QP.d2,loop:true})}
 return B}

const OLD=[1610,0,860,1627,29,909,1684,32,930,1722,-13,917,1699,-56,882,1650,-43,851,1647,11,825,1695,47,824,1748,62,848,1773,48,900,1767,19,952,1745,-20,991,1720,-74,997,1701,-127,975,1686,-178,946,1673,-231,922,1658,-288,910,1643,-345,918,1629,-397,945,1617,-439,986,1607,-475,1033,1599,-510,1081,1591,-549,1126,1585,-598,1160,1580,-656,1174,1580,-712,1152,1585,-736,1098,1592,-721,1040,1603,-689,990,1621,-656,944,1647,-615,909,1677,-563,901,1703,-511,912,1730,-457,916,1757,-404,919,1784,-350,923,1950,0,860,1895,-13,881,1841,-25,905,1788,-36,931,1734,-44,954,1677,-32,939,1666,4,891,1658,51,856,1669,98,820,1694,141,787,1728,184,762,1765,227,744,1803,272,731,1841,318,732,1876,364,750,1904,408,780,1929,451,812,1956,497,841,1986,547,856,2020,596,855,2056,639,835,2089,674,798,2112,697,748,2125,708,691,2124,705,631,2127,692,572,2160,675,525,2209,659,496,2250,634,460,2279,605,416,2294,578,364,2319,558,313,2354,544,267,2413,551,262,2473,557,257,2532,564,253]

// how the laces lie at the start: different every time
const startLaces=(J,rnd)=>{const T=J.T,n=T.n,[ea,eb]=J.EY,r=(a,b)=>a+(b-a)*rnd(),k=rnd(),kind=k<.28?'old bow':k<.48?'end under the shoe':'loose'
 T.hold(0,ea);T.hold(n,eb);J.setq(0,J.ik(0,HOMES[0],-1),true);J.setq(1,J.ik(1,HOMES[1],-1),true)
 if(kind==='old bow'){const m=OLD.length/6;for(let s=0;s<2;s++)for(let i=0;i<n;i++)for(let q=0;q<3;q++){const o=3*(s*m+Math.min(i,m-1))+q,e=3*(s*m+m-1)+q;T.X[3*(s*n+i)+q]=OLD[o]/10+(i>=m?Math.max(q===2?0:-99,(OLD[e]-OLD[e-3])/10)*(i-m+1)*(q===2?.1:1):0)}T.P.set(T.X);T.V.fill(0);return {kind,bow:true}}
 const s=rnd()<.6?1:-1,q=r(-6,10),w=r(4,30),v=r(-4,16);T.lay(0,curveOf([ea,[138,s*10,72],[126,s*15,40],[122,s*(25+w),3],[122-r(0,8),s*300,3]]));T.lay(1,curveOf([eb,[217,q,72],[232,q+6,40],[234+r(0,8),q+25,3],[234+v,q+300,3]]))
 if(kind!=='loose'){const u=Math.round(125/6);for(let i=0;i<n;i++){const d=i*6;let p=curveOf([eb,[217,q,72],[232,q+14,40],[236,q+34,4],[SHX+hw(q+46-SHY)+3,q+46,2.2],[SHX+hw(q+46-SHY)-60,q+64,2]])(d);for(let c=0;c<3;c++)T.X[3*(n+i)+c]=T.P[3*(n+i)+c]=p[c]}for(let i=9;i<n;i++){const p=T.pos(n+i);if(p[2]<8&&Math.abs(p[0]-SHX)<hw(p[1]-SHY)+2.5)T.hold(n+i,p)};return {kind,under:true}}
 return {kind}}

// ---- the whole job, from two loose ends to a tested bow
const TRIES=3,WANT=3
const makeFlow=(J,o)=>{                                          // o: rnd, say(text), ask(text), step(n), start
 const T=J.T,n=T.n,B=makeBow(J,k=>{F.now=k;if(o.mark)o.mark(k);if(NOTE[k])o.say(NOTE[k])})
 const NOTE={'gather A':'I bring the near lace over the shoe.','gather B':'Now the far lace.','lift B':'I hold the far lace up …','A over':'… lay the near lace over it …','through':'… and pull it back underneath.','miss':'Missed it. Again.'}
 const F={B,snug:o.snug??.12,pull:0,peak:0,tries:0,halves:0,bows:0,halfOk:0,drops:0,result:'',held:null,lock:false,test:0,hurt:false,now:'',sway:[0,0,0],tap:0,tied:false,give:0,tucked:[-1,-1],loop:null}
 B.mark=k=>o.mark&&o.mark(k)
 const rnd=o.rnd,W=J.wait
 // The lacing below the top holes is a rule: above 1.2 N the lace slides through the holes and the shoe closes, at 8 N it would be fully closed.
 const base=[J.EY[0].slice(),J.EY[1].slice()]
 let ph=rnd()*9;const fixed=new Map();let wasSH=0
 let good=null,tk=0;F.glitch=0
 F.tick=()=>{if(++tk%60===0){let m=0;for(const v of T.ten)if(!(v<=m))m=v;if(!(m<60)){if(good){T.load(good);F.glitch++;for(const c of J.claws)if(c.held>=0){J.release(c.i)}}}else if(tk%240===0&&m<12)good=T.save()}
  const f=Math.min(J.F[0],J.F[1]),pulling=F.tugging;if(pulling){F.pull=f;F.peak=Math.max(F.peak,f);const to=cl((f-1.2)/6.8,0,1);if(to>F.snug)F.snug+=(to-F.snug)*.012}
  else{F.pull=0;if(!F.tied&&!F.lock&&F.snug>F.floor)F.snug-=(F.snug-F.floor)*.0004}
  ph+=1/240;const q=F.tap,s=.8*(1-q);F.sway[0]=s*Math.sin(ph*.7)+q*5*Math.sin(ph*9);F.sway[1]=s*.7*Math.sin(ph*.43+2)+q*3*Math.sin(ph*6.1);F.sway[2]=q*9*Math.max(0,Math.sin(ph*9+1))+(F.liftFoot||0)
  for(let k=0;k<3;k++)SH[k]+=(F.sway[k]-SH[k])*.08
  const g=1.5*(.5-F.snug)+F.give;for(const i of [0,1])T.hold(i*n,[base[i][0]+(i?g:-g)+SH[0],base[i][1]+SH[1],base[i][2]+SH[2]])
  for(const [i,p] of fixed)T.hold(i,p.map((v,k)=>v+SH[k]))
  if(F.lock||F.lid)lockRod(J,SH,F.lock?1:F.lid);if(F.lock){J.org=LOCK.map(p=>p.map((v,k)=>v+SH[k]))}}
 F.floor=F.snug
 const knot=()=>{const h=J.claws.map(c=>c.held);if(h[0]<0||h[1]<0||(h[0]<n)===(h[1]<n))return 1;return knotOf(T,Math.min(...h),Math.max(...h))}
 const beneath=()=>{for(let i=n;i<2*n;i++){const p=T.pos(i);if(p[2]<20&&hw(p[1]-SHY)+1>Math.abs(p[0]-SHX))return true}return false}
 const homes=function*(){J.release(LC);J.release(RC);J.post=false;J.soft=3;yield* W(.15);yield* J.up(LC,90);yield* J.up(RC,90);yield* J.both(J.go(RC,HOMES[1],110),J.go(LC,HOMES[0],110))}
 const tug=function*(f,s,e){F.tugging=!F.lock;const r=yield* B.tug(f,s,e);F.tugging=false;return r}
 F.homes=homes
 /** The bow that is really there: a loop has gone through (3) and its end has not (1). Measured on the simulated laces above the lock. */
 const bowOf=()=>{if(!F.loop)return {K:1,tail:0};const [ha,hb]=F.loop,C=[SHX+SH[0],SHY+9+SH[1]],k=q=>knotOf(T,q,hb,C,J.b);let q=n-1;const K=k(ha);if(k(n-1)!==1)return {K,tail:0};while(q>ha&&k(q)===1)q--;return {K,tail:(n-1-q)*T.S,at:q}}
 F.fixedList=()=>[...fixed];F.setFixed=l=>{for(const [i,p] of l)fixed.set(i,p)};F.bowNow=bowOf
 F.isBow=()=>{const r=bowOf();F.seen=r;return r.K===3&&r.tail>=12}
 /** The person wiggles the foot, and the lock with the bow goes with it. Is the bow still there? */
 F.lowest=()=>{let z=99;for(const [k,b] of J.b.entries())for(let i=b;i<n;i++)z=Math.min(z,T.pos(k*n+i)[2]-T.R);return F.low=z}
 F.testKnot=function*(){o.say('Please wiggle your foot. I keep my claws away.');F.tap=0;for(let k=0;k<4.2*240;k++){F.tap=Math.min(1,k/120)*Math.min(1,(4.2*240-k)/120);yield}F.tap=0;yield* W(.4);return F.isBow()}
 /** The open clip on the tongue lies under the crossing. A claw presses it shut: from then on both laces are held there. */
 F.close=function*(){if(held(LC)>=0){J.release(LC);yield* W(.1)}yield* J.up(LC,110);J.soft=3
  yield* J.path(LC,[[182,44,120],[182,14,114],[178,2,102]],110)
  if(held(RC)>=0){const p=J.claws[RC].p,d=[SHX-p[0],SHY+9-p[1],100-p[2]],l=Math.hypot(...d);J.soft=4;yield* J.go(RC,p.map((v,k)=>v+d[k]/l*QP.eas),110)}
  // both laces are gripped just outside the crossing
  const g=[0,1].map(k=>{let last=4;for(let i=3;i<17;i++){const p=T.pos(k*n+i);for(let j=2;j<20;j++){const q=T.pos((1-k)*n+j);if(Math.hypot(p[0]-q[0],p[1]-q[1],p[2]-q[2])<6.5)last=Math.max(last,i)}}return last+1}),from=[],w=[]
  for(const k of [0,1])for(let i=1;i<=g[k];i++){w.push(k*n+i);from.push(T.pos(k*n+i).map((v,c)=>v-SH[c]))}
  const base_=[0,1].map(k=>T.pos(k*n+g[k]).map((v,c)=>v-SH[c]))
  for(const r of [J.claws[LC].tip,J.claws[LC].body])r.off=true;for(let s=1;s<=100;s++){const u=s/100;F.lid=u;w.forEach((i,m)=>{const k=i<n?0:1,q=(i%n)/g[k];fixed.set(i,from[m].map((v,c)=>{let t=v+(LOCK[k][c]-base_[k][c])*q;return v+(t-v)*u}))});yield}
  J.b=g.slice();J.org=LOCK.map(p=>p.slice());F.lock=true;F.floor=F.snug;o.say('Click. The lace lock is closed. The shoe cannot loosen now.');yield* W(.4)
  yield* J.path(LC,[[182,40,120],HOMES[0]],110);for(const r of [J.claws[LC].tip,J.claws[LC].body])r.off=false
  if(held(RC)>=0){J.soft=2;yield* J.path(RC,[HOMES[1],[166,-44,126],[178,4,118]],110);yield* J.down(RC,topOf(180,18,4),80);J.release(RC);yield* W(.15);yield* J.path(RC,[[176,-6,118],[164,-46,126]],110)}yield* homes()}
 /** Pushes a lace end into the slit of the lock. */
 F.tuck=function*(k){for(let q=0;q<2;q++){J.soft=2;J.post=false;if(!(yield* B.bring(k,F.tuckAt||160,LC,20))){yield* homes();continue}yield* J.up(LC,90);const s=SLOT[k];yield* J.go(LC,[s[0]+6,s[1]+14,122],90);yield* J.go(LC,[s[0],s[1],s[2]+7],70);const h=held(LC);if(h<0){yield* homes();continue}
   const p0=T.pos(h).map((v,c)=>v-SH[c]);J.release(LC);for(let s_=1;s_<=30;s_++){fixed.set(h,p0.map((v,c)=>v+(s[c]-v)*s_/30));yield}F.tucked[k]=h;yield* homes();return true}
  return false}
 const held=i=>J.claws[i].held
 F.run=function*(){
  o.step(1)
  if(o.start.under){o.say('One lace end is under your shoe. I pull very gently.');const g=yield* B.fetch(LC,1,100);if(g>=0){J.soft=1.4;yield* J.up(LC,70);yield* J.go(LC,[205,70,122],70)}yield* W(.4)
   o.say('It is stuck. Please lift your foot a little.');yield* W(.8);for(let k=0;k<160;k++){F.liftFoot=26*Math.min(1,k/90);if(k===40)for(const i of [...T.pins.keys()])if(i%n>5&&i!==held(0)&&i!==held(1))T.free(i);yield}
   o.start.under=false;F.freed=true;if(held(LC)>=0){J.soft=3;yield* J.go(LC,[214,92,146],80)}yield* W(.5);for(let q=0;q<3&&beneath();q++){if(held(LC)>=0){J.release(LC);yield* W(.2)}const g=yield* B.fetch(LC,1,110-q*20);if(g<0)break;J.soft=3;yield* J.up(LC,80);yield* J.go(LC,[214,92,146],80);yield* W(.4)}if(o.mark)o.mark('freed');o.say('Thank you. It is free.');for(let k=0;k<160;k++){F.liftFoot=26*Math.max(0,1-k/110);yield}F.liftFoot=0;yield* W(.3);if(held(LC)>=0){yield* J.go(LC,[194,58,122],80);yield* J.down(LC,topOf(194,58,4),80)}yield* homes()}
  if(o.start.bow){o.say('An old, loose bow. I pull its loop open by the end.');yield* B.fetch(RC,0,n*6-18);J.soft=5;yield* J.up(RC,80);yield* J.path(RC,[HOMES[1],[140,-105,157],[124,-126,153]],80);yield* W(.2);yield* homes()}
  o.step(2)
  yield* F.tie();return F.result}
 F.tie=function*(){
  // 1. half knot, pull, ask
  for(let q=0;q<4&&!F.lock;q++){F.halves++;o.step(2);o.say(q?'I cross the laces once more.':'I cross the laces: a half knot.');const r=yield* B.first()
   if(!r){F.drops++;F.log=(F.log||'')+' {'+B.why+'}';o.say('Oh. '+(B.why[0].toUpperCase()+B.why.slice(1))+'.');yield* homes();continue}
   o.say('Both claws pull, against each other. The shoe closes.');yield* tug(3.4,3);const half=knot()===3;if(half)F.halfOk++;if(held(0)<0||held(1)<0||F.snug<.2){F.drops++;F.log=(F.log||'')+' {slip '+F.snug.toFixed(2)+'}';o.say('A lace slipped out of my claw.');yield* homes();continue}
   if(!F.asked){F.asked=true;o.ask('Tight enough?');yield* W(1.1);const a_=rnd();if(a_<.3){o.reply('A little more, please.');yield* W(.6);yield* tug(4.6,2.5);o.reply('That is fine.')}else if(a_<.42){o.reply('Ouch, that is enough!');F.hurt=true;yield* B.ease(20)}else o.reply('Yes, that is fine.');yield* W(.7)}
   if(!half&&q<2){F.drops++;F.log=(F.log||'')+' {cross}';o.say('The laces only cross. I want a half knot under the lock.');yield* homes();continue}
   F.base=half?3:knot();F.floor=F.snug*.55;o.step(3);o.say('Now I press the lace lock shut, right on the crossing.');yield* F.close()}
  if(!F.lock){F.tries=0;F.result='help';return}
  if(o.mark)o.mark('locked')
  yield* F.tieBow()}
 F.tieBow=function*(){
  // 2. the bow above the lock
  for(F.tries=1;F.tries<=TRIES;F.tries++){o.step(4);o.say(F.tries===1?'The lock holds the shoe. Now a loop for the bow.':'I try the bow again. Try '+F.tries+' of '+TRIES+'.')
   F.bows++;F.loop=null;const r=yield* B.loop()
   if(!r){F.drops++;F.log=(F.log||'')+' ['+B.why+']';o.say('Oh. '+(B.why[0].toUpperCase()+B.why.slice(1))+'.');yield* homes();continue}
   o.say('The loop is through. I pull it tight.');yield* tug(WANT,3,[[214,88,118],QP.r2]);const h=J.claws.map(c=>c.held);if(h[0]<n||h[1]<0||h[1]>=n){F.drops++;F.log=(F.log||'')+' [slipped]';o.say('It slipped out of my claw.');yield* homes();continue}
   F.loop=[h[1],h[0]];const ok=F.isBow();F.log=(F.log||'')+' K'+F.seen.K+'/'+F.seen.tail;yield* homes()
   if(!ok){F.drops++;o.say('That is not a bow. The loop did not go through properly.');continue}
   if(!F.isBow()){F.drops++;F.log+=' [fell open]';o.say('It came open again.');continue}
   o.step(5);o.say('A bow with one loop. The long end goes into the slit of the lock.');yield* F.tuck(1);if(o.mark)o.mark('tucked');F.tied=true;
   if(yield* F.testKnot()){F.result='bow';F.held=true;F.lowest();return}
   F.log+=' [lost K'+F.seen.K+'/'+F.seen.tail+']';F.held=false;F.drops++;o.say('It came open again.');if(F.tucked[1]>=0){fixed.delete(F.tucked[1]);T.free(F.tucked[1]);F.tucked[1]=-1}}
  F.tries=TRIES;o.step(5);o.say('No bow this time. I push both ends into the slit of the lock.');yield* F.tuck(0);yield* F.tuck(1);yield* W(.4);F.lowest();F.result='lock'}
 return F}
// ---- the place: job frame = room frame. The robot ends up lying at the origin, looking along x; the shoe stands across in front of it, toes to +y
const {view,scene,bot,app,TICK,mix}=P3,live=!!gl,add3=P3.add,sub3=P3.sub
const put=live?P3.put:(g,o={})=>({model:P3.ONE,visible:true,...o,paint(){}}),fresh_=live?P3.refresh:()=>{}
const rnd=Math.random,ND=45
const state={run:false,what:'Waiting',lying:false,arms:0,fold:1,tally:{runs:0,bow:0,first:0,lock:0,help:0},done:false,said:'',you:''}
const say=t=>{state.said=t;const e=live&&$('#task');if(e)e.textContent=t}
const STEPS=['Walk up and lie down on its shell','Free the laces, open an old bow','Cross them, pull, ask “tight enough?”','Press the lace lock shut','Pull a loop through: the bow','Push the long end in, wiggle test']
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
const upper=()=>sweep(US.filter(u=>u<100).map(u=>{const w=hw(u),r=[];for(let k=0;k<=30;k++){const a=-Math.cos(k/30*Math.PI),v=a*w,top=ridge(u);r.push([SHX+v,SHY+u,SOLE-3+(Math.max(SOLE,top)-SOLE+3)*Math.pow(Math.max(0,1-Math.pow(Math.abs(a),2.4)),.6)])}return r}))
/** The upper with the hole for the foot cut out, under the collar. */
const open_=g=>{const o=k=>{const [x,y,z]=[0,1,2].map(q=>g.p[3*k+q]);if(COLLAR.inside(x,y,2)&&z>50)return true;const a=Math.atan2(y+100,x-SHX);return Math.sin(a)<.1&&z>COLLAR.wall(a,.05)[2]+3},i=[];for(let k=0;k<g.i.length;k+=3)if(!(o(g.i[k])&&o(g.i[k+1])&&o(g.i[k+2])))i.push(g.i[k],g.i[k+1],g.i[k+2]);return {...g,i}}
const sole=()=>{const side=(z0,z1,e)=>US.map(u=>{const w=hw(u)+e;return [[SHX-w,SHY+u*(1+e/140),z0],[SHX-w,SHY+u*(1+e/140),z1],[SHX+w,SHY+u*(1+e/140),z1],[SHX+w,SHY+u*(1+e/140),z0]]})
 const a=side(1,SOLE,1.5);const p=[],i=[];for(const r of a)for(const q of r)p.push(...q);for(let k=0;k<a.length-1;k++)for(const [b,c] of [[0,1],[1,2],[2,3],[3,0]]){const x=4*k+b,y=4*k+c;i.push(x,y,x+4,y,y+4,x+4)}return {p,i}}
const onTop=(x,y,h=1)=>[x,y,surf(x,y)+h]
const SHAFT=[0,-80]
/** Stitches along a line that lies on the shoe. */
const stitch=(pts,step=3.4,r=.42,h=.5)=>{const c=[0],o=[];for(let k=1;k<pts.length;k++)c.push(c[k-1]+Math.hypot(pts[k][0]-pts[k-1][0],pts[k][1]-pts[k-1][1]));const at_=d=>{let k=1;while(k<c.length-1&&c[k]<d)k++;const t=(d-c[k-1])/(c[k]-c[k-1]||1),x=pts[k-1][0]+(pts[k][0]-pts[k-1][0])*t,y=pts[k-1][1]+(pts[k][1]-pts[k-1][1])*t;return onTop(x,y,h)};for(let d=0;d<c.at(-1)-step;d+=step)o.push(P3.tube([at_(d+step*.14),at_(d+step*.74)],r,4));return P3.merge(o)}
const nose=u=>Math.sqrt(Math.max(0,1-Math.pow(Math.max(0,(u-Ln/2+44)/44),2.6)))
/** The shape of the collar round the opening: t is the angle round it (0 at the outer ankle, -90 degrees at the heel). wall: from the side of the shoe (f=0) up to the seam (f=1), pad: round the stuffed rim, in: the lining. */
const COLLAR=(()=>{
 const C=[SHX,-100],R=5,rim=t=>{const c=Math.cos(t),s=Math.sin(t),b=s<0?37:42;return 30*b/Math.hypot(b*c,30*s)},zc=t=>{const s=Math.sin(t);return 81+10*Math.pow(Math.max(0,-s),1.6)+Math.max(0,s)**2},P=(t,r,z)=>[C[0]+Math.cos(t)*r,C[1]+Math.sin(t)*r,z]
 const foot=t=>{const s=Math.sin(t),z=43+16*Math.max(0,-s)**3+34*cl((s-.2)/.7,0,1)**2;let r=8;while(r<51&&surf(C[0]+Math.cos(t)*r,C[1]+Math.sin(t)*r)>z)r+=.1;return [r,r>=51?surf(C[0]+Math.cos(t)*r,C[1]+Math.sin(t)*r):z]}
 const pad=(t,d)=>P(t,rim(t)+Math.cos(d*Math.PI/180)*R,zc(t)+Math.sin(d*Math.PI/180)*R)
 const side=(t,z,o=0)=>{let r=8;while(r<53&&surf(C[0]+Math.cos(t)*r,C[1]+Math.sin(t)*r)>z)r+=.1;return P(t,r+o,z)}
 return {rim,pad,side,wall(t,f,o=0){const [r,z]=foot(t),e=rim(t)+R*.6-.9,h=zc(t)-R*.9;return P(t,r+.9+(e-r-.9)*f+Math.sin(f*Math.PI)*1.1+o,z+(h-z)*f)},in:(t,k,h)=>P(t,rim(t)*k,zc(t)+h),inside:(x,y,m)=>{const d=Math.hypot(x-C[0],y-C[1]);return d<rim(Math.atan2(y-C[1],x-C[0]))-m}}
})()
function shoe(){
 const S=look.shoe=[],a=(g,o)=>{const q=put(g,o);S.push(q);return q},line=(v0,v1,u0,u1,n=16)=>Array.from({length:n+1},(_,k)=>[SHX+v0+(v1-v0)*k/n,SHY+u0+(u1-u0)*k/n])
 const TEAL='#2f6670',DARK='#234c54',TAN='#a8683c',CREAM='#efe8d8',THREAD='#e9ddc2'
 look.upper=a(open_(upper()),{color:TEAL,mat:'denim',scale:.55})
 // midsole: a rounded band with a groove and a coloured line, a ribbed toe bumper, and a dark tread underneath
 const band=(prof)=>sweep(US.map(u=>[u,hw(u)]).concat(US.slice().reverse().map(u=>[u,-hw(u)])).concat([[US[0],hw(US[0])]]).map(([u,w])=>prof.map(([e,q])=>[SHX+w+Math.sign(w||1)*e,SHY+u*(1+e/140),q])))
 a(band([[-1,3.2],[1.4,3.6],[2.5,6],[2.7,11],[1.9,12.2],[1.9,13.2],[2.7,14.4],[2.5,22],[1.5,25.2],[-1.2,26.4]]),{color:CREAM,mat:'rubber',rough:.6})
 a(band([[-2,.2],[1.6,.2],[1.9,2],[1.3,3.8],[-2,3.8]]),{color:'#5b4a3c',mat:'rubber'})
 {const l=[],lugs=[];for(const s of [-1,1]){const q=[];for(let k=3;k<US.length-3;k++)q.push([SHX+s*(hw(US[k])+2.6),SHY+US[k],18.6]);l.push(P3.tube(q,.9,5));for(let u=-Ln/2+14;u<Ln/2-12;u+=9){const w=hw(u)+1.9;lugs.push(P3.box([SHX+s*w-.9,SHY+u-2.6,0],[SHX+s*w+.9,SHY+u+2.6,3.1]))}}a(P3.merge(l),{color:'#c96a3c',mat:'rubber'});a(P3.merge(lugs),{color:'#4b3d32',mat:'rubber'})}
 {const l=[];for(let k=-13;k<=13;k++){const t=k/13*1.12,u=Ln/2-34+34*Math.cos(t),v=hw(Math.min(u,Ln/2*.995))*Math.sign(k||1);l.push(P3.tube([[SHX+v+Math.sign(k)*2.8,SHY+u,7],[SHX+v+Math.sign(k)*2.8,SHY+u,20]],.8,5))}a(P3.merge(l),{color:'#ddd3bd',mat:'rubber'})}
 const strip=(v0,v1,u0,u1,h,n=18,m=6)=>sweep(Array.from({length:n+1},(_,k)=>{const u=u0+(u1-u0)*k/n;return Array.from({length:m+1},(_,j)=>onTop(SHX+v0+(v1-v0)*j/m,SHY+u,h))}))
 // the tongue: padded, with a bound edge and a small blank label
 a(strip(-12,12,-46,64,1.1),{color:'#9fc0bd',mat:'cloth',scale:.5});a(P3.merge([-1,1].map(s=>P3.tube(Array.from({length:19},(_,k)=>onTop(SHX+s*11,SHY-46+k*6,1.3)),1,5))),{color:'#6f9a98',mat:'cotton'})
 // the leather bands that carry the holes, with two rows of stitches
 look.flaps=[-1,1].flatMap(s=>{const l=[strip(s*12.6,s*24.5,-50,60,1.7,22,4),P3.tube(Array.from({length:19},(_,k)=>onTop(SHX+s*12.6,SHY-50+k*6.1,1.3)),1.1,6)],q=s<0?0:1;const m=a(P3.merge(l),{color:TAN,mat:'leather',scale:.4});m.side=q;const t=a(P3.merge([stitch(line(s*14.4,s*14.4,-49,59),3.4,.42,2.1),stitch(line(s*22.9,s*22.9,-49,59),3.4,.42,2.1)]),{color:THREAD,mat:'cotton'});t.side=q;return [m,t]})
 // rubber toe cap with a bead where it meets the canvas
 a(sweep(US.concat([112,118,124,129,133,136,138.5,140.5,141.8,142.4]).sort((a,b)=>a-b).filter(u=>u>84).map(u=>{const w=hw(Math.min(u,Ln/2*.9995))+.9,top=ridge(u)+1.3,r=[];for(let k=0;k<=30;k++){const q=-Math.cos(k/30*Math.PI);r.push([SHX+q*w,SHY+u+(u>140?.8:0),SOLE-3+(top-SOLE+3)*nose(u)*Math.pow(Math.max(0,1-Math.pow(Math.abs(q),2.4)),.6)])}return r})),{color:CREAM,mat:'rubber',rough:.45})
 const across=(u,k=.93,n=30)=>Array.from({length:n+1},(_,j)=>[SHX-Math.cos(j/n*Math.PI)*hw(u)*k,SHY+u])
 a(P3.merge([P3.tube(across(86).map(q=>onTop(q[0],q[1],1.2)),1.3,6)]),{color:'#e2d9c4',mat:'rubber',rough:.5})
 // seams: the quarter panels, the heel patch
 {const l=[stitch(across(79)),stitch(across(76))];for(const s of [-1,1]){const c=(u0,u1,v0,v1)=>Array.from({length:21},(_,k)=>{const t=k/20;return [SHX+s*(v0+(v1-v0)*Math.pow(t,.7)),SHY+u0+(u1-u0)*t]});l.push(stitch(c(62,22,25,41)),stitch(c(65,25,26.5,43)))}a(P3.merge(l),{color:THREAD,mat:'cotton'})}
 {const T0=-Math.PI/2,w=1.02,row=f=>Array.from({length:37},(_,k)=>{const t=T0+(k/18-1)*w,b=COLLAR.wall(t,.05)[2];return COLLAR.side(t,SOLE-1+(b-SOLE+1)*f,1)}),e=[];for(const s of [-1,1])for(let k=0;k<7;k++){const q=f=>{const t=T0+s*(w-.05);return COLLAR.side(t,SOLE+2+(COLLAR.wall(t,.05)[2]-SOLE-4)*f,1.5)};e.push(P3.tube([q((k+.15)/7),q((k+.7)/7)],.42,4))}
  a(sweep([0,.2,.4,.6,.8,1].map(row)),{color:TAN,mat:'leather',scale:.4});a(P3.merge(e),{color:THREAD,mat:'cotton'})}
 // the padded collar: the canvas goes on upwards from the side of the shoe into a stuffed rim, high at the heel and lower at the ankle; lining, seams, a tongue against the shin, a pull tab
 {const N=72,at_=k=>k/N*2*Math.PI,skin_=(rows,o)=>a(sweep(rows),o),ring_=f=>Array.from({length:N+1},(_,k)=>f(at_(k%N)))
  skin_([.0,.12,.25,.4,.55,.7,.85,.95].map(f=>ring_(t=>COLLAR.wall(t,f))).concat([-52,-30,-8,14,36,58,80].map(d=>ring_(t=>COLLAR.pad(t,d)))),{color:TEAL,mat:'denim',scale:.55})
  skin_([80,102,124,146,168,190].map(d=>ring_(t=>COLLAR.pad(t,d))).concat([[.80,-16],[.74,-32],[.5,-44],[.01,-45]].map(([k,h])=>ring_(t=>COLLAR.in(t,k,h)))),{color:DARK,mat:'velvet'})
  const dash=(f,n)=>{const l=[];for(let k=0;k<n;k++){const u=(k+.15)/n*2*Math.PI,v=(k+.75)/n*2*Math.PI;if(Math.sin(u)>.62)continue;l.push(P3.tube([COLLAR.wall(u,f,.5),COLLAR.wall(v,f,.5)],.42,4))}return l}
  a(P3.merge([...dash(.1,62),...dash(.17,62),...dash(.86,62)]),{color:THREAD,mat:'cotton'})
  const mid=[[-44,surf(SHX,-44)+.6,12.4,1.4],[-51,91.6,12.6,1.8],[-57,93.6,13.2,2.2],[-62,97.6,14,2.5],[-66,102.6,14.4,2.5],[-68.6,106.4,13.4,2.2],[-69.6,108,11,1.4],[-70,108.6,7,.5]],rows=mid.map(([y,z_,w,h],k)=>{const q=mid[Math.min(k+1,mid.length-1)],r=mid[Math.max(k-1,0)],dy=q[0]-r[0],dz=q[1]-r[1],l=Math.hypot(dy,dz),ny=dz/l,nz=-dy/l;return Array.from({length:25},(_,j)=>{const g=j/24*2*Math.PI,c=Math.cos(g),s=Math.sin(g);return [SHX+w*Math.sign(c)*Math.pow(Math.abs(c),.7),y+ny*h*s,z_+nz*h*s]})});a(sweep(rows),{color:'#9fc0bd',mat:'cloth',scale:.5})
  const b=COLLAR.wall(-Math.PI/2,.35,1.1),c=COLLAR.wall(-Math.PI/2,.9,1.3),o=COLLAR.pad(-Math.PI/2,0),r=COLLAR.pad(-Math.PI/2,96),pull=[b,c,[SHX,o[1]-1.2,o[2]+3],[SHX,o[1]-1.6,o[2]+11],[SHX,o[1]+.4,o[2]+15.5],[SHX,o[1]+3,o[2]+14],[SHX,(o[1]+r[1])/2+1,o[2]+9],[SHX,r[1],r[2]+.6]],l=[.3,.42,.54,.66,.78,.9].map(f=>[-5.5,-2.7,0,2.7,5.5].map(x=>{const q=COLLAR.wall(-Math.PI/2+x/42,f,1.4+f*.6);return [SHX+x,q[1],q[2]]})).concat(pull.slice(2).map(q=>[-5.5,-2.7,0,2.7,5.5].map(x=>[q[0]+x,q[1]+Math.abs(x)*.12,q[2]])))
  a(sweep(l),{color:TAN,mat:'leather',scale:.4});a(sweep(l.map((q,k)=>{const e=l[Math.min(k+1,l.length-1)][2],s=l[Math.max(k-1,0)][2],dy=e[1]-s[1],dz=e[2]-s[2],m=Math.hypot(dy,dz);return q.slice().reverse().map(v=>[v[0],v[1]+dz/m*.9,v[2]-dy/m*.9])})),{color:shade_(TAN,-.2),mat:'leather'})
  a(P3.merge([-4.2,4.2].map(x=>P3.tube([0,.25,.5,.75,1].map(f=>{const g=.33+f*.5,q=COLLAR.wall(-Math.PI/2+x/42,g,1.7+g*.6);return [SHX+x,q[1],q[2]]}),.4,4))),{color:THREAD,mat:'cotton'})}
 // eyelets: metal rings with a dark hole, and the lacing below the top holes
 look.eyes=[-1,1].flatMap(s=>{const at_=[-6,-22,-38,-54].map((d,k)=>{const x=SHX+s*(17-k*.6),y=SHY+7-d-6-1;return onTop(x,y,2.1)}),ax=[s*.25,.1,1],m=a(P3.merge(at_.map(c=>P3.ring(c,3.5,1.15,ax,20))),{color:'#d8d3c6',mat:'steel'}),h=a(P3.merge(at_.map(c=>P3.cylinder([c[0],c[1],c[2]-1],[c[0]+s*.1,c[1],c[2]+.2],3,14))),{color:'#1d2326',mat:'cloth'});m.side=h.side=s<0?0:1;return [m,h]})
 look.rungs=[0,1].map(k=>a(rung(k,.2),{color:k?LACE[1]:LACE[0],dynamic:true,mat:'cotton'}))
 // the lace lock: a flat clip on the tongue. Open, its lid lies back towards the shin; shut, both laces come out through its top
 const lx=[SHX-19,SHX+19],hy=SHY+3;a(P3.roundBox([lx[0],hy,89.5],[lx[1],hy+21,91.6],1),{color:'#23272b',mat:'plastic'});a(P3.cylinder([lx[0],hy,91.6],[lx[1],hy,91.6],2),{color:'#94a09b',mat:'steel'})
 look.lid=[put(P3.roundBox([lx[0],.5,.2],[lx[1],20,4.4],1.8),{color:'#94c04a',mat:'plastic'}),put(P3.merge([...LOCK.map(q=>P3.ring([q[0],q[1]-hy,4.4],3.2,1.1,[0,0,1],14)),P3.roundBox([SLOT[0][0]-6,SLOT[0][1]-hy+.5,4],[SLOT[1][0]+6,SLOT[1][1]-hy+2.2,5.6],.7)]),{color:'#23272b',mat:'rubber'})]
 look.shoeOnly=S.length;sock(SHX,S)
}
const shade_=(c,k)=>typeof DECOR==='undefined'?c:DECOR.shade(c,k)
/** A ribbed knitted sock on a shin, with two coloured stripes; bare:true adds the foot. Goes along with the shoe when it is given a list. */
function sock(x,list,bare){
 const L=t=>LEG.a.map((v,k)=>k?v+(LEG.b[k]-v)*t:x),a=(g,o)=>{const q=put(g,o);if(list)list.push(q);return q},ax=P3.norm(sub3(LEG.b,LEG.a)),ay=[0,ax[2],-ax[1]],col='#e7dcc6'
 const rows=(bare?[[-.03,28],[.02,33],[.08,33.6]]:[[.0,22],[.03,23],[.06,25.5],[.085,27.6],[.115,29.6]]).concat([.15,.2,.27,.34,.41,.48,.545].map((t,k)=>[t,bare?33.6+k*.25:Math.min(31.4+k*1.1,33.6+k*.25)])),ribs=n=>(q=>{const P=[],I=[],m=n*6;for(const [t,r] of q){const c=L(t);for(let j=0;j<=m;j++){const w=j/m*2*Math.PI,s=r+.55*(bare?1:cl((t-.095)/.04,0,1))*Math.cos(w*n);P.push(c[0]+Math.cos(w)*s,c[1]+ay[1]*Math.sin(w)*s,c[2]+ay[2]*Math.sin(w)*s)}}for(let k=0;k<q.length-1;k++)for(let j=0;j<m;j++){const u=k*(m+1)+j,v=u+m+1;I.push(u,u+1,v,u+1,v+1,v)}return {p:P,i:I,n:P3.normals(P,I)}})
 a(ribs(30)(rows),{color:col,mat:'cotton'});a(ribs(30)([[.44,35.4],[.45,36.2],[.545,36.4],[.55,35.4]]),{color:col,mat:'cotton'})
 a(P3.merge([.39,.42].map(t=>ribs(30)([[t-.009,34.6],[t-.006,35.3],[t+.006,35.3],[t+.009,34.6]]))),{color:'#c96a3c',mat:'cotton'})
 // the turned-up hem of the trouser leg
 const H=(t0,t1,r)=>{const m=40,P=[],I=[],q=[[t0,r-4],[t0-.004,r-1.5],[t0,r],[t0+.02,r+.8],[t1-.02,r+1],[t1,r],[t1+.004,r-2],[t1,r-5]];for(const [t,s] of q){const c=L(t);for(let j=0;j<=m;j++){const w=j/m*2*Math.PI,e=s+.9*Math.sin(w*5+t*30);P.push(c[0]+Math.cos(w)*e,c[1]+ay[1]*Math.sin(w)*e,c[2]+ay[2]*Math.sin(w)*e)}}for(let k=0;k<q.length-1;k++)for(let j=0;j<m;j++){const u=k*(m+1)+j,v=u+m+1;I.push(u,u+1,v,u+1,v+1,v)}return {p:P,i:I,n:P3.normals(P,I)}}
 put(H(.475,.60,51),{color:'#5d6f8a',mat:'denim'})
 {const c=L(.592),q=[],n=64;for(let j=0;j<n;j++){const p_=f=>{const w=(j+f)/n*2*Math.PI,e=52.6+.9*Math.sin(w*5+18);return [c[0]+Math.cos(w)*e,c[1]+ay[1]*Math.sin(w)*e,c[2]+ay[2]*Math.sin(w)*e]};q.push(P3.tube([p_(.1),p_(.7)],.5,4))}put(P3.merge(q),{color:'#d9a35a',mat:'cotton'})}
 if(bare)a(P3.merge([P3.cushion([x,-30,33],[36,90,31],.9,.85),P3.cushion([x,-86,42],[33.5,42,42],1,1)]),{color:col,mat:'cotton'})
}
const LACE=['#e8743b','#f6e7bb']
/** The criss-cross below the top holes: every row a little tighter when the shoe closes. */
function rung(k,snug,give=0){const g=1.5*(.5-snug)+give,l=[],s=k?1:-1,row=j=>SHY+7+j*16;for(let j=0;j<3;j++){const d=j%2?-s:s,x0=SHX+d*(17+g-j*.6),x1=SHX-d*(17+g-j*.6-.6),q=[];for(let m=0;m<=8;m++){const t=m/8,x=x0+(x1-x0)*t,y=row(j)+(row(j+1)-row(j))*t;q.push([x,y,surf(x,y)+2.2+(d>0?1.6:0)+Math.sin(t*Math.PI)*(1+3*(1-snug))])}l.push(P3.tube(q,2,7))}return P3.merge(l)}
const laceMesh=k=>{const T=J.T,b=k*T.n,p=[];for(let i=0;i<T.n-1;i++){const a=T.pos(b+Math.max(0,i-1)),c=T.pos(b+i),d=T.pos(b+i+1),e=T.pos(b+Math.min(T.n-1,i+2));for(let m=0;m<2;m++){const t=m/2;p.push([0,1,2].map(q=>.5*(2*c[q]+(d[q]-a[q])*t+(2*a[q]-5*c[q]+4*d[q]-e[q])*t*t+(3*c[q]-a[q]-3*d[q]+e[q])*t*t*t)))}}p.push(T.pos(b+T.n-1));return P3.tube(p,2.1,7)}
const tagMesh=k=>{const T=J.T,b=k*T.n+T.n-1,a=T.pos(b),c=T.pos(b-1),d=P3.norm(sub3(a,c));return P3.tube([add3(a,P3.mulS(d,-4)),add3(a,P3.mulS(d,9))],1.7,7)}
let person
/** The hallway: a bench under a row of hooks, the front door, a chest of drawers. The robot comes from the free floor on the left. */
function hall(cx,seat){
 const Q=DECOR,{shade,wood}=Q,W=-1010,put_=(mat,...g)=>put(P3.merge(g.flat()),mat),back=e=>e[1]<W
 Q.tiles({x0:-1650,y0:W,x1:1750,y1:1500,w:210,pattern:'checker',color:'#e6dfcf',b:'#a9b4ab',grout:'#c9c0b0',gap:4,vary:.03})
 const dx=-800;Q.wall({from:[-1650,W],to:[1750,W],color:'#d9cdb6',panel:1080,panelColor:'#8ea398',h:2500,openings:[{a:dx+1650-430,b:dx+1650+430,z0:0,z1:2050}]})
 Q.wall({from:[-1650,1500],to:[-1650,W],color:'#d9cdb6',panel:1080,panelColor:'#8ea398'});Q.wall({from:[1750,W],to:[1750,1500],color:'#d9cdb6',panel:1080,panelColor:'#8ea398'})
 Q.door({at:[dx,W,0],turn:180,w:820,color:'#b4573a',glazed:true,hide:back});Q.rug({x0:dx-380,y0:W+70,x1:dx+380,y1:W+500,t:5,style:'border',c:['#6e5a44','#3d3228','#c9a77a','#3d3228'],fringe:false})
 // the bench: a board on turned legs, a rail below with shoes, a cushion with a sewn edge
 const x0=cx-560,x1=cx+640,y0=-960,y1=-560,w='#a8744a',gx=[.002,.04,.04],gy=[.04,.002,.04],gz=[.04,.04,.002],oak=g=>({color:w,mat:'oak',grain:g})
 put_(oak(gx),P3.roundBox([x0,y0,seat-52],[x1,y1,seat-22],7),P3.roundBox([x0+50,y0+20,seat-112],[x1-50,y0+44,seat-50],4),P3.roundBox([x0+50,y1-44,seat-112],[x1-50,y1-20,seat-50],4))
 put_({...oak(gz),color:shade(w,-.08)},...[x0+46,x1-46].flatMap(x=>[y0+40,y1-40].map(y=>Q.taper(x,y,0,seat-50,17,26))))
 put_(oak(gx),...[0,1,2,3,4].map(k=>P3.roundBox([x0+40,y0+50+k*58,112],[x1-40,y0+90+k*58,126],3)));put_({...oak(gy),color:shade(w,-.08)},...[x0+46,x1-46].map(x=>P3.roundBox([x-14,y0+44,88],[x+14,y1-44,112],4)))
 const pad=puffBench(Q,x0+16,x1-16,y0+14,y1+4,seat);put_({color:'#c9b48f',mat:'linen'},pad[0]);put_({color:'#8f7a58',mat:'cotton'},...pad[1])
 // under the bench: the other shoe, a pair of boots, a basket
 {const T=mul(mul(move(cx+330,-700,128),turnZ(176)),move(-SHX,-SHY,0)),n=look.shoeOnly;for(let k=0;k<n;k++){const o=look.shoe[k];const q={...o,model:T};scene.objects.push(q);spare.push([q,o])}}
 for(const s of [0,1])Q.piece({at:[cx-420+s*118,-770,127],turn:172+s*9},to=>{const L={color:'#6b4326',mat:'leather'},D={color:'#2f2620',mat:'rubber'},pt=(z,a,b,y)=>Array.from({length:26},(_,j)=>{const t=j/25*2*Math.PI;return [a*Math.cos(t),y+b*Math.sin(t),z]});to(L,sweep([pt(14,40,118,-48),pt(40,42,116,-46),pt(66,40,98,-34),pt(92,38,66,-6),pt(120,38,50,8),pt(190,42,48,12),pt(214,43,49,12),pt(214,39,45,12),pt(150,37,43,10)].map(r=>r.slice().reverse())));to(D,sweep([pt(0,43,124,-49),pt(3,45,126,-49),pt(15,45,126,-49),pt(17,40,118,-48)].map(r=>r.slice().reverse())));to({color:'#e2b45a',mat:'cotton'},P3.ring([0,-6,92],1,.1));to({color:'#8a5a36',mat:'leather'},P3.tube(pt(212,43,49,12),2.6,6,true))})
 Q.basket({at:[cx+30,-790,127],r:128,h:190,fill:'#c96a4a',handles:false})
 // hooks with a coat, a scarf, a hat and a bag; a shelf with baskets above
 const hz=1500,hx=[cx-470,cx-300,cx+320,cx+490,cx+640];Q.piece({at:[0,W,0],hide:back},to=>{to({...oak(gx)},P3.roundBox([cx-560,0,hz-45],[cx+760,22,hz+45],5),P3.roundBox([cx-560,0,hz+190],[cx+760,210,hz+214],5));to({...oak(gy)},...[cx-480,cx+80,cx+680].map(x=>P3.roundBox([x-11,0,hz+110],[x+11,190,hz+192],5)))
  to(Q.M.brass,...hx.concat([cx-60,cx+130]).flatMap(x=>[P3.tube([[x,22,hz+14],[x,62,hz+18],[x,78,hz+44]],5.5,8),P3.cushion([x,80,hz+50],[10,10,10],1,1,8),P3.tube([[x,22,hz-10],[x,46,hz-26],[x,62,hz-14]],4.6,8),P3.cylinder([x,21,hz],[x,27,hz],17,18)]))})
 coat(Q,hx[0]+30,W+82,hz+28,'#3f5a63',560);coat(Q,hx[3]+20,W+82,hz+28,'#b98a4e',620);
 Q.piece({at:[hx[2]-20,W+66,hz+30]},to=>{for(const [c,k] of [['#c9583f',0],['#c9583f',1]])to({color:c,mat:'knit'},Q.sheet(8,26,(u,v)=>[(u-.5)*86+k*46-20+Math.sin(v*5+k)*6,14+k*16+Math.sin(u*9+v*3)*7,-v*(k?560:690)+(u-.5)*(u-.5)*-30]),Q.sheet(8,26,(u,v)=>[(.5-u)*86+k*46-20+Math.sin(v*5+k)*6,9+k*16+Math.sin((1-u)*9+v*3)*7,-v*(k?560:690)+(u-.5)*(u-.5)*-30]));to({color:'#efe3c9',mat:'knit'},...[0,1].flatMap(k=>[...Array(9)].map((_,j)=>P3.tube([[-60+j*10+k*46+Math.sin(5+k)*6,14+k*16,-(k?556:686)],[-60+j*10+k*46+Math.sin(5+k)*6,16+k*16,-(k?600:730)]],2,5))))})
 Q.basket({at:[cx-300,W+108,hz+214],r:92,h:130,handles:false,color:'#b98f5a'});Q.bookStack({at:[cx+30,W+110,hz+214],turn:180,n:3});Q.plant({at:[cx+480,W+110,hz+214],h:330,r:62,kind:'trailing',color:'#e4dccb',potMat:'ceramic',seed:3})
 // a chest of drawers with a lamp, keys and flowers; a round mirror over it; umbrellas, a plant
 Q.cabinet({at:[1400,W+215,0],turn:180,w:620,d:380,h:800,rows:[['d'],['d'],['d']],color:'#8f6440',mat:'walnut'});Q.tableLamp({at:[1570,W+215,800],h:420,on:true,color:'#b4573a'});Q.flowers({at:[1330,W+205,800],h:340,color:'#6f8f8a'});Q.tray({at:[1330,W+330,800],w:200,d:110});Q.mirror({at:[1400,W+2,1560],turn:180,w:520,round:true})
 Q.plant({at:[-1370,W+300,0],h:1350,kind:'fig',r:165,color:'#c08263',seed:5});Q.picture({at:[-1650+2,-250,1560],turn:90,art:'hills',w:420,h:560})
 Q.piece({at:[-1290+980,W+130,0]},to=>{to({color:'#5f6f69',mat:'iron'},Q.lathe(0,0,[[0,0],[92,0],[95,6],[98,430],[101,436],[95,436],[90,12],[0,10]],30));for(const [x,y,c,l] of [[-26,10,'#2f4d5c',800],[30,-14,'#c9583f',760]]){const t=[x*1.4,y*2,l];to({color:c,mat:'cloth'},Q.lathe(0,0,[[3,60],[12,120],[25,l*.55],[30,l-150],[16,l-118],[5,l-110]],14).p?P3.moved(Q.lathe(0,0,[[3,60],[12,120],[25,l*.55],[30,l-150],[16,l-118],[5,l-110]],14),mul(move(x,y,0),turnX(y*.35))):[]);to(wood('#7a4b2c',gz),P3.moved(P3.tube([[0,0,l-120],[0,0,l],[14,0,l+30],[38,0,l+32],[50,0,l+6]],9,9),mul(move(x,y,0),turnX(y*.35))))}})
 Q.sunbeam({u:-330,z:560,w:760,h:1250,k:.42})
}
/** The bench cushion, pressed down where somebody sits. */
function puffBench(Q,x0,x1,y0,y1,seat){
 const f=(x,y)=>14*Math.exp(-Math.pow((x-SHX-128)/190,2)-Math.pow((y+720)/150,2)),g=Q.puff([x0,y0,seat-22],[x1,y1,seat+18],17,7,4,3,22);for(let k=0;k<g.p.length;k+=3)if(g.p[k+2]>seat)g.p[k+2]-=f(g.p[k],g.p[k+1]);g.n=P3.normals(g.p,g.i,true)
 return [g,[Q.piping(x0+3,y0+3,x1-3,y1-3,seat+7,22,2.6),Q.piping(x0+3,y0+3,x1-3,y1-3,seat-14,22,2.6)]]
}
/** A coat on a hook: body with folds, two sleeves, collar, buttons and pockets. */
function coat(Q,x,y,z,color,l){Q.piece({at:[x,y,z]},to=>{const C={color,mat:'wool'},body=(k,n=44)=>Q.sheet(n,20,(u,v)=>{const a=u*2*Math.PI,w=(62+Math.pow(v,.55)*108)*(1+.05*Math.sin(a*7+v*2)*v),d=(34+v*26)*(1+.16*Math.sin(a*7+v*2)*v);return [-Math.cos(a)*w,30+Math.sin(a)*d,-18-v*l-10*Math.sin(a*7)*v*v]})
 to(C,body(1));for(const s of [-1,1])to(C,Q.sheet(14,12,(u,v)=>{const a=u*2*Math.PI*s,r=38-v*9;return [s*(84+v*46+Math.sin(v*3)*8)+Math.cos(a)*r,42+v*10+Math.sin(a)*r*.8,-54-v*(l*.74)]}),Q.sheet(14,3,(u,v)=>{const a=u*2*Math.PI*s,r=38*Math.sin((1-v)*Math.PI/2+.01);return [s*84+Math.cos(a)*r,42+Math.sin(a)*r*.8,-54+v*24]}).p?[]:[])
 to({color:DECOR.shade(color,-.18),mat:'wool'},P3.moved(P3.ring([0,0,0],52,17,[0,.35,1],26),move(0,30,-22)),P3.roundBox([-96,82,-l*.68],[-34,90,-l*.68+14],4),P3.roundBox([34,82,-l*.68],[96,90,-l*.68+14],4));to({color:'#e8dcc0',mat:'plastic'},...[.25,.42,.59,.76].map(k=>P3.cylinder([6,78+k*14,-l*k],[6,83+k*14,-l*k],8,12)))
})}
const spare=[]
function room(){
bot.ground=()=>0;scene.centre=[150,-250,300];scene.radius=1700;scene.sky='#e9e4da';scene.sun=P3.norm([-.42,.6,1])
 const cx=SHX+128,seat=430
 // the person, leaning forward a little to watch. The trouser legs are pulled up; feet and shins below them are drawn on their own
 if(live){const py=-672,k=[LEG.b[0]-LEG.a[0],LEG.b[1]-LEG.a[1],LEG.b[2]-LEG.a[2]];person=FIGURE.make({top:'sweater',shirt:'#d9a441',bottom:'jeans',trousers:'#4f5f78',cuffZ:-612,socks:'#e7dcc6',hairStyle:'side',hair:'#4a3226',skin:FIGURE.TONES.tan,smile:.75,gaze:[0,-20],curl:.16});person.build()
  person.pose({at:[cx,py,seat+88],up:P3.norm([0,-.1,1]),lat:[-1,0,0],upC:P3.norm([0,.16,1]),latC:[-1,0,0],upH:P3.norm([-.1,.62,1]),latH:P3.norm([-1,-.2,0]),
   hands:[[-1,206],[1,398]].map(([s,x])=>({to:[x+s*4,-432,548],pole:[s*.8,-.5,-.3],dir:P3.norm([-s*.12,.93,-.34]),palm:P3.norm([0,-.34,-.94])})),
   feet:[SHX,SHX+256].map(x=>({to:[x,LEG.a[1]+k[1]*.02,LEG.a[2]+k[2]*.02],pole:[0,.3,1],dir:P3.norm([0,1,-.25])}))});for(const q of person.parts)if(q.name==='feet')scene.objects.splice(scene.objects.indexOf(q.obj),1)}   // its own feet go: sock and shoe are drawn here
 // the other foot, in its sock
 if(live)sock(SHX+256,null,true)
 shoe();if(live&&typeof DECOR!=='undefined')hall(cx,seat);look.laces=[0,1].map(k=>put(laceMesh(k),{color:LACE[k],dynamic:true,mat:'cotton'}));look.tags=[0,1].map(k=>put(tagMesh(k),{color:'#cfd4d2',dynamic:true,mat:'gloss'}))
 // slim tips on both front claws: two prongs and a sleeve, in the shin's frame
 const prong=s=>P3.tube([[0,s*7,1],[14,s*6,1],[30,s*2.6+s*.6,0],[42,s*1.7,0]],1.9,8);look.tips=[0,1].map(()=>[-1,1].map(s=>put(prong(s),{color:'#e9e4d8',shine:.35})).concat(put(P3.roundBox([-13,-10,-5],[3,10,8],3),{color:'#d0501f',shine:.2})))
}
const rotY=a=>{const c=Math.cos(a),s=Math.sin(a);return [c,0,-s,0,0,1,0,0,s,0,c,0,0,0,0,1]}
let drawn={snug:-1,give:0}
function show(){
 if(!live)return
 const m=move(SH[0],SH[1],SH[2]);for(const o of look.shoe)o.model=m
 if(Math.abs(drawn.snug-F.snug)>.004||Math.abs(drawn.give-F.give)>.05){drawn={snug:F.snug,give:F.give};look.rungs.forEach((o,k)=>P3.refresh(o.mesh,rung(k,F.snug,F.give)))}
 look.eyes.forEach(o=>{const k=o.side;o.model=move(SH[0]+(k?1:-1)*(1.5*(.5-F.snug)+F.give),SH[1],SH[2])});look.flaps.forEach(o=>{const k=o.side;o.model=move(SH[0]+(k?1:-1)*(1.5*(.5-F.snug)+F.give),SH[1],SH[2])})
 {const u=ez(F.lid||0),t=(1-u)*2.75,c=Math.cos(t),s=Math.sin(t),m_=[1,0,0,0,0,c,s,0,0,-s,c,0,SH[0],SHY+3+SH[1],91.6+SH[2],1];for(const o of look.lid)o.model=m_;look.lid[0].paint(F.lock?'#e0b33c':'#94c04a')}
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
 say(r==='bow'?'Done. The lock keeps the shoe closed and the bow held when you wiggled your foot. '+(F.low<5?'One end still touches the floor: please tuck it in. ':'')+'Pull the short end to open it. Please look at it before you walk.':r==='lock'?'The lock keeps the shoe closed, but I did not manage a bow. '+(F.tucked[0]>=0&&F.tucked[1]>=0?'Both lace ends are pushed into the lock, so they do not trail. Please check them before you walk.':'A lace end still hangs loose. That is something to trip over: please tie it before you walk.'):'I could not do it this time. The shoe is still loose and not tied. Please tie it yourself, and mind the laces that hang down.')
 sim.order=null;yield* P3.walk([-190,0,0],60,20,8)
}
/** Stop: let go at once, get up, stand back. */
function* halt(why){
 state.run=true;F.tugging=false;F.tied=false;for(const i of [0,1])J.release(i);J.post=false;J.full=false;if(why)say(why)
 const a=F.tap,l=F.liftFoot||0;for(let k=1;k<=90;k++){F.tap=a*(1-k/90);F.liftFoot=l*(1-k/90);yield}
 if(why&&/moved/.test(why))for(let k=0;k<260;k++){F.tap=Math.min(1,k/30)*Math.min(1,(260-k)/60);yield}F.tap=0;while(F.give>0){F.give=Math.max(0,F.give-.1);yield}
 sim.order=[0,0,0];if(!sim.manual)while(!P3.still())yield;yield* getUp();say((why?why+' ':'')+(F.lock?'The lace lock is shut, but the lace ends hang loose: do not walk like that. ':'The laces are loose now: do not walk like that. ')+'Press Tie my shoe and I start again.');state.what='Stopped';state.run=false;stage(-1)
}
app.tick=()=>{F.tick();J.tick()}

// ---- the page
const VIEWS={Laces:{az:62,el:44,dist:560,at:[172,2,92]},'From the other side':{az:-14,el:40,dist:600,at:[165,0,85]},Robot:{az:118,el:30,dist:900,at:[90,0,70]},'The whole scene':{az:62,el:12,dist:3250,at:[0,-330,565]},'From above':{az:180,el:86,dist:760,at:[140,-10,60]}}
const cam={follow:false,own:false,shown:0}
const setView=(n,keep)=>{const v=VIEWS[n];cam.goal=null;const g={az:v.az,el:v.el,dist:v.dist*(innerWidth<700?1.25:1),at:v.at.slice()};cam.follow=false;if(keep)cam.goal=g;else Object.assign(view,g);marks()}
const report=()=>({what:state.what,result:F.result,log:F.log||'',tries:F.tries,halves:F.halves,halfOk:F.halfOk||0,bows:F.bows,snug:F.snug,peak:F.peak,tucked:F.tucked.join(),seen:F.seen,low:F.low,base:F.base,glitch:F.glitch,kind:start_.kind,lost:state.lost||0,said:state.said,done:state.done,t:J.t})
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
 scene.labels=[['Near lace',()=>q(12),-150,-70],['Far lace',()=>q(ND+12),90,-80],['Lace lock (not built)',()=>[SHX+16,SHY+10,96],130,50],['Slim tips (not built)',()=>state.lying?J.claws[0].p:null,-190,60],['Lying on its shell',()=>state.lying?at(P3.robotBase(),[-20,0,60]):null,60,-95]].map(([text,p,dx,dy])=>({text,p,dx,dy,want:[dx,dy]}))
 marks()
}
/** Moves the labels apart: each takes the free place nearest to where it wants to be, and keeps it while it is free. */
function labels(){
 if(!scene.showLabels)return
 const c=$('#stage'),W_=c.clientWidth,H_=c.clientHeight,done=[],box=(s,l,d)=>{const w=l.text.length*7.6+16,x=cl(s[0]+d[0],6,W_-w-2),y=cl(s[1]+d[1],14,H_-14);return [x-10,y-15,x+w+6,y+15]},hit=b=>done.some(o=>b[0]<o[2]&&b[2]>o[0]&&b[1]<o[3]&&b[3]>o[1])
 const pts=scene.labels.map(l=>{const p=l.p();return p&&P3.project(p)})
 scene.labels.forEach((l,k)=>{const s=pts[k];if(!s)return;const near=d=>{const b=box(s,l,d);return hit(b)||pts.some(q=>q&&q[0]>b[0]&&q[0]<b[2]&&q[1]>b[1]&&q[1]<b[3])};let d=[l.dx,l.dy];if(near(d)){let best=1e9;for(let r=0;r<=240;r+=20)for(let m=0;m<16;m++){const e=[l.want[0]+Math.cos(m*Math.PI/8)*r,l.want[1]+Math.sin(m*Math.PI/8)*r];if(r<best&&!near(e)){best=r;d=e}}}l.dx=d[0];l.dy=d[1];done.push(box(s,l,d))})
}
app.frame=dt=>{
 show();labels()
 if(cam.goal){const g=cam.goal,k=1-Math.exp(-dt/.5);view.az+=P3.wrap(g.az-view.az)*k;view.el+=(g.el-view.el)*k;view.dist+=(g.dist-view.dist)*k;view.at=mix(view.at,g.at,k);if(Math.abs(g.dist-view.dist)<3)cam.goal=null}
 if(cam.follow){const b=P3.robotBase(),k=1-Math.exp(-dt/.4);view.at=mix(view.at,[b[12]+40,b[13],60],k)}
 const now=performance.now();if(now-cam.shown>150){cam.shown=now;const t=state.tally
  P3.stats([['Now',state.what],['Pull, left / right claw',J.F.map(f=>f.toFixed(1)).join(' / ')+' N'],['Shoe closed',Math.round(F.snug*100)+' %'],['Try',F.tries?Math.min(F.tries,TRIES)+' of '+TRIES:'–'],['Lace lock',F.lock?'shut':'open'],['Bow',F.held?'held':F.held===false?'came open':F.lock?'not yet':'–'],['This visit: bows / lock only / no luck',t.bow+' / '+t.lock+' / '+t.help]])}
}
scene.objects.length=0;fresh();room();fresh()
if(live){page();setView('The whole scene');Object.assign(view,{min:220,max:5200});app.speed=2;marks();say(HELLO[start_.kind]+' Press Tie my shoe.');P3.start()}

return {state,job,halt,fresh,report,get J(){return J},get F(){return F},start:()=>start_,knotOf,step(s){for(let t=0;t<s;t+=TICK){if(app.job){if(app.job.next().done)app.job=null}P3.stepRobot(TICK);app.tick(TICK)}}}
})()
if(typeof module!=='undefined'&&module)module.exports=TIE
