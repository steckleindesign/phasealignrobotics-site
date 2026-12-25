'use strict'
// Small physics for the playground: rigid bodies made of balls, cloth made of linked balls, boxes that are moved from outside.
// Position-based with small time steps (Müller et al., "Detailed rigid body simulation with XPBD", 2020). Units: mm, gram, second.
const physics=(()=>{
 const GRAVITY=9810,FLOOR=.6,PUSH=2.5                 // mm/s², floor friction, most a contact may push in one step (mm)
 const bodies=[],links=[],boxes=[]
 const cross=(a,b)=>[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]],dot=(a,b)=>a[0]*b[0]+a[1]*b[1]+a[2]*b[2]
 // quaternions are [x, y, z, w]
 const turn=(q,v)=>{const [x,y,z,w]=q,a=2*(y*v[2]-z*v[1]),b=2*(z*v[0]-x*v[2]),c=2*(x*v[1]-y*v[0]);return [v[0]+w*a+y*c-z*b,v[1]+w*b+z*a-x*c,v[2]+w*c+x*b-y*a]}
 const unturn=(q,v)=>turn([-q[0],-q[1],-q[2],q[3]],v)
 const qmul=(a,b)=>[a[3]*b[0]+a[0]*b[3]+a[1]*b[2]-a[2]*b[1],a[3]*b[1]-a[0]*b[2]+a[1]*b[3]+a[2]*b[0],a[3]*b[2]+a[0]*b[1]-a[1]*b[0]+a[2]*b[3],a[3]*b[3]-a[0]*b[0]-a[1]*b[1]-a[2]*b[2]]
 const unit=q=>{const n=Math.hypot(q[0],q[1],q[2],q[3])||1;return [q[0]/n,q[1]/n,q[2]/n,q[3]/n]}
 /** Rotation of a rigid 4x4 column-major matrix as a quaternion. */
 function fromMatrix(m){
  const t=m[0]+m[5]+m[10];let q
  if(t>0){const s=Math.sqrt(t+1)*2;q=[(m[6]-m[9])/s,(m[8]-m[2])/s,(m[1]-m[4])/s,s/4]}
  else if(m[0]>m[5]&&m[0]>m[10]){const s=Math.sqrt(1+m[0]-m[5]-m[10])*2;q=[s/4,(m[4]+m[1])/s,(m[8]+m[2])/s,(m[6]-m[9])/s]}
  else if(m[5]>m[10]){const s=Math.sqrt(1+m[5]-m[0]-m[10])*2;q=[(m[4]+m[1])/s,s/4,(m[9]+m[6])/s,(m[8]-m[2])/s]}
  else{const s=Math.sqrt(1+m[10]-m[0]-m[5])*2;q=[(m[8]+m[2])/s,(m[9]+m[6])/s,s/4,(m[1]-m[4])/s]}
  return unit(q)
 }
 const toMatrix=(x,q)=>{const a=turn(q,[1,0,0]),b=turn(q,[0,1,0]),c=turn(q,[0,0,1]);return [...a,0,...b,0,...c,0,...x,1]}
 /** balls: [x, y, z, radius] in the body's own frame, around its centre of mass. inertia: the three moments about its own axes, or null for a point. */
 function addBody({x,q=[0,0,0,1],mass,inertia=null,balls=[[0,0,0,1]],grip=.5,drag=.4,spin=1.5,data={}}){
  const b={x:x.slice(),q:q.slice(),v:[0,0,0],w:[0,0,0],xp:x.slice(),qp:q.slice(),im:1/mass,mass,ii:inertia?inertia.map(i=>1/i):null,balls,grip,drag,spin,data,
   reach:Math.max(...balls.map(s=>Math.hypot(s[0],s[1],s[2])+s[3])),ax:[0,0,0],ar:[0,0,0],an:0,held:null,hit:0,floor:false,still:0}
  bodies.push(b);return b
 }
 const addLink=(a,b,rest,soft=0,pullOnly=false)=>links.push({a,b,rest,soft,pullOnly})
 /** A box moved from outside. c, e: centre and half size in its own frame; m: its 4x4 placement, set by move(). bit: marks bodies it touches. */
 function addBox({c,e,grip=.4,bit=0,m=[1,0,0,0,0,1,0,0,0,0,1,0,0,0,0,1]}){const k={c,e,grip,bit,m:m.slice(),mp:m.slice(),on:true,reach:Math.hypot(...e),mid:[0,0,0],fresh:true};boxes.push(k);return k}
 function move(k,m){k.m=m;if(k.fresh){k.mp=m;k.fresh=false}}
 const where=(m,p)=>[m[0]*p[0]+m[4]*p[1]+m[8]*p[2]+m[12],m[1]*p[0]+m[5]*p[1]+m[9]*p[2]+m[13],m[2]*p[0]+m[6]*p[1]+m[10]*p[2]+m[14]]
 const ball=(b,s)=>{const p=turn(b.q,s);return [p[0]+b.x[0],p[1]+b.x[1],p[2]+b.x[2]]}
 // how easily a push at lever arm r along n moves the body
 function give(b,r,n){
  if(!b.im||b.held)return 0
  if(!b.ii)return b.im
  const c=unturn(b.q,cross(r,n));return b.im+c[0]*c[0]*b.ii[0]+c[1]*c[1]*b.ii[1]+c[2]*c[2]*b.ii[2]
 }
 // pushes are collected and their average applied once per pass, so a body resting on many balls is not rocked by the order they are visited in
 function shove(b,r,p){
  if(!b.im||b.held)return
  b.ax[0]+=p[0]*b.im;b.ax[1]+=p[1]*b.im;b.ax[2]+=p[2]*b.im
  if(!b.ii)return
  const c=unturn(b.q,cross(r,p)),o=turn(b.q,[c[0]*b.ii[0],c[1]*b.ii[1],c[2]*b.ii[2]])
  b.ar[0]+=o[0];b.ar[1]+=o[1];b.ar[2]+=o[2]
 }
 function settle(b){
  if(!b.an)return
  const k=1/b.an;b.x[0]+=b.ax[0]*k;b.x[1]+=b.ax[1]*k;b.x[2]+=b.ax[2]*k
  if(b.ii){const d=qmul([b.ar[0]*k,b.ar[1]*k,b.ar[2]*k,0],b.q);b.q=unit([b.q[0]+d[0]/2,b.q[1]+d[1]/2,b.q[2]+d[2]/2,b.q[3]+d[3]/2])}
  b.ax=[0,0,0];b.ar=[0,0,0];b.an=0
 }
 // how far the point of the body now at lever arm r has moved during this step
 function moved(b,r){
  if(!b.ii&&!b.held)return [b.x[0]-b.xp[0],b.x[1]-b.xp[1],b.x[2]-b.xp[2]]
  const o=turn(b.qp,unturn(b.q,r));return [b.x[0]+r[0]-b.xp[0]-o[0],b.x[1]+r[1]-b.xp[1]-o[1],b.x[2]+r[2]-b.xp[2]-o[2]]
 }
 /** Push body a out of something along n by depth, with friction. b: the other body or null; slid: how far the other surface moved. */
 function contact(a,ra,n,depth,grip,b,rb,slid){
  const wa=give(a,ra,n),wb=b?give(b,rb,n):0;if(wa+wb===0)return
  const l=Math.min(depth,PUSH)/(wa+wb),p=[n[0]*l,n[1]*l,n[2]*l]
  a.an++;if(b)b.an++
  shove(a,ra,p);if(b)shove(b,rb,[-p[0],-p[1],-p[2]])
  const da=moved(a,ra),db=b?moved(b,rb):slid,d=[da[0]-db[0],da[1]-db[1],da[2]-db[2]],along=dot(d,n),t=[d[0]-n[0]*along,d[1]-n[1]*along,d[2]-n[2]*along],len=Math.hypot(t[0],t[1],t[2])
  if(len<1e-7)return
  t[0]/=len;t[1]/=len;t[2]/=len
  const wt=give(a,ra,t)+(b?give(b,rb,t):0);if(!wt)return
  const f=-Math.min(len/wt,grip*l),g=[t[0]*f,t[1]*f,t[2]*f]
  shove(a,ra,g);if(b)shove(b,rb,[-g[0],-g[1],-g[2]])
 }
 function step(h){
  for(const k of boxes)if(k.on)k.mid=where(k.m,k.c)
  for(const b of bodies){
   b.hit=0;b.xp=b.x.slice();b.qp=b.q.slice()
   if(b.held){const [x,q]=b.held();b.x=x;b.q=q;continue}
   b.v[2]-=GRAVITY*h
   b.x[0]+=b.v[0]*h;b.x[1]+=b.v[1]*h;b.x[2]+=b.v[2]*h
   if(b.ii){const d=qmul([b.w[0],b.w[1],b.w[2],0],b.q);b.q=unit([b.q[0]+d[0]*h/2,b.q[1]+d[1]*h/2,b.q[2]+d[2]*h/2,b.q[3]+d[3]*h/2])}
  }
  for(let pass=0;pass<2;pass++){
   for(const l of links){
    const a=l.a,b=l.b,d=[a.x[0]-b.x[0],a.x[1]-b.x[1],a.x[2]-b.x[2]],len=Math.hypot(d[0],d[1],d[2]),c=len-l.rest,wa=a.held?0:a.im,wb=b.held?0:b.im
    if(len<1e-6||(l.pullOnly&&c<0)||wa+wb===0)continue
    const s=-c/(wa+wb+l.soft/(h*h))/len
    a.x[0]+=d[0]*s*wa;a.x[1]+=d[1]*s*wa;a.x[2]+=d[2]*s*wa;b.x[0]-=d[0]*s*wb;b.x[1]-=d[1]*s*wb;b.x[2]-=d[2]*s*wb
   }
   if(pass)break
   for(const b of bodies){
    if(b.held)continue
    let onFloor=false
    const balls=b.balls
    for(const s of balls){const p=ball(b,s);if(p[2]<s[3]){onFloor=true;contact(b,[p[0]-b.x[0],p[1]-b.x[1],p[2]-s[3]-b.x[2]],[0,0,1],s[3]-p[2],Math.max(FLOOR,b.grip),null,null,[0,0,0])}}
    for(const k of boxes){
     if(!k.on)continue
     const far=b.reach+k.reach,m=k.m;if(Math.abs(b.x[0]-k.mid[0])>far||Math.abs(b.x[1]-k.mid[1])>far||Math.abs(b.x[2]-k.mid[2])>far)continue
     for(const s of balls){
      const p=ball(b,s),d=[p[0]-m[12],p[1]-m[13],p[2]-m[14]],u=[m[0]*d[0]+m[1]*d[1]+m[2]*d[2]-k.c[0],m[4]*d[0]+m[5]*d[1]+m[6]*d[2]-k.c[1],m[8]*d[0]+m[9]*d[1]+m[10]*d[2]-k.c[2]]
      const near=[Math.max(-k.e[0],Math.min(k.e[0],u[0])),Math.max(-k.e[1],Math.min(k.e[1],u[1])),Math.max(-k.e[2],Math.min(k.e[2],u[2]))]
      let g=[u[0]-near[0],u[1]-near[1],u[2]-near[2]],dist=Math.hypot(g[0],g[1],g[2]),depth
      if(dist>=s[3])continue
      if(dist<1e-6){                                 // the ball's centre is inside the box: leave by the nearest face
       let best=1e9,ax=0,sg=1
       for(let j=0;j<3;j++){const room=k.e[j]-Math.abs(u[j]);if(room<best){best=room;ax=j;sg=u[j]<0?-1:1}}
       g=[0,0,0];g[ax]=sg;near[ax]=sg*k.e[ax];depth=best+s[3]
      }else{g=[g[0]/dist,g[1]/dist,g[2]/dist];depth=s[3]-dist}
      let n=[m[0]*g[0]+m[4]*g[1]+m[8]*g[2],m[1]*g[0]+m[5]*g[1]+m[9]*g[2],m[2]*g[0]+m[6]*g[1]+m[10]*g[2]]
      b.hit|=k.bit
      if(n[2]<-.3&&b.floor){                          // pressed onto the floor from above: only push it aside, never into the floor
       const flat=Math.hypot(n[0],n[1]);if(flat<.05)continue
       depth*=flat;n=[n[0]/flat,n[1]/flat,0]
      }
      const l=[near[0]+k.c[0],near[1]+k.c[1],near[2]+k.c[2]],now=where(m,l),was=where(k.mp,l)
      contact(b,[p[0]-n[0]*s[3]-b.x[0],p[1]-n[1]*s[3]-b.x[1],p[2]-n[2]*s[3]-b.x[2]],n,depth,Math.max(k.grip,b.grip),null,null,[now[0]-was[0],now[1]-was[1],now[2]-was[2]])
     }
    }
    b.floor=onFloor
   }
   for(const b of bodies)settle(b)
   for(let i=0;i<bodies.length;i++)for(let j=i+1;j<bodies.length;j++){
    const a=bodies[i],b=bodies[j];if((a.held&&b.held)||(a.data.skip&&a.data.skip===b.data.skip&&Math.abs(a.data.n-b.data.n)<2))continue
    const far=a.reach+b.reach,dx=a.x[0]-b.x[0],dy=a.x[1]-b.x[1],dz=a.x[2]-b.x[2];if(dx*dx+dy*dy+dz*dz>far*far)continue
    for(const s of a.balls)for(const t of b.balls){
     const p=ball(a,s),o=ball(b,t),d=[p[0]-o[0],p[1]-o[1],p[2]-o[2]],dist=Math.hypot(d[0],d[1],d[2]),sum=s[3]+t[3]
     if(dist>=sum||dist<1e-6)continue
     const n=[d[0]/dist,d[1]/dist,d[2]/dist]
     contact(a,[p[0]-n[0]*s[3]-a.x[0],p[1]-n[1]*s[3]-a.x[1],p[2]-n[2]*s[3]-a.x[2]],n,sum-dist,Math.sqrt(a.grip*b.grip),b,[o[0]+n[0]*t[3]-b.x[0],o[1]+n[1]*t[3]-b.x[1],o[2]+n[2]*t[3]-b.x[2]],null)
    }
   }
   for(const b of bodies)settle(b)
  }
  for(const b of bodies){
   const v=[(b.x[0]-b.xp[0])/h,(b.x[1]-b.xp[1])/h,(b.x[2]-b.xp[2])/h],fast=Math.hypot(v[0],v[1],v[2]),cap=fast>2500?2500/fast:1,slow=Math.max(0,1-b.drag*h)*cap
   b.v=[v[0]*slow,v[1]*slow,v[2]*slow]
   if(b.ii||b.held){
    const d=qmul(b.q,[-b.qp[0],-b.qp[1],-b.qp[2],b.qp[3]]),s=(d[3]<0?-2:2)/h*Math.max(0,1-b.spin*h);b.w=[d[0]*s,d[1]*s,d[2]*s]
    const turnRate=Math.hypot(b.w[0],b.w[1],b.w[2]);if(turnRate>60){b.w[0]*=60/turnRate;b.w[1]*=60/turnRate;b.w[2]*=60/turnRate}
   }
  }
  for(const k of boxes)k.mp=k.m
 }
 function clear(){bodies.length=0;links.length=0}
 function remove(list){for(const b of list){const i=bodies.indexOf(b);if(i>=0)bodies.splice(i,1)};for(let i=links.length-1;i>=0;i--)if(list.includes(links[i].a)||list.includes(links[i].b))links.splice(i,1)}
 return {bodies,links,boxes,addBody,addLink,addBox,move,step,clear,remove,turn,unturn,qmul,unit,fromMatrix,toMatrix,ball,where}
})()
