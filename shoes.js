'use strict'
// Lining up the shoes: a heap of 8 to 12 shoes thrown down by the front door, and a straight row along the wall. Loaded after play3d.js.
// x east (the front door is at x = 900), y north (the row stands at the north wall, y = 600), z up. mm, seconds, kg; so forces are in mN.
// The shoes are rigid bodies that slide, tip, tumble and lie on each other with friction. The robot walks with the same gait and arm solver
// as on the other pages. It pulls with a crook on a cord and pushes with a cupped bumper; the pull is limited to 4 N.
const SHOES=(()=>{
const AREA={x0:-2400,x1:900,y0:-1250,y1:600}
const {box,roundBox,tube,cylinder,ring,cushion,merge,moved,view,scene,bot,app,TICK,wrap,add,sub,cross,norm}=P3,scl=P3.mulS,dot3=P3.dot,long=P3.len
const live=!!gl,hyp=Math.hypot
const put=live?P3.put:(g,o={})=>({model:P3.ONE,visible:true,mesh:{},glow:0,...o,paint(){}})
let seed=(live?Math.floor(Math.random()*1e9):7)|0
const rnd=()=>{seed=seed+0x6D2B79F5|0;let t=Math.imul(seed^seed>>>15,1|seed);t=t+Math.imul(t^t>>>7,61|t)^t;return ((t^t>>>14)>>>0)/4294967296}
const ran=(a,b)=>a+(b-a)*rnd(),pickOf=a=>a[Math.floor(rnd()*a.length)],ways=a=>[Math.cos(a*D),Math.sin(a*D)],bearing=(a,b)=>Math.atan2(b[1]-a[1],b[0]-a[0])/D
const smooth=u=>{u=clamp(u,0,1);return u*u*(3-2*u)}
const clock=t=>Math.floor(t/60)+':'+String(Math.floor(t%60)).padStart(2,'0')

// ---- where the robot can go. Things on the floor are rectangles [middle x, middle y, heading, half length, half width].
const BODY=[138,-142,122]                                   // how far the standing robot reaches forward, back and to each side
const away=(p,r)=>{const c=Math.cos(r[2]*D),s=Math.sin(r[2]*D),dx=p[0]-r[0],dy=p[1]-r[1],a=Math.abs(c*dx+s*dy)-r[3],b=Math.abs(-s*dx+c*dy)-r[4];return hyp(Math.max(a,0),Math.max(b,0))+Math.min(0,Math.max(a,b))}
const clearance=(p,T)=>{let d=1e9;for(const r of T)d=Math.min(d,away(p,r));return d}
/** Can the robot stand at a pose? margin: space kept round it. */
function fits(pose,T,margin=6){
 const X=[BODY[0]+margin,60,-60,BODY[1]-margin],Y=[BODY[2]+margin,40,-40,-BODY[2]-margin],pts=X.flatMap(x=>Y.map(y=>toWorld(pose,[x,y])))
 for(const r of T){
  if(hyp(r[0]-pose[0],r[1]-pose[1])>r[3]+r[4]+290)continue
  for(const p of pts)if(away(p,r)<0)return false
  for(const [x,y] of [[1,1],[1,-1],[-1,1],[-1,-1],[0,1],[0,-1],[1,0],[-1,0],[.5,1],[.5,-1],[-.5,1],[-.5,-1]]){const q=toBody(pose,toWorld([r[0],r[1],r[2]],[x*r[3],y*r[4]]));if(q[0]<BODY[0]+margin&&q[0]>BODY[1]-margin&&Math.abs(q[1])<BODY[2]+margin)return false}
 }
 return true
}
const CELL=50,GX=Math.ceil((AREA.x1-AREA.x0)/CELL),GY=Math.ceil((AREA.y1-AREA.y0)/CELL)
const cellAt=p=>[clamp(Math.floor((p[0]-AREA.x0)/CELL),0,GX-1),clamp(Math.floor((p[1]-AREA.y0)/CELL),0,GY-1)],midOf=(i,j)=>[AREA.x0+(i+.5)*CELL,AREA.y0+(j+.5)*CELL]
/** Shortest way across the floor from a to b keeping `rad` from everything (less close to both ends): a list of points, or null. Without b: the walking distance to every cell. */
function way(a,b,T,rad=typeof SLIM==='number'?SLIM:180){
 const all=!b;if(all)b=a
 const N=GX*GY,g=new Float32Array(N).fill(1e9),from=new Int32Array(N).fill(-1),done=new Uint8Array(N),open=[],[bi,bj]=cellAt(b),[ai,aj]=cellAt(a),room=new Float32Array(N).fill(-1e3)
 const ends=p=>Math.min(hyp(p[0]-a[0],p[1]-a[1]),hyp(p[0]-b[0],p[1]-b[1]))
 const cost=n=>{const p=midOf(n%GX,Math.floor(n/GX));if(room[n]===-1e3)room[n]=clearance(p,T);const c=room[n];if(c>=rad+60)return 1;if(c>=rad)return 1.4;const e=ends(p);return e<400&&c>126?5:e<130&&c>60?12:0}
 const push=(n,f)=>{open.push([f,n]);let k=open.length-1;while(k){const q=k-1>>1;if(open[q][0]<=open[k][0])break;[open[q],open[k]]=[open[k],open[q]];k=q}}
 const pop=()=>{const t=open[0],l=open.pop();if(open.length){open[0]=l;let k=0;for(;;){let c=2*k+1;if(c>=open.length)break;if(c+1<open.length&&open[c+1][0]<open[c][0])c++;if(open[k][0]<=open[c][0])break;[open[c],open[k]]=[open[k],open[c]];k=c}}return t}
 const s=aj*GX+ai,t=bj*GX+bi;g[s]=0;push(s,0)
 while(open.length){
  const [,n]=pop();if(done[n])continue;done[n]=1;if(n===t&&!all)break
  const i=n%GX,j=Math.floor(n/GX)
  for(const [di,dj,l] of [[1,0,1],[-1,0,1],[0,1,1],[0,-1,1],[1,1,1.414],[1,-1,1.414],[-1,1,1.414],[-1,-1,1.414]]){
   const x=i+di,y=j+dj;if(x<0||y<0||x>=GX||y>=GY)continue;const m=y*GX+x;if(done[m])continue;const c=m===t?1:cost(m);if(!c)continue
   const d=g[n]+l*c;if(d<g[m]){g[m]=d;from[m]=n;push(m,all?d:d+hyp(x-bi,y-bj))}
  }
 }
 if(all)return p=>{const [i,j]=cellAt(p);let d=1e9;for(let y=Math.max(0,j-1);y<=Math.min(GY-1,j+1);y++)for(let x=Math.max(0,i-1);x<=Math.min(GX-1,i+1);x++)d=Math.min(d,g[y*GX+x]);return d*CELL}
 if(!done[t])return null
 const pts=[];for(let n=t;n!==s&&n>=0;n=from[n])pts.push(midOf(n%GX,Math.floor(n/GX)));pts.reverse();if(pts.length)pts[pts.length-1]=b.slice(0,2);else pts.push(b.slice(0,2))
 const out=[];let p=a.slice(0,2),k=0                        // straighten: skip points while the straight line keeps clear
 const free=(u,v)=>{const l=hyp(v[0]-u[0],v[1]-u[1]),q=Math.ceil(l/40)||1;for(let e=0;e<=q;e++){const w=[u[0]+(v[0]-u[0])*e/q,u[1]+(v[1]-u[1])*e/q];if(clearance(w,T)<(ends(w)<200?Math.min(rad,Math.max(60,Math.min(clearance(u,T),clearance(v,T)))):rad))return false}return true}
 while(k<pts.length){let m=k;for(let q=Math.min(pts.length-1,k+60);q>k;q--)if(free(p,pts[q])){m=q;break}out.push(pts[m]);p=pts[m];k=m+1}
 return out
}
/** Walk to a pose, nose first, and plan again every second or so in case something was moved. T: a function giving what is in the way. */
function* go(to,T,top=100){
 for(let n=0;n<60;n++){
  if(state.freeze&&state.freeze()){sim.order=[0,0,0];while(!P3.still())yield;return false}
  const w=way(sim.pose,to,T());if(!w){sim.order=[0,0,0];return false}
  let t=0,k=0
  while(k<w.length&&t<1.5&&!(state.freeze&&state.freeze())){
   const last=k===w.length-1,p=w[k],d=hyp(p[0]-sim.pose[0],p[1]-sim.pose[1]);if(d<(last?9:36)){k++;continue}
   const a=bearing(sim.pose,p),far=d>170||!last,want=far?a:to[2],da=wrap(want-sim.pose[2]),v=Math.min(top,d*2.4+8)*(far?Math.max(0,Math.cos(clamp(da*1.3,-90,90)*D)):1),e=(a-sim.pose[2])*D
   sim.order=P3.rein([v*Math.cos(e),v*Math.sin(e),clamp(da*2.2,-55,55)]);t+=TICK;yield
  }
  if(k>=w.length){yield* P3.walk(to,60,4,2.5);return true}
 }
 return false
}
const backOff=function*(d,T){for(const k of [1,.6,.3]){const p=toWorld(sim.pose,[-d*k,0]);if(fits([p[0],p[1],sim.pose[2]],T,0)){yield* P3.walk([p[0],p[1],sim.pose[2]],70,6,4);return}}}

// ---- the front left leg as an arm
const LEAN=P3.leanFor(0,legs.map((_,i)=>home(i)))
/** The pose from which the claw is at p (room) when p has to be at b, seen from the middle of the standing robot, and the robot heads for a. */
const poseFor=(p,a,b)=>{const w=toWorld([0,0,a],b);return [p[0]-w[0],p[1]-w[1],a]}
/** Lift the front left foot to use it as an arm, with the body leaning to exactly where the plan put it. */
function* armUp(pose){yield* P3.freeLeg(0);yield* P3.lean(toBody(sim.pose,toWorld(pose,LEAN)));yield* P3.wait(.12)}
/** Arm in a straight line to a point of the room, the joints solved again at every step. ik(point, claw) -> joints or null. False where it cannot follow. */
function* handLine(from,p,claw,ik,speed=90){
 const L=long(sub(p,from)),T=Math.max(.1,L/speed),c0=sim.arm.q[3];let ok=true
 for(let t=0;t<T;t+=TICK){const u=Math.min(1,(t+TICK)/T),q=ik(add(from,scl(sub(p,from),u)),c0+(claw-c0)*u);if(q&&Math.max(...q.slice(0,3).map((v,k)=>Math.abs(v-sim.arm.q[k])))<9)sim.arm={...sim.arm,q};else ok=false;yield}
 return ok
}

// ---- things: balls that keep their distances, 480 times a second. A rigid thing also pulls its balls back into shape. mm, s, kg.
const SUBS=2,HS=TICK/SUBS,GR=9810,bodies=[]
/** parts: [x,y,z,radius] of each ball; rigid: indexes that form one stiff piece; links: [i,j,length]; mass in kg. */
function thing(o){
 const n=o.parts.length,b={n,mu:.4,rigid:[],links:[],mass:.05,...o,X:o.parts.map(p=>p.slice(0,3)),P:o.parts.map(p=>p.slice(0,3)),V:o.parts.map(()=>[0,0,0]),r:o.parts.map(p=>p[3]),pin:null,asleep:false,still:0,lock:null,Q:[0,0,0,1]}
 if(b.rigid.length){const c=mean3(b.rigid.map(i=>o.parts[i]));b.rest=b.rigid.map(i=>sub(o.parts[i].slice(0,3),c))}
 bodies.push(b);return b
}
const mean3=a=>{const s=[0,0,0];for(const p of a)for(let k=0;k<3;k++)s[k]+=p[k]/a.length;return s}
const qrot=(q,v)=>{const [x,y,z,w]=q,tx=2*(y*v[2]-z*v[1]),ty=2*(z*v[0]-x*v[2]),tz=2*(x*v[1]-y*v[0]);return [v[0]+w*tx+y*tz-z*ty,v[1]+w*ty+z*tx-x*tz,v[2]+w*tz+x*ty-y*tx]}
/** The turn that fits the rest shape best to where the balls are now, starting from the last one (a few steps are enough). */
function fitTurn(b,c){
 const A=[[0,0,0],[0,0,0],[0,0,0]];b.rigid.forEach((i,k)=>{const p=b.X[i],r=b.rest[k];for(let j=0;j<3;j++)for(let m=0;m<3;m++)A[j][m]+=r[j]*(p[m]-c[m])})
 for(let n=0;n<4;n++){
  const R=[qrot(b.Q,[1,0,0]),qrot(b.Q,[0,1,0]),qrot(b.Q,[0,0,1])];let w=[0,0,0],d=1e-6;for(let j=0;j<3;j++){w=add(w,cross(R[j],A[j]));d+=dot3(R[j],A[j])}
  w=scl(w,1/(Math.abs(d)+1e-6));const a=long(w);if(a<1e-7)break
  const s=Math.sin(a/2)/a,[x,y,z,u]=[w[0]*s,w[1]*s,w[2]*s,Math.cos(a/2)],[X,Y,Z,U]=b.Q,q=[u*X+x*U+y*Z-z*Y,u*Y-x*Z+y*U+z*X,u*Z+x*Y-y*X+z*U,u*U-x*X-y*Y-z*Z],l=hyp(...q);b.Q=q.map(v=>v/l)
 }
}
const wakeUp=b=>{b.asleep=false;b.still=0}
/** Put a thing down somewhere: middle c, turned by quaternion Q, moving at v and spinning at w. */
function placeThing(b,c,Q=[0,0,0,1],v=[0,0,0],w=[0,0,0]){const m=mean3(b.parts);b.parts.forEach((p,i)=>{const d=qrot(Q,sub(p.slice(0,3),m));b.X[i]=add(c,d);b.P[i]=b.X[i].slice();b.V[i]=add(v,cross(w,d))});b.Q=Q.slice();b.pin=null;b.lock=null;wakeUp(b)}
const quatOf=(axis,a)=>{const s=Math.sin(a*D/2),n=norm(axis);return [n[0]*s,n[1]*s,n[2]*s,Math.cos(a*D/2)]}
const middle=b=>mean3(b.X)
/** Rubbing: take back at most mu x (how far it was pushed out) of the sideways movement of ball i since the last step. */
function rub(b,i,n,depth,mu,vx=0,vy=0,vz=0){const X=b.X[i],P=b.P[i],d=[X[0]-P[0]-vx,X[1]-P[1]-vy,X[2]-P[2]-vz],a=dot3(d,n),t=[d[0]-n[0]*a,d[1]-n[1]*a,d[2]-n[2]*a],l=hyp(...t);if(l<1e-9)return;const k=Math.min(1,mu*depth/l);X[0]-=t[0]*k;X[1]-=t[1]*k;X[2]-=t[2]*k}
function stepThings(floorAt,solids,extra){
 for(let s=1;s<=SUBS;s++){
  for(const b of bodies){
   if(b.asleep||b.lock||b.gone)continue
   for(let i=0;i<b.n;i++){const X=b.X[i],V=b.V[i];b.P[i]=X.slice();V[2]-=GR*HS;X[0]+=V[0]*HS;X[1]+=V[1]*HS;X[2]+=V[2]*HS}
   for(let it=0;it<3;it++){
    if(b.pin)b.X[b.pin.i]=add(b.pin.from,scl(sub(b.pin.to,b.pin.from),s/SUBS))
    for(const [i,j,l,rope] of b.links){const A=b.X[i],B=b.X[j],d=sub(B,A),e=long(d)||1e-6;if(rope&&e<l)continue;const wa=b.pin&&b.pin.i===i?0:1,wb=b.pin&&b.pin.i===j?0:1,k=(e-l)/e/(wa+wb||1);for(let q=0;q<3;q++){A[q]+=d[q]*k*wa;B[q]-=d[q]*k*wb}}
    if(b.rest){const c=mean3(b.rigid.map(i=>b.X[i]));fitTurn(b,c);const f=b.stiff??1;b.rigid.forEach((i,k)=>{const g=add(c,qrot(b.Q,b.rest[k])),X=b.X[i];for(let q=0;q<3;q++)X[q]+=(g[q]-X[q])*f})}
   }
   for(let i=0;i<b.n;i++){
    const X=b.X[i],r=b.r[i],g=floorAt(X[0],X[1])
    if(X[2]<g+r){const d=g+r-X[2];X[2]=g+r;rub(b,i,[0,0,1],d,b.mu)}
    for(const q of solids){
     if(X[0]<q[0]-r||X[0]>q[2]+r||X[1]<q[1]-r||X[1]>q[3]+r||X[2]<q[4]-r||X[2]>q[5]+r)continue
     const d=[X[0]-q[0]+r,q[2]+r-X[0],X[1]-q[1]+r,q[3]+r-X[1],q[4]>5?X[2]-q[4]+r:1e9,q[5]+r-X[2]];let k=0;d.forEach((v,j)=>{if(v<d[k])k=j})
     const n=[[-1,0,0],[1,0,0],[0,-1,0],[0,1,0],[0,0,-1],[0,0,1]][k];for(let j=0;j<3;j++)X[j]+=n[j]*d[k];rub(b,i,n,d[k],b.mu)
    }
   }
   if(extra)extra(b,s)
   let fast=0;for(let i=0;i<b.n;i++){const X=b.X[i],P=b.P[i],V=b.V[i];for(let k=0;k<3;k++)V[k]=(X[k]-P[k])/HS*(1-(b.drag??.4)*HS);const v=hyp(...V),m=b.top||4000;if(v>m)for(let k=0;k<3;k++)V[k]*=m/v;if(v>fast)fast=v}
   if(fast<(b.calm||22)&&!b.pin){b.still+=HS;if(b.still>.35){b.asleep=true;for(const V of b.V)V[0]=V[1]=V[2]=0}}else b.still=0
  }
 }
}

// ---- drawing helpers
const facing3=(o,z,x)=>{const c=norm(z),a=norm(sub(x,scl(c,dot3(x,c)))),b=cross(c,a);return [...a,0,...b,0,...c,0,...o,1]}   // a frame at o with its z along z and its x as near x as it can
const lay=(b,off=[0,0,0])=>{const c=mean3(b.rigid.map(i=>b.X[i])),x=qrot(b.Q,[1,0,0]),y=qrot(b.Q,[0,1,0]),z=qrot(b.Q,[0,0,1]);return mul([...x,0,...y,0,...z,0,...c,1],move(...off))}
const stick=(o,a,b)=>{const d=sub(b,a),l=long(d)||1,m=facing3(a,d,Math.abs(d[2])>.9*l?[1,0,0]:[0,0,1]);for(let k=8;k<11;k++)m[k]*=l;o.model=m}      // o: a bar from z=0 to z=1
/** A smooth closed shape from rings [z, x radius, y radius, x middle, y middle]. */
function loft(R,seg=22){const p=[],i=[],w=seg+1;for(const [z,a,b,cx=0,cy=0] of R)for(let j=0;j<=seg;j++){const t=j/seg*2*Math.PI;p.push(cx+Math.cos(t)*a,cy+Math.sin(t)*b,z)}for(let k=0;k<R.length-1;k++)for(let j=0;j<seg;j++){const a=k*w+j;i.push(a,a+1,a+w,a+1,a+w+1,a+w)}const g={p,i};g.n=P3.normals(p,i,true);return g}
function crosses(a,b,q){let lo=0,hi=1;for(const k of [0,1]){const d=b[k]-a[k],m=q[k],M=q[k+2];if(Math.abs(d)<1e-6){if(a[k]<m||a[k]>M)return false;continue}const s=(m-a[k])/d,t=(M-a[k])/d;lo=Math.max(lo,Math.min(s,t));hi=Math.min(hi,Math.max(s,t))}return lo<hi}
/** A wall that is left out of the picture when it stands between the viewer and what is looked at. */
const wall=(x0,x1,y0,y1,color,z0=0,z1=2300)=>put(box([x0,y0,z0],[x1,y1,z1]),{color,cast:false,shine:0,hide:e=>crosses(e,view.at,[x0,y0,x1,y1])})
function planks(x0,x1,y0,y1,w=112){
 const tones=['#b98d5f','#b28456','#c29768','#ac7f52'],pl=tones.map(()=>[]);let s=5;const r=()=>{s=(s*16807)%2147483647;return s/2147483647}
 for(let y=y0;y<y1-1;y+=w){let x=x0-r()*800;while(x<x1){const l=600+r()*700,a=Math.max(x,x0),b=Math.min(x+l,x1);if(b>a+2)pl[Math.floor(r()*4)].push(box([a+.7,y+.6,-14],[b-.7,Math.min(y+w,y1)-.6,0]));x+=l}}
 put(box([x0,y0,-16],[x1,y1,-1]),{color:'#5b432b',cast:false});pl.forEach((g,k)=>g.length&&put(merge(g),{color:tones[k],grain:[.0018,.03,.5],cast:false,shine:.1}))
}
function bubble(fg,p,text){
 const s=P3.project(p);if(!s)return;const W=stage.clientWidth;fg.font='600 14px system-ui';const max=Math.min(240,W-40),lines=[];let l='';for(const w of text.split(' ')){if(fg.measureText(l+w).width>max){lines.push(l.trim());l=''}l+=w+' '}lines.push(l.trim())
 const w=Math.max(...lines.map(t=>fg.measureText(t).width))+22,h=lines.length*19+13,x=clamp(s[0]-w*.35,8,W-w-8),y=clamp(s[1]-h-30,8,stage.clientHeight-h-8)
 fg.fillStyle='#ffffff';fg.strokeStyle='#10261c';fg.lineWidth=1.5;fg.beginPath();fg.roundRect(x,y,w,h,10);fg.fill();fg.stroke();const tx=clamp(s[0],x+16,x+w-16),ty=Math.max(y+h+8,Math.min(s[1]-8,y+h+30));fg.beginPath();fg.moveTo(tx-8,y+h-1);fg.lineTo(tx,ty);fg.lineTo(tx+8,y+h-1);fg.fill();fg.beginPath();fg.moveTo(tx-8,y+h);fg.lineTo(tx,ty);fg.lineTo(tx+8,y+h);fg.stroke()
 fg.fillStyle='#10261c';fg.textBaseline='middle';lines.forEach((t,k)=>fg.fillText(t,x+11,y+17+k*19))
}

// ---- what the page shows
const state={busy:false,time:0,what:'Waiting',stage:-1,said:'',log:[],talk:[]}
const say=t=>{if(state.said===t)return;state.said=t;const e=$('#task');if(e)e.textContent=t}
const phase=n=>{state.stage=n;document.querySelectorAll('#steps li').forEach((li,k)=>{li.className=k<n?'done':k===n?'now':''})}
/** A speech bubble. p: a function giving the point it belongs to. */
const speak=(who,p,text,left=3.5)=>{state.talk=state.talk.filter(b=>b.who!==who);state.talk.push({who,p,text,left})}
const cam_={follow:false,shown:0,auto:false}
function marks(){
 $('#pause').textContent=app.paused?'Play':'Pause';$('#follow').setAttribute('aria-pressed',cam_.follow);$('#labels').setAttribute('aria-pressed',scene.showLabels)
 document.querySelectorAll('#speeds button').forEach(b=>b.setAttribute('aria-pressed',b.textContent==='×'+app.speed));document.querySelectorAll('#colors button').forEach((b,k)=>b.setAttribute('aria-pressed',k===P3.finish))
}
function page(VIEWS,STEPS){
 P3.buttons('#views',Object.keys(VIEWS),n=>{const v=VIEWS[n];cam_.follow=cam_.auto=false;Object.assign(view,{az:v.az,el:v.el,dist:v.dist*(stage.clientWidth<520?1.35:1),at:(typeof v.at==='function'?v.at():v.at).slice()});marks()})
 P3.buttons('#speeds',['×1','×2','×4'],n=>{app.speed=+n.slice(1);marks()});P3.buttons('#colors',['Clay','Sage','Graphite'],n=>{P3.finish=['Clay','Sage','Graphite'].indexOf(n);marks()})
 $('#steps').innerHTML=STEPS.map(s=>'<li>'+s+'</li>').join('')
 $('#pause').onclick=()=>{app.paused=!app.paused;marks()};$('#follow').onclick=()=>{cam_.follow=!cam_.follow;cam_.auto=cam_.follow;marks()};$('#labels').onclick=()=>{scene.showLabels=!scene.showLabels;marks()}
 $('#plus').onclick=()=>{cam_.auto=false;P3.zoom(1/1.2)};$('#minus').onclick=()=>{cam_.auto=false;P3.zoom(1.2)}
 stage.addEventListener('pointermove',e=>{if(e.buttons)cam_.auto=false});stage.addEventListener('wheel',()=>{cam_.auto=false})
}
// ---- the hall
const solids=[],solid=(x0,y0,x1,y1,z0,z1)=>{const s=[x0,y0,x1,y1,z0,z1];solids.push(s);return s}
const G=9810,MAT={x0:180,x1:860,y0:-480,y1:260,h:8},HEELS=280,ROW0=-2090,PULLMAX=4
solid(900,-1360,1010,710,0,2300);solid(-2510,-1360,-2400,710,0,2300);solid(-2400,600,900,710,0,2300);solid(-2400,-1360,900,-1250,0,2300)
solid(-620,-1250,560,-930,0,430);                            // a bench with a closed front, against the south wall
solid(700,420,860,580,0,560)                                 // the umbrella stand
const FURNITURE=solids.map(s=>[(s[0]+s[2])/2,(s[1]+s[3])/2,0,(s[2]-s[0])/2,(s[3]-s[1])/2])
const onMat=(x,y)=>x>MAT.x0&&x<MAT.x1&&y>MAT.y0&&y<MAT.y1
const floorAt=(x,y)=>{const d=Math.min(x-MAT.x0,MAT.x1-x,y-MAT.y0,MAT.y1-y);return d<=0?0:d>=16?MAT.h:MAT.h*d/16}
bot.ground=floorAt
const FLOORS={tiles:{sole:.45,upper:.35},boards:{sole:.55,upper:.4}},COIR={sole:.6,upper:.55}
let floorKind='tiles'
const muAt=(x,y,k)=>(onMat(x,y)?COIR:FLOORS[floorKind])[k]

// ---- the shoes. A shoe's own frame: x towards the toes, y to its left, z up from the floor, origin under its middle.
const KIND={
 trainer:{a:'trainers',one:'trainer',L:[282,304],w:.355,H:72,S:28,m:[.29,.4]},runner:{a:'running shoes',one:'running shoe',L:[262,290],w:.35,H:66,S:32,m:[.22,.3]},
 child:{a:'children’s shoes',one:'child’s shoe',L:[178,206],w:.385,H:50,S:20,m:[.13,.2]},loafer:{a:'loafers',one:'loafer',L:[262,290],w:.34,H:54,S:16,m:[.25,.36]},
 ankle:{a:'ankle boots',one:'ankle boot',L:[278,300],w:.355,H:102,S:26,m:[.42,.58]},boot:{a:'winter boots',one:'winter boot',L:[292,310],w:.37,H:112,S:34,m:[.88,1.12],shaft:235}}
const OUTLINE=[[-.5,0],[-.47,.21],[-.37,.32],[-.2,.31],[0,.34],[.18,.44],[.32,.43],[.43,.31],[.485,.15],[.5,-.03],[.47,-.2],[.4,-.36],[.27,-.49],[.12,-.5],[-.02,-.43],[-.2,-.35],[-.37,-.33],[-.47,-.2]]   // the right shoe; its inner side is its left
function smoothLoop(P,n){const o=[],m=P.length;for(let k=0;k<m;k++)for(let j=0;j<n;j++){const t=j/n,[a,b,c,d]=[P[(k+m-1)%m],P[k],P[(k+1)%m],P[(k+2)%m]];o.push([0,1].map(q=>.5*(2*b[q]+(c[q]-a[q])*t+(2*a[q]-5*b[q]+4*c[q]-d[q])*t*t+(3*b[q]-a[q]-3*c[q]+d[q])*t*t*t)))}return o}
const CUT=55*D
/** The shape of one shoe of a kind, length L, width W: outline, upper, rim, points that touch things, balls that touch other shoes. */
function shape(kind,L,side){
 const K=KIND[kind],W=K.w*L,S=K.S,H=K.H,M=p=>[p[0],side?p[1]:-p[1],p[2]],loop=smoothLoop(OUTLINE,3).map(p=>[p[0]*L,p[1]*W]),top=H/Math.sin(CUT)*1.02,toe=kind==='child'?40:kind==='loafer'?42:kind==='boot'||kind==='ankle'?62:50
 const ridge=x=>{const t=clamp((x/L-.02)/.36,0,1);return top*(1-t)+toe*t-(top-toe)*.16*Math.sin(t*Math.PI)*(kind==='loafer'?1.5:1)},cut=x=>{const t=clamp((x/L+.04)/.17,0,1);return CUT+(Math.PI/2-CUT)*t*t*(3-2*t)}
 const upper=(k,th)=>{const [x,y]=loop[k],ax=clamp(x,-.42*L,.33*L),u=1-Math.cos(th);return M([x+(ax-x)*u,y*(1-u),S+(ridge(Math.max(ax,-.3*L))-S)*Math.sin(th)])}
 const rim=loop.map((p,k)=>p[0]<.125*L?upper(k,cut(p[0])):null),pts=[]
 loop.forEach((p,k)=>{if(k%3===0||(p[0]>.42*L&&k%2===0))pts.push([...M([p[0],p[1],0]),'sole']);if(k%6===0)pts.push([...M([p[0],p[1],S]),'sole']);if(k%5===0&&rim[k])pts.push([...rim[k],'upper']);if(k%4===0&&p[0]>.1*L)pts.push([...upper(k,.75),'upper'])})
 for(const x of [.1,.2,.32])pts.push([x*L,0,ridge(x*L),'upper'])
 const r=.21*W,balls=[];for(const [x,w] of [[-.39,.28],[-.13,.3],[.14,.42],[.36,.3]])for(const y of [-1,1])balls.push([...M([x*L,y*(w*W-r+4),r]),r])
 balls.push([.4*L,0,toe-20,20],[.18*L,0,ridge(.18*L)-26,26],[-.36*L,0,H-24,24],[-.12*L,0,H-26,24])
 if(K.shaft){for(const z of [150,195,K.shaft-32])balls.push([-.2*L,0,z,36]);for(const z of [170,K.shaft])for(let k=0;k<8;k++){const a=k*45*D;pts.push([-.2*L+58*Math.cos(a),50*Math.sin(a),z,'upper'])}}
 return {K,L,W,S,H,loop:loop.map(p=>[p[0],side?p[1]:-p[1]]),raw:loop,upper,rim,ridge,cut,M,pts,balls,com:[-.03*L,0,K.shaft?78:H*.33],heel:[rim[0][0],0,rim[0][2]],size:K.shaft||H}
}
const shoes=[],pairs=[]
const turned=(s,p)=>{const R=s.R;return [R[0]*p[0]+R[3]*p[1]+R[6]*p[2],R[1]*p[0]+R[4]*p[1]+R[7]*p[2],R[2]*p[0]+R[5]*p[1]+R[8]*p[2]]}
const unturned=(s,p)=>{const R=s.R;return [R[0]*p[0]+R[1]*p[1]+R[2]*p[2],R[3]*p[0]+R[4]*p[1]+R[5]*p[2],R[6]*p[0]+R[7]*p[1]+R[8]*p[2]]}
const spot=(s,p)=>add(s.c,turned(s,sub(p,s.g.com)))          // a point of the shoe's own frame, in the room
const upright=s=>s.R[8]>.93,over_=s=>s.R[8]<-.6,headingOf=s=>Math.atan2(s.R[1],s.R[0])/D,wake=s=>{s.asleep=false;s.still=0}
function setR(s){const [w,x,y,z]=s.q;s.R=[1-2*(y*y+z*z),2*(x*y+w*z),2*(x*z-w*y),2*(x*y-w*z),1-2*(x*x+z*z),2*(y*z+w*x),2*(x*z+w*y),2*(y*z-w*x),1-2*(x*x+y*y)]}
const spinInv=(s,t)=>{const l=unturned(s,t);return turned(s,[l[0]*s.inv[0],l[1]*s.inv[1],l[2]*s.inv[2]])}
const speedAt=(s,r)=>add(s.v,cross(s.w,r))
function kick(s,r,J){for(let k=0;k<3;k++)s.v[k]+=J[k]/s.m;const w=spinInv(s,cross(r,J));for(let k=0;k<3;k++)s.w[k]+=w[k]}
const give=(s,r,n)=>1/s.m+dot3(cross(spinInv(s,cross(r,n)),r),n)
let pushSum=0,posts=[]                                                // what of the robot can touch a shoe: upright posts {p,v,r,z0,z1}
function contacts(s,h,list){
 const g=s.g,add1=(r,n,depth,mu,vs=[0,0,0],o=null,ro=null)=>{
  const t1=norm(Math.abs(n[2])<.7?cross(n,[0,0,1]):cross(n,[1,0,0])),t2=cross(n,t1),e=v=>1/(give(s,r,v)+(o?give(o,ro,v):0)),rel=dot3(sub(speedAt(s,r),o?speedAt(o,ro):vs),n)
  list.push({s,r,n,t1,t2,mu,vs,o,ro,en:e(n),e1:e(t1),e2:e(t2),jn:0,j1:0,j2:0,want:Math.max(Math.min(.15*Math.max(0,depth-.3)/h,300),rel<-300?-.12*rel:0)})}
 const near=solids.filter(b=>s.c[0]>b[0]-250&&s.c[0]<b[2]+250&&s.c[1]>b[1]-250&&s.c[1]<b[3]+250)
 if(s.c[2]<260)for(const q of g.pts){
  const r=turned(s,[q[0]-g.com[0],q[1]-g.com[1],q[2]-g.com[2]]),x=s.c[0]+r[0],y=s.c[1]+r[1],z=s.c[2]+r[2],f=floorAt(x,y)
  if(z<f+.2)add1(r,[0,0,1],f-z,muAt(x,y,q[3]))
  for(const b of near)if(x>b[0]&&x<b[2]&&y>b[1]&&y<b[3]&&z<b[5]){const d=[x-b[0],b[2]-x,y-b[1],b[3]-y,b[5]-z];let k=0;d.forEach((v,j)=>{if(v<d[k])k=j});add1(r,[[-1,0,0],[1,0,0],[0,-1,0],[0,1,0],[0,0,1]][k],d[k],.3)}
 }
 for(const o of shoes){                                      // every pair once: the later one looks, unless the other is asleep
  if(o===s||(o.i>s.i&&!o.asleep))continue;const dx=s.c[0]-o.c[0],dy=s.c[1]-o.c[1],dz=s.c[2]-o.c[2];if(dx*dx+dy*dy+dz*dz>Math.pow((g.L+o.g.L)*.6+(g.K.shaft||o.g.K.shaft?60:0),2))continue
  for(const a of s.wb)for(const b of o.wb){const ex=a[0]-b[0],ey=a[1]-b[1],ez=a[2]-b[2],R=a[3]+b[3],l2=ex*ex+ey*ey+ez*ez;if(l2>=R*R||l2<1)continue;const l=Math.sqrt(l2),n=[ex/l,ey/l,ez/l]
   if(o.asleep&&R-l>1.5&&long(s.v)>25)wake(o);const w=[a[0]-n[0]*a[3],a[1]-n[1]*a[3],a[2]-n[2]*a[3]];add1(sub(w,s.c),n,R-l,.4,[0,0,0],o.asleep?null:o,sub(w,o.c))}
 }
 for(const f of posts){
  if(hyp(f.p[0]-s.c[0],f.p[1]-s.c[1])>g.L*.6+60)continue
  if(s.R[8]>.8){
   if(f.p[2]+f.z0>s.c[2]-g.com[2]+g.H)continue
   const c=unturned(s,sub(f.p,s.c)),x=c[0]+g.com[0],y=c[1];if(Math.abs(x)>g.L/2+30||Math.abs(y)>g.W/2+30)continue
   let best=1e9,bp=null,in_=false;const L=g.loop;for(let k=0,j=L.length-1;k<L.length;j=k++){const a=L[j],b=L[k],dx=b[0]-a[0],dy=b[1]-a[1],t=clamp(((x-a[0])*dx+(y-a[1])*dy)/(dx*dx+dy*dy),0,1),px=a[0]+dx*t,py=a[1]+dy*t,d=hyp(x-px,y-py);if(d<best){best=d;bp=[px,py]}if((a[1]>y)!==(b[1]>y)&&x<dx*(y-a[1])/dy+a[0])in_=!in_}
   const pen=in_?f.r+best:f.r-best;if(pen<=0)continue;const w=norm(in_?[x-bp[0],y-bp[1],0]:[bp[0]-x,bp[1]-y,0]);add1(turned(s,[bp[0]-g.com[0],bp[1],Math.min(22,g.H*.4)-g.com[2]]),turned(s,w),Math.min(pen,6),.3,f.v);list[list.length-1].post=true
  }else for(const a of s.wb){const ex=a[0]-f.p[0],ey=a[1]-f.p[1],l=hyp(ex,ey),R=a[3]+f.r;if(l>=R||l<1||a[2]-a[3]>f.p[2]+f.z1)continue;const n=[ex/l,ey/l,0];add1([-n[0]*a[3]+a[0]-s.c[0],-n[1]*a[3]+a[1]-s.c[1],a[2]-s.c[2]],n,Math.min(6,R-l),.3,f.v);list[list.length-1].post=true}
 }
}
function physics(h){
 const list=[]
 for(const s of shoes){if(s.ext.length)wake(s);if(!s.wb||!s.asleep)s.wb=s.g.balls.map(b=>{const w=spot(s,b);return [w[0],w[1],w[2],b[3]]})}
 for(const s of shoes){
  if(s.asleep)continue;s.v[2]-=G*h
  for(const e of s.ext){                                    // held by the crook's cord, or by the mouse
   const r=turned(s,sub(e.p,s.g.com)),w=add(s.c,r),v=speedAt(s,r),A=add(e.at,scl(sub(e.to,e.at),e.u)),va=scl(sub(e.to,e.at),1/TICK);let F
   if(e.rope){const d=sub(A,w),l=long(d),n=scl(d,1/l),T=l>e.rope?Math.max(0,350*(l-e.rope)+8*dot3(sub(va,v),n)):0;e.T=Math.min(T,PULLMAX*1000);F=scl(n,e.T)}
   else{F=[0,1,2].map(k=>s.m*(900*(A[k]-w[k])+38*(va[k]-v[k])));const l=long(F);if(l>16000)F=scl(F,16000/l)}
   e.u=Math.min(1,e.u+h/TICK);kick(s,r,scl(F,h))
  }
  contacts(s,h,list)
 }
 for(let it=0;it<9;it++)for(const c of list){
  const {s,r,o,ro}=c,push=(n,dj)=>{const J=scl(n,dj);kick(s,r,J);if(o)kick(o,ro,scl(J,-1))},rel=n=>dot3(sub(speedAt(s,r),o?speedAt(o,ro):c.vs),n)
  const j=Math.max(0,c.jn+(c.want-rel(c.n))*c.en),d=j-c.jn;c.jn=j;if(d)push(c.n,d)
  const m=c.mu*c.jn;let a1=c.j1-rel(c.t1)*c.e1,a2=c.j2-rel(c.t2)*c.e2;const l=hyp(a1,a2);if(l>m){a1*=m/l;a2*=m/l}
  const d1=a1-c.j1,d2=a2-c.j2;c.j1=a1;c.j2=a2;if(d1||d2)push(add(scl(c.t1,d1),scl(c.t2,d2)),1)
 }
 for(const c of list)if(c.post)pushSum+=c.jn/h
 for(const s of shoes){
  if(s.asleep)continue
  const calm=long(s.v)<45&&long(s.w)<.7&&!s.ext.length,k=1-(calm?9:.8)*h;for(let a=0;a<3;a++){s.c[a]+=s.v[a]*h;s.w[a]*=k;if(calm&&a<2)s.v[a]*=1-3*h}
  const [w,x,y,z]=s.q,[a,b,c]=s.w.map(v=>v*h/2);s.q=[w-a*x-b*y-c*z,x+a*w+b*z-c*y,y+b*w+c*x-a*z,z+c*w+a*y-b*x];const l=hyp(...s.q);s.q=s.q.map(v=>v/l);setR(s)
  if(long(s.v)<14&&long(s.w)<.16&&!s.ext.length){s.still+=h;if(s.still>.3){s.asleep=true;s.v=[0,0,0];s.w=[0,0,0]}}else s.still=0
 }
}
const stepAll=()=>{for(const s of shoes)for(const e of s.ext)e.u=0;physics(TICK/2);physics(TICK/2)}

// ---- a new heap
const COLOURS={trainer:[['red','#b5402f'],['blue','#33608a'],['white','#e9e6de'],['green','#4d7a57']],runner:[['orange','#dd7a34'],['grey','#7c868c'],['teal','#2f8a8a']],child:[['yellow','#e2b53c'],['pink','#d9788f'],['light blue','#6fa8c9']],loafer:[['brown','#7a4e30'],['black','#2c2b2d']],ankle:[['tan','#a8743f'],['dark brown','#4f3626']],boot:[['black','#26282b'],['olive','#59603f']]}
const wild={boots:false,many:false}
function newHeap(){
 app.job=null;Object.assign(state,{busy:false,done:false,time:0,talk:[],log:[],peak:0,pull:0});crook.state='park';crook.rope=null;posts=[];state.cur=ROW0
 for(let go_=0;go_<12;go_++){
  shoes.length=0;pairs.length=0
  const n=wild.many?6:Math.floor(ran(3,5)),list=[];if(wild.boots)list.push('boot');while(list.length<n)list.push(pickOf(['trainer','trainer','runner','child','loafer','ankle']))
  const used={};for(const kind of list){let c,t=0;do c=pickOf(COLOURS[kind]);while(used[kind+c[0]]&&t++<20);if(used[kind+c[0]])continue;used[kind+c[0]]=1
   const K=KIND[kind],L=ran(...K.L),m=ran(...K.m),p={kind,colour:c[1],name:c[0]+' '+K.a,one:c[0]+' '+K.one,L,W:K.w*L,m,x:null,shoes:[]};pairs.push(p)
   for(const side of [0,1]){const g=shape(kind,L,side),h=K.shaft?160:K.H,I=(a,b)=>12/(m*(a*a+b*b));const s={i:0,pair:p,side,g,m,inv:[I(p.W*.8,h),I(L*.85,h),I(L*.85,p.W*.8)],c:[0,0,0],q:[1,0,0,0],v:[0,0,0],w:[0,0,0],R:[1,0,0,0,1,0,0,0,1],ext:[],asleep:false,still:0,note:'',tries:0,placed:false,name:(side?'right ':'left ')+p.one};p.shoes.push(s);shoes.push(s)}}
  state.cur=Math.max(ROW0,-840-pairs.reduce((a,p)=>a+p.W*2+80,0))                 // the row ends near the heap, so that no way is longer than it has to be
  for(let k=shoes.length-1;k>0;k--){const j=Math.floor(rnd()*(k+1));[shoes[k],shoes[j]]=[shoes[j],shoes[k]]}
  shoes.forEach((s,k)=>{s.i=k;const boot=s.g.K.shaft,yaw=ran(-180,180),roll=boot?ran(-90,90):ran(-55,55),a=quatOf([0,0,1],yaw),b=quatOf([1,0,0],roll),q=[a[3]*b[3]-a[2]*b[2],a[3]*b[0]-a[2]*b[1],a[3]*b[1]+a[2]*b[0],a[2]*b[3]+a[3]*b[2]];s.q=q;setR(s)
   s.c=[boot?ran(430,740):ran(-240,700),boot?ran(-420,260):ran(-740,270),150+k*70];s.v=[ran(-300,150),ran(-250,250),-200];s.w=[ran(-3,3),ran(-3,3),ran(-4,4)];s.wb=null})
  let t=0;for(;t<9&&!shoes.every(s=>s.asleep);t+=TICK)stepAll()
  for(const s of shoes)if(!s.asleep){s.asleep=true;s.v=[0,0,0];s.w=[0,0,0]}
  state.tries_=go_+1;if(shoes.every(s=>s.c[0]>-360&&s.c[0]<860&&s.c[1]>-900&&s.c[1]<470&&s.c[2]<330&&s.c[2]>5&&spotLow(s)>-9)||go_===11)if(go_===11||!shoes.some(over_))break                         // none starts upside down: the crook has nothing to hold on to there. The page says so
 }
 P3.teleport(...DOCK);set.height=34;bot.z=0
}
const spotLow=s=>{let m=1e9;for(const q of s.g.pts){const w=spot(s,q);m=Math.min(m,w[2]-floorAt(w[0],w[1]))}return m}
const DOCK=[-700,-560,20]
let SLIM=140,snug=2                                         // room it wants on either side of its middle, and round it when it stands; less when it is stuck
const squeeze=n=>{SLIM=[140,128,118][Math.min(n,2)];snug=[2,-8,-16][Math.min(n,2)]}

// ---- where the robot can stand and what its claw can reach. Two add-ons in front: a cupped bumper, and a crook on a cord.
const crook={state:'park',s:null,p:null,rope:null,at:[0,0,0]}  // park: on its peg; claw: held; on: over an edge of shoe s at p; loose: lying on the floor
const GRIPP=[65.2,0,12],EYE=[158,-15,42],CORD=155,CUP=[[168,8],[168,-38]],CUPR=7,FEET=legs.map((_,i)=>home(i))
const canReach=(b,z,claw=50)=>P3.reach(0,[b[0]-LEAN[0],b[1]-LEAN[1],z-set.height],GRIPP,claw,-90,-150,-8)
const ABOVE=[[0,46],[12,46],[24,46],[-10,46],[0,38],[14,38],[28,38],[-10,38],[38,34],[14,30],[0,30]],aboveOf=(b,z)=>ABOVE.find(o=>canReach([b[0]+o[0],b[1]],z+o[1]))
const spotMemo=new Map(),GRID=[];for(const x of [132,138,144,150,156,162])for(const y of [58,66,50,74,82])GRID.push([x,y])
const spotsAt=z=>{const e=Math.max(6,Math.round(z/6)*6);if(!spotMemo.has(e))spotMemo.set(e,GRID.filter(b=>canReach(b,e)&&aboveOf(b,e)&&canReach([b[0]-6,b[1]],e,15)&&canReach([b[0]+4,b[1]],e,15)));return spotMemo.get(e)}
// at rest the crook lies across the bumper, wound in on its cord, with the end of its handle where the claw can take it
const PARKB=[166,162,158,170,154,174].flatMap(x=>[60,66,72,78].flatMap(y=>[14,20,26].map(z=>[x,y,z]))).find(b=>P3.reach(0,b,GRIPP,15,-90,-150,-8)&&P3.reach(0,b,GRIPP,50,-90,-150,-8)&&P3.reach(0,[b[0],b[1],b[2]+26],GRIPP,50,-90,-150,-8)),parkQ=(up,c)=>P3.reach(0,[PARKB[0],PARKB[1],PARKB[2]+up],GRIPP,c,-90,-150,-8)
/** The rectangle a shoe takes up on the floor. */
function rectOf(s){if(s.rect&&s.asleep&&s.rectAt===s.c[0]+s.c[1]*7+s.R[0]*99)return s.rect;const a=headingOf(s),u=ways(a),v=[-u[1],u[0]];let x0=1e9,x1=-1e9,y0=1e9,y1=-1e9;for(const q of s.g.pts){const w=spot(s,q);if(w[2]>140)continue;const x=w[0]*u[0]+w[1]*u[1],y=w[0]*v[0]+w[1]*v[1];x0=Math.min(x0,x);x1=Math.max(x1,x);y0=Math.min(y0,y);y1=Math.max(y1,y)}const cx=(x0+x1)/2,cy=(y0+y1)/2;s.rectAt=s.c[0]+s.c[1]*7+s.R[0]*99;return s.rect=[cx*u[0]+cy*v[0],cx*u[1]+cy*v[1],a,(x1-x0)/2,(y1-y0)/2]}
const things=(skip)=>[...FURNITURE,...shoes.filter(s=>s!==skip&&!s.held).map(rectOf)]
const cupFree=(pose,T)=>[[172,14],[172,-44],[150,-15]].every(q=>{const w=toWorld(pose,q);return T.every(r=>away(w,r)>Math.min(3,snug))})
const stands=(pose,T,m)=>fits(pose,T,m)&&cupFree(pose,T)
/** Is the standing robot clear of the shoe it is about to work on? */
function ownClear(pose,s,m){for(const q of s.g.pts){const w=spot(s,q),b=toBody(pose,w);if(b[0]<98+m&&b[0]>-95&&Math.abs(b[1])<60+m)return false;for(const f of FEET)if(hyp(b[0]-f[0],b[1]-f[1])<13+m)return false;if(w[2]<75&&b[0]>140&&b[0]<178+m&&b[1]>-48-m&&b[1]<18+m)return false}return true}
const HANDLE=100,gripAt=(w,n)=>{const x=w[0]+n[0]*HANDLE,y=w[1]+n[1]*HANDLE,f=floorAt(x,y);return [x,y,clamp(w[2]-4,f+13,f+88)]}   // the crook has a handle of 100 mm: the claw holds its end
/** The nearest place to stand for each side it could come from. */
function standFor(w,n,T,s){
 const all=[];const u=bearing([0,0],n),g=gripAt(w,n)
 for(const da of [0,-12,12,-25,25,-40,40,-55,55]){let best=null;const a=u+180+da;for(const b of spotsAt(g[2]-floorAt(g[0],g[1]))){
  const pose=poseFor(g,a,b);if(!ownClear(pose,s,4)||!stands(pose,T,snug))continue
  const q=[-150,-100,-55].map(x=>toWorld(pose,[x,0])).find(q=>stands([q[0],q[1],a],T,snug));if(!q)continue
  const l=hyp(q[0]-sim.pose[0],q[1]-sim.pose[1])
  const cost=l+Math.abs(da)*4;if(!best||cost<best.cost)best={pose,pre:[q[0],q[1],a],cost,g,a}}if(best)all.push(best)}
 return all
}
/** Places on a shoe where the crook can drop over an edge from above: the rim of an upright one, the upper edge of the sole of one that lies on its side. */
function edgesOf(s){
 const g=s.g,L=g.loop
 if(s.R[8]>.8){if(g.K.shaft)return [];return [{p:g.heel,n:[-1,0,0],heel:true},...g.rim.map((p,k)=>p&&k%4===0&&p[0]<-.33*g.L&&Math.abs(p[1])>6?{p,n:norm([-.6,p[1]/g.W*2.2,0]),heel:true,beside:true}:p&&g.H<80&&k%4===0&&p[0]<-.05*g.L?{p,n:[0,Math.sign(p[1]),0],flank:true}:null).filter(Boolean)]}
 if(s.R[8]<-.75)return []
 const hi=s.R[5]>0?1:-1;return L.map((p,k)=>k%2===0&&Math.sign(p[1])===hi&&Math.abs(p[0])<.38*g.L?{p:[p[0],p[1]*.98,g.S*.9],n:[0,0,-1],edge:true}:null).filter(Boolean)
}
const covered=(s,w,g)=>shoes.some(o=>o!==s&&o.wb.some(b=>[[w[0],w[1],w[2]+12],[w[0],w[1],w[2]+40],[g[0],g[1],g[2]+25],g,scl(add(w,g),.5),add(scl(add(w,g),.5),[0,0,30])].some(q=>long(sub(q,b))<b[3]+8)))
const pressed=s=>shoes.filter(o=>o!==s&&o.c[2]>s.c[2]+14&&o.wb.some(b=>s.wb.some(a=>b[2]>a[2]&&long(sub(a,b))<a[3]+b[3]+2)))    // what lies on it
function hitchAt(s,far,heelOnly){
 const T=things(s),all=[]
 for(const e of edgesOf(s)){
  if(heelOnly&&!e.heel)continue;const w=spot(s,e.p),d=turned(s,e.n),h=hyp(d[0],d[1]);if(w[2]>122||w[2]<18||h<.45)continue
  const n=[d[0]/h,d[1]/h,0];if(covered(s,w,gripAt(w,n)))continue
  for(const st of standFor(w,n,T,s))all.push({...st,...e,cost:st.cost+(e.heel&&!e.beside?-300:0)+(e.edge?Math.abs(e.p[0])*3:0)+(e.flank?500:0)+rnd()*700*s.fails})
 }
 all.sort((a,b)=>a.cost-b.cost);if(!far)return all[0]||null
 const A=things(),F=way(sim.pose,null,A);for(const c of all){const l=Math.min(...[0,-90,-180,-270].map(x=>F(toWorld(c.pre,[x,0]))-x));c.cost+=l<1e8?l-hyp(c.pre[0]-sim.pose[0],c.pre[1]-sim.pose[1]):5000}   // places in a pocket behind the shoes come last
 all.sort((a,b)=>a.cost-b.cost);let n=0;for(const c of all){if(n++>=(all.length>30?16:12))break;if(way(sim.pose,c.pre,A))return c}      // the cheapest one that it can walk to
 return all.length>16?all.slice(16).filter((_,k)=>k%6===0).slice(0,10).find(c=>way(sim.pose,c.pre,A))||null:null
}

// ---- moving the arm
const reachTo=(p,claw)=>P3.reach(0,back(P3.robotBase(),p),GRIPP,claw,-90,-150,-8),clawAt=()=>at(P3.legFrames()[0][2],GRIPP),eyeAt=()=>at(P3.robotBase(),EYE)
function* handOver(p,claw){const M=P3.robotBase();for(const o of ABOVE){const q=reachTo([p[0]+M[0]*o[0],p[1]+M[1]*o[0],p[2]+o[1]],claw);if(q){yield* P3.armVia(q,190);return true}}return false}
const handTo=(p,claw,v)=>handLine(clawAt(),p,claw,reachTo,v)
function* parkCrook(){if(crook.state!=='claw')return;yield* P3.armVia(parkQ(26,15),200);yield* P3.arm(parkQ(0,15),150);crook.state='park';yield* P3.arm(parkQ(0,50),240);yield* P3.arm(parkQ(26,50),200)}
function* plant(){if(sim.arm){yield* parkCrook();yield* P3.plantLeg()}}
const letLoose=()=>{if(crook.state!=='on')return;crook.at=spot(crook.s,crook.p);crook.s.ext=crook.s.ext.filter(e=>e!==crook.rope);crook.rope=null;crook.state='loose'}
/** Walk to a shoe and put the crook over an edge of it. */
function* hitch(s,st,text){
 const was=s.c.slice();say(text);state.what='Walking to a shoe';if(!(yield* go(st.pre,()=>things(),110))){state.log.push('no way there');return false}
 yield* P3.walk(st.pose,55,2.5,1.2);if(long(sub(s.c,was))>15){state.log.push('it moved '+Math.round(long(sub(s.c,was))));return false}
 state.what='Hooking on';yield* armUp(st.pose);yield* P3.armVia(parkQ(26,50),230);yield* P3.arm(parkQ(0,50),160);yield* P3.arm(parkQ(0,15),240);crook.state='claw';yield* P3.arm(parkQ(26,15),160)
 if(!(yield* handOver(st.g,15))||(yield* handTo(st.g,15,95),long(sub(clawAt(),st.g))>14)){state.log.push('no way down '+st.g.map(Math.round));yield* plant();return false}
 crook.state='on';crook.s=s;crook.p=st.p;crook.edge=!!st.edge;crook.heel=!!st.heel;const w=eyeAt();crook.rope={p:st.p,at:w,to:w,u:0,rope:CORD,T:0};s.ext.push(crook.rope);yield* P3.wait(.1);yield* P3.arm([...sim.arm.q.slice(0,3),50],220);yield* handTo(add(clawAt(),[0,0,34]),50,120);yield* plant();return true
}
/** Take the crook again, off the shoe or off the floor, and hang it on its peg. */
function* unhook(){
 if(crook.state==='loose')while(crook.state==='loose')yield
 if(crook.state==='park')return true
 state.what='Taking the crook off'
 for(let n=0;n<4;n++){
  if(crook.state!=='on')break;const s=crook.s,w=spot(s,crook.p),near=s;let best=null
  const u=bearing(w,sim.pose),T=things(near)
  for(const da of [0,12,-12,25,-25,40,-40,60,-60,80,-80,105,-105])for(const b of spotsAt(gripAt(w,[...ways(u),0])[2]-floorAt(w[0],w[1]))){const nn=[...ways(u+da),0],g=gripAt(w,nn),pose=poseFor(g,u+da+180,b);if(near&&!ownClear(pose,near,3)||!stands(pose,T,1))continue;const c=hyp(pose[0]-sim.pose[0],pose[1]-sim.pose[1])+Math.abs(da)*3;if(!best||c<best.c)best={pose,c,g}}
  if(!best){const q=[[-120,0],[-90,80],[-90,-80]].map(q=>toWorld(sim.pose,q)).find(q=>fits([q[0],q[1],sim.pose[2]],T,2));if(!q)break;yield* P3.walk([q[0],q[1],sim.pose[2]],60,6,4);if(s)yield* P3.wait(.3);continue}
  yield* P3.walk(best.pose,60,3,1.5);yield* armUp(best.pose)
  if((yield* handOver(best.g,50))&&(yield* handTo(best.g,50,110),long(sub(clawAt(),best.g))<16)){yield* P3.arm([...sim.arm.q.slice(0,3),15],220);letLoose();crook.state='claw';yield* handTo(add(clawAt(),[0,0,42]),15,110);yield* plant();return true}
  yield* plant()
 }
 if(crook.state==='on'){state.log.push('crook shaken off');letLoose()}while(crook.state==='loose')yield;return true
}
/** Walk backwards along points with a shoe on the cord. 'ok', 'hard' (it takes more than 4 N), 'free' (it tipped upright and the crook came off) or 'stuck'. */
function* tow(pts,top=85,line=null){
 const s=crook.s;let hard=0;state.what='Pulling, walking backwards'
 for(let k=0;k<pts.length;k++){let last=1e9,slow=0;for(;;){
  if(crook.state!=='on'){sim.order=[0,0,0];while(!P3.still())yield;return 'free'}
  const end=k===pts.length-1,on=end&&line!==null,trim=on&&sim.pose[1]-pts[k][1]<480,p=trim?[s.c[0]-15-clamp(wrap(headingOf(s)-90),-40,40)*2.6,sim.pose[1]-150]:on?[Math.max(-2235,line-15-clamp((s.c[0]-line)*1.1+30,-60,260)),sim.pose[1]-280]:pts[k],c=spot(s,crook.p),d=on?Math.max(0,sim.pose[1]-pts[k][1]):hyp(p[0]-sim.pose[0],p[1]-sim.pose[1]);if(d<(end?6:50))break
  if(state.trace&&on&&Math.abs(sim.pose[1]-(state.tr||1e9))>140){state.tr=sim.pose[1];console.log('  lane y',state.tr.toFixed(0),'rob dx',(sim.pose[0]-line).toFixed(0),'hd',wrap(sim.pose[2]-90).toFixed(0),'shoe dx',(s.c[0]-line).toFixed(0),'deg',wrap(headingOf(s)-90).toFixed(0),'y',s.c[1].toFixed(0))}
  const w=toBody(sim.pose,c),want=bearing(sim.pose,c)+Math.asin(clamp(15/hyp(...w),-.5,.5))/D,da=wrap(want-sim.pose[2]),v=Math.min(top,d*2.4+8)*(Math.abs(da)>50?.25:1),e=(bearing(sim.pose,p)-sim.pose[2])*D
  const F=crook.rope.T;hard=F>PULLMAX*985?hard+TICK:Math.max(0,hard-TICK);if(hard>.8){sim.order=[0,0,0];yield* P3.wait(.3);return 'hard'}
  const f=F>3400?.15:1;sim.order=P3.rein([v*f*Math.cos(e),v*f*Math.sin(e),clamp(da*2.2,-45,45)]);if(d<last-.02){last=d;slow=0}else if((slow+=TICK)>6){sim.order=[0,0,0];return 'stuck'}
  yield}}
 sim.order=[0,0,0];while(!P3.still())yield;return 'ok'
}
const KP=[.4,12,1.2,.2,16],ROW_E=-420,LANE=110,stageAt=x=>x>-770?-740:-1050,APRON=[];for(let x=-900;x<=700;x+=100)for(let y=-800;y<=100;y+=100)APRON.push([x,y])
/** The place of a pair in the row is given out when its first shoe sets off. */
function slotOf(s){const p=s.pair;if(!p.x){p.x=[state.cur+p.W/2,state.cur+p.W*1.5+22];state.cur+=p.W*2+22+58}return p.x[s.side]}
const heelEnd=s=>spot(s,[-s.g.L/2,0,0]),miss=s=>{const h=heelEnd(s),x=slotOf(s);return {dx:s.c[0]-x,hx:h[0]-x,dy:h[1]-HEELS,deg:wrap(headingOf(s)-90)}}
const good=(s,k=1)=>{const m=miss(s);return upright(s)&&Math.abs(m.hx)<13*k&&Math.abs(m.dx)<13*k&&Math.abs(m.dy)<13*k&&Math.abs(m.deg)<6*k}
/** Push it by the heel to its place. The cup holds the heel at two points. */
function* shove(s){
 const x=slotOf(s);state.what='Pushing it into the row';let idle=0,lastY=-1e9,hard=0;const d0=Math.abs(miss(s).dx)
 for(let t=0;t<70;t+=TICK){
  const m=miss(s),h=headingOf(s),left=-m.dy;if(left<=1.5)break
  if(!upright(s)||Math.abs(m.dx)>Math.max(75,d0+30)||Math.abs(m.deg)>32){state.log.push('off course');break}
  if(state.trace&&Math.round(t/TICK)%240===0)console.log('   push',m.hx.toFixed(0),m.dx.toFixed(0),m.dy.toFixed(0),m.deg.toFixed(1),'rob',toBody(sim.pose,heelEnd(s)).map(Math.round).join(),(sim.pose[2]-90).toFixed(1))
  const e=wrap(90-h),b=toBody(sim.pose,heelEnd(s)),gap=b[0]-166,off=b[1]+15
  if(gap>6){const da=wrap(h-sim.pose[2]);sim.order=P3.rein([Math.abs(off)<9&&Math.abs(da)<8?Math.min(80,gap*2+8):0,clamp(off*2.6,-50,50),clamp(da*2.4,-36,36)])}
  else{                                                     // two points hold the heel, so shoe and robot move as one, as long as the push goes roughly along the shoe and turns are wide
   const v=Math.min(Math.abs(m.deg)>3.5?50:80,10+left*.8),turn=clamp(e*KP[2],-KP[3]*v,KP[3]*v),a=(h+clamp(wrap(90+clamp(m.dx*KP[0],-KP[1],KP[1])*clamp((left-8)/30,0,1)-h),-KP[4],KP[4])-sim.pose[2])*D,c=toBody(sim.pose,s.c)
   sim.order=P3.rein([v*Math.cos(a)+turn*D*c[1],v*Math.sin(a)-turn*D*c[0]+clamp(off*.5,-6,6),turn])}
  hard=state.push>PULLMAX?hard+TICK:0;if(hard>.6){state.log.push('push too hard');break}
  if(-left>lastY+1){lastY=-left;idle=0}else if((idle+=TICK)>8){state.log.push('push idle '+[left,off,gap].map(Math.round));break}
  yield}
 sim.order=[0,0,0];while(!P3.still())yield;yield* backOff(70,things(s));const m=miss(s);state.log.push('in '+[m.hx,m.dx,m.dy,m.deg].map(v=>v.toFixed(1)));return good(s)
}
/** Nothing is free to hook: push one shoe aside with the bumper, to where there is room, so that others come free. */
function* nudge(only=shoes){
 const A=things(),C=[];let best=null
 for(const s of only){
  if(s.placed||s.g.K.shaft||(s.nudged||0)>(only.length===1||!upright(s)?4:2))continue;const mix_=shoes.filter(o=>o!==s&&!o.placed&&!o.g.K.shaft&&o.wb.some(b=>s.wb.some(a=>long(sub(a,b))<a[3]+b[3]+3)));if([s,...mix_].reduce((a,o)=>a+need(o),0)>PULLMAX*1.25)continue;const T=[...FURNITURE,...shoes.filter(o=>o!==s&&!mix_.includes(o)).map(rectOf)]
  const tight=!upright(s)&&clearance(s.c,FURNITURE)<520      // on its side close to a wall: a push near one end turns it round, so that the edge faces the room
  const nz=turned(s,[0,0,-1]),turn_=Math.sign(nz[0]*(-350-s.c[1])-nz[1]*(-250-s.c[0]))||1
  for(const off of tight?[-turn_*.32*s.g.L]:[0])for(let k=0;k<16;k++){if(off&&Math.abs(Math.sin((k*22.5-headingOf(s))*D))<.5)continue;const f=k*22.5,u=ways(f);let e=0;for(const q of s.g.pts){const w=spot(s,q);e=Math.max(e,-((w[0]-s.c[0])*u[0]+(w[1]-s.c[1])*u[1]))}
   const p0=toWorld([s.c[0],s.c[1],f],[-e-190,15+off]),pose=[p0[0],p0[1],f];if(!stands(pose,[...T,...mix_.map(rectOf)],0))continue;let room=0;for(let d=60;d<=260;d+=40){if(clearance([s.c[0]+u[0]*(d+60),s.c[1]+u[1]*(d+60)],T)<75)break;const q=[pose[0]+u[0]*d,pose[1]+u[1]*d,f];if(!fits(q,T,-10))break;const e_=[s.c[0]+u[0]*d,s.c[1]+u[1]*d],w0=clearance(s.c,FURNITURE),w1=clearance(e_,FURNITURE);if(e_[1]<-760&&u[1]<-.2||(off?d>140:w1<270&&w1<w0+40))break;room=d}
   if(room<100)continue;const c=hyp(p0[0]-sim.pose[0],p0[1]-sim.pose[1])*.5-room*3+(s.nudged||0)*600+hyp(s.c[0]+u[0]*room+250,s.c[1]+u[1]*room+350)*(off?4:1.2)   /* towards the open floor, never into a corner */;C.push({s,pose,u,room,c,f})}}
 C.sort((a,b)=>a.c-b.c);const F=way(sim.pose,null,A);best=C.filter(c=>F(toWorld(c.pose,[-120,0]))<1e8||F(toWorld(c.pose,[-220,0]))<1e8).slice(0,8).find(c=>way(sim.pose,c.pose,A))||C.slice(0,6).find(c=>way(sim.pose,c.pose,A))
 if(!best)return false
 const {s,pose,u,room}=best;s.nudged=(s.nudged||0)+1;state.what='Making room';say(only.length===1?'The '+s.name+' slides along instead of tipping over. It pushes it with the bumper, to try from another side.':only===shoes?'Nothing else is free to hook. It pushes the '+s.name+' aside with its bumper, to get at the others.':'One shoe lies on another. It pushes the '+s.name+' with its bumper, to get them apart.')
 if(!(yield* go(pose,()=>things(),110)))return false;const c0=s.c.slice();let hard=0
 for(let t=0;t<12&&hyp(s.c[0]-c0[0],s.c[1]-c0[1])<room;t+=TICK){const da=wrap(best.f-sim.pose[2]);sim.order=P3.rein([45,0,clamp(da*2,-20,20)]);hard=state.push>PULLMAX?hard+TICK:0;if(hard>.5||hyp(sim.pose[0]-pose[0],sim.pose[1]-pose[1])>room+110)break;yield}
 sim.order=[0,0,0];while(!P3.still())yield;state.log.push('nudged '+s.name+' '+Math.round(hyp(s.c[0]-c0[0],s.c[1]-c0[1])));yield* backOff(110,things(s));return true
}
/** Shut in between shoes and a wall: it turns to the open floor and shoves its way out, with no more than 4 N. */
function* breakOut(){
 if([[-520,-450,30],[-100,-560,0],[-1500,-450,0]].some(p=>way(sim.pose,p,things(),118)))return false
 state.what='Making room';say('It is shut in between the shoes and the wall. It pushes its way out.');state.log.push('shut in')
 const a0=bearing(sim.pose,[-520,-300]);for(const da of [0,35,-35,70,-70]){
  const from=sim.pose.slice();let hard=0;for(let t=0;t<9&&hyp(sim.pose[0]-from[0],sim.pose[1]-from[1])<420;t+=TICK){const d=wrap(a0+da-sim.pose[2]),q=toWorld(sim.pose,[190,0]);if(clearance(q,FURNITURE)<40&&Math.abs(d)<20)break;sim.order=P3.rein([Math.abs(d)<20?45:0,0,clamp(d*2,-30,30)]);hard=state.push>PULLMAX?hard+TICK:0;if(hard>.5)break;yield}
  sim.order=[0,0,0];while(!P3.still())yield;if(way(sim.pose,[-520,-450,30],things(),118))return true}
 return true
}
const STEPS=['Look at the heap: which shoe is free, which way it lies','Drop the crook over an edge and pull, walking backwards','On its side? Pull at the top edge, so that it tips onto its sole','By the heel to the row, toes to the wall','Off with the crook, and push it in by the heel until the heels line up','Say what was too heavy']
const need=s=>s.m*G/1000*muAt(s.c[0],s.c[1],upright(s)?'sole':'upper'),left_=()=>shoes.filter(s=>!s.placed&&!s.note),mateOf=s=>s.pair.shoes[1-s.side],mouth=()=>at(P3.robotBase(),[60,0,120])
const heavyNote=s=>'about '+(s.m<1?Math.round(s.m*20)*50+' g':s.m.toFixed(1)+' kg')
/** After every success the ones that failed before get a new chance: the heap has changed. */
function again(L){for(const s of L){s.fails=0;s.tries=0;s.nudged=0;s.slid=0;s.shut=0;s.rest=false;s.why=''}state.stuck=0;squeeze(0)}
function* job(){
 state.busy=true;state.done=false;state.time=0;state.peak=0;for(const s of shoes){s.note='';s.tries=0;s.fails=0;s.shut=0;s.nudged=0;s.shoves=0;s.rest=false;s.why='';s.placed=!!s.pair.x&&good(s,2)}state.last=0;state.out=0;state.moves=1;state.stuck=0;squeeze(0)
 yield* plant();if(crook.state==='on'||crook.state==='loose')yield* unhook()
 phase(0);say(shoes.length+' shoes in a heap by the door. The robot looks which ones are free.');yield* P3.wait(1)
 for(let n=0;n<160&&state.time<2700;n++){
  for(let t=0;t<3&&!shoes.every(s=>s.asleep||s.ext.length);t+=TICK)yield
  for(const s of shoes)if(s.placed&&!good(s,1.7)){s.placed=false;s.rough=false;s.fails=0;s.tries=0;s.rest=false;s.shut=0;state.log.push('knocked out of line: '+s.name)}   // it checks the row again before every trip
  const L=left_();if(!L.length)break
  const open_=L.filter(s=>s.shut!==state.moves&&!s.rest),far=true;let best=null
  for(const s of open_){
   if(over_(s)&&s.R[8]<-.75||upright(s)&&s.g.K.shaft)continue
   const st=hitchAt(s,far);if(!st){s.shut=state.moves;continue}
   const c=st.cost+(mateOf(s).placed?-900:0)+(upright(s)?0:250)+(s.g.K.shaft?4000:0)+pressed(s).length*2500+s.fails*900;if(!best||c<best.c)best={s,st,c}
  }
  if(best&&best.s.g.K.shaft&&!L.some(s=>!s.g.K.shaft&&pressed(s).length)){for(const s of L)if(s.g.K.shaft)s.note=heavyNote(s)+': too heavy to stand up, and too tall for the crook';if(L.every(s=>s.g.K.shaft))break;best=null}
  if(!best&&(state.stuck=(state.stuck||0)+1)<4){state.moves++;squeeze(state.stuck);if(state.stuck>0&&(yield* breakOut())){state.stuck=0;state.out=(state.out||0)+1;for(const s of L)s.shut=0;if(state.out<6)continue}if(state.stuck>0&&(yield* nudge())){state.stuck=0;continue}state.log.push('look again');yield* go([[-520,-520,30],[-500,150,-20],[-300,-700,40]][state.stuck-1],()=>things(),110);continue}
  if(!best&&(state.last||0)<2&&L.some(s=>!s.g.K.shaft)){state.last=(state.last||0)+1;state.log.push('all again');again(L);continue}
  if(!best){for(const s of L)if(!s.note)s.note=s.why||(over_(s)&&s.R[8]<-.75?'it lies upside down, and the crook finds no edge':s.g.K.shaft&&upright(s)?heavyNote(s)+', and its top is out of reach':s.g.K.shaft?heavyNote(s)+': too heavy to stand up, and too tall for the crook':pressed(s).length?'something lies on it':upright(s)?'no room to stand beside it':'the edge it would hook faces the wrong way, and there is no room on that side');break}
  if(pressed(best.s).some(o=>!o.g.K.shaft)&&(yield* nudge([best.s,...pressed(best.s)]))){state.moves++;continue}
  const {s,st}=best;state.stuck=Math.max(0,state.stuck-1);s.tries++;s.shut=0
  phase(1);const was_r=s.c.slice();if(!(yield* hitch(s,st,upright(s)?'The '+s.name+' stands on its sole. The crook goes '+(st.heel?'into its heel.':'over its rim.'):'The '+s.name+' lies on its side. The crook goes over the upper edge of its sole.'))){state.log.push('hitch missed');s.fails++;if(long(sub(s.c,was_r))>15)s.tries-=.7;if(s.tries>8){s.rest=true;s.why='it could not hook it'}continue}
  const T=things(s),b0=toWorld(sim.pose,[-150,0]);let r
  if(crook.heel){
   const x=slotOf(s),to=[Math.min(x+60,ROW_E),LANE],w=way(b0,to,[...T,rectOf(s)],188)||way(b0,to,[...T,rectOf(s)])||way(b0,to,T)||way(b0,to,T,118);phase(3);say('Pulling the '+s.name+' by its heel to the row. Moving it takes '+need(s).toFixed(1)+' N here, and the robot has about 4.')
   r=w?yield* tow([b0,...w,[x,stageAt(x)]],95,x):yield* tow([toWorld(sim.pose,[-260,0])],70)
   if(r==='ok'&&w){phase(4);{const m=miss(s);state.log.push('arrived '+[m.dx,m.hx,m.dy,m.deg].map(Math.round))}for(let q=0;q<3;q++){yield* unhook();say('The heel sits in the cup of the bumper. Pushing the '+s.name+' in, toes to the wall, until its heel is in line.');s.shoves++;if(yield* shove(s)){s.placed=true;break}if(q===2||!upright(s))break
     const h=hitchAt(s,null,true);say('Not straight enough. Out again, and once more.');if(!h||!(yield* hitch(s,h,'Not straight enough. Out again, and once more.')))break;{const b1=toWorld(sim.pose,[-130,0]),far_=Math.abs(miss(s).dx)>45||Math.abs(miss(s).deg)>10,w2=far_&&miss(s).dy<-260?way(b1,to,[...things(s),rectOf(s)]):null;if((yield* tow([...(w2?[b1,...w2]:[]),[x,stageAt(x)]],85,x))!=='ok')break}}
    if(!s.placed&&good(s,1.6)){s.placed=true;s.rough=true}if(s.placed){state.moves++;state.last=0;again(L);continue}}
  }else{phase(crook.edge?2:1);say(crook.edge?'It pulls at the top edge, towards the sole. The lower edge holds on the floor, and the shoe tips over onto its sole.':'Pulling the '+s.name+' out of the heap first.')
   const ap=APRON.filter(q=>hyp(q[0]-b0[0],q[1]-b0[1])>260&&clearance(q,T)>210).sort((a,b)=>hyp(a[0]-b0[0],a[1]-b0[1])-hyp(b[0]-b0[0],b[1]-b0[1])).map(q=>crook.edge?null:way(b0,q,[...T,rectOf(s)])||way(b0,q,T)).find(Boolean)
   const goals=[330,250,180,120].map(d=>toWorld(sim.pose,[-d,0])).find(q=>fits([q[0],q[1],sim.pose[2]],T,4))||toWorld(sim.pose,[-90,0]);r=yield* tow(ap?[b0,...ap]:[goals],crook.edge?60:80)}
  for(let k=0,sg=rnd()<.5?1:-1;k<4&&r==='hard'&&crook.state==='on'&&!s.g.K.shaft&&need(s)<PULLMAX*.93;k++){   // caught: not harder, but another way
   const c=spot(s,crook.p),b=bearing(c,sim.pose),l=hyp(c[0]-sim.pose[0],c[1]-sim.pose[1]),a=[45,-45,85,-85][k]*sg,at_=(f,m)=>[c[0]+ways(b+a*f)[0]*(l+m),c[1]+ways(b+a*f)[1]*(l+m)],q=at_(1,70)
   if(!fits([q[0],q[1],b+a+180],T,-6)||!fits([...at_(.5,-10),b+a/2+180],T,-6))continue
   state.what='Trying another way';say('The '+s.name+' is caught, and it stops at 4 N. It walks round and pulls the other way.');const c1=s.c.slice(),f_=toWorld(sim.pose,[45,0]);yield* P3.walk([f_[0],f_[1],sim.pose[2]],60,8,8);const r2=yield* tow([at_(.5,-15),at_(1,-15),q],70);state.log.push('round '+a+' '+r2+' '+Math.round(long(sub(s.c,c1))));if(r2==='free'){r='free';break}if(long(sub(s.c,c1))>45)r='ok'}
  state.log.push((crook.heel?'heel ':crook.edge?'edge ':'rim ')+s.name+' '+r+' '+s.R[8].toFixed(2))
  if(r==='ok'&&crook.heel)s.fails+=.5;if(r==='ok'&&crook.edge&&s.R[8]<.86){s.fails+=.7;s.slid=(s.slid||0)+1}else if(r==='free')s.slid=0;if(r==='hard'){s.fails++;state.log.push('hard at '+s.c.map(Math.round)+' near '+shoes.filter(o=>o!==s&&hyp(o.c[0]-s.c[0],o.c[1]-s.c[1])<260).map(o=>o.name+' '+o.c.map(Math.round)).join(' & ')+' rob '+sim.pose.map(Math.round));const n0=need(s),on=pressed(s);if(n0>PULLMAX*.93||s.g.K.shaft){s.note=heavyNote(s)+', and it did not move at 4 N';if(!mateOf(s).placed&&s.g.K.shaft)mateOf(s).note=heavyNote(s)+' like the other one';say('Four newtons, and the '+s.name+' does not move. It leaves it where it is.');yield* P3.wait(.8)}else{s.shut=state.moves;if(s.fails>2)s.rest=true;s.why=on.length?(on.some(o=>o.g.K.shaft)?'something heavy lies on it':'another shoe lies on it, and the two are caught'):'it is caught on something'}}else{state.moves++;squeeze(state.stuck)}
  yield* unhook();yield* backOff(80,things());if(s.slid>2){s.slid=0;state.log.push('slides');if(!(yield* nudge([s]))){s.rest=true;s.why='it slides instead of tipping over'}}if(s.tries>9&&!s.placed){s.rest=true;s.why='it would not come'}
 }
 for(const s of shoes)if(!s.placed&&!s.note)s.note=s.why||'it ran out of time'
 const P_=shoes.filter(s=>s.placed),N=shoes.filter(s=>!s.placed);state.what='Stepping aside';phase(5);yield* go([-1000,-760,20],()=>things(),110)
 const full=pairs.filter(p=>p.shoes.every(s=>s.placed)).length,names=[];for(const p of pairs){const q=p.shoes.filter(s=>!s.placed);if(q.length===2&&q[0].g.K.shaft)names.push('the '+p.name+' ('+(q.find(s=>/4 N/.test(s.note))||q[0]).note+')');else for(const s of q)names.push('the '+s.name+' ('+s.note+')')}
 const off=P_.length?Math.max(...P_.map(s=>Math.abs(miss(s).dy))):0;state.off=off
 speak('robot',mouth,N.length?'Left by the door: '+names.map(t=>t.replace(/ \(.*\)/,'')).join(', ')+'.':'All in a row.',6);phase(6);state.busy=false;state.done=true;state.what='Done'
 say('Done in '+clock(state.time)+'. '+full+' of '+pairs.length+' pairs stand in the row'+(P_.length?', heels in line to within '+Math.max(1,Math.ceil(off))+' mm':'')+'.'+(names.length?' Left: '+names.join('; ')+'.':''))
}
function* halt(){
 state.what='Stopping';sim.order=[0,0,0];if(sim.arm)yield* plant();else if(sim.leanAim)yield* P3.lean(null);while(!P3.still())yield
 state.busy=false;phase(-1);state.what='Stopped';say('Stopped. It stands on four feet.'+(crook.state==='on'?' The crook is still on the '+crook.s.name+'.':'')+' Press the button to go on.')
}
let was_=null
function tick(dt){
 if(state.busy)state.time+=dt
 const M=P3.robotBase(),F=P3.legFrames(),now=[...F.map((f,i)=>i===0&&sim.arm?null:at(f[2],foot[i].p)),...CUP.map(c=>at(M,[c[0],c[1],0]))];posts=[]
 const near=shoes.some(s=>hyp(s.c[0]-M[12],s.c[1]-M[13])<360)
 if(near)now.forEach((p,k)=>{if(!p)return;const o=was_&&was_[k],v=o?scl(sub(p,o),1/dt):[0,0,0];if(long(v)>800)return;posts.push(k<4?{p,v,r:10,z0:0,z1:60}:{p,v,r:CUPR,z0:-12,z1:12})})
 was_=now
 if(posts.length)for(const s of shoes)if(s.asleep&&posts.some(f=>hyp(f.p[0]-s.c[0],f.p[1]-s.c[1])<s.g.L*.5+20&&long(f.v)>4)){const c=posts.some(f=>{const l=unturned(s,sub(f.p,s.c));return Math.abs(l[0]+s.g.com[0])<s.g.L/2+f.r+1&&Math.abs(l[1])<s.g.W/2+f.r+1});if(c)wake(s)}
 if(crook.rope){crook.rope.at=crook.rope.to;crook.rope.to=eyeAt()}
 if(state.hand){const h=state.hand;h.ext.at=h.ext.to;h.ext.to=add(h.ext.to,scl(sub(h.want,h.ext.to),.06))}
 pushSum=0;stepAll();state.push=pushSum/2/1000;state.pull=crook.rope?crook.rope.T/1000:0;state.peak=Math.max(state.peak,state.pull)
 if(crook.state==='on'&&crook.edge&&crook.s.R[8]>.86)letLoose()
 if(crook.state==='loose'){const e=eyeAt(),d=sub(crook.at,e),l=long(d);if(l<12)crook.state='park';else crook.at=add(e,scl(d,Math.max(0,l-260*dt)/l))}                      // a spring in the reel winds the cord in
 for(const b of state.talk)b.left-=dt;state.talk=state.talk.filter(b=>b.left>0)
}
app.tick=tick

// ---- drawing
const ob={shoes:[]}
/** The surfaces of a shoe, from the same outline and curves that the physics uses. */
function shoeMesh(g){
 const n=g.loop.length,M=g.M,Q=10,sole={p:[],i:[]},rings=[[0,-2],[3,1.5],[g.S-3,2.5],[g.S,.5]],flip_=M([0,1,0])[1]<0
 rings.forEach(([z,o])=>g.raw.forEach((p,k)=>{const a=g.raw[(k+n-1)%n],b=g.raw[(k+1)%n],t=norm([b[0]-a[0],b[1]-a[1],0]);sole.p.push(...M([p[0]-t[1]*o,p[1]+t[0]*o,z]))}))
 for(let r=0;r<rings.length-1;r++)for(let k=0;k<n;k++){const a=r*n+k,b=r*n+(k+1)%n;sole.i.push(a,b,a+n,b,b+n,a+n)}
 const c0=sole.p.length/3;sole.p.push(...M([0,0,0]));for(let k=0;k<n;k++)sole.i.push(c0,k,(k+1)%n)
 const c1=sole.p.length/3;sole.p.push(...M([0,0,g.S]));for(let k=0;k<n;k++)sole.i.push(c1,3*n+k,3*n+(k+1)%n);sole.n=P3.normals(sole.p,sole.i,true)
 const up={p:[],i:[]};g.raw.forEach((p,k)=>{const e=g.rim[k]?g.cut(p[0]):Math.PI/2;for(let q=0;q<=Q;q++)up.p.push(...g.upper(k,e*q/Q))});for(let k=0;k<n;k++)for(let q=0;q<Q;q++){const a=k*(Q+1)+q,b=((k+1)%n)*(Q+1)+q;up.i.push(a,b,a+1,b,b+1,a+1)}up.n=P3.normals(up.p,up.i,true)
 // the dark inside, just below the rim
 const R=[];for(let k=0;k<n;k++)if(g.rim[k])R.push([g.raw[k],g.rim[k]]);const cx=-.18*g.L,ins={p:[cx,0,g.H*.62],i:[]};R.sort((a,b)=>Math.atan2(a[1][1],a[1][0]-cx)-Math.atan2(b[1][1],b[1][0]-cx));for(const [,q] of R)ins.p.push(cx+(q[0]-cx)*.97,q[1]*.95,q[2]-5);for(let k=0;k<R.length;k++)ins.i.push(0,1+k,1+(k+1)%R.length);ins.n=P3.normals(ins.p,ins.i,true)
 const rimPts=R.map(([,q])=>[q[0],q[1],q[2]]);return {sole,up,ins,rimPts}
}
function dress(){
 for(const o of ob.shoes)for(const q of o.list)q.visible=false
 for(const s of shoes){
  const g=s.g,key=s.pair.kind+s.side,L0=(KIND[s.pair.kind].L[0]+KIND[s.pair.kind].L[1])/2;let o=ob.shoes.find(o=>o.key===key+s.pair.colour)
  if(!o){const g0=shape(s.pair.kind,L0,s.side),m=shoeMesh(g0),k=s.pair.kind,c=s.pair.colour,light=k==='loafer'||k==='boot'||k==='ankle',list=[put(m.sole,{color:k==='loafer'?'#2b2320':k==='boot'?'#1d1d1f':k==='ankle'?'#3a2d24':k==='trainer'?'#f1eee6':'#e9ecec',shine:.08}),put(m.up,{color:c,shine:light?.22:.03,...(light?{}:{grain:[.12,.12,.12]})}),put(m.ins,{color:'#201c1a',shine:0,cast:false})].map((q,j)=>q)
   const rp=m.rimPts,lip=[];for(let j=0;j<rp.length;j++)lip.push(rp[j]);lip.push(rp[0]);list.push(put(tube(lip,k==='child'?2.2:3,6),{color:k==='trainer'?'#2d3136':hexMix(c,'#1b1b1b',.45),shine:.05}))
   const bits=[],z=x=>g0.ridge(x*g0.L);if(k!=='loafer'&&k!=='boot')for(const x of [.12,.17,.22,.27])bits.push(tube([g0.M([x*g0.L,.15*g0.W,z(x)*.93]),g0.M([x*g0.L-2,0,z(x)+1.6]),g0.M([x*g0.L,-.15*g0.W,z(x)*.93])],2.2,6));if(k==='loafer')bits.push(tube([g0.M([.13*g0.L,.24*g0.W,z(.13)*.82]),g0.M([.12*g0.L,0,z(.12)+2]),g0.M([.13*g0.L,-.24*g0.W,z(.13)*.82])],5,8));if(bits.length)list.push(put(merge(bits),{color:k==='loafer'?hexMix(c,'#000000',.35):k==='ankle'?'#d8b56a':'#f7f5ef',shine:.05}))
   if(k==='boot'){list.push(put(loft([[g0.H*.55,64,52,-.2*g0.L,0],[130,60,51,-.2*g0.L,0],[180,58,50,-.2*g0.L,0],[g0.K.shaft-4,62,54,-.2*g0.L,0],[g0.K.shaft,58,50,-.2*g0.L,0],[g0.K.shaft-2,50,43,-.2*g0.L,0],[g0.K.shaft-40,46,40,-.2*g0.L,0],[g0.K.shaft-40,1,1,-.2*g0.L,0]]),{color:c,shine:.15}),put(loft([[g0.K.shaft-26,64,56,-.2*g0.L,0],[g0.K.shaft+3,66,58,-.2*g0.L,0],[g0.K.shaft+5,58,50,-.2*g0.L,0]]),{color:'#cfc4ae',grain:[.3,.3,.3],shine:0}))}
   o={key:key+s.pair.colour,list,g:g0};ob.shoes.push(o)}
  s.look=o;s.fit=g.L/o.g.L;for(const q of o.list)q.visible=true}
}
const hexMix=(a,b,t)=>'#'+[1,3,5].map(k=>Math.round(parseInt(a.slice(k,k+2),16)*(1-t)+parseInt(b.slice(k,k+2),16)*t).toString(16).padStart(2,'0')).join('')
const FLOORLOOK={tiles:[],boards:[]}
function buildRoom(){
 const W='#e4dccb',TRIM='#f7f4ec'
 {const n0=scene.objects.length;planks(-2400,900,-1250,600);FLOORLOOK.boards=scene.objects.slice(n0)}
 {const n0=scene.objects.length,a=[],b=[],s=220;put(box([-2400,-1250,-14],[900,600,-1]),{color:'#8f9a95',cast:false});for(let i=0;i*s<3300;i++)for(let j=0;j*s<1850;j++){const x=-2400+i*s,y=-1250+j*s;((i+j)&1?a:b).push(box([x+1.5,y+1.5,-6],[Math.min(x+s,900)-1.5,Math.min(y+s,600)-1.5,0]))}put(merge(a),{color:'#c9d0c9',cast:false,shine:.22});put(merge(b),{color:'#bcc5bf',cast:false,shine:.22});FLOORLOOK.tiles=scene.objects.slice(n0)}
 wall(-2400,900,-1360,-1250,W);wall(-2400,900,600,710,W);wall(-2510,-2400,-1360,710,W);wall(900,1010,-1360,-560,W);wall(900,1010,340,710,W);wall(900,1010,-560,340,W,2060)
 for(const [a,b,c,d] of [[-2400,900,588,600],[-2400,900,-1250,-1238]])put(box([a,c,0],[b,d,85]),{color:TRIM,cast:false,hide:e=>crosses(e,view.at,[a,c-60,b,d+60])})
 put(merge([box([884,-620,0],[1012,-560,2120]),box([884,340,0],[1012,400,2120]),box([884,-620,2060],[1012,400,2120])]),{color:TRIM,cast:false})
 put(roundBox([905,-558,6],[950,338,2056],3,2),{color:'#3f5a47',shine:.2});{const p=[];for(const [z0,z1] of [[130,900],[1060,1900]])for(const s of [-1,1])p.push(roundBox([899,s>0?-60:-500,z0],[908,s>0?280:-160,z1],5,2));put(merge(p),{color:'#4a6a53',shine:.2})}
 put(merge([tube([[905,-490,1040],[850,-490,1040],[850,-380,1040]],11,10),cylinder([898,-490,1040],[906,-490,1040],26,20)]),{color:'#c9ab63',shine:.7})
 put(roundBox([MAT.x0,MAT.y0,0],[MAT.x1,MAT.y1,MAT.h],3,2),{color:'#6d5136',grain:[.3,.3,.3],shine:0,cast:false});put(box([MAT.x0+45,MAT.y0+45,MAT.h-.5],[MAT.x1-45,MAT.y1-45,MAT.h+.3]),{color:'#86684a',grain:[.4,.4,.4],shine:0,cast:false})
 // the bench, the umbrella stand, hooks with coats and a mirror
 put(merge([roundBox([-620,-1250,20],[560,-935,390],6,2),roundBox([-630,-1250,388],[570,-925,432],8,2)]),{color:'#a9774a',grain:[.002,.03,.3],shine:.12,hide:e=>e[1]<-1200});put(merge([0,1,2].map(k=>roundBox([-600+k*390,-938,50],[-230+k*390,-928,365],4,2))),{color:'#b98655',grain:[.002,.03,.3],shine:.12,hide:e=>e[1]<-1200})
 put(loft([[0,70,70],[520,80,80],[560,82,82],[560,72,72],[500,70,70],[500,1,1]].map(q=>[q[0],q[1],q[2],780,500])),{color:'#59636a',shine:.25});put(merge([tube([[790,490,80],[770,500,640],[770,480,730],[755,455,730]],9,8)]),{color:'#a5533a',shine:.1})
 put(box([-60,582,1560],[640,600,1640]),{color:'#a97b4f',grain:[.002,.03,.3]});for(const [x,c,w] of [[60,'#7a4f62',150],[280,'#4e6b7d',165],[520,'#b08a45',140]])put(loft([[700,w,46],[960,w*.96,52],[1320,w*.8,56],[1490,w*.55,44],[1560,30,20]].map(q=>[q[0],q[1],q[2],x,540])),{color:c,grain:[.15,.15,.15],shine:0})
 put(roundBox([-1500,586,900],[-900,600,1900],10,3),{color:'#8a5a38',shine:.12});put(box([-1470,583,930],[-930,587,1870]),{color:'#c4d3d6',shine:.7,cast:false})
 // the line for the heels
 put(box([-2160,HEELS-2.5,0],[-330,HEELS+2.5,.7]),{color:'#e07b39',cast:false,shine:0})
}
function buildGear(){
 const DARK='#33393d'
 ob.bumper=[put(merge([roundBox([92,-32,8],[158,2,20],3,2),roundBox([152,-46,-10],[161,16,24],3,2),...CUP.map(c=>cylinder([c[0],c[1],-12],[c[0],c[1],12],CUPR,14))]),{color:'#d8743f',shine:.08}),put(merge([cylinder([120,-15,20],[120,-15,EYE[2]+4],5,12),cylinder([120,-15,EYE[2]+2],[120,-15,EYE[2]+14],19,20),cylinder([124,-15,EYE[2]+8],[EYE[0]+3,EYE[1],EYE[2]+8],4,10)]),{color:DARK,shine:.35})]
 ob.crook=put(merge([tube([[14,0,-14],[15,0,-2],[9,0,7],[0,0,8],[-10,0,5],[-HANDLE*.5,0,0],[-HANDLE-6,0,0]],3.1,10),roundBox([-HANDLE-14,-7,-7],[-HANDLE+14,7,7],4,2)]),{color:'#c9d0d4',shine:.7});ob.cord=[...Array(8)].map(()=>put(cylinder([0,0,0],[0,0,1],1.5,6),{color:'#3b3026',shine:0}))
}
function show(){
 const M=P3.robotBase();for(const o of ob.bumper)o.model=M;for(const k in FLOORLOOK)for(const o of FLOORLOOK[k])o.visible=k===floorKind
 for(const s of shoes){const R=s.R,o=spot(s,[0,0,0]),f=s.fit,m=[R[0]*f,R[1]*f,R[2]*f,0,R[3]*f,R[4]*f,R[5]*f,0,R[6]*f,R[7]*f,R[8]*f,0,...o,1];for(const q of s.look.list)q.model=m}
 const eye_=eyeAt();let tip,dir,end
 if(crook.state==='on'){const s=crook.s,w=spot(s,crook.p),d=sub(eye_,w),l=long(d)||1;dir=scl(d,1/l);tip=w}
 else if(crook.state==='claw'){const g=clawAt();dir=[-M[0],-M[1],-.05];const n=norm(dir);dir=n;tip=sub(g,scl(n,HANDLE))}
 else if(crook.state==='park'){const e=at(M,PARKB);dir=norm(sub(e,add(eye_,[0,0,8])));tip=sub(e,scl(dir,HANDLE))}
 else{const d=sub(eye_,crook.at);dir=long(d)>5?norm(d):[1,0,0];tip=crook.at}
 end=add(tip,scl(dir,HANDLE+8));ob.crook.model=facing3(tip,sub([0,0,1],scl(dir,dir[2])),scl(dir,-1))
 const a=add(eye_,[0,0,8]),slack=Math.max(0,CORD-HANDLE-8-long(sub(end,a))),q=t=>{const w=add(a,scl(sub(end,a),t));return [w[0],w[1],Math.max(floorAt(w[0],w[1])+2,w[2]-Math.min(26,slack*.6)*4*t*(1-t))]};ob.cord.forEach((c,k)=>{c.visible=crook.state!=='park';stick(c,q(k/8),q((k+1)/8))})
}
const VIEWS={'The whole hall':{az:-100,el:37,dist:4900,at:[-760,-60,60]},'By the door':{az:-128,el:32,dist:2500,at:[250,-150,60]},'The robot':{az:-118,el:26,dist:1250,at:()=>{const b=bodyPose();return [b[0],b[1],70]}},'The row':{az:-96,el:30,dist:2900,at:[-1450,380,40]},'From above':{az:-90,el:86,dist:5400,at:[-760,-320,0]}}
app.frame=dt=>{
 show()
 if(cam_.follow){const b=bodyPose(),k=1-Math.exp(-dt/.5),t=[b[0],b[1],70];view.at=view.at.map((v,j)=>v+(t[j]-v)*k);if(cam_.auto){const g=b[0]<-900?[-104,34,2000]:[-122,34,1900],e=1-Math.exp(-dt/1.1);view.az+=wrap(g[0]-view.az)*e;view.el+=(g[1]-view.el)*e;view.dist+=(g[2]*(stage.clientWidth<520?1.3:1)-view.dist)*e}}
 if(performance.now()-cam_.shown>150){cam_.shown=performance.now();const P_=shoes.filter(s=>s.placed);P3.stats([['In the row',P_.length+' of '+shoes.length+' shoes'],['Force now',Math.max(state.pull||0,state.push||0).toFixed(1)+' of 4 N'],['Hardest pull',(state.peak||0).toFixed(1)+' N'],['Heels out of line',P_.length?Math.ceil(Math.max(...P_.map(s=>Math.abs(miss(s).dy))))+' mm at most':'nothing there yet'],['Time',clock(state.time)],['Now',state.what]])}
}
app.overlay=fg=>{for(const t of state.talk)bubble(fg,t.p(),t.text)}
const forces=()=>{const e=$('#pull');if(!e)return;const f=(m,w)=>(m*9.81*FLOORS[floorKind][w]).toFixed(1),q=m=>(m*9.81*COIR.sole).toFixed(1);e.textContent='On '+(floorKind==='tiles'?'tiles':'wooden boards')+' a trainer of 350 g takes '+f(.35,'sole')+' N to slide, an ankle boot of 500 g '+f(.5,'sole')+' N, a winter boot of 1 kg '+f(1,'sole')+' N. On the door mat: '+q(.35)+', '+q(.5)+' and '+q(1)+' N. The robot has about 4.'}
function fresh(){newHeap();if(live)dress();phase(-1);state.what='Waiting';say('It is '+pairs.length+' pairs this time: '+pairs.map(p=>p.name).join(', ')+'. Press the button, or pull a shoe somewhere else first.');forces()}
function start_(){if(app.paused)app.paused=false;if(state.done&&shoes.every(s=>s.placed))fresh();cam_.follow=cam_.auto=true;marks();P3.run(job)}
function wire(){
 page(VIEWS,STEPS);$('#go').onclick=start_;$('#stop').onclick=()=>P3.run(halt);$('#new').onclick=fresh
 for(const [id,k] of [['#boots','boots'],['#many','many']]){const b=$(id);b.setAttribute('aria-pressed',wild[k]);b.onclick=()=>{wild[k]=!wild[k];b.setAttribute('aria-pressed',wild[k]);if(!state.busy)fresh()}}
 const f=$('#floor'),t=()=>{f.textContent=floorKind==='tiles'?'Floor: tiles':'Floor: wooden boards'};t();f.onclick=()=>{floorKind=floorKind==='tiles'?'boards':'tiles';t();forces();for(const s of shoes)wake(s)}
 app.onGrab=r=>{
  let best=null;for(const s of shoes)for(const b of s.wb||[]){const c=[b[0],b[1],b[2]],t=dot3(sub(c,r.from),r.dir),d=long(sub(add(r.from,scl(r.dir,t)),c));if(d<b[3]+6&&(!best||t<best.t))best={s,t,c}}
  if(!best)return false;const s=best.s;if(crook.state==='on'&&crook.s===s)letLoose();const p=add(unturned(s,sub(best.c,s.c)),s.g.com),w=best.c;s.placed=false;s.note='';state.hand={s,z:w[2]+70,want:[w[0],w[1],w[2]+70],ext:{p,at:w,to:w,u:0}};s.ext.push(state.hand.ext);return true
 }
 app.onDrag=r=>{const h=state.hand;if(!h||r.dir[2]>-.02)return;const t=(h.z-r.from[2])/r.dir[2];h.want=[clamp(r.from[0]+r.dir[0]*t,-2250,780),clamp(r.from[1]+r.dir[1]*t,-1050,440),h.z]}
 app.onDrop=()=>{const h=state.hand;if(!h)return;h.s.ext=h.s.ext.filter(e=>e!==h.ext);state.hand=null;wake(h.s)}
}
newHeap()
if(live){buildRoom();buildGear();scene.centre=[-750,-300,150];scene.radius=2100;scene.sun=norm([-.36,-.5,1]);scene.sky='#e4e1d6'
 scene.labels=[{text:'Crook on a cord',p:()=>crook.state==='on'?spot(crook.s,crook.p):at(P3.robotBase(),PARKB),dx:40,dy:-90},{text:'Bumper with a cup for the heel',p:()=>at(P3.robotBase(),[166,-15,0]),dx:-170,dy:70},{text:'Heels go on this line',p:[-1300,HEELS,0],dx:-40,dy:80},{text:'Door mat: more friction',p:[MAT.x1-60,MAT.y0+60,8],dx:20,dy:60}]
 wire();Object.assign(view,VIEWS['The whole hall'],{at:VIEWS['The whole hall'].at.slice(),min:260,max:9000,fov:30});if(stage.clientWidth<520)view.dist*=1.5;app.speed=2;fresh();marks();P3.start()}
return {rectOf,pressed,shoes,pairs,newHeap,state,job,halt,upright,over_,spotLow,wild,headingOf,crook,miss,spotsAt,PARKB,shove,slotOf,setR,wake,edgesOf,covered,gripAt,standFor,stands,ownClear,fits,things,cupFree,poseFor,spot,turned,way,good,hitchAt,start:start_,fresh,cam:cam_,views:VIEWS,get floorKind(){return floorKind},set floorKind(v){floorKind=v},set seed(v){seed=v}}
})()
if(typeof module!=='undefined'&&module)module.exports=SHOES
