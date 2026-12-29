'use strict'
// Bringing in the post: a heap of letters behind the front door, picked up one by one and carried to the desk. Loaded after play3d.js and play3d-person.js.
// x east (the front door is at x = 900), y north, z up. mm, seconds, kg. Each piece is a thin plate of 12 balls: it flutters down, slides, and lies
// on top of or under others with friction. The robot walks with the same gait and arm solver as on the other pages.
const MAIL=(()=>{
const AREA={x0:-3200,x1:900,y0:-600,y1:1500}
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
function way(a,b,T,rad=180){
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
// ---- the hall and the study. The front door is at x = 900, with a letter slot 1 m up. The desk is at the other end.
const solids=[],solid=(x0,y0,x1,y1,z0,z1)=>{const s=[x0,y0,x1,y1,z0,z1];solids.push(s);return s}
const SLOT=1000,DESK=[-2850,900,-1750,1500],TRAYS=[{name:'low tray',c:[-1440,1130]},{name:'paper box',c:[-1050,1130]}],TW=145,TD=[-105,140],BIG=[-1500,210]   // half width of a tray, its front and back edge, where heavy things go
solid(900,-710,1010,1610,0,2300);solid(-3200,-710,900,-600,0,2300);solid(-900,600,900,710,0,2300);solid(-900,710,-790,1500,0,2300);solid(-3200,1500,-790,1610,0,2300);solid(-3310,-710,-3200,1610,0,2300)
solid(...DESK,700,730);for(const x of [DESK[0]+20,DESK[2]-60])for(const y of [DESK[1]+20,DESK[3]-60])solid(x,y,x+40,y+40,0,700)
for(const t of TRAYS){const [x,y]=t.c;solid(x-TW,y+TD[0],x-TW+8,y+TD[1],0,40);solid(x+TW-8,y+TD[0],x+TW,y+TD[1],0,40);solid(x-TW,y+TD[1]-14,x+TW,y+TD[1],0,80);solid(x-TW,y+TD[0],x+TW,y+TD[0]+6,0,11)}
const CHAIR=[-2300,640],inTrayArea=(t,x,y,m=0)=>Math.abs(x-t.c[0])<TW+m&&y>t.c[1]+TD[0]-m&&y<t.c[1]+TD[1]+m
solid(CHAIR[0]-215,CHAIR[1]-215,CHAIR[0]+215,CHAIR[1]+215,430,460);for(const x of [-205,175])for(const y of [-205,175])solid(CHAIR[0]+x,CHAIR[1]+y,CHAIR[0]+x+30,CHAIR[1]+y+30,0,430);solid(CHAIR[0]-210,CHAIR[1]+140,CHAIR[0]+210,CHAIR[1]+430,0,120)
const floorAt=(x,y)=>TRAYS.some(t=>inTrayArea(t,x,y))?4:0
const FURNITURE=[...solids.filter(s=>s[4]<118&&s[5]>41),...TRAYS.map(t=>[t.c[0]-TW,t.c[1]+TD[0],t.c[0]+TW,t.c[1]+TD[1]])].map(s=>[(s[0]+s[2])/2,(s[1]+s[3])/2,0,(s[2]-s[0])/2,(s[3]-s[1])/2])
const clutter=[],DOCK=[-420,-440,0]

// ---- the post: thin plates of 4 x 3 balls that stay almost stiff. Later pieces lie on top of earlier ones.
const KINDS={
 letter:{a:'a letter',L:220,W:110,r:1.2,m:.012,col:'#f4f1e8',vt:2.1},big:{a:'a large letter',L:229,W:162,r:1.4,m:.024,col:'#efe6d2',vt:2.2},card:{a:'a postcard',L:148,W:105,r:.8,m:.005,col:'#f7f3ea',vt:1.6},
 flyer:{a:'a flyer',L:210,W:148,r:.7,m:.006,col:'#f6d04a',vt:1.1},magazine:{a:'the magazine',L:297,W:210,r:3,m:.26,col:'#c8452f',vt:5,heavy:true},packet:{a:'the padded envelope',L:260,W:180,r:11,m:.5,col:'#c79a62',vt:8,heavy:true}}
const post=[];let order=0
function makePiece(kind){
 const K=KINDS[kind],parts=[];for(let i=0;i<4;i++)for(let j=0;j<3;j++)parts.push([-K.L/2+K.r+i*(K.L-2*K.r)/3,-K.W/2+K.r+j*(K.W-2*K.r)/2,0,K.r])
 return {...thing({kind,parts,rigid:[...Array(12).keys()],mass:K.m,mu:kind==='packet'?.4:.34,drag:K.heavy?.3:kind==='flyer'?6:4,calm:16,stiff:K.heavy?1:.75}),K}
}
/** A frame fixed to the middle of a piece: x along its long side, z out of its front. */
const sheet=b=>{const c=mean3(b.X),x=qrot(b.Q,[1,0,0]),y=qrot(b.Q,[0,1,0]),z=qrot(b.Q,[0,0,1]);return [...x,0,...y,0,...z,0,...c,1]}
/** Push a piece at (u,v) of its own surface: the balls nearest to that spot take the push. */
function pushAt(b,u,v,d){const K=b.K,a=clamp((u/K.L+.5)*3,0,3),e=clamp((v/K.W+.5)*2,0,2),i=Math.min(2,Math.floor(a)),j=Math.min(1,Math.floor(e)),s=a-i,t=e-j;for(const [k,w] of [[i*3+j,(1-s)*(1-t)],[i*3+j+1,(1-s)*t],[i*3+3+j,s*(1-t)],[i*3+4+j,s*t]])for(let q=0;q<3;q++)b.X[k][q]+=d[q]*w}
const near2=(a,b)=>hyp(a.mid[0]-b.mid[0],a.mid[1]-b.mid[1])<(a.K.L+b.K.L)*.62&&Math.abs(a.mid[2]-b.mid[2])<260
/** A lies over B. */
function stack(A,B){
 const M=B.fr,s=M[10]>=0?1:-1;if(Math.abs(M[10])<.5)return
 const n=[M[8]*s,M[9]*s,M[10]*s],t=A.K.r+B.K.r,mv=B.asleep||B.lock?[0,0,0]:B.move
 for(let i=0;i<12;i++){const l=back(M,A.X[i]);if(Math.abs(l[0])>B.K.L/2+1||Math.abs(l[1])>B.K.W/2+1)continue;const w=l[2]*s;if(w>=t||w<-14)continue;const d=Math.min(t-w,2.5);for(let q=0;q<3;q++)A.X[i][q]+=n[q]*d;rub(A,i,n,d,.4,...mv)}
 const N=A.fr,e=N[10]>=0?1:-1;if(Math.abs(N[10])<.5)return
 for(let i=0;i<12;i++){const l=back(N,B.X[i]);if(Math.abs(l[0])>A.K.L/2||Math.abs(l[1])>A.K.W/2)continue;const w=l[2]*e;if(w<=-t||w>14)continue;const d=Math.min(w+t,2.5);const m=[N[8]*e,N[9]*e,N[10]*e];pushAt(A,l[0],l[1],scl(m,d));rub(A,clamp(Math.round((l[0]/A.K.L+.5)*3),0,3)*3+clamp(Math.round((l[1]/A.K.W+.5)*2),0,2),m,d,.4,...mv)}
}
// ---- the rack on the robot's back: a sloping plate. Its own frame: x down the slope, z out of it.
const TILT=15,YAW=24,PINCH=[62,56,148],RACK=(()=>{const c=Math.cos(TILT*D),s=Math.sin(TILT*D),a=Math.cos(YAW*D),b=Math.sin(YAW*D),x=[-a*c,-b*c,-s],z=[-a*s,-b*s,c],y=cross(z,x);return [...x,0,...y,0,...z,0,...PINCH,1]})()
const RK={x0:20,x1:176,y:72}
let nudge=null,hold=null                                    // hold: the piece or pieces in the letter tongs {list:[{b,loc,k}], }
function each(b,s){
 if(s===1||!b.fr){b.fr=sheet(b);b.mid=b.fr.slice(12,15)}
 {const c=mean3(b.X),o=mean3(b.P);b.move=sub(c,o)}
 // air: a sheet moves easily along itself and hardly at all face on
 if(!b.ride&&!(hold&&hold.list.some(h=>h.b===b))){const n=[b.fr[8],b.fr[9],b.fr[10]],k=GR/(b.K.vt*1000)*HS;for(let i=0;i<12;i++){const v=dot3(sub(b.X[i],b.P[i]),n)*Math.min(.5,k);for(let q=0;q<3;q++)b.X[i][q]-=n[q]*v}}
 for(const o of post)if(o!==b&&!o.gone&&o.fr&&o.mid&&b.mid&&near2(b,o)&&!(b.where==='claw'&&o.where==='claw')){if(b.ord>o.ord)stack(b,o)}
 if(b.ride==='falling'){const M=mul(P3.robotBase(),RACK);for(let i=0;i<12;i++){const l=back(M,b.X[i]);if(l[0]>RK.x0-4&&l[0]<RK.x1+6&&Math.abs(l[1])<RK.y+4&&l[2]<b.K.r&&l[2]>-25){const d=Math.min(4,b.K.r-l[2]);for(let q=0;q<3;q++)b.X[i][q]+=M[8+q]*d;rub(b,i,[M[8],M[9],M[10]],d,.8)}
  if(b.K.L<200&&l[0]>RK.x1-3&&l[0]<RK.x1+20&&l[2]<16&&l[2]>-10){const d=l[0]-RK.x1+3;for(let q=0;q<3;q++)b.X[i][q]-=M[q]*Math.min(d,3)}}}
 if(nudge&&b.where==='tray'&&!b.lock){const y=at(shinM(),TP)[1]+6;let m=1e9;for(const p of b.X)m=Math.min(m,p[1]);if(m<y&&hyp(b.mid[0]-nudge.x,b.mid[1]-nudge.t.c[1])<260){wakeUp(b);const d=Math.min(y-m,1.2);for(const p of b.X)p[1]+=d}}
 if(hold){const h=hold.list.find(h=>h.b===b);if(h){const M=hold.m;for(let i=0;i<12;i++){const g=at(M,h.loc[i]);const lag=long(sub(g,b.X[i]))>45;for(let q=0;q<3;q++)b.X[i][q]+=(g[q]-b.X[i][q])*(lag?.8:h.k[i])}}}
 if(b.towed){const T=b.towed,l=T.uv,f=(l[0]/b.K.L+.5)*3,A=b.X[clamp(Math.round(f),0,3)*3+(l[1]>0?2:l[1]<0?0:1)],d=sub(T.from,A),e=long(d);if(e>T.len){const k=Math.min(e-T.len,2.2);const n=scl(d,1/e);for(let i=0;i<12;i++)for(let q=0;q<2;q++)b.X[i][q]+=n[q]*k*(b.X[i]===A?.9:.0);T.pull=1}else T.pull=0}
}

// ---- new post
const wild={heavy:false,many:false};let floorMu=.32
const flat=b=>Math.abs(sheet(b)[10])>.985&&b.X.every(p=>p[2]<70)
function throwPost(list){
 post.length=0;bodies.length=0;order=0
 for(const kind of list){const b=makePiece(kind);bodies[bodies.length-1]=b;post.push(b);b.ord=order++;b.gone=true
  b.start={t:post.length*.34+ran(0,.12),c:[892-b.K.L/2,ran(-40,40),SLOT+ran(-15,15)],Q:(()=>{const a=quatOf([0,0,1],ran(-14,14)+(rnd()<.5?180:0)),t=quatOf([1,0,0],rnd()<.5?180:0),r=quatOf([0,1,0],ran(5,30)),m=(p,q)=>[p[3]*q[0]+p[0]*q[3]+p[1]*q[2]-p[2]*q[1],p[3]*q[1]-p[0]*q[2]+p[1]*q[3]+p[2]*q[0],p[3]*q[2]+p[0]*q[1]-p[1]*q[0]+p[2]*q[3],p[3]*q[3]-p[0]*q[0]-p[1]*q[1]-p[2]*q[2]];return m(r,m(a,t))})(),v:[-ran(120,b.K.heavy?480:640),ran(-200,200),ran(-50,100)],w:[ran(-3,3),ran(-5,2),ran(-3,3)]}}
}
const enter=b=>{b.gone=false;placeThing(b,b.start.c,b.start.Q,b.start.v,b.start.w);b.fr=null;b.where='air'}
let clockPost=-1
function stepPost(dt){
 if(clockPost>=0){clockPost+=dt;for(const b of post)if(b.gone&&!b.done&&clockPost>b.start.t)enter(b);if(post.every(b=>!b.gone&&b.asleep)||clockPost>14){clockPost=-1;for(const b of post)b.where='floor'}}
 stepThings(floorAt,solids,each)
}
function newPost(){
 app.job=null;hold=nudge=null;state.busy=false;state.done=false;state.time=0;state.trips=state.missed=0;state.talk=[];state.peak=0;state.log=[];tool.at='park';state.notes=[]
 clutter.length=0;for(let k=0,t=0;k<3&&t<80;t++){const p=[ran(-700,150),pickOf([-1,1])*ran(420,500)];if(hyp(p[0]-DOCK[0],p[1]-DOCK[1])<420||clutter.some(c=>hyp(c[0]-p[0],c[1]-p[1])<170))continue;clutter.push([...p,ran(-30,30)+(rnd()<.5?180:0),138,48]);k++}
 P3.teleport(...DOCK);set.height=34;bot.z=0
 for(let go_=0;go_<8;go_++){
  const n=wild.many?8:Math.floor(ran(4,7)),L=[];for(let k=0;k<n;k++)L.push(pickOf(['letter','letter','big','card','flyer','flyer']));if(!L.includes('flyer'))L[0]='flyer'
  if(wild.heavy||rnd()<.65)L.splice(Math.floor(rnd()*(L.length+1)),0,pickOf(['magazine','magazine','packet']));throwPost(L)
  for(const b of post)if(b.kind==='packet'){b.mass=ran(.35,.7);}else if(b.kind==='magazine')b.mass=ran(.2,.32)
  clockPost=0;for(let t=0;t<14&&clockPost>=0;t+=TICK)stepPost(TICK)
  const ok=post.every(b=>flat(b)&&b.mid[0]>-420&&Math.abs(b.mid[1])<520);state.tries_=go_+1;if(ok||go_===7){for(const b of post){b.end={X:b.X.map(p=>p.slice()),Q:b.Q.slice()}}break}
 }
 order=post.length
}
/** Show it falling once more, the same way. */
function replay(){for(const b of post){b.gone=true;b.where='air'}clockPost=0}
/** Straight to how it ended up. */
function settled_(){clockPost=-1;for(const b of post){b.gone=false;b.X=b.end.X.map(p=>p.slice());b.P=b.end.X.map(p=>p.slice());b.V=b.X.map(()=>[0,0,0]);b.Q=b.end.Q.slice();b.asleep=true;b.where='floor';b.fr=sheet(b);b.mid=b.fr.slice(12,15);b.move=[0,0,0]}}

// ---- the letter tongs: a thin steel tongue on the claw's shoe, a rubber tip on its finger. Kept on a holder in front of the rack.
const TP=[71,0,14],OPEN=45,SHUT=11,PARK=[-64,16,-58],tool={at:'park'},LAY=[24,84,-21],TAKE=[28,65,-51]
const shinM=()=>P3.legFrames()[0][2],reachT=(p,claw,want=-90,lo=-108,hi=-72)=>P3.reach(0,back(P3.robotBase(),p),TP,claw,want,lo,hi)
const planT=(b,z)=>P3.reach(0,[b[0]-LEAN[0],b[1]-LEAN[1],z-set.height],TP,OPEN,-90,-104-Math.min(8,z/3),-76+Math.min(14,z/2))
const HOVER=[[0,34],[-8,30],[-10,24],[0,24],[8,24],[0,18],[8,18],[14,20],[0,13],[-6,16],[6,13],[-6,10],[20,24],[26,26],[24,18],[30,20],[18,12],[0,9]]
const spotCache=new Map(),gridB=[];for(const y of [52,42,62,72,32,82,92])for(const x of [120,126,112,132,138,144,150,104])gridB.push([x,y])
/** Where the pinch can be, seen from the middle of the standing robot, for an edge at height z; the hip's angle there, and where the claw waits above. */
function spotsAt(z){
 const e=Math.max(0,Math.round(z/6))*6+2;if(!spotCache.has(e))spotCache.set(e,gridB.map(b=>{const q=planT(b,e);if(!q||![[4,0],[-4,0],[0,4],[0,-4]].every(d=>planT([b[0]+d[0],b[1]+d[1]],e)))return null;const u=ways(q[0]),hov=HOVER.find(([d,h])=>P3.reach(0,[b[0]+u[0]*d-LEAN[0],b[1]+u[1]*d-LEAN[1],e+h-set.height],TP,OPEN,-90,-130,-45));return hov&&{b,h:q[0],hov}}).filter(Boolean))
 return spotCache.get(e)
}
const things=(o={})=>{const T=[...FURNITURE,...clutter];for(const b of post)if(!b.gone&&b.where==='floor'&&b!==o.skip&&(b.kind==='packet'||o.paper)){const f=b.fr;T.push([b.mid[0],b.mid[1],Math.atan2(f[1],f[0])/D,b.K.L/2,b.K.W/2])}return T}
const FEET=legs.map((_,i)=>home(i))
const over=(b)=>post.filter(o=>o!==b&&!o.gone&&o.where==='floor'&&o.ord>b.ord&&near2(o,b)&&(()=>{for(let i=0;i<=6;i++)for(let j=0;j<=4;j++){const p=at(b.fr,[(i/6-.5)*b.K.L*.98,(j/4-.5)*b.K.W*.98,0]),l=back(o.fr,p);if(Math.abs(l[0])<o.K.L/2&&Math.abs(l[1])<o.K.W/2)return true}return false})())
/** The best edge of a piece to take hold of, and where to stand for it. */
function standFor(b,T){
 let best=null;const {L,W}=b.K,cover=b.K.heavy?over(b):[],walk=way(sim.pose,null,T)
 for(const [ex,ey,l,w] of [[0,1,L,W],[0,-1,L,W],[1,0,W,L],[-1,0,W,L]])for(const k of [0,-.18,.18]){
  const p=at(b.fr,ey?[k*L,ey*W/2,0]:[ex*L/2,k*W,0]),n=[ex*b.fr[0]+ey*b.fr[4],ex*b.fr[1]+ey*b.fr[5]],f=bearing([0,0],[-n[0],-n[1]])       // f: the way the claw points, into the piece
  if(cover.some(o=>[0,-12].some(e=>{const l=back(o.fr,add(p,[n[0]*e,n[1]*e,0]));return Math.abs(l[0])<o.K.L/2+14&&Math.abs(l[1])<o.K.W/2+14})))continue        // something lies over this edge
  if(p[0]>858&&n[0]>.5||Math.abs(p[1])>560&&n[1]*p[1]>0)continue                                          // against the wall
  const SP=spotsAt(p[2]);for(const da of [0,14,-14,28,-28]){const u=ways(f+da),c=[p[0]-u[0]*16,p[1]-u[1]*16,p[2]]
   for(const s of SP){
    const pose=poseFor(c,f+da-s.h,s.b);if(!fits(pose,T,3))continue
    let bad=0;for(let i=1;i<4;i++){const w=toWorld(pose,FEET[i]);for(const o of post){if(o.gone||o.where!=='floor')continue;const q=back(o.fr,[w[0],w[1],o.mid[2]]);if(Math.abs(q[0])<o.K.L/2+13&&Math.abs(q[1])<o.K.W/2+13)bad+=o===b?100:o.kind==='packet'?20:o.K.heavy?4:1}}
    if(bad>=20)continue
    const pre=[-130,-70,0].map(x=>toWorld(pose,[x,0])).find(q=>fits([q[0],q[1],pose[2]],T,5));if(!pre)continue
    const d=walk(pre);if(d>1e8)continue
    const cost=d*.5+bad*160+Math.abs(da)*3+Math.abs(k)*200+(ex&&!b.K.heavy&&L>170?500:0)+SP.indexOf(s)*2+(b.miss||0)*rnd()*400;if(!best||cost<best.cost)best={hov:s.hov,pose,pre:[pre[0],pre[1],pose[2]],cost,c,uv:ey?[k*L,ey*W/2]:[ex*L/2,k*W],e:[ex,ey],f:f+da,bad}
   }}
 }
 return best
}
function* takeTool(){yield* P3.armVia([...PARK,OPEN],230);yield* P3.arm([...PARK,30],160);tool.at='claw';yield* P3.wait(.1)}
function* parkTool(){if(tool.at!=='claw')return;yield* P3.armVia([...PARK,30],220);tool.at='park';yield* P3.arm([...PARK,OPEN],200)}
function* plant(){if(sim.arm){yield* parkTool();yield* P3.plantLeg()}}
const isBig=b=>b.K.heavy
const Cap=s=>s[0].toUpperCase()+s.slice(1)
/** What the camera makes of a piece: only what lies face up can be read. */
const reads=b=>b.fr[10]>0?(b.kind==='flyer'?'flyer':'post'):'unread'
const classOf=b=>state.sort&&reads(b)==='flyer'?1:0        // 1: into the paper box
const riding=()=>post.filter(b=>b.ride),lying=()=>post.filter(b=>!b.gone&&b.where==='floor'&&!b.note)
function grabInto(list,near_=60){const m=shinM();hold={m,list:list.map(b=>({b,loc:b.X.map(p=>back(m,p)),k:b.X.map(p=>{const d=long(sub(p,at(m,TP)));return clamp(.75-(d-near_)/260,.16,.75)})}))};for(const h of hold.list){h.b.lock=null;wakeUp(h.b)}}
/** Draw the edge of a piece onto the tongue and close. The rubber tip pulls; the thin edge can catch, and then it has to try again. */
function* pinch(b,st){
 const flatOn=st.c[2]<b.K.r+1.6,catches=rnd()<(b.K.heavy?.12:flatOn?.17:.08)
 const base=sim.arm.q.slice(0,3),u=ways(st.f),T=.55,pull=catches?6:21;b.lock=null;wakeUp(b)
 for(let t=0;t<T;t+=TICK){const s=t/T;sim.arm={...sim.arm,q:[...base,OPEN+(SHUT-OPEN)*smooth(s)]};if(s>.25){const v=pull*TICK/(T*.75);for(let i=0;i<12;i++){b.X[i][0]-=u[0]*v;b.X[i][1]-=u[1]*v;b.P[i][0]-=u[0]*v;b.P[i][1]-=u[1]*v}wakeUp(b)}yield}
 if(catches){state.missed++;return false}
 return true
}
function* approach(b,st,text){
 state.target=b; say(text);state.what='Walking to '+b.K.a
 const was=b.mid.slice();let T=()=>things({paper:true,skip:b});if(!way(sim.pose,st.pre,T()))T=()=>things({skip:b});if(!(yield* go(st.pre,T)))return false
 yield* P3.walk(st.pose,55,2.2,1.1);if(hyp(b.mid[0]-was[0],b.mid[1]-was[1])>12)return false
 yield* armUp(st.pose);yield* takeTool()
 const u=ways(st.f),above=[st.hov,...HOVER].map(([d,z])=>[st.c[0]+u[0]*d,st.c[1]+u[1]*d,st.c[2]+z]).find(p=>reachT(p,OPEN,-90,-135,-40));if(!above){state.log.push('above '+[...st.c,...back(P3.robotBase(),st.c)].map(v=>v.toFixed(1)));yield* plant();return false}
 yield* P3.armVia(reachT(above,OPEN,-90,-130,-45),200);const low=[st.c[0],st.c[1],Math.max(1,st.c[2]-.4)];if(!(yield* handLine(above,low,OPEN,(a,c)=>reachT(a,c,-90,-130,-45),70))){state.log.push('down '+[...st.c,...sub(at(shinM(),TP),low),st.pose[0]-sim.pose[0],st.pose[1]-sim.pose[1],st.pose[2]-sim.pose[2]].map(v=>v.toFixed(1)));yield* plant();return false}
 return true
}
function* pick(b){
 const T=things({skip:b}),st=standFor(b,T);if(!st)return 'noroom'
 const r=reads(b);if(!(yield* approach(b,st,r==='flyer'?'A flyer, face up. '+(state.sort?'That one goes into the paper box.':'It goes with the rest.'):r==='unread'?'This one lies face down, so it cannot tell what it is. It goes with the letters: it never throws away what it has not read.':Cap(b.K.a)+'. It takes it by an edge it can get at.'))){b.miss=(b.miss||0)+1;return 'missed'}
 state.what='Under the edge';say('The hard part: paper lying flat on a hard floor. A rubber tip draws the edge onto a tongue of thin steel, then the claw closes.')
 if(!(yield* pinch(b,st))){say('The edge caught on the tongue. Once more.');yield* P3.arm([...sim.arm.q.slice(0,3),OPEN],220);const p=at(shinM(),TP);yield* handLine(p,add(p,[0,0,24]),OPEN,(a,c)=>reachT(a,c,-90,-130,-45),90);yield* plant();b.miss=(b.miss||0)+1;return 'missed'}
 b.cls=classOf(b);b.where='claw';b.top=500;grabInto([b]);yield* P3.wait(.08);const p=at(shinM(),TP);yield* handLine(p,add(p,[0,0,30]),SHUT,(a,c)=>reachT(a,c,-90,-130,-45),70)
 state.what='Over the shoulder';say('Over the shoulder and onto the sloping rack on its back: '+Math.round(b.mass*1000)+' g.')
 yield* P3.armVia([...LAY,SHUT],150);yield* P3.wait(.25);const inR=()=>back(mul(P3.robotBase(),RACK),mean3(b.X)).map(Math.round)+'';state.log.push('L '+inR())
 hold=null;b.ride='falling';b.ord=order++;wakeUp(b);yield* P3.arm([...LAY,30],160);const q0=sim.arm.q.slice();yield* P3.arm([q0[0]-6,q0[1]-14,q0[2]+16,30],90);for(let t=0;t<1.2&&!b.asleep;t+=TICK)yield
 state.log.push('R '+inR())
 {const l=back(P3.robotBase(),mean3(b.X));if(l[2]<60||hyp(l[0],l[1])>130){b.ride=null;b.where='floor';wakeUp(b);b.miss=(b.miss||0)+1;say('It slid off the rack. Picking it up again.');yield* plant();return 'slid'}}
 b.where='rack';b.ride='on';b.lock=b.X.map(q=>back(P3.robotBase(),q))
 yield* plant();return 'ok'
}
const DEALZ=34,DEAL=[146,55]
function* deal(k){
 const t=TRAYS[k],list=riding();if(!list.length)return true
 phase(3);state.what='To the '+t.name;say('Carrying '+list.length+(list.length>1?' pieces':' piece')+', '+Math.round(list.reduce((s,b)=>s+b.mass,0)*1000)+' g, to the '+t.name+' by the desk.')
 const pose=poseFor([t.c[0],t.c[1]+TD[0]+2],90,DEAL),pre=toWorld(pose,[-160,0])
 if(!(yield* go([pre[0],pre[1],90],()=>way(sim.pose,pre,things({paper:true}))?things({paper:true}):things(),110)))return false
 yield* P3.walk(pose,55,2.5,1.2);yield* armUp(pose);yield* takeTool()
 state.what='Taking the stack';say('The tongs take the whole stack by its front edge and turn it over into the tray, like turning a page.')
 yield* P3.armVia([LAY[0],LAY[1]-14,LAY[2]+16,OPEN],190);yield* P3.arm([...TAKE,OPEN],110);yield* P3.arm([...TAKE,SHUT+4],150);for(const b of list){b.ride='held';b.where='claw'}grabInto(list,80)
 yield* P3.arm([TAKE[0],TAKE[1]-16,TAKE[2]+18,SHUT+4],90)
 const goal=[t.c[0],t.c[1]+TD[0]+2,DEALZ],q=reachT(goal,SHUT+4,-84,-100,-60);if(!q)state.log.push('deal: no reach')
 yield* P3.armVia(q||[5,28,94,SHUT+4],130);yield* P3.wait(.2);state.log.push('rel '+at(shinM(),TP).map(Math.round)+' > '+list.map(b=>b.kind+mean3(b.X).map(Math.round)).join(' ')+(q?'':'NOQ'));yield* P3.arm([...sim.arm.q.slice(0,3),OPEN],240)
 hold=null;for(const b of [...list].reverse()){b.ride=null;b.where='tray';b.tray=k;b.top=320;b.ord=order++;wakeUp(b)}
 yield* P3.wait(.5)
 // the front edges still lie on the tray's lip: one push with the closed claw sends them home
 const free_=(a,c)=>reachT(a,c,-80,-130,-40),p=at(shinM(),TP);yield* handLine(p,add(p,[0,-26,16]),OPEN,free_,90);const lo_=at(shinM(),TP);yield* handLine(lo_,add(lo_,[0,-6,-34]),SHUT,free_,90)
 nudge={t,x:t.c[0]};const n0=at(shinM(),TP);yield* handLine(n0,add(n0,[0,56,4]),SHUT,free_,90);nudge=null;const n1=at(shinM(),TP);yield* handLine(n1,add(n1,[0,-14,26]),SHUT,free_,100);yield* plant();state.trips++
 const o=toWorld(sim.pose,[-170,0]);yield* P3.walk([o[0],o[1],90],80,8,5);return true
}
// ---- what is too heavy to lift is pulled along the floor, on a cord, walking backwards
const CORD=170,HOOK=[99,0,16],HAUL=4
const needs=b=>b.mu*b.mass*9.81
function* haul(b){
 phase(4);const need=needs(b);state.what='Looking at '+b.K.a
 if(need>HAUL*.95){b.note='too heavy to pull';return false}
 const st=standFor(b,things({skip:b}));if(!st){b.note='nowhere to stand beside it';return false}
 b.miss=(b.miss||0)+.3;if(!(yield* approach(b,st,Cap(b.K.a)+' weighs '+Math.round(b.mass*1000)+' g. The claw lifts about 100. So it stays on the floor and is pulled: that takes '+need.toFixed(1)+' N, and the robot has about 4.')))return false
 state.what='Clipping on';if(!(yield* pinch(b,st))){say('The clip slipped off. Once more.');yield* plant();b.miss=(b.miss||0)+1;return false}
 tool.at='on';b.towed={uv:st.uv,len:CORD,from:at(P3.robotBase(),HOOK),pull:0};tool.b=b;tool.uv=[st.uv[0]*.94,st.uv[1]*.92];yield* P3.arm([...sim.arm.q.slice(0,3),OPEN],220);const p=at(shinM(),TP);yield* handLine(p,add(p,[-ways(st.f)[0]*6,-ways(st.f)[1]*6,34]),OPEN,(a,c)=>reachT(a,c,-90,-130,-45),90);yield* P3.plantLeg()
 state.what='Pulling, walking backwards';say('The clip stays on its edge, with a cord to the front of the robot. It walks backwards and pulls.');state.peak=need
 const out=toWorld(sim.pose,[-150,0]),line=[[Math.min(out[0],500),clamp(out[1],-150,150)],[-500,60],[BIG[0]-CORD-60,BIG[1]]];let ok=true
 for(let k=0;k<line.length&&ok;k++){let slow=0,last=1e9;for(;;){
  const q=line[k],d=hyp(q[0]-sim.pose[0],q[1]-sim.pose[1]);if(d<(k===line.length-1?12:70))break
  const c=at(b.fr,[...tool.uv,0]),want=bearing(sim.pose,c),da=wrap(want-sim.pose[2]),v=Math.min(80,d*2.4+8)*(Math.abs(da)>55?.3:1),e=(bearing(sim.pose,q)-sim.pose[2])*D;let sx=v*Math.cos(e),sy=v*Math.sin(e)
  for(const o of [...FURNITURE,...clutter]){const g=away(sim.pose,o);if(g<200){const l=toBody(sim.pose,[o[0],o[1]]),m=hyp(...l)||1;sx-=l[0]/m*(200-g)*.7;sy-=l[1]/m*(200-g)*.7}}
  sim.order=P3.rein([sx,sy,clamp(da*2.2,-45,45)]);if(d<last-.03){last=d;slow=0}else if((slow+=TICK)>8){ok=false;break}
  yield}}
 sim.order=[0,0,0];while(!P3.still())yield
 state.what='Taking the clip off';say('There. Taking the clip off again.');const c=()=>at(b.fr,[...st.uv,0])
 b.towed=null;const f=bearing(sim.pose,b.mid);let best=null;for(const s of spotsAt(b.K.r))for(const da of [0,12,-12,25,-25,40,-40]){const pt=c(),pose=poseFor([pt[0],pt[1],2],f+da-s.h,s.b),d=hyp(pose[0]-sim.pose[0],pose[1]-sim.pose[1]);if(!fits(pose,FURNITURE,2))continue;let bad=0;for(let i=1;i<4;i++){const w=toWorld(pose,FEET[i]),q=back(b.fr,[w[0],w[1],b.mid[2]]);if(Math.abs(q[0])<b.K.L/2+13&&Math.abs(q[1])<b.K.W/2+13)bad=1}if(!bad&&(!best||d<best.d))best={pose,d}}
 if(best)yield* P3.walk(best.pose,55,3,1.5);yield* P3.freeLeg(0);const g=c(),q=reachT(add(g,[0,0,3]),OPEN,-90,-130,-45);if(q)yield* P3.armVia(q,170);yield* P3.arm([...sim.arm.q.slice(0,3),30],160);tool.at='claw';b.where=ok?'spot':'floor';if(!ok)b.miss=(b.miss||0)+2
 yield* plant();const o=toWorld(sim.pose,[-120,0]);if(fits([o[0],o[1],sim.pose[2]],things(),0))yield* P3.walk([o[0],o[1],sim.pose[2]],70,8,5);return ok
}
const STEPS=['The post falls through the door','Look at the heap: what lies on top, what lies face up','One edge at a time: onto the steel tongue, over the shoulder, onto the rack','Letters into the low tray by the desk, flyers into the paper box','What is too heavy to lift is pulled over on a cord','Tell you what came']
const RACKFULL=5,GRAMS=.09,mouth=()=>at(P3.robotBase(),[60,0,120])
function* job(){
 state.busy=true;state.done=false;if(clockPost>=0){phase(0);state.what='Waiting';while(clockPost>=0)yield;yield* P3.wait(.5)}
 state.time=0;state.moves=1;state.stuck=0;for(const b of post){b.shut=0;b.note='';if(b.rode&&b.where!=='spot')b.rode=false;b.miss=b.miss&&0}phase(1);say('Post. The robot looks at how the heap lies: what is on top has to go first.');yield* P3.wait(1)
 for(let n=0;n<70;n++){
  for(let t=0;t<2&&post.some(b=>!b.gone&&!b.asleep&&!b.lock);t+=TICK)yield
  const L=lying(),free=L.filter(b=>!over(b).length),R=riding(),cls=R.length?classOf_(R):null,w=R.reduce((s,b)=>s+b.mass,0)
  if(!L.length&&!R.length)break
  const open_=free.filter(b=>b.shut!==state.moves)
  const light=open_.filter(b=>!isBig(b)&&(cls===null||classOf(b)===cls)&&w+b.mass<GRAMS)
  if(R.length&&(R.length>=RACKFULL||!light.length)){if(!(yield* deal(cls))){state.log.push('deal failed');if((state.stuck=(state.stuck||0)+1)>4)break}continue}
  if(light.length){
   phase(2);const T=things();let best=null;for(const b of light){const st=standFor(b,T);if(st&&(!best||st.cost<best.st.cost))best={b,st}}
   if(!best){for(const b of light)b.shut=state.moves;continue}
   const r=yield* pick(best.b);state.log.push(best.b.kind+' '+r);if(r==='ok')state.moves++;else if(r==='noroom')best.b.shut=state.moves;if((best.b.miss||0)>6)best.b.note='the edge would not come up';continue}
  const big=open_.find(isBig)||L.find(b=>isBig(b)&&b.shut!==state.moves);if(!big){for(const b of L)b.note=b.note||(over(b).length?'something lies on it':'no room to stand beside it');break}
  const ok=yield* haul(big);if(ok){state.moves++;for(let t=0;t<1.5&&post.some(b=>!b.asleep&&!b.lock);t+=TICK)yield;for(const b of post)if(b.where==='floor'&&!isBig(b)){const l=back(big.fr,b.mid);if(Math.abs(l[0])<big.K.L/2&&Math.abs(l[1])<big.K.W/2){b.where='spot';b.rode=true}}}else if(big.note==='nowhere to stand beside it'){big.note='';big.shut=state.moves;continue};state.log.push(big.kind+' '+(ok?'hauled':big.note||'again'));if(!ok&&!big.note&&(big.miss||0)>5)big.note='the clip would not hold'
 }
 phase(5);state.what='Stepping aside';yield* go([BIG[0]+520,-180,170],()=>things({paper:true}),105)
 const A=post.filter(b=>b.where==='tray'&&b.tray===0),F=post.filter(b=>b.where==='tray'&&b.tray===1),H=post.filter(b=>b.where==='spot'&&!b.rode),RO=post.filter(b=>b.rode).length,N=post.filter(b=>b.note),un=A.filter(b=>b.kind==='flyer'&&state.sort).length,c=(n,w,z)=>n+' '+(n===1?w:z||w+'s')
 const msg=[A.length&&c(A.length,'piece')+' in the tray',F.length&&c(F.length,'flyer')+' in the paper box',H.length&&H.map(b=>b.K.a).join(' and ')+' beside the desk'+(RO?' with '+c(RO,'piece')+' still on top':'')].filter(Boolean).join(', ')||'nothing brought in'
 speak('robot',mouth,'Post: '+msg+'.',6);phase(N.length?5:6);state.busy=false;state.done=true;state.what='Done'
 say('Done in '+clock(state.time)+'. '+Cap(msg)+'.'+(un?' '+c(un,'flyer')+' lay face down and went with the letters.':'')+(N.length?' Left by the door: '+N.map(b=>b.K.a+' ('+b.note+')').join(', ')+'.':''))
}
const classOf_=R=>R[0].cls??0
function* halt(){
 state.what='Stopping';sim.order=[0,0,0];const H=hold;hold=nudge=null
 if(H)for(const h of H.list){h.b.ride=null;h.b.where='floor';h.b.lock=null;h.b.ord=order++;wakeUp(h.b)}
 for(const b of post){if(b.ride==='falling')b.ride=null,b.where='floor',wakeUp(b);if(b.towed){b.towed=null;tool.at='park'}}
 if(sim.arm)yield* plant();else if(sim.leanAim)yield* P3.lean(null);if(tool.at==='on')tool.at='park'
 while(!P3.still())yield;state.busy=false;phase(-1);state.what='Stopped';say('Stopped. '+(riding().length?riding().length+' on the rack. ':'')+'Press the button to go on.')
}
function tick(dt){
 if(state.busy&&clockPost<0)state.time+=dt
 const M=P3.robotBase();if(hold)hold.m=shinM()
 for(const b of post){if(b.ride==='on'&&b.lock){for(let i=0;i<12;i++){b.X[i]=at(M,b.lock[i]);b.P[i]=b.X[i].slice()}b.Q=fitNow(b);b.fr=sheet(b);b.mid=b.fr.slice(12,15);b.move=[0,0,0]}if(b.towed){b.towed.from=at(M,HOOK);wakeUp(b)}if(b.asleep&&!b.lock&&b.where!=='air'){b.fr=b.fr||sheet(b)}}
 stepPost(dt)
 for(const b of post)if(!b.gone&&!b.lock){b.fr=sheet(b);b.mid=b.fr.slice(12,15)}
 for(const b of state.talk)b.left-=dt;state.talk=state.talk.filter(b=>b.left>0)
}
function fitNow(b){fitTurn(b,mean3(b.X));return b.Q}
app.tick=tick;state.sort=true

// ---- drawing
const ob={pool:{}},LOOK={tongs:null}
const flat3=(p,i)=>{const g={p,i};g.n=P3.normals(p,i,false);return g}
/** The parts of a piece: [shape, colour, shine]. Front is +z. */
function sheetLook(kind,k){
 const {L,W,r,col}=KINDS[kind],t=Math.max(r,.7),f=(x0,y0,x1,y1,side=1,h=.25)=>side>0?box([x0,y0,t-.1],[x1,y1,t+h]):box([x0,y0,-t-h],[x1,y1,-t+.1]),lines=(x,y,w,n,s=1,d=7)=>Array.from({length:n},(_,j)=>f(x,y-j*d,x+w*(j===n-1?.6:1),y-j*d+2.2,s)),out=[]
 const tri=(a,b,c,z)=>{const e=[...a,z,...b,z,...c,z];return flat3([...e,...e],[0,1,2,5,4,3])},A=L/2,B=W/2
 if(kind==='letter'||kind==='big'){
  const c=[['#f4f1e8','#ffffff','#dfe8ee'],['#e3c79a','#f1ead9','#e3c79a']][kind==='big'?1:0][k%3];out.push([roundBox([-A,-B,-t],[A,B,t],.6,1),c,0])
  out.push([merge([...lines(kind==='big'?-10:5,4,75,4),...lines(-A+10,B-12,42,2)]),'#4a4f57',0])
  out.push([f(A-30,B-32,A-9,B-8),['#b8443a','#2f6f8f','#5a8a4a'][k%3],.1]);if(k%2===0&&kind==='letter')out.push([f(0,-18,92,12,1,.12),'#cfdbe2',.5])
  out.push([tri([-A+2,B-1],[A-2,B-1],[0,-B*.12],-t-.35),kind==='big'?'#cfae7c':'#e2dccb',0])
 }else if(kind==='card'){
  out.push([roundBox([-A,-B,-t],[A,B,t],.4,1),col,0],[f(-A+4,-B+4,A-4,B-4),['#7fb4cf','#e8a05a','#86a878'][k%3],.3],[merge([f(-A+4,-B+4,A-4,-B+34,1,.4)]),['#2f7f8f','#7a4a5a','#d8c48a'][k%3],.3],[moved(cylinder([0,0,t],[0,0,t+.5],13,24),move(30,22,0)),'#f8e7a0',.3],[merge([...lines(-A+9,20,52,5,-1),f(-.6,-B+10,.6,B-10,-1),...lines(12,-6,48,3,-1)]),'#7a7f86',0],[f(A-26,B-28,A-8,B-8,-1),'#b8443a',.1])
 }else if(kind==='flyer'){
  const c=['#f6c93a','#ef7f4d','#7cc06a','#f08fa8'][k%4],d=['#c0392b','#1f4e79','#ffffff','#5b2a6e'][k%4];out.push([roundBox([-A,-B,-t],[A,B,t],.3,1),'#f7f4ea',.25],[f(-A,-B,A,B,1,.12),c,.3],[merge([moved(cylinder([0,0,t],[0,0,t+.4],44,36),move(-46,6,0)),f(18,28,92,46,1,.35),f(18,2,80,18,1,.35)]),d,.3],[moved(cylinder([0,0,t],[0,0,t+.6],30,30),move(-46,6,0)),'#fff3c4',.3],[merge([...lines(18,-18,70,4)]),'#3a3a3a',0],[merge([...lines(-A+14,B-20,150,9,-1,9)]),'#8b8f96',0])
 }else if(kind==='magazine'){
  out.push([roundBox([-A,-B,-t],[A,B,t],.8,1),'#efeadf',.1],[f(-A,-B,A,B,1,.15),['#c8452f','#2d6a75','#6b4a86'][k%3],.45],[merge([f(A-52,-B+14,A-16,B-14,1,.3)]),'#fff6dc',.3],[moved(cushion([0,0,t],[86,62,1.4],.6,.6,16),move(-20,0,0)),'#f0c58a',.3],[merge([...Array(4).keys()].map(j=>f(-A+16,-B+20+j*40,-A+44,-B+44+j*40,1,.3))),'#ffffff',.2],[f(-A,-B,A,B,-1,.15),'#3f6f86',.45],[merge(lines(-60,20,120,4,-1,12)),'#f3efe2',.2])
 }else{
  out.push([cushion([0,0,0],[A,B,t],.18,.5,20),'#c99d63',.05],[roundBox([-A,-B,-1.6],[A,B,1.6],1.4,2),'#c1935a',.05],[moved(box([-52,-34,0],[52,34,.8]),move(10,-6,t-.4)),'#f7f5ee',.1],[merge([0,1,2,3].map(j=>box([-36,10-j*11,t],[-36+(j===3?40:76),13-j*11,t+.8]))),'#4a4f57',0],[box([-A+6,B-56,-t-.2],[-A+30,-B+56,-t+3]),'#a87b45',.1])
 }
 return out
}
let kindNo=0
/** Give every piece of the new post something to be drawn with. */
function dress(){for(const k in ob.pool)for(const g of ob.pool[k]){g.used=false;for(const o of g.list)o.visible=false}
 for(const b of post){const P_=ob.pool[b.kind]=ob.pool[b.kind]||[];let g=P_.find(g=>!g.used);if(!g){g={list:sheetLook(b.kind,kindNo++).map(([m,c,s])=>put(m,{color:c,shine:s})),used:false};P_.push(g)}g.used=true;b.look=g.list}}
function buildRoom(){
 const W='#e6ded0',W2='#d5dcd6',TRIM='#f7f4ec',DOORC='#7a3b34'
 put(box([-3200,-600,-14],[900,1500,-1]),{color:'#b9ad99',cast:false})
 {const a=[],b=[],s=200;for(let x=-3200;x<900;x+=s)for(let y=-600;y<1500;y+=s)(((x/s+y/s)&1)?a:b).push(box([x+1.5,y+1.5,-6],[Math.min(x+s,900)-1.5,Math.min(y+s,1500)-1.5,0]));put(merge(a),{color:'#d9d0bf',cast:false,shine:.22});put(merge(b),{color:'#cfc4b0',cast:false,shine:.22})}
 wall(-3200,900,-710,-600,W);wall(-900,900,600,710,W);wall(-900,-790,710,1500,W);wall(-3200,-790,1500,1610,W2);wall(-3310,-3200,-710,1610,W2)
 wall(900,1010,-710,-440,W);wall(900,1010,440,710,W);wall(900,1010,-440,440,W,2060)
 for(const [a,b,c,d] of [[-900,900,588,600],[-3200,-790,1488,1500],[-3200,900,-600,-588]])put(box([a,c,0],[b,d,85]),{color:TRIM,cast:false,hide:e=>crosses(e,view.at,[a,c-60,b,d+60])})
 put(merge([box([884,-500,0],[1012,-440,2120]),box([884,440,0],[1012,500,2120]),box([884,-500,2060],[1012,500,2120])]),{color:TRIM,cast:false})
 // the front door with its slot
 put(merge([roundBox([905,-438,6],[950,438,SLOT-24],3,2),roundBox([905,-438,SLOT+24],[950,438,2056],3,2),box([905,-438,SLOT-26],[950,-150,SLOT+26]),box([905,150,SLOT-26],[950,438,SLOT+26])]),{color:DOORC,shine:.2})
 {const p=[];for(const [z0,z1] of [[130,860],[1130,1900]])for(const s of [-1,1])p.push(roundBox([900,s>0?50:-380,z0],[908,s>0?380:-50,z1],5,2));put(merge(p),{color:'#8a463d',shine:.2})}
 put(merge([box([896,-165,SLOT+22],[906,165,SLOT+44]),box([896,-165,SLOT-44],[906,165,SLOT-22]),box([896,-165,SLOT-24],[906,-146,SLOT+24]),box([896,146,SLOT-24],[906,165,SLOT+24])]),{color:'#c9ab63',shine:.7});ob.flap=put(box([-3,-146,-46],[0,146,0]),{color:'#d4b872',shine:.7})
 put(merge([tube([[905,-370,1040],[850,-370,1040],[850,-260,1040]],11,10),cylinder([898,-370,1040],[906,-370,1040],26,20)]),{color:'#c9ab63',shine:.7})
 // coats on the wall
 put(box([-100,582,1560],[700,600,1640]),{color:'#a97b4f',grain:[.002,.03,.3]});for(const [x,c,w] of [[40,'#58708a',150],[260,'#a9653f',165],[520,'#6e7f5a',140]])put(loft([[620,w,46],[900,w*.96,52],[1300,w*.8,56],[1480,w*.55,44],[1560,30,20]].map(q=>[q[0],q[1],q[2],x,540])),{color:c,grain:[.15,.15,.15],shine:0})
 const shoe=(x,y,z,a,c)=>{const m=mul(move(x,y,z),turnZ(a));put(cushion([0,0,14],[138,45,15],.75,.4,16),{color:'#efeade',shine:.05,model:m});put(merge([cushion([35,0,38],[98,40,33],.8,.9,14),cushion([-70,0,52],[58,37,42],.75,.7,14)]),{color:c,grain:[.2,.2,.2],shine:.05,model:m});put(cushion([-66,0,88],[43,24,8],.9,1,10),{color:'#2a2623',shine:0,cast:false,model:m})}
 ob.shoes=['#40566e','#8f3f35','#6b4a36'].map(c=>{const n0=scene.objects.length;shoe(0,0,0,0,c);return scene.objects.slice(n0)})
 // the desk
 const WOOD={color:'#b98452',grain:[.002,.03,.3],shine:.12};put(merge([roundBox([DESK[0],DESK[1],702],[DESK[2],DESK[3],730],6,2),...solids.filter(s=>s[4]===0&&s[5]===700).map(s=>roundBox([s[0],s[1],0],[s[2],s[3],704],5,2))]),WOOD)
 put(merge([roundBox([-2600,1330,820],[-2000,1360,1180],8,2),box([-2330,1350,740],[-2270,1370,900]),roundBox([-2420,1290,730],[-2180,1420,742],4,2)]),{color:'#2b3035',shine:.3});put(box([-2585,1326,835],[-2015,1331,1165]),{color:'#a9c7cf',emit:.35,cast:false});put(roundBox([-2480,1060,730],[-2120,1190,746],5,2),{color:'#e9e7e0',shine:.2});put(cylinder([-1930,1080,730],[-1930,1080,820],38,22),{color:'#d8743f',shine:.3})
 put(merge([cylinder([-2720,1380,730],[-2720,1380,746],80,28),tube([[-2720,1380,740],[-2720,1380,1000],[-2640,1330,1130]],8,10)]),{color:'#3a3d40',shine:.4});put(moved(loft([[0,85,85],[90,34,34]]),mul(move(-2630,1322,1070),turnX(8))),{color:'#e0b04a',shine:.2})
 // the chair and the person
 const [cx,cy]=CHAIR;put(merge([roundBox([cx-215,cy-215,430],[cx+215,cy+215,458],16,3),...[-205,175].flatMap(x=>[-205,175].map(y=>roundBox([cx+x,cy+y,0],[cx+x+30,cy+y+30,432],6,2))),...[-205,175].map(x=>roundBox([cx+x,cy-212,440],[cx+x+30,cy-184,900],6,2)),roundBox([cx-205,cy-214,700],[cx+205,cy-186,890],10,3)]),{color:'#8a5a38',grain:[.03,.03,.002],shine:.12})
 ob.who=makePerson({pose:'sitting',at:[cx,cy-20,458],turn:180,seat:458,cell:14,shirt:'#4f7f86',trousers:'#5a4f48',socks:'#d9a441',hair:'#6b4a2f'});ob.who.build()
 // the two trays, low enough for the robot
 TRAYS.forEach((t,k)=>{const [x,y]=t.c,z=40,c=k?'#c79a62':'#4f6f78',g=[box([x-TW,y+TD[0],0],[x+TW,y+TD[1],3.6]),roundBox([x-TW,y+TD[0],0],[x-TW+8,y+TD[1],z],3,2),roundBox([x+TW-8,y+TD[0],0],[x+TW,y+TD[1],z],3,2),roundBox([x-TW,y+TD[1]-14,0],[x+TW,y+TD[1],80],3,2),roundBox([x-TW,y+TD[0],0],[x+TW,y+TD[0]+6,10.5],2,2)];put(merge(g),{color:c,shine:k?0:.2,...(k?{grain:[.2,.2,.2]}:{})})})
 put(roundBox([BIG[0]-10,BIG[1]-190,0],[BIG[0]+350,BIG[1]+120,.8],.4,1),{color:'#9fb0a4',cast:false,shine:0});put(roundBox([DOCK[0]-150,DOCK[1]-150,0],[DOCK[0]+150,DOCK[1]+150,1.4],.6,1),{color:'#3a4045',cast:false})
}
const PARKM=frames(0,[...PARK,30])[2]
function buildGear(){
 const DARK='#33393d',ST='#c9d0d4'
 ob.rack=[put(merge([roundBox([10,-76,-4],[184,76,-.8],1.4,2),roundBox([179,-76,-4],[184,76,13],1.5,2)]),{color:'#e9e2d2',shine:.1}),put(merge([-40,0,40].map(y=>roundBox([18,y-3,-1],[178,y+3,-.2],.3,1))),{color:'#6f8f7f',shine:0})]
 const post_=(l,z=57)=>{const p=at(RACK,l);return cylinder([clamp(p[0],-66,56),clamp(p[1],-50,50),z],[p[0],p[1],p[2]],2.6,10)},pk=at(PARKM,[60,0,-6]);ob.frame=put(merge([post_([30,50,-3]),post_([30,-50,-3]),post_([165,50,-3]),post_([165,-50,-3]),cylinder([46,46,57],pk,2.4,10)]),{color:DARK,shine:.3})
 // the tongs: a tongue of thin steel under the shoe, a rubber tip on the finger
 ob.tongue=put(merge([roundBox([71.2,-15,-4],[72.2,15,25],.4,1),roundBox([50,-13,-13],[72,13,-10.4],1,1),box([70,-13,-13],[72.2,13,-3])]),{color:ST,shine:.8})
 const F=frames(0,[0,0,0,SHUT]),l=back(F[3],at(F[2],[66,0,15]));ob.tip=put(moved(roundBox([-6,-11,-3.5],[5,11,3.5],2,2),mul(move(...l),lift(SHUT))),{color:'#d8743f',shine:.05})
 ob.tipPark=put(moved(roundBox([-6,-11,-3.5],[5,11,3.5],2,2),move(63,0,17)),{color:'#d8743f',shine:.05})
 ob.clip=put(merge([roundBox([-14,-13,-3],[10,13,-1.8],.5,1),roundBox([-14,-11,1.8],[6,11,5],1.4,2),cylinder([-14,-9,0],[-14,9,0],4,12)]),{color:'#d8743f',shine:.2});ob.cord=[...Array(8)].map(()=>put(cylinder([0,0,0],[0,0,1],1.3,6),{color:'#3b3026',shine:0}));ob.eye=put(P3.ring([0,0,0],5,1.4,[1,0,0],16),{color:DARK,shine:.5})
}
function show(){
 const M=P3.robotBase(),R=mul(M,RACK);for(const o of ob.rack)o.model=R;ob.frame.model=M;ob.eye.model=mul(M,move(...HOOK))
 const inClaw=tool.at==='claw'&&sim.arm,F=inClaw?mul(M,frames(0,sim.arm.q)[2]):mul(M,PARKM);ob.tongue.visible=tool.at!=='on';ob.tongue.model=F;ob.tip.visible=!!inClaw;ob.tipPark.visible=tool.at==='park';ob.tipPark.model=F;if(inClaw)ob.tip.model=mul(M,frames(0,sim.arm.q)[3])
 const on=tool.at==='on'&&tool.b;ob.clip.visible=!!on;for(const c of ob.cord)c.visible=!!on
 if(on){const b=tool.b,f=sheet(b),[u,v]=tool.uv,p=at(f,[u,v,0]),s=Math.abs(v)/b.K.W>Math.abs(u)/b.K.L?[0,Math.sign(v)]:[Math.sign(u),0],d=norm([-(f[0]*s[0]+f[4]*s[1]),-(f[1]*s[0]+f[5]*s[1]),-(f[2]*s[0]+f[6]*s[1])]);ob.clip.model=facing3([p[0],p[1],Math.max(3,p[2])],[0,0,1],d)
  const a=at(M,HOOK),e=add([p[0],p[1],Math.max(3,p[2])],scl(d,-14)),l=long(sub(e,a)),sag=Math.sqrt(Math.max(0,CORD*CORD-l*l))*.45,q=t=>{const w=add(a,scl(sub(e,a),t));return [w[0],w[1],Math.max(1.6,w[2]-sag*4*t*(1-t))]};ob.cord.forEach((c,k)=>stick(c,q(k/8),q((k+1)/8)))}
 for(const b of post){const m=b.gone?null:sheet(b);for(const o of b.look){o.visible=!b.gone;if(m)o.model=m}}
 ob.shoes.forEach((g,k)=>{const s=clutter[k];for(const o of g){o.visible=!!s;if(s)o.model=mul(move(s[0],s[1],0),turnZ(s[2]))}})
 const near_=clockPost>=0&&post.some(b=>!b.gone&&Math.abs(b.mid?b.mid[0]-840:0)<150&&(!b.mid||b.mid[2]>SLOT-140));LOOK.flap=(LOOK.flap||0)+((near_?62:0)-(LOOK.flap||0))*.25;ob.flap.model=mul(move(896,0,SLOT+24),lift(LOOK.flap))
}
const VIEWS={'The whole way':{az:-100,el:40,dist:5700,at:[-1060,520,60]},'By the door':{az:-140,el:27,dist:2700,at:[480,-20,300]},'The robot':{az:-118,el:24,dist:1150,at:()=>{const b=bodyPose();return [b[0],b[1],90]}},'Under the edge':{az:0,el:12,dist:430,at:()=>{const p=at(shinM(),TP);view.az=sim.pose[2]+75;VIEWS['Under the edge'].az=sim.pose[2]+75;return [p[0],p[1],Math.min(p[2],60)+14]}},'The trays':{az:-100,el:40,dist:1700,at:[-1290,950,60]},'From above':{az:-90,el:86,dist:6300,at:[-1150,450,0]}}
app.frame=dt=>{
 show()
 if(cam_.follow){
  const b=bodyPose(),fall=clockPost>=0,t=fall?[560,-10,420]:[b[0],b[1],90],k=1-Math.exp(-dt/(fall?.3:.5));view.at=view.at.map((v,j)=>v+(t[j]-v)*k)
  if(cam_.auto){const g=fall?[-146,20,3300]:b[1]>450?[-112,36,1700]:[-118,28,1650],e=1-Math.exp(-dt/1.1);view.az+=wrap(g[0]-view.az)*e;view.el+=(g[1]-view.el)*e;view.dist+=(g[2]*(stage.clientWidth<520?1.3:1)-view.dist)*e}
 }
 if(performance.now()-cam_.shown>150){cam_.shown=performance.now();const w=riding().reduce((s,b)=>s+b.mass,0);P3.stats([['Brought in',post.filter(b=>b.where==='tray'||b.where==='spot').length+' of '+post.length],['In the low tray',post.filter(b=>b.where==='tray'&&b.tray===0).length],['In the paper box',post.filter(b=>b.where==='tray'&&b.tray===1).length],['On the rack',riding().length+' · '+Math.round(w*1000)+' g'],['Hardest pull',state.peak?state.peak.toFixed(1)+' N of about 4':'none yet'],['Time',clock(state.time)],['Now',state.what]])}
}
app.overlay=fg=>{for(const t of state.talk)bubble(fg,t.p(),t.text)}
function fresh(){newPost();if(live)dress();phase(0);state.what='The post is coming';replay();cam_.follow=cam_.auto=true;marks();say('Here comes the post: '+post.length+' pieces, through the slot and onto the hard floor. Press the button, or drag them about first.')}
function start_(){if(app.paused)app.paused=false;if(state.done&&!post.some(b=>b.where==='floor'))fresh();cam_.follow=cam_.auto=true;marks();P3.run(job)}
function wire(){
 page(VIEWS,STEPS);$('#go').onclick=start_;$('#stop').onclick=()=>P3.run(halt);$('#new').onclick=fresh
 for(const [id,k] of [['#heavy','heavy'],['#many','many']]){const b=$(id);b.setAttribute('aria-pressed',wild[k]);b.onclick=()=>{wild[k]=!wild[k];b.setAttribute('aria-pressed',wild[k]);if(!state.busy)fresh()}}
 const s=$('#sort'),t=()=>{s.setAttribute('aria-pressed',state.sort);s.textContent=state.sort?'Flyers go into the paper box':'Flyers go with the letters'};t();s.onclick=()=>{state.sort=!state.sort;t()}
 app.onGrab=r=>{
  if(clockPost>=0)return false;const t=(6-r.from[2])/r.dir[2];if(t<0)return false;const p=add(r.from,scl(r.dir,t));let best=null
  for(const b of post)if(!b.gone&&b.where==='floor'&&!b.towed&&!(sim.arm&&state.target===b)){const l=back(b.fr,[p[0],p[1],b.mid[2]]);if(Math.abs(l[0])<b.K.L/2&&Math.abs(l[1])<b.K.W/2&&(!best||b.ord>best.ord))best=b}
  if(!best)return false;best.where='user';best.lock=[];state.drop=best;for(const p of best.X)p[2]+=50;return true
 }
 app.onDrag=r=>{const b=state.drop;if(!b||r.dir[2]>-.02)return;const t=(50-r.from[2])/r.dir[2],p=[clamp(r.from[0]+r.dir[0]*t,-700,760),clamp(r.from[1]+r.dir[1]*t,-440,440)],c=mean3(b.X);for(const x of b.X){x[0]+=p[0]-c[0];x[1]+=p[1]-c[1]}b.fr=sheet(b);b.mid=b.fr.slice(12,15)}
 app.onDrop=()=>{const b=state.drop;if(!b)return;state.drop=null;b.where='floor';b.lock=null;b.ord=order++;b.note='';b.miss=0;b.P=b.X.map(p=>p.slice());for(const v of b.V)v[0]=v[1]=v[2]=0;wakeUp(b)}
}
newPost()
if(live){buildRoom();buildGear();scene.centre=[-1150,300,200];scene.radius=2500;scene.sun=norm([-.38,-.55,1]);scene.sky='#e9e2d5'
 scene.labels=[{text:'Letter slot, 1 m up',p:[890,0,SLOT],dx:-90,dy:-50},{text:'Letter tongs: steel tongue, rubber tip',p:()=>tool.at==='on'?null:at(tool.at==='claw'&&sim.arm?shinM():mul(P3.robotBase(),PARKM),TP),dx:-150,dy:-90},{text:'Sloping rack',p:()=>at(mul(P3.robotBase(),RACK),[150,-60,0]),dx:70,dy:-60},{text:'Low tray for letters',p:[-1440,1130,40],dx:-90,dy:-70},{text:'Paper box for flyers',p:[-1050,1130,40],dx:60,dy:-70},{text:'Heavy post goes here',p:[-1330,175,2],dx:-40,dy:80}]
 wire();fresh();settled_();cam_.follow=cam_.auto=false;Object.assign(view,VIEWS['The whole way'],{at:VIEWS['The whole way'].at.slice(),min:220,max:9500,fov:30});if(stage.clientWidth<520)view.dist*=1.5
 phase(1);state.what='Waiting';say('The post has come: '+post.length+' pieces on the hard floor behind the door. Press the button, or drag them about first.');marks();P3.start()}
return {state,post,newPost,job,halt,wild,settled_,replay,tool,standFor,over,things,spotsAt,start:start_,fresh,cam:cam_,views:VIEWS,ob,set seed(v){seed=v}}
})()
if(typeof module!=='undefined'&&module)module.exports=MAIL
