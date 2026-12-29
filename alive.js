'use strict'
// Movement on the front page and simulations.html: sections rise into place, Nanobot walks along the lines between sections as you scroll, videos run
// while they can be seen, and the menu shows where you are. Loaded after pages.js. Without this file, or with "reduce motion" set, everything is simply there.
;(()=>{
const calm=matchMedia('(prefers-reduced-motion: reduce)').matches,all=(s,r=document)=>[...r.querySelectorAll(s)]

// ---- the turning robot: <a data-turn="48"> holds the first of 48 views (img/revf/turn/00.webp ...). It turns with the scrolling, and by hand: drag sideways or use the arrow keys.
for(const box of all('a[data-turn]')){
 const n=+box.dataset.turn,img=box.querySelector('img'),views=[],cv=document.createElement('canvas'),ctx=cv.getContext('2d')
 cv.width=800;cv.height=600;cv.setAttribute('aria-hidden','true');box.classList.add('turn')
 let at=0,goal=0,hand=0,drag=null,moved=false,when=0,shown=-1,going=false,fling=0
 const ready=k=>views[k]&&views[k].ok
 const paint=()=>{let k=((Math.round(at)%n)+n)%n;for(let d=0;d<n/2;d++){const a=(k+d)%n,b=(k-d+n)%n;if(ready(a)){k=a;break}if(ready(b)){k=b;break}}   // the nearest view that has arrived
  if(k!==shown&&ready(k)){ctx.clearRect(0,0,800,600);ctx.drawImage(views[k],0,0);shown=k;if(!cv.parentNode){box.append(cv);img.style.opacity=0}}}
 const aim=()=>{const r=box.getBoundingClientRect(),part=Math.min(1,Math.max(0,(innerHeight-r.top)/(innerHeight+r.height)));goal=(calm?0:(part-.5)*n*.9)+hand}      // front view in the middle of the screen
 const tick=()=>{if(!drag&&Math.abs(fling)>.02){hand+=fling;fling*=.93;aim()}else if(!drag)fling=0
  at+=(goal-at)*(drag?.5:.14);paint();if(drag||fling||Math.abs(goal-at)>.05)requestAnimationFrame(tick);else going=false}
 const go=()=>{aim();if(!going){going=true;requestAnimationFrame(tick)}}
 const fetchViews=()=>{const order=[];for(const s of [8,4,2,1])for(let k=0;k<n;k+=s)if(!order.includes(k))order.push(k)                         // a rough turn first, then the steps between
  let next=0;const one=()=>{if(next>=order.length)return;const k=order[next++],v=new Image;views[k]=v;v.onload=()=>{(v.decode?v.decode():Promise.resolve()).catch(()=>{}).then(()=>{v.ok=true;if(next<8)at=goal;shown=-1;paint();one()})};v.onerror=one;v.src='img/revf/turn/'+String(k).padStart(2,'0')+'.webp'}
  for(let k=0;k<6;k++)one()}
 new IntersectionObserver((es,o)=>{if(es.some(e=>e.isIntersecting)){o.disconnect();aim();at=goal;fetchViews()}},{rootMargin:'700px'}).observe(box)
 addEventListener('scroll',()=>{const r=box.getBoundingClientRect();if(r.bottom>-50&&r.top<innerHeight+50)go()},{passive:true})
 box.addEventListener('dragstart',e=>e.preventDefault())
 box.addEventListener('pointerdown',e=>{if(e.button)return;drag={x:e.clientX,id:e.pointerId};moved=false;fling=0})
 addEventListener('pointermove',e=>{if(!drag||e.pointerId!==drag.id)return;const d=e.clientX-drag.x;if(!moved&&Math.abs(d)<5)return;moved=true;box.classList.add('used');drag.x=e.clientX;fling=-d/box.offsetWidth*n*.75;when=e.timeStamp;hand+=fling;go()})
 const drop=e=>{if(drag&&e.pointerId===drag.id){drag=null;if(calm||e.timeStamp-when>90)fling=0;go()}};addEventListener('pointerup',drop);addEventListener('pointercancel',drop)
 box.addEventListener('click',e=>{if(moved)e.preventDefault()})                 // a plain click still opens the big picture
 box.addEventListener('keydown',e=>{const d=e.key==='ArrowLeft'?2:e.key==='ArrowRight'?-2:0;if(d){e.preventDefault();hand+=d;go()}})
}

// ---- the tiled floor between Tools and Product: green tiles shrink away as it scrolls up, and the lighter floor shows between them
for(const s of all('.green + .clay')){
 const cv=document.createElement('canvas'),ctx=cv.getContext('2d');cv.className='tiles';cv.setAttribute('aria-hidden','true');s.prepend(cv)
 const chance=(x,y,k)=>{const v=Math.sin(x*127.1+y*311.7+k*74.7)*43758.5453;return v-Math.floor(v)}
 const base=getComputedStyle(all('.green')[0]).getPropertyValue('--bg').trim(),greens=['#1a4837','#26604a','#0d2a20','#3b7a5f']
 let at=0,going=false,drawn=''
 const paint=()=>{
  const w=cv.clientWidth,h=cv.clientHeight,d=Math.min(devicePixelRatio||1,2),key=[w,h,at.toFixed(3)].join();if(key===drawn)return;drawn=key
  if(cv.width!==Math.round(w*d)||cv.height!==Math.round(h*d)){cv.width=Math.round(w*d);cv.height=Math.round(h*d)}
  ctx.setTransform(d,0,0,d,0,0);ctx.clearRect(0,0,w,h)
  const rows=8,t=h/rows,cols=Math.ceil(w/t)
  for(let y=0;y<rows;y++)for(let x=0;x<cols;x++){
   const r=(y+.5)/rows,fill=1.2+(1.08-r*1.22-1.2)*at,k=Math.min(1,Math.max(0,(fill-chance(x,y,1))/.16));if(k<=0)continue      // fill: how many tiles of this row are still there
   const c=chance(x,y,2),odd=chance(x,y,3);ctx.fillStyle=y&&odd>.978?'#c2603f':y>1&&odd>.962?'#7cc7a0':c<r*.6?greens[Math.floor(chance(x,y,4)*greens.length)]:base
   const e=k*k*(3-2*k),z=k>=1?t+.6:t*(.25+.67*e),o=(t-z)/2;ctx.globalAlpha=Math.min(1,k*3);ctx.beginPath();ctx.roundRect(x*t+o,y*t+o,z,z,k>=1?0:t*.12);ctx.fill()
  }
  ctx.globalAlpha=1
 }
 const goal=()=>calm?1:Math.min(1,Math.max(0,(innerHeight*.95-cv.getBoundingClientRect().top)/(innerHeight*.7)))
 const tick=()=>{const g=goal();at+=(g-at)*.12;if(Math.abs(g-at)<.002)at=g;paint();if(at!==g)requestAnimationFrame(tick);else going=false}
 const go=()=>{const r=cv.getBoundingClientRect();if(!going&&r.bottom>-200&&r.top<innerHeight+200){going=true;requestAnimationFrame(tick)}}
 at=goal();paint();go();addEventListener('scroll',go,{passive:true});addEventListener('resize',go)
}

// ---- the soft-edged videos have one small button in place of the browser's bar; a click on the picture does the same
for(const box of all('.duo .soft')){
 const v=box.querySelector('video');if(!v)continue
 const b=document.createElement('button');b.type='button';b.className='playbtn';box.after(b);v.controls=false
 const name=()=>{b.textContent=v.paused?'play':'pause';b.setAttribute('aria-label',v.paused?'Play the video':'Pause the video')}
 const flip=()=>{if(v.paused)v.play().catch(()=>{});else v.pause()}
 b.onclick=flip;v.onclick=flip;v.style.cursor='pointer';v.addEventListener('play',name);v.addEventListener('pause',name);name()
}

// ---- the menu marks the section in the middle of the screen
const links=all('header.top nav a[href^="#"]')
if(links.length){
 const mark=new IntersectionObserver(es=>{for(const e of es){const a=links.find(a=>a.hash==='#'+e.target.id);if(a)a.classList.toggle('here',e.isIntersecting)}},{rootMargin:'-45% 0px -54% 0px'})
 all('main section[id]').forEach(s=>mark.observe(s))
}
if(calm){all('video[autoplay]').forEach(v=>{v.autoplay=false;v.pause()});return}

// ---- rise into place, once
const parts=all('main section:not(.hero) :is(.label,h1,h2,h3.rev,.simgroup,.lede,.revnote,.toolgroup,figure,.specs,.cta,.sims a)')
const show=new IntersectionObserver(es=>{
 const seen=es.filter(e=>e.isIntersecting||e.boundingClientRect.bottom<0)
 seen.forEach((e,n)=>{
  const el=e.target;show.unobserve(el);el.classList.remove('wait')
  if(!e.isIntersecting)return
  const small=el.matches('.sims a')
  el.animate([{opacity:0,transform:small?'translateY(18px) scale(.94)':'translateY(28px)'},{opacity:1,transform:'none'}],{duration:small?480:650,delay:Math.min(n*(small?28:80),640),easing:'cubic-bezier(.2,.7,.2,1)',fill:'backwards'})
 })
},{rootMargin:'0px 0px -7% 0px'})
for(const el of parts)if(el.getBoundingClientRect().top>innerHeight*.93){el.classList.add('wait');show.observe(el)}

// ---- videos run while at least half of them is on the screen; one you stopped yourself stays stopped
const thrifty=navigator.connection&&navigator.connection.saveData
const run=new IntersectionObserver(es=>{for(const {target:v,isIntersecting:on} of es){
 v.inView=on
 if(!on){if(!v.paused){v.byPage=true;v.pause()}}
 else if(!v.stopped&&!(thrifty&&!v.autoplay))v.play().catch(()=>{})
}},{threshold:.5})
all('main video').forEach(v=>{
 v.addEventListener('pause',()=>{if(v.byPage)v.byPage=false;else if(v.inView&&!v.ended)v.stopped=true})
 v.addEventListener('play',()=>{v.stopped=false})
 run.observe(v)
})

// ---- the walker: 24 pictures of one walking cycle, taken from the design's 3D model (6 x 4, 256 px wide each). Its place follows the scrolling, at its own pace.
const N=24,STRIDE=.24                                     // one cycle moves it this share of its own width (a little more than the true stride, so the feet are not a blur)
const walkers=all('main section:not(:last-child)').filter(s=>s.offsetHeight>200).map((s,n)=>{
 const el=document.createElement('div');el.className='walker';el.setAttribute('aria-hidden','true');s.append(el)
 return {s,el,left:n%2===1,x:0,on:false}
})
// Below Capabilities three toy bricks lie on its way. It stops at each one, picks it up and drops it in its tray: 39 pictures of the picking routine of the walking page,
// from the same view as the walk (8 x 5, robot and brick on separate sheets; the last cell is the brick lying on the floor).
const PICK=39,PACE=13,COLS=8
const cell=f=>`${f%COLS*100/(COLS-1)}% ${Math.floor(f/COLS)*25}%`
const picker=walkers.find(w=>w.s.matches('.cream'))
if(picker){
 const w=picker,arm=document.createElement('i');arm.className='arm';w.el.append(arm);w.arm=arm;w.bricks=[]
 new IntersectionObserver((es,o)=>{if(!es.some(e=>e.isIntersecting))return;o.disconnect()
  const url=c=>`img/nanobot-pick${c}.webp`,load=c=>{const i=new Image();i.src=url(c);return i.decode()}
  Promise.all(['','-red','-yellow','-blue'].map(load)).then(()=>{
   w.bricks=[['-red',.2],['-yellow',.47],['-blue',.74]].map(([c,share])=>{const el=document.createElement('div');el.className='brick';el.setAttribute('aria-hidden','true');el.style.backgroundImage=`url(${url(c)})`;el.style.backgroundPosition=cell(39);w.el.before(el);return {el,share,sheet:`url(${url(c)}), url(${url('')})`,got:false}})
   w.laid='';lay(w);wake()
  }).catch(()=>{})                                          // no pictures, no bricks: it just walks
 },{rootMargin:'900px 0px'}).observe(w.s)
}
const flip=(w,x,wide,size)=>w.left?`translateX(${(wide-size-x).toFixed(1)}px) scaleX(-1)`:`translateX(${x.toFixed(1)}px)`
/** Puts the bricks where the robot's stride has all four feet down, so the picking pictures join on to the walk. */
function lay(w){
 const size=w.el.offsetWidth,wide=w.s.clientWidth;if(w.laid===size+'/'+wide)return;w.laid=size+'/'+wide
 const cycle=size*STRIDE;for(const b of w.bricks){b.at=(Math.round(b.share*(wide-size)/cycle)+.51)*cycle;b.el.style.transform=flip(w,b.at,wide,size)}
}
function pickUp(w,dt){                                     // true while it is busy with a brick
 const b=w.now;if(!b)return false
 w.t+=dt;const f=Math.floor(w.t*PACE);b.el.hidden=true
 if(f>=PICK){w.now=null;w.el.classList.remove('busy');return false}
 w.arm.style.backgroundPosition=cell(f)+', '+cell(f);return true
}
const start=()=>{for(const w of walkers)if(!w.x)w.el.style.transform=flip(w,0,w.s.clientWidth,w.el.offsetWidth)};start();addEventListener('resize',start)      // at its own end from the first picture on
let busy=false,before=0
function step(now){
 const dt=Math.max(0,Math.min(.05,(now-before)/1000));before=now;let more=false
 const got=walkers.filter(w=>w.on).map(w=>[w,w.s.getBoundingClientRect(),w.el.offsetWidth])
 for(const [w,r,size] of got){
  const cycle=size*STRIDE,room=r.width-size,part=Math.min(1,Math.max(0,(innerHeight*.98-r.bottom)/(innerHeight*.8)))
  if(w.bricks)lay(w)
  if(pickUp(w,dt)){more=true;continue}
  let goal=Math.max(.01,Math.floor(part*room/cycle*4)/4+.01)*cycle          // stop where all four feet are down: at every quarter of the cycle
  const next=w.bricks&&w.bricks.find(b=>!b.got&&b.at>w.x-1&&b.at<=goal+1);if(next)goal=next.at
  const gap=goal-w.x,most=size*Math.min(1.5,.4+Math.abs(gap)/size)*dt;w.x+=Math.min(most,Math.max(-most,gap));if(Math.abs(goal-w.x)>.05)more=true
  if(next&&Math.abs(next.at-w.x)<.05){w.x=next.at;w.now=next;next.got=true;w.t=0;w.arm.style.backgroundImage=next.sheet;w.arm.style.backgroundPosition=cell(0)+', '+cell(0);w.el.classList.add('busy');next.el.hidden=true;more=true}
  const f=Math.floor((w.x/cycle%1+1)%1*N)%N
  w.el.style.transform=flip(w,w.x,r.width,size)
  w.el.style.backgroundPosition=`${f%6*20}% ${Math.floor(f/6)*100/3}%`
 }
 if(more)requestAnimationFrame(step);else busy=false
}
const wake=()=>{if(!busy){busy=true;before=performance.now();requestAnimationFrame(step)}}
const near=new IntersectionObserver(es=>{for(const e of es){
 const w=walkers.find(w=>w.el.parentNode===e.target.parentNode);w.on=e.isIntersecting
 if(w.bricks&&!w.on&&e.boundingClientRect.top>innerHeight){w.x=0;w.now=null;w.el.classList.remove('busy');for(const b of w.bricks){b.got=false;b.el.hidden=false}}      // scrolled back up, out of sight: the bricks lie there again
}wake()},{rootMargin:'20px'})
for(const w of walkers){const line=document.createElement('i');line.className='walkline';w.s.append(line);near.observe(line)}
addEventListener('scroll',wake,{passive:true});addEventListener('resize',wake)

// ---- the sage Nanobot on the line of the footer: the page ends there, so it walks by itself, off one edge and back again, while the footer is on the screen
const foot=document.querySelector('footer')
if(foot){
 const el=document.createElement('div');el.className='walker sage';el.setAttribute('aria-hidden','true');foot.append(el)
 let x=null,way=1,then=0,frame=0
 const stroll=now=>{
  const dt=Math.max(0,Math.min(.05,(now-then)/1000)),size=el.offsetWidth,room=foot.clientWidth;then=now
  if(x===null)x=room*.06
  x+=way*size*.4*dt;if(x>room+8)way=-1;else if(x<-size-8)way=1
  const f=Math.floor(((way*x/(size*STRIDE))%1+1)%1*N)%N
  el.style.transform=`translateX(${x.toFixed(1)}px)`+(way<0?' scaleX(-1)':'')
  el.style.backgroundPosition=`${f%6*20}% ${Math.floor(f/6)*100/3}%`
  frame=requestAnimationFrame(stroll)
 }
 new IntersectionObserver(([e])=>{cancelAnimationFrame(frame);if(e.isIntersecting){then=performance.now();frame=requestAnimationFrame(stroll)}},{rootMargin:'120px 0px'}).observe(foot)
}
})()
