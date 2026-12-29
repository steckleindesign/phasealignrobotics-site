// Going from a gallery picture to its simulation: the picture grows into the 3D view (browsers that cannot do this just change the page).
// Loaded in the head of every page, before anything is drawn. pages.js puts the same picture behind the 3D view until the scene has been drawn.
(()=>{
const base=u=>{try{return new URL(u).pathname.split('/').pop().replace(/\.html$/,'')}catch(e){return ''}}
const keep=v=>{try{if(v)sessionStorage.setItem('from',JSON.stringify(v));else{const s=sessionStorage.getItem('from');sessionStorage.removeItem('from');return s&&JSON.parse(s)}}catch(e){}return null}
// leaving the gallery: name the picture that belongs to the page we go to, and remember where it is
addEventListener('pageswap',e=>{
 const name=e.viewTransition&&e.activation&&e.activation.entry&&base(e.activation.entry.url);if(!name)return
 const a=[...document.querySelectorAll('.sims a')].find(a=>base(a.href)===name),el=a&&a.querySelector('.shot'),r=el&&el.getBoundingClientRect();if(!r||r.bottom<0||r.top>innerHeight)return
 el.style.viewTransitionName='sim';keep([name,r.left,r.top,r.width,r.height]);setTimeout(()=>{el.style.viewTransitionName=''},1500)
})
// arriving: the growing is written as a movement and a scaling only, which stays smooth while the page is busy building its scene
addEventListener('pagereveal',e=>{
 const from=keep(),stage=document.querySelector('#stage');if(!stage)return
 if(!e.viewTransition||!from||from[0]!==base(location.href)){stage.style.viewTransitionName='none';return}
 const r=stage.getBoundingClientRect(),s=document.createElement('style'),[,x,y,w,h]=from
 s.textContent=`@keyframes simgrow{from{transform:translate(${x}px,${y}px) scale(${w/r.width},${h/r.height})}}::view-transition-group(sim){animation-name:simgrow;transform-origin:0 0}`+
  '::view-transition-image-pair(sim){overflow:hidden;border-radius:14px}::view-transition-old(sim),::view-transition-new(sim){width:100%;height:100%;object-fit:cover}'
 document.head.append(s);e.viewTransition.finished.finally(()=>{s.remove();stage.style.viewTransitionName='none'})
})
})()
