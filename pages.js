'use strict'
// The one list of playground pages, used by the small gallery on the front page (<div data-gallery="small">), the gallery with descriptions (simulations.html, <div data-gallery>) and by the row of links at the top
// of every simulation (an empty <nav data-pages>). To add a page: add a line here and a picture img/sims/<name>.webp (800 x 600).
;(()=>{
const GROUPS=[
 ['Around the home',[
  ['torch.html','Hold the light','Under the sink with both hands full. It keeps the lamp where your own hands cast no shadow.'],
  ['bench.html','Mind the screws','Keeps every screw in order while you take something apart, and goes looking for the one that rolls away.'],
  ['stairs.html','Climb and sweep the stairs','Climbs each step sideways, like a crab, then sweeps from the top down. Worked out in simulation, not yet tried.'],
 ]],
 ['Tidying and cleaning',[
  ['rev-f-walk.html','Tidy the floor','Picks small things off the floor, or takes your orders. You can drive it yourself.'],
  ['hamper.html','Clear the bedroom floor','Socks on one mat, toys on the other. Pull the cord and each mat is a sack.'],
  ['cables.html','Clear the cables','Takes the tangle apart one lead at a time and lays each into hooks along the wall.'],
  ['spill.html','Clean up a spill','Stays on the dry side, soaks the juice up pad by pad and wipes the sticky film.'],
  ['highchair.html','Clean under the high chair','Peas, pasta and yoghurt, three times a day. Big bits first, then the brush, then a damp pad.'],
  ['shoes.html','Line up the shoes','Too heavy to lift, so it hooks each shoe by the heel, pulls it over and stands the pairs in a row.'],
  ['glass.html','Sweep up broken glass','It warns you, stands between you and the pieces, sweeps, and tells you what it may have missed.'],
  ['grout.html','Scrub the tile joints','A small stiff brush, a hand’s width at a time. Slow, but it has all night, and the next one.'],
  ['bed.html','Make the bed','From a duvet thrown on in a heap to a made bed, with a cord, a clip and a reel.'],
  ['baseboard.html','Dust the baseboards','The ledge nobody bends down for, and the bits behind pipes and desk legs.'],
 ]],
 ['Finding and fetching',[
  ['slippers.html','Bring your slippers','Turns them the right way up, tows them over by the heel and pushes them in beside your feet.'],
  ['paper.html','Bring toilet paper','You press the button. It fetches a roll, knocks, and comes in backwards.'],
  ['mail.html','Bring in the post','Picks it up from the hall, takes the letters to your desk and the flyers to the paper box.'],
  ['leaving.html','Never leave without your keys','Collects keys, wallet and card at night, waits by the door, and taps when you forget one.'],
  ['find.html','Find what you lost','Keys, an earring, an earbud. It really has to search, and you see what its camera sees.'],
 ]],
 ['Looking after you',[
  ['charge.html','Keep things charged','Fetches whatever will run out first, puts it on a charging plate and brings it back full.'],
  ['phone.html','Hold your phone','It finds where you can see the screen, swipes for you, and takes the phone away when time is up.'],
  ['nap.html','When a baby is asleep on you','You cannot get up. It brings the remote, a snack, your water and the dummy, on soft feet.'],
  ['back.html','Scratch your back','Stands beside you on the bed and reaches over. Left a bit, up a bit, there.'],
 ]],
 ['Night and morning',[
  ['alarm.html','The alarm that walks away','Your phone rings on its back. Reach for it and it steps out of reach.'],
  ['nightlight.html','Light the way at 3 am','Two dim lamps on the spot where your next step lands, and the toys pushed aside.'],
 ]],
 ['Keeping watch',[
  ['tie.html','Tie your shoe','Lies down on its shell, pulls the laces tight with both front claws and makes a bow. Not always at the first try.'],
  ['pills.html','The pill round','Brings the closed pill box and water, waits, and tells one person you chose if the lid stays shut.'],
  ['fall.html','Your phone after a fall','You are on the floor and the phone is not. It brings it to the hand you can move, or calls for you.'],
  ['night.html','The night round','Checks the stove, the doors, the fridge and the floor under the sink, and says what it cannot tell.'],
 ]],
 ['With animals',[
  ['cat.html','Play with the cat','A feather on a string, and a cat with a mind of its own. The skill is knowing when to stop.'],
  ['paws.html','Wipe up the paw prints','Follows the trail through the hall, wipes each print with one claw and dries it with the other.'],
  ['litter.html','Sweep round the litter box','A few thousand grains across the floor, gathered with a wide broom while the cat looks on.'],
  ['spider.html','Take the spider outside','A clear cup, a thin card and soft steps. Nobody has to go near it, and nobody is hurt.'],
 ]],
 ['In the garden',[
  ['garden.html','Tend the garden','Steps between the plants, pulls young weeds and gives the dry ones a drink.'],
  ['ants.html','Ants in the lawn','Follows them home, sets closed bait stations, counts for weeks and rakes the empty mounds flat.'],
  ['poop.html','After the dog','Walks the lawn in lines, and rakes what the dog left into a bag on a flat pan.'],
  ['edges.html','Trim the edges','The strip the mower leaves. Roll a ball in and watch the blade stop.'],
 ]],
 ['Art and play',[
  ['mosaic.html','A mosaic every morning','Takes the old picture apart, sorts the tiles and lays a new one while you sleep.'],
  ['surprise.html','A domino surprise','Lays a heart, a wave or a letter overnight. In the morning you tip the first one.'],
  ['chess.html','Chess with a far-away friend','They send a move, Nanobot walks round the board and plays it.'],
 ]],
]
const here=location.pathname.split('/').pop().replace(/\.html$/,''),is=f=>f.replace('.html','')===here
const el=(tag,text,o={})=>Object.assign(document.createElement(tag),{textContent:text},o)
for(const nav of document.querySelectorAll('nav[data-pages]')){
 const mine=GROUPS.find(g=>g[1].some(p=>is(p[0])))
 nav.append(el('a','All simulations',{href:'simulations.html'}))
 for(const [file,name] of mine?mine[1]:[]){const a=el('a',name,{href:file});if(is(file))a.setAttribute('aria-current','page');nav.append(a)}
}
// On a simulation page: its gallery picture stands in the 3D view until the scene has been drawn, so that there is something to see at once.
if(document.querySelector('nav[data-pages]')&&GROUPS.some(g=>g[1].some(p=>is(p[0])))){
 const s=el('style',`#stage{background:#dfe3e1 url(img/sims/${here}.webp) center/cover}`);document.head.append(s)
 addEventListener('load',()=>setTimeout(()=>s.remove(),250))
}
const card=([file,name,text],small)=>{const a=el('a','',{href:file}),img=el('img','',{src:'img/sims/'+file.replace('.html','')+'.webp',alt:'',width:800,height:600,loading:'lazy'});const shot=el('i','',{className:'shot'});shot.append(img);a.append(shot,el('strong',name));if(small)a.title=text;else a.append(el('span',text));return a}
for(const box of document.querySelectorAll('[data-gallery="small"]')){const row=el('div','',{className:'sims small'});row.append(...GROUPS.flatMap(g=>g[1]).map(p=>card(p,true)));box.append(row)}
for(const box of document.querySelectorAll('[data-gallery=""]'))for(const [title,pages] of GROUPS){
 box.append(el('h2',title,{className:'simgroup'}));const row=el('div','',{className:'sims'})
 row.append(...pages.map(p=>card(p)))
 box.append(row)
}
// The menu button for small screens (front page and simulations.html)
const top=document.querySelector('header.top'),menu=top&&top.querySelector('nav')
if(menu){
 const b=el('button','',{type:'button',className:'menubtn',innerHTML:'<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" aria-hidden="true"><path d="M4 6h16"/><path d="M4 12h16"/><path d="M4 18h16"/></svg>'})
 const set=open=>{top.classList.toggle('open',open);b.setAttribute('aria-expanded',open);b.setAttribute('aria-label',open?'Close menu':'Open menu')}
 menu.id='menu';b.setAttribute('aria-controls','menu');set(false);menu.before(b)
 b.onclick=()=>set(!top.classList.contains('open'))
 top.addEventListener('click',e=>{if(e.target.closest('a'))set(false)})
 document.addEventListener('pointerdown',e=>{if(!top.contains(e.target))set(false)},true) // caught on the way down: a video's controls keep their taps
 document.addEventListener('keydown',e=>{if(e.key==='Escape'&&top.classList.contains('open')){set(false);b.focus()}})
}
})()
