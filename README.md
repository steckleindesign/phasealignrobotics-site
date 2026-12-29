# phasealignrobotics.com

Source of the Phase Align Robotics website. Plain HTML and CSS, no build step; served by GitHub Pages.

- `index.html`, `style.css`: the main page.
- `rev-f-poses.html`: only forwards to the playground (old links). `rev-f-poses.js` is no longer loaded by any page. `img/revf/poses/geometry.js`: the next robot's 3D model, limit tables and stored poses, generated from its CAD.
- `rev-f-walk.html`, `rev-f-walk.js`, `rev-f-play.js`, `rev-f-move.js`, `rev-f-physics.js`: playground, the one interactive page. Two modes: give it jobs, or move it yourself (`rev-f-move.js`: every joint by slider or by dragging a leg, the 12 stored poses, claws that hold what they close on; open with `#move`). Walking (gaits, speed, direction, turning) on the same geometry and limit tables, plus toy bricks and socks that Nanobot fetches and drops in its tray, or sits down and sweeps onto its drawer. The things are simulated (`rev-f-physics.js`: balls and links, position-based, 360 steps a second); the robot is not: joint angles are solved from foot and claw positions, and torque, slip and tipping are not simulated. A gripped thing is held until the claw opens. Only the tray is loaded: the claws cannot reach inside the drawer.
- `play3d.js`, `play3d.css`: a small 3D engine shared by the room scenes below (global `P3`): orbit camera, sun and lamps, soft shadows, contact darkness, reflections, procedural materials (`P3.MATS`: oak, linen, chrome and so on; no picture files), labels, and helpers that walk the playground's robot around a room and use a front leg as an arm. On a slow graphics chip it lowers its own quality. It loads after `geometry.js` and `rev-f-walk.js` and reuses their robot. No libraries.
- `bed.html`, `bed.js`, `play3d-cloth.js`: Nanobot makes a bed, starting from a duvet thrown on in a heap (any way round). The duvet is simulated cloth (points and links, friction on the sheet, layers that pile up and weigh on each other). The robot rides the lift up and clips a cord onto the duvet; a reel on the station pulls. It has the low edge of the heap pulled out towards a corner until a loop turns up, hangs four of the duvet's eight loops on four corner posts, nudges folded edges over the sides and squares the pillows. `BEDSIM` in `bed.js` has no drawing and also runs in Node: `crumple` makes the heap, `next` decides what to clip onto, `flaps` finds folded-back edges.
- `play3d-decor.js` (global `DECOR`): furniture, floors, walls, windows, plants and small things for all rooms. More of the same by area: `play3d-decor-living.js`, `-bed`, `-kitchen`, `-hall`, `-study`, `-table`, `-yard`. They only draw; what the robot can bump into is defined in each page.
- `play3d-figure.js` (global `FIGURE`): the people, with faces, hair and clothes; the options are at the top of the file.
- `bed-heap.js`: the duvet's first heap, stored so the page opens with it. `rev-f-stage.js`: the playground's surroundings.
- `simulations.html`: the gallery of all simulations with descriptions; the front page's Capabilities section shows the same list as small pictures. `pages.js`: the one list of them, which fills the gallery and the row of links (`<nav data-pages>`) on every simulation page; add a page by adding a line and a picture `img/sims/<name>.webp`.
- `play3d-person.js`: `makePerson`, a simple human figure (lying face down, sitting, reclined) for scenes with a person in them. It can also say where the body's surface is.
- `lift.html`, `lift.js`, `play3d-lift.js`: the charging station that is also a lift, beside a couch. The page is not in the gallery since 2026-12-29. `makeLift` in `play3d-lift.js` is the reusable part; the bed scene uses it too.
- `baseboard.html`, `baseboard.js`: Nanobot dusts the baseboards of a room, with a side pad on the long runs and a hand duster in a claw behind pipes and furniture legs.
- `play3d-rope.js`: `makeRope`, a simulated cord or cable (points with weight, friction on the floor and on other cords, corners it can catch on). Used by the cables page.
- The other simulations are one page each, `<name>.html` with its scene and job in `<name>.js`:
  - Cleaning: `hamper` (socks and toys), `cables`, `spill`, `highchair`, `glass`, `grout`, `stairs`, `litter`, `paws`, `shoes`.
  - Fetching: `slippers`, `paper` (toilet paper), `find` (lost things), `mail`, `leaving` (keys, wallet, card).
  - For a person: `charge`, `phone`, `back`, `nap`, `alarm`, `nightlight`, `fall`, `pills`, `night` (stove, doors, leaks), `tie` (shoelaces), `torch`, `bench`.
  - Outdoors and animals: `garden`, `edges`, `ants`, `poop` (after the dog), `cat`, `spider`.
  - For fun: `chess`, `surprise`, `mosaic` (a picture of loose tiles every morning).
- Every start is random, and a job can fail. Pages say what the robot is told for free, what is assumed and what has not been built; keep that text in step with the code.
- In all of them the robot moves exactly as commanded (joint angles solved from foot and claw positions, inside the design's limits). Strength, balance and grip are not simulated, and the lift, the reel and the hand tools have not been built. Each page says so.
- `img/`: photos and renders, resized for the web, with camera metadata removed.
- `CNAME`: tells GitHub Pages which domain to serve.

Preview locally: `python3 -m http.server 8080` in this folder, then open http://localhost:8080.
