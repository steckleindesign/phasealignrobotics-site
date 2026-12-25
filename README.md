# phasealignrobotics.com

Source of the Phase Align Robotics website. Plain HTML and CSS, no build step; served by GitHub Pages.

- `index.html`, `style.css`: the main page.
- `rev-f-poses.html`, `rev-f-poses.js`, `img/revf/poses/geometry.js`: 3D viewer of the next robot, generated from its CAD.
- `rev-f-walk.html`, `rev-f-walk.js`, `rev-f-play.js`, `rev-f-physics.js`: playground. Walking (gaits, speed, direction, turning) on the same geometry and limit tables, plus toy bricks and socks that Nanobot fetches and drops in its tray. The things are simulated (`rev-f-physics.js`: balls and links, position-based, 360 steps a second); the robot is not: joint angles are solved from foot and claw positions, and torque, slip and tipping are not simulated. A gripped thing is held until the claw opens. Only the tray is loaded: the claws cannot reach inside the drawer.
- `img/`: photos and renders, resized for the web, with camera metadata removed.
- `CNAME`: tells GitHub Pages which domain to serve.

Preview locally: `python3 -m http.server 8080` in this folder, then open http://localhost:8080.
