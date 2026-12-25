# phasealignrobotics.com

Source of the Phase Align Robotics website. Plain HTML and CSS, no build step; served by GitHub Pages.

- `index.html`, `style.css`: the main page.
- `rev-f-poses.html`, `rev-f-poses.js`, `img/revf/poses/geometry.js`: 3D viewer of the next robot, generated from its CAD.
- `img/`: photos and renders, resized for the web, with camera metadata removed.
- `CNAME`: tells GitHub Pages which domain to serve.

Preview locally: `python3 -m http.server 8080` in this folder, then open http://localhost:8080.
