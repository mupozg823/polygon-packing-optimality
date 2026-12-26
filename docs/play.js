// The interactive picture. Everything here is ordinary floating-point geometry for looking at; the proof is the Lean code.
const INK = {octagon: '#2f6fde', hexagon: '#f0a81c', pentagon: '#e0527a', domino: '#1f9d74', tromino: '#8a5be0', square: '#1f9d74', tan: '#8a5be0', tri: '#e0527a'};
const MANY = {octagon: 'octagons', hexagon: 'hexagons', pentagon: 'pentagons', domino: 'dominoes', tromino: 'L-trominoes', square: 'squares', tan: 'right triangles', tri: 'triangles'};
const ONE = {tromino: 'L-tromino', tan: 'right triangle', tri: 'triangle'}, PERIOD = {octagon: 45, hexagon: 60, pentagon: 72, domino: 180, tromino: 360, square: 90, tan: 360, tri: 120};
const Cap = t => t[0].toUpperCase()+t.slice(1);
const WORD = ['none', 'one', 'two', 'three', 'four', 'five', 'six', 'seven', 'eight', 'nine', 'ten'];
const NS = 'http://www.w3.org/2000/svg', $ = s => document.querySelector(s);
// Tolerances of the picture only. EPS (length) keeps a piece that touches a wall, a point or the side of a zone on the near side of it; SLACK (radians, both ways)
// makes up for zone angles stored with six decimals. So a centre or an angle just outside a zone can count as inside here. The Lean code has no tolerances.
const EPS = 1e-7, SLACK = 1e-6;
const el = (n, a, p) => { const e = document.createElementNS(NS, n); for (const k in a) e.setAttribute(k, a[k]); if (p) p.append(e); return e; };
const pts = q => q.map(p => p[0].toFixed(5) + ',' + (-p[1]).toFixed(5)).join(' ');
const box = q => { const x = q.map(p => p[0]), y = q.map(p => p[1]); return [Math.min(...x), Math.min(...y), Math.max(...x), Math.max(...y)]; };
const still = matchMedia('(prefers-reduced-motion: reduce)');

// ---------- drawings ----------
function frame(svg, d, m) { const b = box(d.outline); svg.replaceChildren(); svg.setAttribute('viewBox', [b[0]-m, -b[3]-m, b[2]-b[0]+2*m, b[3]-b[1]+2*m].join(' ')); return b; }
function draw(svg, d) {
  const b = frame(svg, d, .04), k = 38, w = Math.max(...d.points.map(p => p[2]));
  svg.setAttribute('width', (b[2]-b[0]+.08)*k); svg.setAttribute('role', 'img'); svg.setAttribute('aria-label', `${d.n} ${MANY[d.piece]} in the smallest container`);
  el('polygon', {points: pts(d.outline), fill: 'var(--tray)'}, svg);
  for (const q of d.pieces) el('polygon', {points: pts(q), fill: INK[d.piece], stroke: 'var(--seam)', 'stroke-width': .05, 'stroke-linejoin': 'round'}, svg);
  el('polygon', {points: pts(d.outline), fill: 'none', stroke: 'var(--edge)', 'stroke-width': .08, 'stroke-linejoin': 'round'}, svg);
  for (const [x, y, v] of d.points) el('circle', {class: 'pin', cx: x, cy: -y, r: few(d)*(.05+.08*Math.sqrt(v/w)), fill: '#fff', stroke: '#131b2b', 'stroke-width': .045*few(d)}, svg);
}

// ---------- geometry ----------
const planes = V => V.map((p, i) => { const q = V[(i+1)%V.length], x = q[1]-p[1], y = p[0]-q[0], l = Math.hypot(x, y); return [x/l, y/l, (x*p[0]+y*p[1])/l]; }); // x·N <= h, counterclockwise
const turned = (V, a) => { const c = Math.cos(a), s = Math.sin(a); return V.map(([x, y]) => [c*x-s*y, s*x+c*y]); };
function parts(name, V) { // the L-tromino is two rectangles; the other pieces are convex
  if (name !== 'tromino') return [V];
  const o = V[0], a = [(V[1][0]-o[0])/2, (V[1][1]-o[1])/2], b = [(V[5][0]-o[0])/2, (V[5][1]-o[1])/2], at = (i, j) => [o[0]+i*a[0]+j*b[0], o[1]+i*a[1]+j*b[1]];
  return [[at(0, 0), at(2, 0), at(2, 1), at(0, 1)], [at(0, 0), at(1, 0), at(1, 2), at(0, 2)]];
}
// Where may the centre of the turned piece V be? A union of convex regions, each a list of half-planes.
function regions(d, V) {
  const sup = ([x, y]) => Math.max(...V.map(p => x*p[0]+y*p[1]));
  if (d.box !== 'ell') return [planes(d.outline).map(([x, y, h]) => [x, y, h-sup([x, y])])];
  const s = d.s, wall = [[1, 0], [-1, 0], [0, 1], [0, -1]].map(([x, y]) => [x, y, s-sup([x, y])]);
  const cut = planes(V).filter(([x, y]) => x > -EPS && y > -EPS).map(([x, y, h]) => [x, y, -h]); // an edge of the piece faces the missing corner
  return [[1, 0, -sup([1, 0])], [0, 1, -sup([0, 1])], ...cut].map(c => [...wall, c]);
}
const within = (R, x, y, e = EPS) => R.every(([a, b, h]) => a*x+b*y <= h+e);
function nearest(Rs, x, y) {
  let best = null, far = Infinity;
  const take = (R, u, v) => { const r = (u-x)**2+(v-y)**2; if (r < far && within(R, u, v)) { far = r; best = [u, v]; } };
  for (const R of Rs) {
    if (within(R, x, y, 0)) return [x, y];
    R.forEach(([a, b, h], i) => {
      const o = a*x+b*y-h; if (o > 0) take(R, x-o*a, y-o*b);
      for (let j = 0; j < i; j++) { const [c, d, k] = R[j], t = a*d-b*c; if (Math.abs(t) > 1e-9) take(R, (h*d-b*k)/t, (a*k-h*c)/t); }
    });
  }
  return best;
}
const covers = (H, x, y) => H.some(P => P.every(([a, b, h]) => a*x+b*y <= h+EPS)); // point given relative to the piece
const setup = (d, a) => { const V = turned(PACK.piece[d.piece], a); return {V, H: parts(d.piece, V).map(planes), R: regions(d, V)}; };
const weigh = (d, g, x, y) => { let t = 0; for (const [u, v, w] of d.points) if (covers(g.H, u-x, v-y)) t += w; return t/d.need; };

// ---------- the tool ----------
let S, run = 0;
const plain = d => d.points.every(p => p[2] === d.points[0][2] && p[2] >= d.need); // one pin is enough
const num = (x, k = 3) => (Math.round(x*10**k)/10**k).toFixed(k); // every rounded number goes to the nearest decimal and is shown with ≈
const about = (x, k = 3) => Math.abs(x-num(x, k)) < 1e-9 ? `${+num(x, k)}` : `≈\u00a0${num(x, k)}`;
function ratio(p, q) { // the exact fraction, then its decimals
  let a = p, b = q; while (b) [a, b] = [b, a%b]; p /= a; q /= a; const t = about(p/q);
  return q === 1 ? `${p}` : q < 1000 ? `${p}/${q} ${t[0] === '≈' ? t : `= ${t}`}` : t;
}
const forced = d => d.zones ? [d.need+(d.n-1)*d.low, d.need] : [d.n, 1]; // the least that n pieces hold together; with zones, when one of them is outside
const all = d => [d.points.reduce((s, p) => s+p[2], 0), d.need];
const few = d => Math.min(1, Math.sqrt(45/d.points.length)); // many pins are drawn smaller
const least = d => ratio(d.low, d.need);
const inZone = (z, m, x, y, a) => x >= z[0]-EPS && x <= z[1]+EPS && y >= z[2]-EPS && y <= z[3]+EPS && turnOK(z, m, a);
const turnOK = (z, m, a) => (((a-z[4]+SLACK)%m)+m)%m <= z[5]-z[4]+2*SLACK; // a zone also limits the angle, up to the symmetry of the piece
function map() { // colour every place the centre can be, at this angle
  if (!$('#map').checked) { S.img.setAttribute('visibility', 'hidden'); return; }
  const {d, b, g} = S, W = 150, H = Math.round(W*(b[3]-b[1])/(b[2]-b[0])), c = document.createElement('canvas'); c.width = W; c.height = H;
  const q = c.getContext('2d'), I = q.createImageData(W, H), top = Math.max(1.6, S.peak);
  for (let j = 0; j < H; j++) for (let i = 0; i < W; i++) {
    const x = b[0]+(i+.5)*(b[2]-b[0])/W, y = b[3]-(j+.5)*(b[3]-b[1])/H; if (!g.R.some(R => within(R, x, y))) continue;
    const w = weigh(d, g, x, y), t = Math.min(1, Math.max(0, (w-1)/(top-1))), k = 4*(j*W+i); // gold at weight 1, blue when heavier, red below 1
    if (w < 1-1e-9) { I.data[k] = 214; I.data[k+1] = 48; I.data[k+2] = 72; I.data[k+3] = 205; continue; }
    I.data[k] = 255-218*t; I.data[k+1] = 196-101*t; I.data[k+2] = 40+165*t; I.data[k+3] = 205;
  }
  q.putImageData(I, 0, 0); S.img.setAttribute('href', c.toDataURL()); S.img.setAttribute('visibility', 'visible');
}
function show() {
  const {d, g} = S, v = g.V.map(p => [p[0]+S.x, p[1]+S.y]); let t = 0, n = 0;
  S.body.setAttribute('points', pts(v)); S.dot.setAttribute('cx', S.x); S.dot.setAttribute('cy', -S.y);
  const r = S.reach, kx = S.x+r*Math.sin(-S.a), ky = S.y+r*Math.cos(S.a);
  for (const [k, x] of Object.entries({x1: S.x, y1: -S.y, x2: kx, y2: -ky})) S.arm.setAttribute(k, x);
  S.knob.setAttribute('cx', kx); S.knob.setAttribute('cy', -ky); S.grip.setAttribute('cx', kx); S.grip.setAttribute('cy', -ky);
  for (const p of S.pin) { const hit = covers(g.H, p.x-S.x, p.y-S.y); if (hit) { t += p.w; n++; } p.e.setAttribute('fill', hit ? 'var(--hit)' : '#fff'); p.e.setAttribute('r', hit ? p.r*1.35 : p.r); }
  t /= d.need; S.low = Math.min(S.low, t);
  const name = ONE[d.piece] || d.piece, light = d.zones && t < 1-1e-9, m = PERIOD[d.piece]*Math.PI/180;
  S.zone.forEach((e, i) => { const z = d.zones[i], on = turnOK(z, m, S.a); e.setAttribute('class', 'zone'+(on ? ' on' : '')+(on && light && inZone(z, m, S.x, S.y, S.a) ? ' here' : '')); });
  const say = plain(d) ? `This ${name} covers ${WORD[n]} of the ${WORD[d.points.length]} pins.` : `This ${name} covers weight ${about(t)}.${light ? ' That is below 1, so its centre is in a zone.' : ''}`;
  if ($('#said').textContent !== say) $('#said').textContent = say;
  $('#low').textContent = plain(d) ? '' : `Your lowest so far: ${about(S.low)}. For a piece that does not touch a wall the proof says never below ${d.zones ? least(d)+', and below 1 only in a zone' : 1}.`;
  $('#have').style.width = 100*Math.min(1, t/S.goal)+'%';
  if (S.strip) { const {X, Y, one, per, here, dot} = S.strip, x = X(Math.min(per, degrees())); here.setAttribute('x1', x); here.setAttribute('x2', x); dot.setAttribute('cx', x); dot.setAttribute('cy', Y(t/one)); $('#strip').setAttribute('aria-valuenow', degrees().toFixed(1)); $('#strip').setAttribute('aria-valuetext', `${degrees().toFixed(1)} degrees, this piece covers ${plain(d) ? `${n} pins` : about(t)}`); }
}
function place(x, y) { const p = nearest(S.g.R, x, y); if (p) [S.x, S.y] = p; }
let queued = false;
function angle(deg) {
  const m = PERIOD[S.d.piece]; deg = ((deg%m)+m)%m; $('#turn').value = deg; S.a = deg*Math.PI/180; S.g = setup(S.d, S.a); place(S.x, S.y); show();
  if (!queued) { queued = true; requestAnimationFrame(() => { queued = false; map(); }); }
}
const degrees = () => S.a*180/Math.PI;
function start(k) {
  const d = PACK.rows[k], svg = $('#toy'), b = frame(svg, d, .14), most = Math.max(...d.points.map(p => p[2])), name = ONE[d.piece] || d.piece; run++;
  const size = Math.max(b[2]-b[0], (b[3]-b[1])*1.5)/7; // strokes keep the same look in small and large containers
  S = {k, d, b, a: .2, x: b[0]+(b[2]-b[0])*.3, y: b[1]+(b[3]-b[1])*.35, low: Infinity, goal: forced(d)[0]/forced(d)[1], reach: Math.max(...PACK.piece[d.piece].map(p => Math.hypot(...p)))+.32*size};
  S.g = setup(d, S.a); S.peak = 0; for (let i = 0; i < 400; i++) { const p = nearest(S.g.R, b[0]+Math.random()*(b[2]-b[0]), b[1]+Math.random()*(b[3]-b[1])); S.peak = Math.max(S.peak, weigh(d, S.g, ...p)); }
  el('polygon', {points: pts(d.outline), fill: 'var(--tray)'}, svg);
  S.img = el('image', {x: b[0], y: -b[3], width: b[2]-b[0], height: b[3]-b[1], preserveAspectRatio: 'none', visibility: 'hidden'}, svg);
  S.zone = (d.zones || []).map(z => el('rect', {class: 'zone', x: z[0], y: -z[3], width: z[1]-z[0], height: z[3]-z[2], 'stroke-width': .03*size, 'pointer-events': 'none'}, svg));
  S.pack = el('g', {class: 'pack'}, svg); for (const q of d.pieces) el('polygon', {points: pts(q), fill: 'none', stroke: 'var(--ink)', 'stroke-width': .05*size, 'stroke-dasharray': `${.16*size} ${.1*size}`, 'stroke-linejoin': 'round'}, S.pack);
  el('polygon', {points: pts(d.outline), fill: 'none', stroke: 'var(--edge)', 'stroke-width': .07*size, 'stroke-linejoin': 'round'}, svg);
  S.piece = el('g', {id: 'piece', tabindex: 0, role: 'application', 'aria-label': `${name}. Arrow keys move it, Q and E turn it. Hold Shift for small steps.`}, svg);
  S.body = el('polygon', {fill: INK[d.piece], 'fill-opacity': .72, stroke: INK[d.piece], 'stroke-width': .03*size, 'stroke-linejoin': 'round'}, S.piece);
  S.pin = d.points.map(([x, y, w]) => { const r = few(d)*size*(.055+.075*Math.sqrt(w/most)); return {x, y, w, r, e: el('circle', {cx: x, cy: -y, r, stroke: '#131b2b', 'stroke-width': .045*size*few(d), 'pointer-events': 'none'}, svg)}; });
  S.dot = el('circle', {class: 'centre', r: .05*size, fill: '#131b2b', 'pointer-events': 'none'}, svg);
  const h = el('g', {id: 'handle', 'aria-hidden': 'true'}, svg);
  S.arm = el('line', {stroke: 'var(--ink)', 'stroke-width': .035*size, 'stroke-dasharray': `${.08*size} ${.06*size}`, 'pointer-events': 'none'}, h);
  S.knob = el('circle', {r: .13*size, fill: 'var(--page)', stroke: 'var(--ink)', 'stroke-width': .05*size}, h); S.grip = el('circle', {r: .34*size, fill: 'transparent'}, h);
  drag(S.piece, p => { const o = [S.x-p[0], S.y-p[1]]; return q => { place(q[0]+o[0], q[1]+o[1]); show(); }; });
  drag(h, p => { const o = degrees()-Math.atan2(p[1]-S.y, p[0]-S.x)*180/Math.PI; return q => angle(o+Math.atan2(q[1]-S.y, q[0]-S.x)*180/Math.PI); });
  S.piece.onkeydown = keys;
  $('#turn').max = PERIOD[d.piece]; $('#problem').value = k; $('#found').textContent = '';
  const [T, q] = all(d), n = Cap(WORD[d.n]); $('#total').style.width = 100*T/q/S.goal+'%';
  $('#sum').textContent = plain(d) ? `${n} ${MANY[d.piece]} would need ${WORD[d.n]} pins, and there ${T > 1.5*q ? 'are' : 'is'} only ${WORD[d.points.length]}.`
    : `All ${d.points.length} pins together: ${ratio(T, q)}. ${n} ${MANY[d.piece]}${d.zones ? ', one of them outside the zones,' : ''} would need ${ratio(...forced(d))}.`;
  $('#rule').textContent = plain(d) ? 'Here one pin is enough for each piece.' : d.zones ? `A piece outside the ${d.zones.length} red zones covers at least 1, and one inside at least ${least(d)}. If all ${WORD[d.n]} are in zones, the weights alone settle nothing.` : `${new Set(d.points.map(p => p[2])).size > 1 ? 'A larger pin weighs more. ' : ''}Every piece covers weight at least 1.`;
  document.body.classList.toggle('has-zones', !!d.zones);
  const cap = document.querySelector(`figure[data-row="${k}"] figcaption`), [stated, proof] = [...cap.querySelectorAll('a[href*="/blob/main/"]')].map(a => a.cloneNode(true)); // the caption in the list below has the exact value and the links
  $('#claimof').textContent = $('#problem').selectedOptions[0].textContent;
  $('#claimis').replaceChildren('s = ', cap.querySelector('math').cloneNode(true), ` ≈ ${num(d.s, 6)}`);
  $('#claimsay').textContent = `This is the smallest container that holds them. ${cap.closest('.shelf').previousElementSibling.textContent} The pieces may be turned and flipped, and may touch, but not overlap.`;
  $('#claimlean').replaceChildren('Proved in Lean: ', stated, ', ', proof, '. ', Object.assign(document.createElement('a'), {href: '#check', textContent: 'Check it yourself'}));
  $('#one').textContent = 'lake build '+proof.getAttribute('href').split('/blob/main/')[1].slice(0, -5).replace('/', '.');
  strip();
  angle(degrees()); document.dispatchEvent(new Event('problem'));
}
function drag(node, begin, svg = $('#toy'), focus = () => S.piece.focus({preventScroll: true})) {
  let move = null; const end = () => { move = null; };
  node.addEventListener('touchstart', e => e.preventDefault(), {passive: false}); // a finger on the piece moves the piece, not the page
  node.onpointerdown = e => { e.preventDefault(); run++; node.setPointerCapture(e.pointerId); focus(); move = begin(at(e, svg)); };
  node.onpointermove = e => { if (move) move(at(e, svg)); }; node.onpointerup = node.onpointercancel = end;
}
function keys(e) {
  const f = e.shiftKey ? .1 : 1, m = {ArrowLeft: [-.05, 0], ArrowRight: [.05, 0], ArrowUp: [0, .05], ArrowDown: [0, -.05]}[e.key], r = {q: 2, e: -2}[e.key.toLowerCase()];
  if (e.ctrlKey || e.metaKey || e.altKey || !(m || r)) return; e.preventDefault(); run++;
  if (m) { place(S.x+f*m[0], S.y+f*m[1]); show(); } else angle(degrees()+f*r);
}
function at(e, svg) { const p = new DOMPoint(e.clientX, e.clientY).matrixTransform(svg.getScreenCTM().inverse()); return [p.x, -p.y]; }
function hunt() { // try many places and angles, then carry the piece to the lightest one
  const {d, b} = S, m = PERIOD[d.piece], me = ++run; let best = null, tries = 0; const end = performance.now()+350;
  while (performance.now() < end || tries < 2000) {
    const deg = Math.random()*m, g = setup(d, deg*Math.PI/180);
    for (let i = 0; i < 60; i++) { const p = nearest(g.R, b[0]+Math.random()*(b[2]-b[0]), b[1]+Math.random()*(b[3]-b[1])), w = weigh(d, g, ...p); tries++; if (!best || w < best.w-1e-9) best = {w, deg, p}; }
  }
  const from = [S.x, S.y, degrees()], turn = ((best.deg-from[2]+m*1.5)%m)-m/2, t0 = performance.now(), T = still.matches ? 1 : 700;
  const done = () => { $('#found').textContent = `${tries.toLocaleString('en')} random places tried. ${plain(d) ? `Every one covers a pin, and the fewest pins covered is ${WORD[Math.round(best.w*d.need/d.points[0][2])]}.` : `The lightest of these weighs ${about(best.w)}${d.zones ? `. The proof says never below ${least(d)}.` : best.w < 1-1e-9 ? '.' : ', still not below 1.'}`}`; };
  requestAnimationFrame(function step(now) {
    if (me !== run) return; const u = Math.min(1, Math.max(0, (now-t0)/T)), s = u*u*(3-2*u);
    S.x = from[0]+s*(best.p[0]-from[0]); S.y = from[1]+s*(best.p[1]-from[1]); angle(from[2]+s*turn);
    if (u < 1) requestAnimationFrame(step); else { [S.x, S.y] = best.p; angle(best.deg); done(); }
  });
}

// ---------- the lightest place at every angle ----------
const BOX = {w: 640, h: 150, l: 34, r: 8, t: 14, b: 26};
function strip() { // values computed in advance by tools/angles.py
  const {d, k} = S, svg = $('#strip'), L = (window.ANGLES?.[k] || {at: []}).at, N = L.length, per = PERIOD[d.piece], one = plain(d) ? d.points[0][2]/d.need : 1; svg.replaceChildren(); $('#angles').hidden = !N; S.strip = null; if (!N) return;
  const w = Math.min(BOX.w, Math.max(320, svg.parentNode.clientWidth)); svg.setAttribute('viewBox', `0 0 ${w} ${BOX.h}`);
  const v = L.map(p => p ? p[0]/one : NaN), low = d.zones ? d.low/d.need : 1, top = Math.max(1.5, ...v.filter(t => t))*1.08, floor = d.zones ? 0.6 : 0.8, X = a => BOX.l+(w-BOX.l-BOX.r)*a/per, Y = t => BOX.t+(BOX.h-BOX.t-BOX.b)*(1-(Math.min(top, t)-floor)/(top-floor));
  const near = d.zones && Y(low)-Y(1) < 14 ? (14-Y(low)+Y(1))/2 : 0; // keep the two labels apart
  const line = (t, c) => { el('line', {x1: BOX.l, x2: w-BOX.r, y1: Y(t), y2: Y(t), class: c}, svg); el('text', {x: BOX.l-6, y: Y(t)+4+(t === 1 ? -near : near), 'text-anchor': 'end'}, svg).textContent = t === 1 ? '1' : num(t).slice(1); };
  const x = i => X(per*i/N).toFixed(1), runs = []; v.forEach((t, i) => { if (t) { if (!v[i-1]) runs.push([i]); runs.at(-1)[1] = i+1; } }); // no curve where the piece does not fit
  const along = ([a, b]) => v.slice(a, b).map((t, i) => `${i ? 'H' : 'M'}${x(a+i)}${i ? 'V' : ' '}${Y(t).toFixed(1)}`).join('')+`H${x(b)}`;
  el('path', {d: runs.map(r => `${along(r)}V${Y(floor)}H${x(r[0])}Z`).join(''), class: 'under'}, svg); line(1, 'need'); el('path', {d: runs.map(along).join(''), class: 'curve'}, svg); if (d.zones) line(low, 'low');
  for (let i = 0; i <= 4; i++) el('text', {x: X(per*i/4), y: BOX.h-6, 'text-anchor': i === 0 ? 'start' : i === 4 ? 'end' : 'middle'}, svg).textContent = `${+(per*i/4).toFixed(1)}°`;
  const cross = el('line', {y1: BOX.t, y2: Y(floor), class: 'cross', visibility: 'hidden'}, svg), here = el('line', {y1: BOX.t, y2: Y(floor), class: 'now'}, svg), dot = el('circle', {r: 6, class: 'mine'}, svg);
  S.strip = {L, N, v, per, one, X, Y, w, here, dot, cross};
  const idle = plain(d) ? 'The curve is the fewest pins found under the piece at each angle, and the dot is your piece.' : 'The curve is the lightest place found at each angle, and the dot is your piece.';
  $('#stripsay').textContent = S.idle = idle+` Press the curve to go to that place.`; svg.setAttribute('aria-valuemax', per);
}
function peek(e) { const {X, per, N, w} = S.strip, r = $('#strip').getBoundingClientRect(), x = (e.clientX-r.left)/r.width*w; return Math.max(0, Math.min(N-1, Math.floor((x-X(0))/(X(per)-X(0))*N))); }
function visit(i) { const {L, N, per} = S.strip; run++; i = (i+N)%N; if (!L[i]) return; angle(per*(i+.5)/N); [S.x, S.y] = L[i].slice(1); show(); map(); }
$('#strip').onpointermove = e => { if (!S.strip) return; const i = peek(e), {X, per, N, v, cross} = S.strip, x = X(per*(i+.5)/N); cross.setAttribute('x1', x); cross.setAttribute('x2', x); cross.setAttribute('visibility', 'visible'); $('#stripsay').textContent = !v[i] ? 'The piece does not fit in the container at this angle.' : `At ${(per*(i+.5)/N).toFixed(1)}° the lightest place found ${plain(S.d) ? `covers ${Math.round(v[i])} pin${Math.round(v[i]) === 1 ? '' : 's'}` : `weighs ${about(v[i])}`}.`; if (e.buttons) visit(i); };
$('#strip').onpointerleave = () => { if (S.strip) { S.strip.cross.setAttribute('visibility', 'hidden'); $('#stripsay').textContent = S.idle; } };
$('#strip').onpointerdown = e => { if (S.strip) { $('#strip').setPointerCapture(e.pointerId); visit(peek(e)); } };
$('#strip').onkeydown = e => { const {N, per} = S.strip, s = {ArrowRight: 1, ArrowUp: 1, ArrowLeft: -1, ArrowDown: -1, PageUp: 15, PageDown: -15}[e.key], i = Math.floor(degrees()/per*N+1e-6); if (s) { e.preventDefault(); visit(i+s); } };
addEventListener('resize', () => { strip(); show(); });

// ---------- wiring ----------
document.querySelectorAll('figure[data-row]').forEach(f => {
  const k = f.dataset.row, d = PACK.rows[k]; draw(f.querySelector('svg'), d); if (!d.points.length) return; // proved without pins, so there is nothing to try here
  const b = document.createElement('button'); b.type = 'button'; b.className = 'try'; b.textContent = 'Move a piece in this one'; b.setAttribute('aria-label', `Move a piece in this one: ${f.querySelector('strong').textContent}, s ≈ ${d.s.toFixed(3)}`);
  b.onclick = () => { history.replaceState(null, '', '#'+k); start(k); $('#claim').scrollIntoView({behavior: still.matches ? 'auto' : 'smooth', block: 'start'}); S.piece.focus({preventScroll: true}); };
  f.querySelector('figcaption').append(b);
});
const IN = {dom: 'In a 2:1 rectangle', ell: 'In an L made of three squares', squ: 'In a square', hex: 'In a regular hexagon or octagon', oct: 'In a regular hexagon or octagon'};
for (const f of document.querySelectorAll('figure[data-row]')) {
  const k = f.dataset.row, d = PACK.rows[k], t = IN[d.box] || 'In triangles'; if (!d.points.length) continue; let g = [...$('#problem').children].find(x => x.label === t);
  if (!g) { g = document.createElement('optgroup'); g.label = t; $('#problem').append(g); }
  g.append(new Option(`${d.n} ${MANY[d.piece]}${' in '+{dom: 'a 2:1 rectangle', ell: 'an L', tan: 'a right triangle', tri: 'an equilateral triangle', squ: 'a square', oct: 'an octagon', hex: 'a hexagon', pen: 'a pentagon', cir: 'a circle'}[d.box]}`, k));
}
$('#pins').onchange = e => document.body.classList.toggle('pins-off', !e.target.checked);
$('#problem').onchange = e => { history.replaceState(null, '', '#'+e.target.value); start(e.target.value); };
$('#turn').oninput = e => { run++; angle(Math.min(+e.target.value, PERIOD[S.d.piece]-1e-6)); };
$('#map').onchange = map; $('#best').onchange = e => $('#toy').classList.toggle('with-pack', e.target.checked); $('#hunt').onclick = hunt;
const asked = () => { const k = location.hash.slice(1); return Object.hasOwn(PACK.rows, k) && PACK.rows[k].points.length ? k : null; };
addEventListener('hashchange', () => { if (asked()) start(asked()); });
start(asked() || 'hexindom6');
