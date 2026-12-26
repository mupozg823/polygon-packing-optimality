// The cases Lean goes through. The first picture follows a certificate from docs/checks.js step by step, the second shows the zones two by two and four by four.
// Everything here is ordinary floating-point geometry for looking at; the proof is the Lean code, which treats each interval of angles as a whole with exact numbers.
const HUES = ['#d63048', '#2f6fde', '#1f9d74']; // the three lines of a case without room
const cutBy = (Q, [a, b, h]) => { const o = []; Q.forEach((p, i) => { const q = Q[(i+1)%Q.length], u = a*p[0]+b*p[1]-h, v = a*q[0]+b*q[1]-h; if (u <= 0) o.push(p); if (u*v < 0) o.push([p[0]+(q[0]-p[0])*u/(u-v), p[1]+(q[1]-p[1])*u/(u-v)]); }); return o; };
const middle = Q => { const A = area(Q); if (A < 1e-12) return Q[0]; let x = 0, y = 0; Q.forEach((p, i) => { const q = Q[(i+1)%Q.length], c = p[0]*q[1]-q[0]*p[1]; x += (p[0]+q[0])*c; y += (p[1]+q[1])*c; }); return [x/6/A, y/6/A]; };
const list = l => l.length < 2 ? l.join('') : `${l.slice(0, -1).join(', ')} and ${l.at(-1)}`;
const deg = a => `${+(a*180/Math.PI).toFixed(1)}°`.replace('-', '−');
const choices = (id, rows, go) => { const s = $(id), all = [...$('#problem').options]; rows.forEach(k => s.append(new Option(all.find(o => o.value === k).textContent, k))); s.onchange = () => go(s.value); return s; };

const print = (svg, u, least = 11) => Math.max(u, least*svg.viewBox.baseVal.width/svg.clientWidth); // the size of a number in the drawing, never below 11 pixels

// ---------- one piece ----------
let K;
function readCells(k) { // the numbers are a+b√d
  const c = CHECKS.cells[k], r = Math.sqrt(c.d), v = ([a, b]) => a+b*r, three = l => l.map(t => t.map(v)), d = PACK.rows[k];
  const p = {k, d, ell: c.ell, need: c.need, edges: three(c.edges), walls: three(c.walls), verts: c.verts.map(t => t.map(x => v(x)/c.L)), sites: c.sites.map(([s, w]) => [...s.map(x => v(x)/c.L), w])};
  p.steps = []; p.arcs = c.arcs.map((s, n) => {
    const [head, ...ins] = s.split(' '), a = head.split(',').map(Number), at = i => 2*Math.atan2(v(a.slice(i+2, i+4)), v(a.slice(i, i+2))), arc = {n, from: at(0), to: at(4)}, todo = [{ins: [], outs: [], q: 0}];
    for (const t of ins) { // `s3` splits at point 3: inside, or past one of the sides. `q` splits by how the piece avoids the missing square.
      const g = todo.shift(), j = +t.slice(1);
      if (t[0] === 's') todo.unshift({...g, ins: [j, ...g.ins]}, ...p.edges.map((_, e) => ({...g, outs: [[j, e], ...g.outs]})));
      else if (t === 'q') todo.unshift(...[1, 2, ...p.edges.map((_, e) => 3+e)].map(q => ({...g, q})));
      else p.steps.push({...g, arc, end: t === 'w' || t === 'n' ? t : t.split(',')});
    }
    return arc;
  });
  return p;
}
function conditions(p, a) { // each condition says on which side of a line the centre is: a·x+b·y <= h
  const c = Math.cos(a), s = Math.sin(a), R = ([x, y]) => [c*x-s*y, s*x+c*y], E = p.edges.map(([x, y, h]) => [...R([x, y]), h]), V = p.verts.map(R);
  const wall = (i, v) => { const [x, y, h] = p.walls[i]; return [x, y, h-x*V[v][0]-y*V[v][1]]; };
  const inn = (j, e) => { const [x, y, h] = E[e], q = p.sites[j]; return [-x, -y, h-x*q[0]-y*q[1]]; }, out = (j, e) => inn(j, e).map(t => -t), left = v => [1, 0, -V[v][0]], below = v => [0, 1, -V[v][1]], corner = e => [E[e][0], E[e][1], -E[e][2]];
  const all = f => V.map((_, v) => f(v)), turnedBy = {W: wall, I: inn, O: out, X: left, Y: below, Q: corner};
  return {V, one: t => { const [i, j] = t.slice(1).split('.').map(Number); return turnedBy[t[0]](i, j); },
    of: g => [...p.walls.flatMap((_, i) => all(v => wall(i, v))), ...g.ins.flatMap(j => E.map((_, e) => inn(j, e))), ...g.outs.map(o => out(...o)), ...(g.q === 1 ? all(left) : g.q === 2 ? all(below) : g.q ? [corner(g.q-3)] : [])]};
}
const place3 = (p, s, a) => { const b = box(p.d.outline); return conditions(p, a).of(s).reduce(cutBy, [[b[0], b[1]], [b[2], b[1]], [b[2], b[3]], [b[0], b[3]]]); };
const WALL = ([x, y]) => Math.abs(x) < 1e-9 ? (y < 0 ? 'the bottom wall' : 'the top wall') : Math.abs(y) < 1e-9 ? (x < 0 ? 'the left wall' : 'the right wall') : 'the slanted wall';
function words(p, t) {
  const [i, j] = t.slice(1).split('.').map(Number);
  return {W: () => `The piece does not cross ${WALL(p.walls[i])}.`, I: () => `Pin ${i+1} is on the inner side of side ${j+1}.`, O: () => `Pin ${i+1} is past side ${j+1}.`, X: () => 'The piece is left of the missing square.', Y: () => 'The piece is below the missing square.', Q: () => `The inner corner is past side ${i+1}.`}[t[0]]();
}
function openCells(k) {
  const p = readCells(k), svg = $('#cells'), b = frame(svg, p.d, .3*sizeOf(box(p.d.outline))), size = sizeOf(b), ends = p.steps.filter(s => s.end === 'w').length;
  K = {...p, b, size, i: p.steps.findIndex(s => s.end === 'w'), a: 0};
  el('polygon', {points: pts(p.d.outline), fill: 'var(--tray)'}, svg); K.room = el('g', {}, svg); el('polygon', {points: pts(p.d.outline), fill: 'none', stroke: 'var(--edge)', 'stroke-width': .06*size, 'stroke-linejoin': 'round'}, svg);
  K.piece = el('g', {class: 'one', tabindex: 0, role: 'application', 'aria-label': `${ONE[p.d.piece] || p.d.piece}. Arrow keys move it, Q and E turn it.`}, svg); K.body = el('polygon', {fill: INK[p.d.piece], stroke: INK[p.d.piece], 'stroke-width': .03*size, 'stroke-linejoin': 'round'}, K.piece); K.marks = el('g', {'pointer-events': 'none'}, svg); K.lines = el('g', {'pointer-events': 'none'}, svg);
  K.dot = el('circle', {r: .045*size, fill: 'var(--ink)', 'pointer-events': 'none'}, svg);
  const near = Math.min(...p.sites.flatMap((q, i) => p.sites.slice(i+1).map(o => Math.hypot(q[0]-o[0], q[1]-o[1])))), font = print(svg, .17*size), want = .77*font, r = Math.min(want, .45*near), beside = r < .7*want; // pins close together are small, with the number next to them
  K.pin = p.sites.map(([x, y], j) => {
    let u = 0, v = 0; if (beside) { for (const [e, f] of p.sites) { const o = Math.hypot(x-e, y-f); if (o && o < .5*size) { u += (x-e)/o; v += (y-f)/o; } } const o = Math.hypot(u, v); [u, v] = o > .1 ? [u/o, v/o] : [0, 1]; }
    const c = el('circle', {cx: x, cy: -y, r, stroke: '#131b2b', 'stroke-width': .27*r, 'pointer-events': 'none'}, svg), off = r+.7*font;
    el('text', {x: x+u*off, y: -y-v*off+.35*font, 'text-anchor': 'middle', 'font-size': font, 'font-weight': 700, fill: beside ? 'var(--ink)' : '#131b2b', 'pointer-events': 'none'}, svg).textContent = j+1; return c;
  });
  drag(K.piece, q => { const o = [K.x-q[0], K.y-q[1]]; return r => moveCell(r[0]+o[0], r[1]+o[1]); }, svg, () => K.piece.focus({preventScroll: true}));
  K.piece.onkeydown = e => { const f = e.shiftKey ? .01 : .05, m = {ArrowLeft: [-f, 0], ArrowRight: [f, 0], ArrowUp: [0, f], ArrowDown: [0, -f]}[e.key], r = {q: 2, e: -2}[e.key.toLowerCase()]; if (e.ctrlKey || e.metaKey || e.altKey || !(m || r)) return; e.preventDefault(); if (m) moveCell(K.x+m[0], K.y+m[1]); else turnCell(K.a+r*Math.PI/180); };
  $('#cellstep').max = p.steps.length; $('#cellturn').max = p.arcs.at(-1).to*180/Math.PI;
  $('#cellsum').textContent = `For this problem Lean splits the turn into ${p.arcs.length === 1 ? 'one interval' : `${p.arcs.length} intervals`} and goes through ${p.steps.length} cases: ${ends} with enough weight and ${p.steps.length-ends} with no room.`;
  goCase(K.i);
}
function goCase(i) { // show one case, at an angle where its place is largest
  const n = K.steps.length; K.i = i = Math.max(0, Math.min(n-1, i)); const s = K.steps[i], {from, to} = s.arc;
  if (s.end === 'w') { let top = -1; const here = K.a > from && K.a < to && area(place3(K, s, K.a)); for (let j = 1; j < 24 && !(here > 1e-4); j++) { const a = from+(to-from)*j/24, A = area(place3(K, s, a)); if (A > top) { top = A; K.a = a; } } const Q = place3(K, s, K.a); s.seen = Q.length > 2; if (s.seen) [K.x, K.y] = middle(Q); }
  else if (!(K.a > from && K.a < to)) K.a = (from+to)/2;
  drawCell();
}
function findCase() { // the case that holds the piece where it is now
  const c = conditions(K, K.a); let best = 0, far = Infinity;
  K.steps.forEach((s, i) => { if (s.end !== 'w' || K.a < s.arc.from-1e-12 || K.a > s.arc.to+1e-12) return; const o = Math.max(...c.of(s).map(([a, b, h]) => (a*K.x+b*K.y-h)/Math.hypot(a, b))); if (o < far-1e-9) { far = o; best = i; } });
  K.i = best; drawCell();
}
function moveCell(x, y) { const q = nearest(regions(K.d, conditions(K, K.a).V), x, y); if (q) { [K.x, K.y] = q; findCase(); } }
function turnCell(a) {
  K.a = Math.max(0, Math.min(K.arcs.at(-1).to, a)); const s = K.steps[K.i];
  if (s.end !== 'w' && K.a >= s.arc.from && K.a <= s.arc.to) return drawCell();
  const q = nearest(regions(K.d, conditions(K, K.a).V), K.x, K.y); if (q) [K.x, K.y] = q; findCase();
}
function drawCell() {
  const {steps, i, size, b, a, d} = K, s = steps[i], c = conditions(K, a), out = d.outline, clear = s.end === 'w';
  K.room.replaceChildren(); K.lines.replaceChildren(); K.marks.replaceChildren();
  for (const t of steps) if (t.end === 'w' && t.arc === s.arc) { const Q = place3(K, t, a); if (Q.length > 2) el('polygon', {points: pts(Q), class: t === s ? 'cell chosen' : 'cell', 'stroke-width': .02*size}, K.room); }
  let sides = [], used = [];
  if (!clear && s.end !== 'n') { // three lines, each with a strip on the side that is allowed; no centre is on the allowed side of all three
    const L = s.end.map(t => { const [x, y, h] = c.one(t), n = Math.hypot(x, y); return [x/n, y/n, h/n]; }), m = .3*size, side = (u, v) => Math.abs(L[u][0]*L[v][1]-L[u][1]*L[v][0]) > 1e-9; used = [side(1, 2), side(2, 0), side(0, 1)], F = [[b[0]-m, b[1]-m], [b[2]+m, b[1]-m], [b[2]+m, b[3]+m], [b[0]-m, b[3]+m]];
    L.forEach(([x, y, h], n) => { if (!used[n]) return; const Q = cutBy(cutBy(F, [x, y, h]), [-x, -y, .13*size-h]), on = Q.filter(p => Math.abs(x*p[0]+y*p[1]-h) < 1e-6); el('polygon', {points: pts(Q), fill: HUES[n], 'fill-opacity': .3}, K.lines); if (on.length > 1) el('line', {x1: on[0][0], y1: -on[0][1], x2: on.at(-1)[0], y2: -on.at(-1)[1], stroke: HUES[n], 'stroke-width': .035*size}, K.lines); });
    const meet = [[0, 1], [0, 2], [1, 2]].filter(q => q.every(n => used[n])).map(([u, v]) => { const [p, q] = [L[u], L[v]], t = p[0]*q[1]-p[1]*q[0]; return Math.abs(t) > 1e-3 ? [(p[2]*q[1]-p[1]*q[2])/t, (p[0]*q[2]-p[2]*q[0])/t] : null; }).filter(p => p && p[0] > b[0] && p[0] < b[2] && p[1] > b[1] && p[1] < b[3]);
    if (meet.length) [K.x, K.y] = meet[0];
    sides = s.end.map((t, n) => !used[n] ? null : 'IO'.includes(t[0]) ? [+t.split('.')[1], n] : t[0] === 'Q' ? [+t.slice(1), n] : null).filter(Boolean);
  }
  const P = PACK.piece[d.piece], named = j => K.edges.findIndex(([x, y, h]) => [P[j], P[(j+1)%P.length]].every(p => Math.abs(x*p[0]+y*p[1]-h) < 1e-6*Math.max(1, h))); // Lean numbers the sides in its own order
  const V = put(K, turned(P, a)); K.body.setAttribute('points', pts(V)); K.body.setAttribute('fill-opacity', clear ? .3 : .12);
  for (const [e, n] of sides) { const j = P.findIndex((_, j) => named(j) === e), p = V[j], q = V[(j+1)%V.length]; el('line', {x1: p[0], y1: -p[1], x2: q[0], y2: -q[1], stroke: HUES[n], 'stroke-width': .08*size, 'stroke-linecap': 'round'}, K.marks); }
  const small = print($('#cells'), .13*size), busy = new Set([...s.outs.map(o => o[1]), ...sides.map(q => q[0]), ...(s.q > 2 ? [s.q-3] : [])]); // where the drawing is small, only the sides this case is about
  if (busy.size) V.forEach((_, j) => { if (small > .131*size && !busy.has(named(j))) return; const m = [0, 1].map(i => (1+.77*small)*(V[j][i]+V[(j+1)%V.length][i])/2-.77*small*[K.x, K.y][i]); el('text', {x: m[0], y: -m[1]+.35*small, 'text-anchor': 'middle', 'font-size': small, fill: 'var(--ink)'}, K.marks).textContent = named(j)+1; });
  K.dot.setAttribute('cx', K.x); K.dot.setAttribute('cy', -K.y);
  K.pin.forEach((e, j) => e.setAttribute('fill', s.ins.includes(j) ? 'var(--hit)' : '#fff'));
  $('#cellstep').value = i+1; $('#cellturn').value = a*180/Math.PI; $('#cellno').textContent = `${i+1} of ${steps.length}`; $('#cellstep').setAttribute('aria-valuetext', `case ${i+1} of ${steps.length}`); $('#cellprev').disabled = !i; $('#cellnext').disabled = i === steps.length-1;
  $('#cellangle').textContent = `${deg(a)}, in the interval from ${deg(s.arc.from)} to ${deg(s.arc.to)}`;
  const sum = s.ins.reduce((t, j) => t+K.sites[j][2], 0)/K.need, names = l => `${l.length > 1 ? 'Pins' : 'Pin'} ${list(l.map(j => j+1).sort((x, y) => x-y))}`;
  const corner = s.q === 1 ? ' The piece is left of the missing square.' : s.q === 2 ? ' The piece is below the missing square.' : s.q ? ` Side ${s.q-2} of the piece keeps it off the inner corner.` : '';
  $('#cellsaid').textContent = clear ? `${names(s.ins)} ${s.ins.length > 1 ? 'are' : 'is'} inside the piece. ${plain(d) ? 'One pin is enough.' : `Together ${s.ins.length > 1 ? 'they weigh' : 'it weighs'} ${about(sum)}, and 1 is enough.`}${s.seen === false ? ' We found no angle where this case has room.' : ''}` : s.end === 'n' ? 'No room: that side never faces the inner corner at these angles.' : `No room: no centre is on the shaded side of ${used.every(Boolean) ? 'all three lines' : 'both lines'}.`;
  $('#cellwhere').textContent = `${s.ins.length && !clear ? `${names(s.ins)} ${s.ins.length > 1 ? 'are' : 'is'} inside.` : ''}${s.outs.length ? ` ${list([...s.outs].reverse().map(([j, e]) => `${'pin'} ${j+1} is past side ${e+1}`))}.`.replace(/^ p/, ' P') : ''}${corner}`.trim();
  $('#celllines').replaceChildren(...(Array.isArray(s.end) ? s.end.flatMap((t, n) => { if (!used[n]) return []; const e = document.createElement('li'); e.style.setProperty('--c', HUES[n]); e.textContent = words(K, t); return e; }) : []));
}

// ---------- the zones ----------
let G;
function openZones(k) {
  const d = PACK.rows[k], svg = $('#zones'), b = frame(svg, d, .14), size = sizeOf(b), z = CHECKS.zones[k].cases, two = z.filter(c => c[0].length === 2).length, m = d.zones.length; let ways = 1; for (let i = 0; i < d.n; i++) ways = ways*(m+i)/(i+1); hatch(svg, size);
  G = {k, d, size, z, two, i: 0}; el('polygon', {points: pts(d.outline), fill: 'var(--tray)'}, svg);
  G.zone = d.zones.map(q => el('rect', {class: 'zone', x: q[0], y: -q[3], width: q[1]-q[0], height: q[3]-q[2], 'stroke-width': .03*size}, svg)); G.all = el('g', {}, svg); G.over = el('g', {}, svg); G.over.size = size; G.name = el('g', {}, svg);
  el('polygon', {points: pts(d.outline), fill: 'none', stroke: 'var(--edge)', 'stroke-width': .07*size, 'stroke-linejoin': 'round'}, svg);
  $('#zonestep').max = z.length; $('#zonesum').textContent = `There are ${Math.round(ways).toLocaleString('en')} ways to put ${WORD[d.n]} centres into the ${m} zones. ${two} cases of two centres rule out all but ${z.length-two} of them, and Lean goes through those one by one.`; goZones(0);
}
function goZones(i) {
  const {d, size, z, two} = G; G.i = i = Math.max(0, Math.min(z.length-1, i)); const font = print($('#zones'), .19*size), [c, X] = z[i], n = c.length, Q = X.map(([x, y, a]) => put({x, y}, turned(PACK.piece[d.piece], a)));
  G.zone.forEach((e, j) => e.setAttribute('class', 'zone'+(c.includes(j) ? ' on' : '')));
  G.all.replaceChildren(); G.name.replaceChildren(); Q.forEach((q, j) => { el('polygon', {points: pts(q), fill: INK[d.piece], 'fill-opacity': .72, stroke: 'var(--seam)', 'stroke-width': .03*size, 'stroke-linejoin': 'round'}, G.all); el('circle', {cx: X[j][0], cy: -X[j][1], r: .79*font, fill: '#fff', stroke: '#131b2b', 'stroke-width': .16*font}, G.name); el('text', {x: X[j][0], y: -X[j][1]+.35*font, 'text-anchor': 'middle', 'font-size': font, 'font-weight': 700, fill: '#131b2b'}, G.name).textContent = j+1; });
  const pairs = []; Q.forEach((p, u) => Q.forEach((q, v) => { if (u < v) { const o = clip(p, q); if (o.length && area(o) > 2e-5) pairs.push([u+1, v+1, o]); } })); crossed(G.over, pairs.map(p => p[2]));
  for (const [,, o] of pairs) if (area(o) < .05*size*size) { const m = middle(o); el('circle', {cx: m[0], cy: -m[1], r: .2*size, fill: 'none', stroke: RED, 'stroke-width': .035*size}, G.over); } // a ring where the overlap is hard to see
  $('#zonesaid').textContent = n === 2 ? 'Two centres here are too close. The pieces always overlap.' : pairs.length ? `At size s no pair is ruled out here, but ${WORD[n]} pieces do not fit in these zones at these turns. Overlapping: ${pairs.map(p => `${p[0]} and ${p[1]}`).join(', ')}.` : `At size s ${WORD[n]} pieces just fit in these zones.`;
  $('#zonewhy').textContent = pairs.length ? 'The drawing is the smallest overlap we found.' : 'Lean shows that with room around all the pieces two of them would overlap.';
  $('#zoneturn').textContent = `Allowed turns: ${c.map((j, q) => `piece ${q+1} from ${deg(d.zones[j][4])} to ${deg(d.zones[j][5])}`).join(', ')}.`;
  $('#zonestep').value = i+1; $('#zoneno').textContent = `${i+1} of ${z.length}`; $('#zonestep').setAttribute('aria-valuetext', `case ${i+1} of ${z.length}`); $('#zoneprev').disabled = !i; $('#zonenext').disabled = i === z.length-1;
}
choices('#cellrow', Object.keys(CHECKS.cells), openCells); choices('#zonerow', Object.keys(CHECKS.zones), openZones);
$('#cellstep').oninput = e => goCase(e.target.value-1); $('#cellprev').onclick = () => goCase(K.i-1); $('#cellnext').onclick = () => goCase(K.i+1); $('#cellturn').oninput = e => turnCell(e.target.value*Math.PI/180);
$('#zonestep').oninput = e => goZones(e.target.value-1); $('#zoneprev').onclick = () => goZones(G.i-1); $('#zonenext').onclick = () => goZones(G.i+1);
const follow = () => { const k = location.hash.slice(1); if (Object.hasOwn(CHECKS.cells, k)) { $('#cellrow').value = k; openCells(k); } if (Object.hasOwn(CHECKS.zones, k)) { $('#zonerow').value = k; openZones(k); } };
{ const size = k => CHECKS.cells[k].arcs.join('').length, k = Object.keys(CHECKS.cells).sort((x, y) => size(x)-size(y))[0]; $('#cellrow').value = k; openCells(k); } // start with the shortest
 openZones(Object.keys(CHECKS.zones)[0]); follow(); addEventListener('hashchange', follow);
let wide = innerWidth; addEventListener('resize', () => { if (innerWidth === wide) return; wide = innerWidth; const {i, a} = K; openCells(K.k); K.a = a; goCase(i); goZones(G.i); });
