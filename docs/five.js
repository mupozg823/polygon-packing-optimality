// Five pentagons in a square, and two hexagons at every height. The numbers come from more.js. Ordinary floating point, for looking at:
// the proofs are the checker in five-pentagons/ and the Lean code.
const BLUE = '#2f6fde', spot = (svg, e) => { const q = new DOMPoint(e.clientX, e.clientY).matrixTransform(svg.getScreenCTM().inverse()); return [q.x, -q.y]; };
const sq = (h, x = 0, y = 0) => [[x-h, y-h], [x+h, y-h], [x+h, y+h], [x-h, y+h]], RAD = Math.PI/180;
const seam = {stroke: 'var(--seam)', 'stroke-width': .04, 'stroke-linejoin': 'round'}, rim = {fill: 'none', stroke: 'var(--edge)', 'stroke-width': .055, 'stroke-linejoin': 'round'};
const view5 = (svg, h, m) => svg.setAttribute('viewBox', [-h-m, -h-m, 2*(h+m), 2*(h+m)].join(' '));

// ---------- the packing, and where its pieces touch ----------
{ const svg = $('#fivefit'), F = FIVE; view5(svg, F.T, .05); el('polygon', {points: pts(sq(F.T)), fill: 'var(--tray)'}, svg);
  for (const q of F.pieces) el('polygon', {points: pts(q), fill: INK.pentagon, ...seam}, svg); el('polygon', {points: pts(sq(F.T)), ...rim}, svg);
  const line = (a, b, s) => el('line', {x1: a[0], y1: -a[1], x2: b[0], y2: -b[1], 'stroke-linecap': 'round', ...s}, svg), mark = {stroke: 'var(--hit)', 'stroke-width': .09};
  for (const [a, b, [u, v]] of F.touch) { const x = (a[0]+b[0])/2, y = (a[1]+b[1])/2; line([x-.8*v, y+.8*u], [x+.8*v, y-.8*u], {stroke: 'var(--ink)', 'stroke-width': .03, 'stroke-dasharray': '.09 .08'}); }
  for (const [a, b] of [...F.walls, ...F.touch]) Math.hypot(a[0]-b[0], a[1]-b[1]) < 1e-6 ? el('circle', {cx: a[0], cy: -a[1], r: .075, fill: 'var(--hit)', stroke: '#131b2b', 'stroke-width': .025}, svg) : line(a, b, mark); }

// ---------- which cells can hold the five centres ----------
function cells5() {
  const F = FIVE, i = +$('#casestep').value-1, [ids, cuts] = F.cases[i], svg = $('#fivecells'); svg.replaceChildren(); view5(svg, F.T, .05); el('polygon', {points: pts(sq(F.T)), fill: 'var(--tray)'}, svg);
  F.cells.forEach(([x, X, y, Y], j) => el('polygon', {points: pts([[x, y], [X, y], [X, Y], [x, Y]]), fill: ids.includes(j) ? (cuts < 0 ? 'var(--hit)' : BLUE) : 'var(--page)', 'fill-opacity': ids.includes(j) ? .9 : .45, stroke: 'var(--edge)', 'stroke-width': .02}, svg));
  el('polygon', {points: pts(sq(F.T)), ...rim}, svg); $('#caseno').textContent = `${i+1} of ${F.cases.length}`; $('#caseprev').disabled = !i; $('#casenext').disabled = i === F.cases.length-1;
  $('#casesaid').textContent = cuts < 0 ? 'Possible so far: the middle cell and one cell in each quarter.' : `Impossible. The program cut these cells ${cuts === 1 ? 'once' : `${cuts.toLocaleString('en')} times`} until every part was ruled out.`;
}
$('#casestep').max = FIVE.cases.length; $('#casestep').value = FIVE.cases.filter(c => c[1] >= 0).length; $('#casestep').oninput = cells5;
for (const [b, d] of [['#caseprev', -1], ['#casenext', 1]]) $(b).onclick = () => { $('#casestep').value = +$('#casestep').value+d; cells5(); }; cells5();

// ---------- the four corners against the middle piece ----------
const CORNER = ['lower right', 'upper right', 'upper left', 'lower left'], HALF = .25, V5 = {p: [...FIVE.middle], s: .985, t: 0};
const sup5 = v => FIVE.R*Math.cos((((v%72)+72)%72-36)*RAD), quarter = ([x, y], k) => { for (; k > 0; k--) [x, y] = [-y, x]; return [y, -x]; }; // turns by k quarters, then to the view of the page
function bound5(k, a, t, s) { // the middle centre p has room on this side of corner k only if n·p < c
  const i = FIVE.E.findIndex((e, j) => j && a <= e[0]), [l, p] = FIVE.E[i-1], [u, q] = FIVE.E[i], D = (p*Math.sin((u-a)*RAD)+q*Math.sin((a-l)*RAD))/Math.sin((u-l)*RAD), c = Math.cos(a*RAD), z = Math.sin(a*RAD);
  return [...quarter([c, z], k), s/2*(c+z)-D-sup5(a+90*k-t)];
}
const keep = (Q, [a, b, h]) => { const o = []; Q.forEach((p, i) => { const q = Q[(i+1)%Q.length], u = a*p[0]+b*p[1]-h, v = a*q[0]+b*q[1]-h; if (u <= 0) o.push(p); if (u*v < 0) o.push([p[0]+(q[0]-p[0])*u/(u-v), p[1]+(q[1]-p[1])*u/(u-v)]); }); return o; };
const open5 = (t, s) => FIVE.lines.map((o, k) => o.map(([i, j]) => bound5(k, i+j*t, t, s)));
const shut5 = L => L.map(o => o.reduce((Q, [a, b, h]) => keep(Q, [-a, -b, -h]), sq(HALF))); // what each corner rules out
const left5 = L => L.reduce((Q, o) => Q.flatMap(q => o.map(l => keep(q, l))).filter(q => q.length > 2 && area(q) > 1e-10), [sq(HALF)]); // what no corner rules out, in overlapping parts
function corner5(k, p, t, s) { // the best place for the piece in corner k, pushed against both walls: the most room it can have beside the middle piece
  let best = {room: -9};
  for (let a = .25; a < 90; a += .25) for (const b of [a, 180, 270]) {
    const c = Math.cos(a*RAD), z = Math.sin(a*RAD), q = [s/2-sup5(180-b), s/2-sup5(270-b)], n = quarter([c, z], k), room = c*q[0]+z*q[1]-sup5(a-b)-n[0]*p[0]-n[1]*p[1]-sup5(a+90*k-t);
    if (room > best.room) best = {room, q: quarter(q, k), b: b+90+90*k};
  }
  return best;
}
const penta = ([x, y], b) => [0, 1, 2, 3, 4].map(i => [x+FIVE.R*Math.cos((b+36+72*i)*RAD), y+FIVE.R*Math.sin((b+36+72*i)*RAD)]);
function corners5() {
  const s = V5.s*FIVE.S, L = open5(V5.t, s), svg = $('#fivebox'), map = $('#fivemap'), mid = penta(V5.p, V5.t-90), C = CORNER.map((_, k) => corner5(k, V5.p, V5.t, s)), bad = C.map((c, k) => c.room < -1e-9 ? k : -1).filter(k => k >= 0);
  svg.replaceChildren(); view5(svg, FIVE.T*1.04, .05); hatch(svg, 1); el('polygon', {points: pts(sq(s/2)), fill: 'var(--tray)'}, svg);
  const Q = C.map(c => penta(c.q, c.b)); Q.forEach((q, k) => el('polygon', {points: pts(q), fill: INK.pentagon, 'fill-opacity': bad.includes(k) ? .55 : 1, ...seam}, svg)); V5.body = el('polygon', {points: pts(mid), fill: BLUE, 'fill-opacity': .8, ...seam, class: 'grab'}, svg);
  const g = el('g', {'pointer-events': 'none'}, svg); g.size = 1; crossed(g, bad.flatMap(k => [clip(mid, Q[k])]).filter(q => q.length > 2)); el('polygon', {points: pts(sq(s/2)), ...rim}, svg); el('polygon', {points: pts(sq(FIVE.T)), fill: 'none', stroke: 'var(--soft)', 'stroke-width': .02, 'stroke-dasharray': '.09 .08'}, svg);
  el('polygon', {points: pts(sq(HALF)), fill: 'none', stroke: 'var(--seam)', 'stroke-width': .02, 'pointer-events': 'none'}, svg);
  map.replaceChildren(); view5(map, HALF, .012); el('polygon', {points: pts(sq(HALF)), fill: 'var(--page)'}, map); const free = left5(L), only = V5.s === 1 && V5.t === 0;
  shut5(L).forEach(q => q.length > 2 && el('polygon', {points: pts(q), fill: BLUE, 'fill-opacity': .3, stroke: BLUE, 'stroke-width': .003}, map));
  for (const q of free) el('polygon', {points: pts(q), fill: 'var(--hit)'}, map); if (only) el('circle', {cx: FIVE.middle[0], cy: -FIVE.middle[1], r: .012, fill: 'var(--hit)', stroke: '#131b2b', 'stroke-width': .003}, map);
  el('polygon', {points: pts(sq(HALF)), ...rim, 'stroke-width': .008}, map); const h = el('g', {class: 'grab', transform: `translate(${V5.p[0]} ${-V5.p[1]})`}, map); el('circle', {r: .05, fill: 'transparent'}, h); el('circle', {r: only ? .02 : .016, fill: only ? 'none' : 'var(--page)', stroke: 'var(--ink)', 'stroke-width': .006}, h);
  $('#sizefive').textContent = `${about(s, 4)}${V5.s === 1 ? ', the least' : `, ${V5.s < 1 ? 'smaller' : 'larger'} than S by ${Math.abs(100*V5.s-100).toFixed(1)}%`}`; $('#turnfive').textContent = `${V5.t.toFixed(1)}°`;
  $('#fivesize').setAttribute('aria-valuetext', $('#sizefive').textContent); $('#fiveturn').setAttribute('aria-valuetext', $('#turnfive').textContent);
  const list = bad.map(k => CORNER[k]), names = list.length > 1 ? `${list.slice(0, -1).join(', ')} and ${list.at(-1)}` : list[0];
  $('#fivesaid').textContent = bad.length === 4 ? 'No corner has room for its piece.' : bad.length ? `No room in the ${names} corner${bad.length > 1 ? 's' : ''}.` : only ? 'Every piece fits. This is the packing.' : 'Every corner has room for its piece here.';
  $('#fiveleft').textContent = V5.s < 1 ? 'The square is smaller than S, so the four blue regions cover the whole map at every turn.' : only ? 'At size S and this turn a single place is left.' : free.length ? 'Yellow places are not ruled out by these lines.' : 'At this turn the blue regions still cover the map.';
}
const go5 = (x, y) => { V5.p = [x, y].map(v => Math.max(-HALF, Math.min(HALF, v))); corners5(); };
for (const [id, whole] of [['#fivemap', true], ['#fivebox', false]]) { const svg = $(id); let from = null;
  svg.addEventListener('pointerdown', e => { if (!whole && e.target !== V5.body) return; const q = spot(svg, e), on = e.target.closest('.grab'); if (whole && !on) go5(...q); from = [q, [...V5.p]]; svg.setPointerCapture(e.pointerId); e.preventDefault(); svg.focus({preventScroll: true}); });
  svg.addEventListener('pointermove', e => { if (!from) return; const q = spot(svg, e); go5(from[1][0]+q[0]-from[0][0], from[1][1]+q[1]-from[0][1]); });
  for (const n of ['pointerup', 'pointercancel']) svg.addEventListener(n, () => from = null); }
$('#fivemap').onkeydown = e => { const d = {ArrowLeft: [-1, 0], ArrowRight: [1, 0], ArrowUp: [0, 1], ArrowDown: [0, -1]}[e.key]; if (!d) return; e.preventDefault(); const u = e.shiftKey ? .05 : .01; go5(V5.p[0]+u*d[0], V5.p[1]+u*d[1]); };
$('#fivesize').oninput = () => { V5.s = $('#fivesize').value/1000; corners5(); }; $('#fiveturn').oninput = () => { V5.t = +$('#fiveturn').value; corners5(); };
$('#fiveshow').onclick = () => { Object.assign(V5, {p: [...FIVE.middle], s: 1, t: 0}); $('#fivesize').value = 1000; $('#fiveturn').value = 0; corners5(); }; corners5();

// ---------- two hexagons: the least width at every height ----------
function pair6(H, steps = 600) { // by the theorem on two pieces it is enough to turn one hexagon and keep the centre of the rectangle out of it
  let best = {w: 9};
  for (let i = 0; i <= steps; i++) { const a = i*30*RAD/steps, hw = Math.cos(a), hh = (R3*Math.cos(a)+Math.sin(a))/2; if (2*hh > H+1e-9) continue;
    for (const q of [-1, 1, 3]) { const x = Math.cos(q*30*RAD+a), y = Math.sin(q*30*RAD+a), need = R3/2-Math.abs(y)*Math.max(0, H/2-hh), w = need < 1e-9 ? 2*hw : Math.abs(x) > 1e-9 ? 2*hw+2*need/Math.abs(x) : 9; if (w < best.w-1e-12) best = {w, a, hw, hh, x, y}; } }
  return best;
}
const TWO = {H: HEXTWO.flat.at[1]+.05, low: R3, high: 5.9, curve: null}, FORM = [{d: HEXTWO.flat, f: H => 5-H/R3, name: '5 − H/√3', ink: 'var(--blue)'}, {d: HEXTWO.high, f: H => R3*(5-H), name: '√3(5 − H)', ink: 'var(--red)'}];
const holds = ({d}, H) => H >= d.at[0]-1e-12 && (d.closed ? H <= d.at[1]+1e-12 : H < d.at[1]-1e-12) || d.at.slice(2).some(h => Math.abs(H-h) < 1e-12);
function chart6() {
  const svg = $('#pairchart'), W = Math.max(280, svg.clientWidth), h = W < 560 ? 300 : 340, l = 34, b = 40, X = H => l+(H-1.6)/(6-1.6)*(W-l-10), Y = w => h-b-(w-1.5)/(4.3-1.5)*(h-b-12), text = (x, y, t, a) => { el('text', {x, y, ...a}, svg).textContent = t; };
  svg.replaceChildren(); svg.setAttribute('viewBox', `0 0 ${W} ${h}`); svg.setAttribute('height', h);
  for (const w of [2, 3, 4]) { el('line', {x1: l, x2: W-10, y1: Y(w), y2: Y(w), class: 'rule'}, svg); text(l-8, Y(w)+4, w, {'text-anchor': 'end'}); } for (const H of [2, 3, 4, 5]) text(X(H), h-b+18, H, {'text-anchor': 'middle'});
  text(l, 12, 'Width'); text(W-10, h-4, 'Height H', {'text-anchor': 'end'}); const path = P => 'M'+P.map(([H, w]) => `${X(H).toFixed(1)} ${Y(w).toFixed(1)}`).join('L');
  TWO.curve ||= [[R3, 2*R3-1e-7], [2*R3, TWO.high]].map(([u, v]) => Array.from({length: 161}, (_, i) => { const H = u+(v-u)*i/160; return [H, pair6(H, 240).w]; }));
  for (const F of FORM) { const [u, v, ...one] = F.d.at, top = H => Math.min(F.f(H), 4.3), s = Math.max(R3, F === FORM[0] ? R3 : 5-4.25/R3), e = F === FORM[0] ? 5.9 : 5-1.55/R3; el('path', {d: path([[s, top(s)], [e, F.f(e)]]), stroke: F.ink, class: 'formula'}, svg); el('path', {d: path([[u, F.f(u)], [v, F.f(v)]]), stroke: F.ink, class: 'proved'}, svg); F.one = one; }
  for (const P of TWO.curve) el('path', {d: path(P), class: 'least'}, svg); for (const F of FORM) for (const H of F.one) el('circle', {cx: X(H), cy: Y(F.f(H)), r: 6, fill: F.ink, stroke: 'var(--page)', 'stroke-width': 2}, svg);
  { const F = FORM[1], v = F.d.at[1]; el('circle', {cx: X(v), cy: Y(F.f(v)), r: 5, fill: 'var(--page)', stroke: F.ink, 'stroke-width': 2.5}, svg); }
  text(X(4.55), Y(FORM[0].f(4.55))-10, FORM[0].name, {class: 'name'}); text(X(2.57)+10, 22, FORM[1].name, {class: 'name'}); text(X(4.2), Y(R3)+18, 'least width', {class: 'name'});
  TWO.X = X; TWO.now = el('line', {y1: 16, y2: h-b, class: 'now'}, svg); TWO.dot = el('circle', {r: 6, class: 'mine'}, svg); TWO.Y = Y; TWO.back = x => 1.6+(x-l)/(W-l-10)*(6-1.6);
}
function show6() {
  const H = TWO.H, P = pair6(H, 3000), svg = $('#pairview'), m = .12, w = P.w; TWO.now.setAttribute('x1', TWO.X(H)); TWO.now.setAttribute('x2', TWO.X(H)); TWO.dot.setAttribute('cx', TWO.X(H)); TWO.dot.setAttribute('cy', TWO.Y(w));
  svg.replaceChildren(); svg.setAttribute('viewBox', [-m, -H-m-.1, 4.3+2*m, H+2*m+.1].join(' ')); const box6 = [[0, 0], [w, 0], [w, H], [0, H]]; el('polygon', {points: pts(box6), fill: 'var(--tray)'}, svg);
  const u = [Math.sign(P.x)*(w/2-P.hw), (Math.sign(P.y) || 1)*(H/2-P.hh)], hex = [0, 1, 2, 3, 4, 5].map(i => [Math.cos(P.a+i*60*RAD)+u[0], Math.sin(P.a+i*60*RAD)+u[1]]);
  for (const z of [1, -1]) el('polygon', {points: pts(hex.map(([x, y]) => [w/2+z*x, H/2+z*y])), fill: INK.hexagon, ...seam}, svg); el('polygon', {points: pts(box6), ...rim}, svg); el('circle', {cx: w/2, cy: -H/2, r: .07, fill: '#fff', stroke: '#131b2b', 'stroke-width': .03}, svg);
  const say = FORM.map(F => { const v = F.f(H), ok = holds(F, H); if (v > 0 && v < 4.31) { el('line', {x1: v, x2: v, y1: .06, y2: -H-.14, stroke: F.ink, 'stroke-width': .05, 'stroke-dasharray': '.13 .1'}, svg); }
    return `<li style="--c:${F.ink}"><b>${F.name} ${about(v)[0] === '≈' ? '' : '= '}${about(v).replace('-', '−')}</b>. ${ok ? 'Proved to be the least width at this height.' : v < R3-1e-12 ? 'Too small. No hexagon fits in a strip narrower than √3.' : `Too large. ${v-w < 5e-4 ? 'The packing drawn here is narrower, but by less than 0.0005.' : `The packing drawn here is narrower by ${num(v-w)}.`}`}</li>`; });
  $('#pairsay').innerHTML = say.join(''); $('#pairh').textContent = about(H); $('#pairw').textContent = `At height ${about(H)} two hexagons need a width of ${about(w)}.`; $('#pairslide').setAttribute('aria-valuetext', about(H));
}
const set6 = H => { TWO.H = Math.max(TWO.low, Math.min(TWO.high, H)); $('#pairslide').value = 1000*(TWO.H-TWO.low)/(TWO.high-TWO.low); show6(); };
$('#pairslide').oninput = () => { TWO.H = TWO.low+(TWO.high-TWO.low)*$('#pairslide').value/1000; show6(); };
{ const pretty = t => t.replace(/\*/g, '').replace(/([+-])/, m => ` ${m === '-' ? '−' : m} `), G = FORM.flatMap(({d}) => [d.from, d.to, ...d.single].map((t, i) => [t, d.at[i]])).sort((a, b) => a[1]-b[1]); // every height named in the two statements
  for (const [t, H] of G) { const b = document.createElement('button'); b.type = 'button'; b.className = 'do quiet'; b.textContent = pretty(t); b.onclick = () => set6(H); $('#pairgo').append(b); } }
{ const svg = $('#pairchart'); let on = false; const to = e => { const r = svg.getBoundingClientRect(); set6(TWO.back((e.clientX-r.left)*(svg.viewBox.baseVal.width/r.width))); };
  svg.addEventListener('pointerdown', e => { on = true; to(e); }); svg.addEventListener('pointermove', e => { if (on || e.pointerType === 'mouse' && e.buttons) to(e); }); for (const n of ['pointerup', 'pointercancel', 'pointerleave']) svg.addEventListener(n, () => on = false); }
chart6(); set6(TWO.H); addEventListener('resize', () => { chart6(); show6(); });
