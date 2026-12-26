// The general theorems in pictures. Uses the geometry in play.js and why.js. Ordinary floating point, for looking at; the proofs are in Theory.lean.
const svgset = (svg, size) => { svg.replaceChildren(); hatch(svg, size); return svg; };

// ---------- two pieces: one piece and its half turn (Theorems 2 and 3) ----------
function two() {
  const a = +$('#ratio').value, t = +$('#off').value, turn = +$('#half').value, r = Math.hypot(a/2, 1), svg = svgset($('#two'), 1), fits = t <= 0;
  const Q = [[-a/2, t], [a/2, t], [a/2, t+1], [-a/2, t+1]], T = turned(Q, turn*Math.PI/180), look = {stroke: 'var(--seam)', 'stroke-width': .04, 'stroke-linejoin': 'round'};
  const b = r+.45; svg.setAttribute('viewBox', `${-b} ${-b} ${2*b} ${2*b}`);
  el('circle', {r, fill: 'var(--tray)', stroke: 'var(--edge)', 'stroke-width': .06}, svg);
  el('polygon', {points: pts(Q), fill: INK.domino, ...look}, svg); el('polygon', {points: pts(T), fill: INK.domino, 'fill-opacity': .55, ...look}, svg);
  const g = el('g', {}, svg); g.size = 1; if (turn === 180) crossed(g, shared([Q], [T]));
  const at = turned([[0, t+.5]], turn*Math.PI/180)[0]; el('path', {d: `M0 ${-(t+.5)}A${Math.abs(t+.5)} ${Math.abs(t+.5)} 0 0 0 ${at[0]} ${-at[1]}`, fill: 'none', stroke: 'var(--ink)', 'stroke-width': .035, 'stroke-dasharray': '.09 .07'}, svg);
  el('circle', {r: .08, fill: t < 0 ? RED : '#fff', stroke: '#131b2b', 'stroke-width': .04}, svg);
  $('#twosay').textContent = turn < 180 ? 'Turning the piece about the centre keeps it in the container.' : t < 0 ? 'The centre is inside the piece, so the piece and its half turn overlap.' : fits ? `The centre is on the edge, so the two do not overlap. Two ${a.toFixed(2)} × 1 rectangles need a disc of radius ${about(r, 4)}.` : 'The centre is outside the piece, but now the piece sticks out of the disc.';
}
for (const k of ['#ratio', '#off', '#half']) $(k).oninput = two; two();

// ---------- a row of points and a chain of any length (Theorems 5 to 8, and the corollary of Theorem 10) ----------
const R2 = Math.SQRT2, R3 = Math.sqrt(3);
const ZIGZAG = { // turn of the best piece in degrees, most turn away from it, heights shown, heights in the theorem, height at the start
  oct: {piece: 'octagon', base: 0, most: 22.5, from: 3.45, to: 4.8, low: 11/3, high: (5+3*R2)/2, range: ['11/3', '(5 + 3√2)/2'], start: (16+11*R2)/7},
  flat: {piece: 'hexagon', base: 0, most: 30, from: 2.4, to: 3.3, low: 5*R3-6, high: 7*R3/4, range: ['5√3 − 6', '7√3/4'], start: 22-11*R3, pair: true, three: [15*R3/8, '15√3/8', 13/4]},
  high: {piece: 'hexagon', base: 30, most: 30, from: 3.15, to: 3.7, low: (12-3*R3)/2, high: 2*R3, range: ['(12 − 3√3)/2', '2√3'], two: [13/4, '13/4'], open: true, start: (315-42*R3)/71}};
function resting(z, H, off) { // the piece on the floor of the strip, turned, with the part of the half-height line in its interior; D = 0 when the line only touches it or misses it
  const V = turned(PACK.piece[z.piece], (z.base+off)*Math.PI/180), low = Math.min(...V.map(p => p[1])), P = V.map(p => [p[0], p[1]-low]), X = [];
  P.forEach((p, i) => { const q = P[(i+1)%P.length], u = p[1]-H/2, v = q[1]-H/2; if (u*v < 0 || u === 0) X.push(p[0]+(u === v ? 0 : (q[0]-p[0])*u/(u-v))); });
  const left = Math.min(...P.map(p => p[0])), right = Math.max(...P.map(p => p[0])), inner = Math.max(...P.map(p => p[1])) > H/2+1e-9, l = inner ? Math.min(...X) : (left+right)/2, D = inner ? Math.max(...X)-l : 0; return {P: P.map(p => [p[0]-left, p[1]]), l: l-left, D, wide: right-left};
}
const chain = (r, H, n) => [...Array(n)].map((_, i) => i%2 ? r.P.map(([x, y]) => [2*r.l+(i+1)*r.D-x, H-y]) : r.P.map(([x, y]) => [x+i*r.D, y])); // each piece is the one before after a half turn about the end of its chord
function row() {
  const z = ZIGZAG[$('#kind').value], n = +$('#count').value, H = z.from+(z.to-z.from)*$('#height').value/1000, off = +$('#lean').value*z.most/100, name = MANY[z.piece], one = called({piece: z.piece});
  const best = resting(z, H, 0), r = off ? resting(z, H, off) : best, m = r.D ? n : 1, Q = chain(r, H, m), xs = Q.flat().map(p => p[0]), L = Math.max(...xs)-Math.min(...xs), shift = -Math.min(...xs), base = (n-1)*best.D+best.wide;
  const wide = Math.max(L, base, 9, innerWidth < 700 ? 0 : (n-1)*resting(z, z.low, 0).D+best.wide), svg = svgset($('#row'), 1.2), line = {fill: 'none', stroke: 'var(--edge)', 'stroke-width': .08, 'stroke-linejoin': 'round'};
  const more = n > 2 && z.three, two = n === 2 && z.two, high = more ? more[0] : z.high, inside = H >= (two ? two[0] : z.low) && (z.open ? H < high : H <= high), rect = (w, a) => el('polygon', {points: pts([[0, 0], [w, 0], [w, H], [0, H]]), ...a}, svg);
  svg.setAttribute('viewBox', `-.06 ${-z.to-.06} ${wide+.12} ${z.to+.12}`); rect(L, {fill: 'var(--tray)'});
  const W = Q.map(q => q.map(p => [p[0]+shift, p[1]])); for (const q of W) el('polygon', {points: pts(q), fill: INK[z.piece], 'fill-opacity': .8, stroke: 'var(--seam)', 'stroke-width': .05, 'stroke-linejoin': 'round'}, svg);
  const over = each(W.map(q => [q]), shared), g = el('g', {}, svg); g.size = 1.2; crossed(g, over);
  for (let i = 0; i < m && r.D; i++) { const x = r.l+shift+i*r.D; el('line', {x1: x+.05, x2: x+r.D-.05, y1: -H/2, y2: -H/2, stroke: 'var(--ink)', 'stroke-width': .07}, svg); }
  rect(L, line); if (off) el('line', {x1: base, x2: base, y1: -H-.05, y2: .05, stroke: 'var(--ink)', 'stroke-width': .06, 'stroke-dasharray': '.16 .12'}, svg);
  if (!off && !(more && H > z.high)) for (let i = 1; i < n; i++) el('circle', {cx: r.l+shift+i*r.D, cy: -H/2, r: .13, fill: '#fff', stroke: '#131b2b', 'stroke-width': .045}, svg);
  const f = $('#gap'), w = Math.max(3.4, best.D+1.4), pass = r.D < best.D-1e-7, cx = w/2, x0 = cx-r.l-r.D/2; svgset(f, 1).setAttribute('viewBox', `-.06 ${-z.to-.06} ${w+.12} ${z.to+.12}`); // one piece against two neighbouring points
  el('rect', {width: w, height: H, y: -H, fill: 'var(--tray)'}, f); el('polygon', {points: pts(r.P.map(p => [p[0]+x0, p[1]])), fill: INK[z.piece], 'fill-opacity': .8, stroke: 'var(--seam)', 'stroke-width': .05, 'stroke-linejoin': 'round'}, f);
  for (const y of [0, -H]) el('line', {x1: 0, x2: w, y1: y, y2: y, stroke: 'var(--edge)', 'stroke-width': .08}, f); el('line', {x1: 0, x2: w, y1: -H/2, y2: -H/2, stroke: 'var(--soft)', 'stroke-width': .03, 'stroke-dasharray': '.1 .08'}, f);
  if (r.D) el('line', {x1: cx-r.D/2, x2: cx+r.D/2, y1: -H/2, y2: -H/2, stroke: 'var(--ink)', 'stroke-width': .09}, f); for (const s of [-1, 1]) el('circle', {cx: cx+s*best.D/2, cy: -H/2, r: .12, fill: pass ? '#fff' : 'var(--hit)', stroke: '#131b2b', 'stroke-width': .045}, f);
  $('#gapsay').textContent = `${r.D ? `The piece is ${about(r.D)} wide at half height` : 'The line at half height does not go through the inside of the piece'}, and the points are ${about(best.D)} apart. ${pass ? 'At this angle it slips between them.' : off ? 'It cannot pass between them.' : 'It just fails to pass between them.'}${H >= z.low && (z.open ? H < z.high : H <= z.high) ? '' : ' At this height this is only a comparison, not a proof.'}`;
  $('#height').setAttribute('aria-valuetext', H.toFixed(3)); $('#highsay').textContent = `${about(H)}, proved from ${two ? two[1] : z.range[0]} to ${z.open ? 'just below ' : ''}${more ? more[1] : z.range[1]}`; const deg = `${Math.abs(off).toFixed(1)}°`; $('#leansay').textContent = deg; $('#lean').setAttribute('aria-valuetext', deg);
  const far = over.length ? ' Pieces two steps apart overlap, so this chain does not work.' : '', each1 = `Each piece takes up ${about(r.D)}`;
  $('#rowsay').textContent = !r.D ? 'Turned this far, the piece has no line inside it at half height, so there is no chain to build.' : off ? `${each1} instead of ${about(best.D)}, so the chain is ${L > base ? 'longer' : 'shorter'}: ${about(L)}${L > base ? '' : `, not ${about(base)}`}.${far}`
    : inside ? `${n} ${name} in a rectangle of height ${about(H)} need a width of ${about(base)}. ${more && H > z.high ? 'The proof here compares each piece with its neighbours.' : `${n-1} ${n > 2 ? 'points prove' : 'point proves'} it.`}` : `This chain has width ${about(base)}. ${more && H > high && H <= more[2] ? `At this height turning only the first and the last piece a little, ${n%2 ? 'in opposite directions' : 'in the same direction'}, makes it shorter. The slider turns every piece, so it does not show that packing.` : n === 2 && z.pair && H > z.high ? `At this height turning both pieces a little makes it shorter. ${[...Array(100)].some((_, i) => { const P = chain(resting(z, H, (i+1)*z.most/100), H, 2).flat().map(p => p[0]); return base-(Math.max(...P)-Math.min(...P)) > 5e-4; }) ? 'Move the slider to the right to see it.' : 'So close to 7√3/4 the gain is too small to see with this slider.'}` : 'At this height the theorem does not say that it is the shortest.'}${far}`;
}
function kind() { const z = ZIGZAG[$('#kind').value]; $('#height').value = 1000*(z.start-z.from)/(z.to-z.from); $('#lean').value = 0; row(); }
$('#kind').onchange = kind; $('#count').oninput = $('#height').oninput = $('#lean').oninput = row; addEventListener('resize', row); kind();
