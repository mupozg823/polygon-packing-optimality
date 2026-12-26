// Why no smaller container works: the argument in three pictures, and a board where all pieces can be moved. Uses the geometry in play.js.
// Everything here is ordinary floating-point geometry for looking at; the proof is the Lean code.
const RED = '#d63048';
const many = (k, d, one) => `${WORD[k]} ${k === 1 ? one || ONE[d.piece] || d.piece : MANY[d.piece]}`;
const called = d => { const s = ONE[d.piece] || d.piece; return `${/^(L|oct)/.test(s) ? 'an' : 'a'} ${s}`; };
const shrunk = (d, f) => ({box: d.box, s: d.s*f, outline: d.outline.map(p => [p[0]*f, p[1]*f])});
const put = (q, V) => V.map(p => [p[0]+q.x, p[1]+q.y]);
const strictly = (H, x, y) => H.some(P => P.every(([a, b, h]) => a*x+b*y < h-1e-6)); // inside, not on the edge
const unit = d => plain(d) ? d.points[0][2] : d.need, total = d => d.points.reduce((s, p) => s+p[2], 0)/unit(d); // where one pin is enough, count pins
const weighs = d => plain(d) ? `${d.points.length}` : ratio(...all(d)), says = (d, x) => plain(d) ? `${Math.round(x)}` : about(x);
function stand(d) { // position and angle of each piece in the best packing
  const P = PACK.piece[d.piece], N = P.length;
  return d.pieces.map(q => {
    let best = null;
    for (let k = 0; k < N; k++) {
      const u = q[(k+1)%N], a = Math.atan2(u[1]-q[k][1], u[0]-q[k][0])-Math.atan2(P[1][1]-P[0][1], P[1][0]-P[0][0]), V = turned(P, a), x = q[k][0]-V[0][0], y = q[k][1]-V[0][1];
      const off = Math.max(...V.map((v, i) => Math.hypot(v[0]+x-q[(k+i)%N][0], v[1]+y-q[(k+i)%N][1]))); if (!best || off < best.off) best = {x, y, a, off};
    }
    return best;
  });
}
function settle(d, f, q) { // the nearest way to have the piece inside the container of size f·s
  for (let i = 0; i < 180; i++) for (const s of [1, -1]) {
    const a = q.a+s*i*Math.PI/180, p = nearest(regions(shrunk(d, f), turned(PACK.piece[d.piece], a)), q.x, q.y); if (p) return {x: p[0], y: p[1], a};
  }
  return q;
}
function clip(A, B) { // the common part of two convex polygons
  for (const [a, b, h] of planes(B)) {
    const o = []; A.forEach((p, i) => { const q = A[(i+1)%A.length], u = a*p[0]+b*p[1]-h, v = a*q[0]+b*q[1]-h; if (u <= 0) o.push(p); if (u*v < 0) o.push([p[0]+(q[0]-p[0])*u/(u-v), p[1]+(q[1]-p[1])*u/(u-v)]); });
    A = o; if (A.length < 3) return [];
  }
  return A;
}
const area = q => q.reduce((s, p, i) => { const r = q[(i+1)%q.length]; return s+p[0]*r[1]-p[1]*r[0]; }, 0)/2;
const shared = (A, B) => A.flatMap(a => B.map(b => clip(a, b))).filter(q => q.length && area(q) > 1e-6);
const each = (l, f) => l.flatMap((a, i) => l.slice(i+1).flatMap(b => f(a, b)));
function hatch(svg, size) { // white and red stripes, so that they show on every colour
  const p = el('pattern', {id: 'hatch-'+svg.id, width: .16*size, height: .16*size, patternUnits: 'userSpaceOnUse', patternTransform: 'rotate(45)'}, el('defs', {}, svg));
  el('rect', {width: .16*size, height: .16*size, fill: '#fff', 'fill-opacity': .85}, p); el('rect', {width: .075*size, height: .16*size, fill: RED}, p);
}
const crossed = (g, Q) => g.replaceChildren(...Q.map(q => el('polygon', {points: pts(q), fill: `url(#hatch-${g.ownerSVGElement.id})`, stroke: RED, 'stroke-width': .02*g.size, 'stroke-linejoin': 'round'})));
function pins(svg, d, f, size) { const w = Math.max(...d.points.map(p => p[2])); return d.points.map(([x, y, v]) => { const r = few(d)*size*(.06+.08*Math.sqrt(v/w)); return {x: x*f, y: y*f, w: v/unit(d), r, e: el('circle', {cx: x*f, cy: -y*f, r, stroke: '#131b2b', 'stroke-width': .045*size*few(d), 'pointer-events': 'none'}, svg)}; }); }
const paint = (p, k) => { p.e.setAttribute('fill', k > 1 ? RED : k ? 'var(--hit)' : '#fff'); p.e.setAttribute('r', k > 1 ? p.r*1.4 : k ? p.r*1.15 : p.r); };
const sizeOf = b => Math.max(b[2]-b[0], (b[3]-b[1])*1.5)/7;
function ledger(node, d, held) { // what the pieces hold against what there is, on one scale, with a line at the least that n pieces hold
  const T = total(d), sum = held.reduce((a, b) => a+b, 0), need = forced(d)[0]/forced(d)[1], top = Math.max(need*1.45, sum*1.02), bar = (w, c) => `<i class="${c}" style="width:${100*w/top}%"></i>`;
  node.innerHTML = `<div class="row"><b>Inside the pieces</b><span>${says(d, sum)}</span><div>${held.map(w => bar(w, 'held')).join('')}</div></div><div class="row"><b>All pins together</b><span>${says(d, T)}</span><div>${bar(T, 'all')}</div></div><u style="left:${100*need/top}%"><s>${about(need)}</s></u>`;
}

// ---------- the argument in three pictures ----------
const SMALL = .93; let Z, walk = 0;
function scenes(d) {
  const svg = $('#scene'), b = frame(svg, d, .14), size = sizeOf(b), P = PACK.piece[d.piece]; hatch(svg, size);
  const C = d.piece === 'tromino' || d.piece === 'domino' ? [0, 0] : [0, 1].map(i => P.reduce((s, p) => s+p[i], 0)/P.length); // each piece grows about this point
  const q = stand(d).map(p => settle(d, SMALL, {x: p.x*SMALL, y: p.y*SMALL, a: p.a}));
  Z = {d, q, C, size, goal: el('polygon', {points: pts(d.outline), fill: 'none', stroke: 'var(--soft)', 'stroke-width': .035*size, 'stroke-dasharray': `${.12*size} ${.1*size}`}, svg)};
  Z.tray = el('polygon', {fill: 'var(--tray)'}, svg);
  Z.big = q.map(() => el('polygon', {fill: INK[d.piece], 'fill-opacity': .72, stroke: 'var(--seam)', 'stroke-width': .04*size, 'stroke-linejoin': 'round'}, svg));
  Z.edge = el('polygon', {fill: 'none', stroke: 'var(--edge)', 'stroke-width': .07*size, 'stroke-linejoin': 'round'}, svg);
  Z.over = el('g', {}, svg); Z.over.size = size;
  Z.copy = q.map(() => el('polygon', {fill: 'none', stroke: 'var(--ink)', 'stroke-width': .035*size, 'stroke-dasharray': `${.12*size} ${.08*size}`, 'stroke-linejoin': 'round'}, svg));
  Z.zone = el('g', {class: 'zones', 'pointer-events': 'none'}, svg); for (const z of d.zones || []) el('rect', {class: 'zone on', x: z[0], y: -z[3], width: z[1]-z[0], height: z[3]-z[2], 'stroke-width': .03*size}, Z.zone);
  Z.pin = pins(svg, d, 1, size); Z.dot = d.zones ? q.map(() => el('circle', {r: .06*size, fill: '#131b2b'}, svg)) : [];
  const name = MANY[d.piece], n = WORD[d.n], T = weighs(d), room = 'with a little room around it';
  $('#step1').textContent = `Say ${n} ${name} fitted in a container a little smaller than s. No drawing can show that, so in this one the pieces overlap where it is hatched.`;
  $('#step2').textContent = `Enlarge the whole picture until the container has size s. Every ${ONE[d.piece] || d.piece} is now slightly too large, so one of the right size fits strictly inside it, drawn dashed.${d.piece === 'tromino' ? ' An L-tromino is not convex, but this still works if it is enlarged about the centre of its corner square.' : ''}`;
  $('#step3').textContent = plain(d) ? `Wherever ${called(d)} of the right size lies in this container ${room}, it covers a pin. So the ${n} dashed ones need ${n} different pins, and there are only ${T}.`
    : d.zones ? `A dashed piece covers pins of total weight at least 1, unless its centre is in one of the ${d.zones.length} zones. There it still covers at least ${least(d)}. If one were outside the zones, all ${n} would cover at least ${ratio(...forced(d))}, but the pins weigh only ${T}. So all ${n} are in zones. Lean then goes through every choice of zones and finds that ${n} pieces with room around them never fit.`
    : `Wherever ${called(d)} of the right size lies in this container ${room}, it covers pins of total weight at least 1. So the ${n} dashed ones cover at least ${d.n}, but all pins together weigh ${T}. Some pin would have to be in two pieces.`;
  turnTo(+$('#step').value/100);
}
function turnTo(v) {
  const {d, q, C} = Z, g = SMALL+(1-SMALL)*Math.min(v, 1), k = g/SMALL, P = PACK.piece[d.piece]; $('#step').value = Math.round(100*v);
  for (const e of [Z.tray, Z.edge]) e.setAttribute('points', pts(d.outline.map(p => [p[0]*g, p[1]*g]))); Z.goal.setAttribute('visibility', v < 1 ? 'visible' : 'hidden');
  const big = q.map(p => put({x: k*p.x, y: k*p.y}, turned(P, p.a).map(c => [k*c[0], k*c[1]]))); big.forEach((V, i) => Z.big[i].setAttribute('points', pts(V)));
  crossed(Z.over, each(big.map(V => parts(d.piece, V)), shared));
  const seen = v <= 1 ? 0 : Math.min(d.n, Math.floor((v-1.08)/.86*d.n+1)), held = [], hits = Z.pin.map(() => 0);
  q.forEach((p, i) => {
    const V = turned(P, p.a), c = turned([C], p.a)[0], at = {x: k*(p.x+c[0])-c[0], y: k*(p.y+c[1])-c[1]}; Z.copy[i].setAttribute('points', pts(put(at, V))); Z.copy[i].setAttribute('opacity', Math.max(0, Math.min(1, (v-.6)/.4)));
    if (i < seen) { const H = parts(d.piece, V).map(planes); let w = 0; Z.pin.forEach((o, j) => { if (covers(H, o.x-at.x, o.y-at.y)) { hits[j]++; w += o.w; } }); held.push(w); }
  });
  Z.pin.forEach((o, j) => { o.e.setAttribute('opacity', Math.max(0, Math.min(1, (v-.98)/.08))); paint(o, hits[j]); });
  Z.zone.setAttribute('opacity', Math.max(0, Math.min(1, (v-1)/.1))); Z.dot.forEach((e, i) => { e.setAttribute('cx', k*q[i].x); e.setAttribute('cy', -k*q[i].y); e.setAttribute('opacity', v > 1 ? 1 : 0); });
  const step = v < .02 ? 1 : v <= 1.02 ? 2 : 3; document.querySelectorAll('#steps li').forEach((l, i) => l.toggleAttribute('data-now', i+1 === step)); document.querySelectorAll('#steps button').forEach((b, i) => b.setAttribute('aria-current', i+1 === step ? 'step' : 'false'));
  $('#step').setAttribute('aria-valuetext', `Picture ${step} of 3`); ledger($('#count1'), d, held); $('#count1').style.visibility = step === 3 ? 'visible' : 'hidden';
  const say = ['Assumption: no packing like this exists.', v < 1 ? 'Everything grows together.' : 'The container has size s, and every piece is too large.', ''][step-1]; if ($('#scenesay').textContent !== say) $('#scenesay').textContent = say;
}
function go(to) {
  const from = +$('#step').value/100, me = ++walk, t0 = performance.now(), T = still.matches ? 1 : 900*Math.max(.6, Math.abs(to-from));
  requestAnimationFrame(function step(now) { if (me !== walk) return; const u = Math.min(1, Math.max(0, (now-t0)/T)); turnTo(from+(to-from)*(still.matches ? 1 : u*u*(3-2*u))); if (u < 1 && !still.matches) requestAnimationFrame(step); });
}
$('#step').oninput = e => { walk++; turnTo(e.target.value/100); };
document.querySelectorAll('#steps button').forEach((b, i) => { b.onclick = () => go(i); });

// ---------- all the pieces at once ----------
let F, job = 0;
const geo = (d, q) => { const V = turned(PACK.piece[d.piece], q.a); return {V, H: parts(d.piece, V).map(planes)}; };
function board(d) {
  const svg = $('#all'), b = frame(svg, d, .14), size = sizeOf(b); job++; hatch(svg, size);
  F = {d, size, b, f: +$('#size').value/1000, moved: false, pick: 0, reach: Math.max(...PACK.piece[d.piece].map(p => Math.hypot(...p)))+.3*size};
  F.goal = el('polygon', {points: pts(d.outline), fill: 'none', stroke: 'var(--soft)', 'stroke-width': .035*size, 'stroke-dasharray': `${.12*size} ${.1*size}`}, svg);
  F.tray = el('polygon', {fill: 'var(--tray)'}, svg);
  F.zone = (d.zones || []).map(() => el('rect', {class: 'zone', 'stroke-width': .03*size, 'pointer-events': 'none'}, svg));
  const name = ONE[d.piece] || d.piece;
  F.node = d.pieces.map((_, i) => {
    const g = el('g', {class: 'one', tabindex: 0, role: 'application', 'aria-label': `${Cap(name)} ${i+1} of ${d.n}. Arrow keys move it, Q and E turn it. Hold Shift for small steps.`}, svg), e = el('polygon', {fill: INK[d.piece], 'fill-opacity': .72, stroke: 'var(--seam)', 'stroke-width': .04*size, 'stroke-linejoin': 'round'}, g);
    g.onfocus = () => { F.pick = i; hands(); };
    drag(g, p => { const q = F.q[i], o = [q.x-p[0], q.y-p[1]]; return r => shift(i, {x: r[0]+o[0], y: r[1]+o[1], a: F.q[i].a}); }, svg, () => g.focus({preventScroll: true}));
    g.onkeydown = e => {
      const f = e.shiftKey ? .1 : 1, m = {ArrowLeft: [-.05, 0], ArrowRight: [.05, 0], ArrowUp: [0, .05], ArrowDown: [0, -.05]}[e.key], r = {q: 2, e: -2}[e.key.toLowerCase()], q = F.q[i];
      if (e.ctrlKey || e.metaKey || e.altKey || !(m || r)) return; e.preventDefault(); shift(i, {x: q.x+(m ? f*m[0] : 0), y: q.y+(m ? f*m[1] : 0), a: q.a+(r ? f*r*Math.PI/180 : 0)});
    };
    return e;
  });
  F.edge = el('polygon', {fill: 'none', stroke: 'var(--edge)', 'stroke-width': .07*size, 'stroke-linejoin': 'round', 'pointer-events': 'none'}, svg);
  F.over = el('g', {'pointer-events': 'none'}, svg); F.over.size = size;
  F.pin = pins(svg, d, 1, size); F.dot = d.zones ? d.pieces.map(() => el('circle', {r: .06*size, fill: '#131b2b', 'pointer-events': 'none'}, svg)) : [];
  const h = el('g', {class: 'turner', 'aria-hidden': 'true'}, svg); F.arm = el('line', {stroke: 'var(--ink)', 'stroke-width': .035*size, 'stroke-dasharray': `${.08*size} ${.06*size}`, 'pointer-events': 'none'}, h);
  F.knob = el('circle', {r: .13*size, fill: 'var(--page)', stroke: 'var(--ink)', 'stroke-width': .05*size}, h); F.grip = el('circle', {r: .34*size, fill: 'transparent'}, h);
  drag(h, p => { const i = F.pick, q = F.q[i], o = q.a-Math.atan2(p[1]-q.y, p[0]-q.x); return r => shift(i, {x: F.q[i].x, y: F.q[i].y, a: o+Math.atan2(r[1]-F.q[i].y, r[0]-F.q[i].x)}); }, svg, () => F.node[F.pick].parentNode.focus({preventScroll: true}));
  const n = WORD[d.n]; $('#alltitle').textContent = d.n === 2 ? 'Try to fit both' : `Try to fit all ${n}`;
  resize();
}
function resize() { // new size of the container; until a piece has been moved, start again from the packing
  const f = $('#size').value/1000, {d} = F, k = f/F.f; F.f = f; F.q = (F.moved ? F.q.map(q => ({x: q.x*k, y: q.y*k, a: q.a})) : stand(d).map(q => ({x: q.x*f, y: q.y*f, a: q.a}))).map(q => settle(d, f, q));
  for (const e of [F.tray, F.edge]) e.setAttribute('points', pts(d.outline.map(p => [p[0]*f, p[1]*f]))); F.goal.setAttribute('visibility', f < 1 ? 'visible' : 'hidden');
  (d.zones || []).forEach((z, i) => { for (const [a, v] of Object.entries({x: z[0], y: -z[3], width: z[1]-z[0], height: z[3]-z[2]})) F.zone[i].setAttribute(a, v*f); });
  F.pin.forEach((p, i) => { p.x = d.points[i][0]*f; p.y = d.points[i][1]*f; p.e.setAttribute('cx', p.x); p.e.setAttribute('cy', -p.y); });
  $('#sizesay').textContent = f < 1 ? `${f.toFixed(3)} s ≈ ${(f*d.s).toFixed(3)}` : `s ≈ ${d.s.toFixed(3)}`; $('#size').setAttribute('aria-valuetext', $('#sizesay').textContent); tell();
}
function shift(i, q) { job++; const p = nearest(regions(shrunk(F.d, F.f), turned(PACK.piece[F.d.piece], q.a)), q.x, q.y); if (!p) return; F.q[i] = {x: p[0], y: p[1], a: q.a}; F.moved = true; F.pick = i; tell(); } // an angle at which it does not fit is refused
function hands() { const q = F.q[F.pick], x = q.x-F.reach*Math.sin(q.a), y = q.y+F.reach*Math.cos(q.a); for (const [k, v] of Object.entries({x1: q.x, y1: -q.y, x2: x, y2: -y})) F.arm.setAttribute(k, v); for (const c of [F.knob, F.grip]) { c.setAttribute('cx', x); c.setAttribute('cy', -y); } F.node.forEach((e, i) => e.parentNode.classList.toggle('picked', i === F.pick)); }
function tell() {
  const {d, f, q} = F, G = q.map(p => geo(d, p)), hits = F.pin.map(() => 0), n = d.n, T = total(d);
  const held = G.map((g, i) => { let w = 0; F.pin.forEach((p, j) => { if (strictly(g.H, p.x-q[i].x, p.y-q[i].y)) { hits[j]++; w += p.w; } }); return w; }), sum = held.reduce((a, b) => a+b, 0);
  const W = G.map((g, i) => put(q[i], g.V)), over = each(W.map(V => parts(d.piece, V)), shared), twice = hits.filter(k => k > 1).length;
  W.forEach((V, i) => F.node[i].setAttribute('points', pts(V))); crossed(F.over, over); F.pin.forEach((p, j) => paint(p, hits[j])); hands();
  ledger($('#count2'), d, held);
  const red = twice ? `${Cap(twice < WORD.length ? WORD[twice] : `${twice}`)} ${twice === 1 ? 'pin is' : 'pins are'} inside two pieces.` : ''; let say, rule;
  if (d.zones) {
    const m = PERIOD[d.piece]*Math.PI/180, hit = q.map(p => d.zones.findIndex(z => inZone(z, m, p.x/f, p.y/f, p.a))), k = hit.filter(i => i >= 0).length;
    F.zone.forEach((e, i) => e.setAttribute('class', 'zone on'+(hit.includes(i) ? ' here' : ''))); F.dot.forEach((e, i) => { e.setAttribute('cx', q[i].x); e.setAttribute('cy', -q[i].y); });
    say = f === 1 && !over.length ? `At size s the ${WORD[n]} pieces fit, each with its centre in a zone.` : `${red ? red+' ' : ''}${k === n ? `All ${WORD[n]} centres are in zones.` : `${Cap(WORD[k])} of the ${WORD[n]} centres ${k === 1 ? 'is' : 'are'} in a zone.`}`;
    rule = `If a piece is outside the zones, the count forces a red pin, as ${ratio(...forced(d))} is more than ${weighs(d)}. With all ${WORD[n]} in zones the count alone settles nothing. Lean then splits the zones until two pieces overlap or one has no room left at a wall.`;
  } else if (f === 1) {
    say = over.length ? (red || 'Two pieces overlap.') : `At size s the ${WORD[n]} pieces fit.`;
    rule = over.length ? 'At this size there is a way to fit them all.' : 'No pin is inside two pieces. Some lie on a shared edge, and those are inside neither. Make the container a little smaller to see the difference.';
  } else {
    say = red || 'No pin is inside two pieces.';
    rule = plain(d) ? `Each piece has a pin inside it, wherever you put it. ${Cap(many(n, d))}, ${WORD[Math.round(T)]} pin${T > 1.5 ? 's' : ''}: at least one is always red.` : `Each piece holds at least 1, wherever you put it, so the ${WORD[n]} hold at least ${n}. The pins weigh ${weighs(d)}. At least one is always red.`;
  }
  if ($('#allsaid').textContent !== say) $('#allsaid').textContent = say; $('#allrule').textContent = rule;
}
function push() { // move single pieces at random and keep what lowers the overlap
  const {d, f} = F, me = ++job, small = shrunk(d, f), P = PACK.piece[d.piece]; let X = F.q.map(q => parts(d.piece, put(q, geo(d, q).V)));
  const cost = (i, A) => X.reduce((s, B, j) => j === i ? s : s+shared(A, B).reduce((t, q) => t+area(q), 0), 0), t0 = performance.now(), T = still.matches ? 700 : 2600; let r = .35;
  const work = until => { while (performance.now() < until) {
    const i = Math.floor(Math.random()*d.n), q = F.q[i], g = () => (Math.random()+Math.random()+Math.random()-1.5)*r, a = q.a+(Math.random() < .5 ? g() : 0), V = turned(P, a), p = nearest(regions(small, V), q.x+g(), q.y+g()); if (!p) continue;
    const A = parts(d.piece, V.map(c => [c[0]+p[0], c[1]+p[1]])); if (cost(i, A) <= cost(i, X[i])+1e-9) { X[i] = A; F.q[i] = {x: p[0], y: p[1], a}; }
  } };
  F.moved = true;
  requestAnimationFrame(function step(now) { if (me !== job) return; r = Math.max(.004, .35*(1-(now-t0)/T)); work(performance.now()+(still.matches ? T : 9)); if (!still.matches || now-t0 >= T) tell(); if (now-t0 < T) requestAnimationFrame(step); });
}
$('#size').oninput = () => { job++; resize(); }; $('#push').onclick = push;
$('#reset').onclick = () => { job++; F.moved = false; $('#size').value = 1000; resize(); };

// ---------- wiring ----------
const again = $('#problem').cloneNode(true); again.id = 'problem2'; $('#problem2').replaceWith(again); again.onchange = e => { history.replaceState(null, '', '#'+e.target.value); start(e.target.value); };
function why() { again.value = S.k; scenes(S.d); board(S.d); }
document.addEventListener('problem', why); why();
