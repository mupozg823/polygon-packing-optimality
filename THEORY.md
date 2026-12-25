# Theory

This page states the general results behind the table, with short proofs. Each one names its Lean theorem. The files are
[`Theory.lean`](Theory.lean), written to be read, [`Rows.lean`](Rows.lean) for section 5, and the checker in `PackAudit/` and `Pack2/`.

**Notation.** The space is a real normed space, in the table the plane. *K* is the piece and *B*(*s*) the container of size *s*. A **copy** of *K* is its
image under a distance-preserving map of the whole space onto itself, so reflections are allowed. *n* copies **fit** in a set *B* if they can be
chosen inside *B* with pairwise disjoint interiors. In Lean this is `Fits n K B`.

## 1. Weighted points give lower bounds

A copy *f*(*K*) has **room to spare** in *B* if, for some *r* > 1, enlarging it *r* times about *f*(0) keeps it inside *B*.

**Theorem 1.** Let *K* be convex with 0 in its interior, and let *B*(σ) contain (σ/*s*)·*B*(*s*) whenever 0 < *s* < σ. Give finitely many points
weights that are not negative and have total less than *n*. Suppose every copy of *K* with room to spare in *B*(σ) covers weight at least 1. Then
*n* copies of *K* do not fit in *B*(*s*) for any 0 < *s* < σ.

*Proof.* Suppose they fit in *B*(*s*). Scale the picture by *r* = σ/*s* > 1. The enlarged pieces lie in *B*(σ) and have disjoint interiors. Each
enlarged piece contains a copy of *K* with the same centre. That copy satisfies the hypothesis, so it covers weight at least 1. Because *K* is convex
and 0 is interior, the copy lies in the interior of the enlarged piece. The interiors are disjoint, so the total weight is at least *n*. ∎

Lean: `Packing.not_fits_of_weights`. There the weights are natural numbers and "at least 1" becomes "at least `need`", which is the same as
rational weights with common denominator `need`. `Packing.K.not_fits_star` replaces convexity by the property
that *tK* lies in the interior of *K* for 0 < *t* < 1, which the L-tromino has about the centre of its corner square. If the bound σ is also attained by a packing, then σ is the
exact minimum, and that is how the theorems in [`Optima.lean`](Optima.lean) are proved.

The theorem with all weights equal is the classical method of unavoidable points. Weighted versions for squares are in earlier work. Nagamochi (2005)
gives scores to points, segments and area. [Burns](https://sam-burns.com/posts/proposing-better-lower-bound-for-n17-square-packing/) (6 August 2026) uses 268 weighted points for 17 squares, and
[Massaccesi](https://gus-massa.blogspot.com/2026/08/linear-programing-for-square-packing.html) (21 August 2026) finds such weights by linear
programming. [Esummins/packing](https://github.com/Esummins/packing/blob/9d6a1dff82d684b099c4ab28a7a808c839532202/docs/results.md) (18 August 2026) states and proves the bound for finitely many
weighted points and unit squares, with the same step from an enlarged piece to a smaller one inside it. Section 6 lists more.

## 2. Two pieces

**Theorem 2.** Let *K* be convex and let *B* be symmetric about 0. Two copies of *K* fit in *B* if and only if one copy of *K* fits in *B* without
having 0 in its interior.

*Proof.* If two copies fit, their interiors are disjoint, so 0 is not in both. Conversely, let *A* be a copy in *B* with 0 outside its interior.
If the interior of *A* is empty, *A* can be used twice. Otherwise it is an open convex set, so a hyperplane through 0 has it strictly on one side. The interior of −*A* is strictly on the
other side, and −*A* lies in *B* because *B* is symmetric. So *A* and −*A* are two copies with disjoint interiors. In odd dimensions −*A* may be a mirror image of *A*, which is why reflections must be allowed. ∎

Lean: `Theory.two_pieces`, for every real normed space, with no condition on the dimension and no compactness.

The forward direction, in the form "if every copy covers the centre then two do not fit", is used for two squares by Nagamochi (2005) and for two
cubes in [wand125/square-packing](https://github.com/wand125/square-packing). The converse is a direct consequence of the separation theorem
for convex sets. Its use is practical. It replaces a search over two pieces, with six parameters in the plane, by a search over
one piece, with three, and the answer it gives is exact.

The equivalence itself is in earlier work, with the same proof:

- [alejandrozu/platonic-packing](https://github.com/alejandrozu/platonic-packing/blob/7dcf1e332209533f95c29ad040585ba900efd7c9/docs/OPTIMALITY.md),
  section 4 (6 November 2026), states it in words for Platonic solids in containers with a centre of symmetry.
- [Zarzuelo](https://polyhedrainpolyhedra.wiki/journal/downloads/width-ball-2026-11-10.pdf), Lemmas 2.2 and 2.4 (8 November 2026, revised 10 November),
  gives the two directions in a finite-dimensional inner product space and concludes that the problem for two pieces "has one piece".
- [konoha-ily2/packing-optimality-certificates](https://github.com/konoha-ily2/packing-optimality-certificates/blob/933d143edcef9607a1afe816135cd8a8189c97b9/docs/reduction_symmetric.md),
  Lemma R (13 November 2026), states the equivalence for a compact convex piece *K* such that −*K* is also a placement of *K*.
- [Nakano](https://github.com/konoha-ily2/packing-optimality-certificates/blob/main/paper/p1.pdf), Lemma 4.1 (25 November 2026), states it
  for compact convex *K* and *C* that are both symmetric.

Theorem 2 differs from these in its hypotheses. The space is any real normed space, and neither *K* nor *B* has to be closed or bounded. *K* need not be symmetric, because
reflections are allowed. Zarzuelo does not ask for a symmetric piece either.

**Theorem 3.** For 0 < *b* ≤ *a*, the smallest closed disc that holds two *a* × *b* rectangles has radius √((*a*/2)² + *b*²).

*Proof.* The disc is symmetric, so by Theorem 2 we need the smallest disc about 0 that holds one rectangle whose interior misses 0. In the
rectangle's own axes let 0 have coordinates (*p*, *q*), measured from the rectangle's centre. The farthest corner is at squared distance
(|*p*| + *a*/2)² + (|*q*| + *b*/2)². Missing the interior means |*p*| ≥ *a*/2 or |*q*| ≥ *b*/2, so this is at least *a*² + *b*²/4 or
*a*²/4 + *b*². Since *b* ≤ *a* the second is smaller. It is attained with a long side centred on 0. ∎

Lean: `Theory.two_rectangles_in_disc`. For *a* = *b* = 1 it gives √5/2, and for *a* = 2, *b* = 1 it gives √2. Both values are listed in the Packing
Center as trivial. The case *a* = *b* = 1 already has a Lean proof in [vltanh/lean4-squares-in-circles](https://github.com/vltanh/lean4-squares-in-circles)
([Theorem 5.1](https://github.com/vltanh/lean4-squares-in-circles/blob/main/docs/proof/05-two.md), September 2026), which also shows that the packing is
unique. The theorem is here because it covers all side lengths at once.

## 3. When weights cannot work

The search for weights is a linear program, and its dual gives a certificate of failure.

**Theorem 4.** Let *P* be a finite family of measurable sets such that every point lies in at most *k* ≥ 1 of them, and let *P* have at least *nk* members. Then for
every measure of total mass less than *n*, some member of *P* has measure less than 1.

*Proof.* Otherwise the measures of the members of *P* add up to at least *nk*. Every point is counted at most *k* times, so the sum is at most
*k* times the total mass, which is less than *nk*. ∎

This is weak duality between fractional packings and fractional covers, a standard fact; see Lovász (1975).

Lean: `Theory.weights_cannot` for weighted points and `Theory.measure_cannot` for any measure. The second covers weight spread along segments or over
regions as well.

**Corollary.** If *P* consists of copies of *K* with room to spare in *B*(σ), then no points and weights satisfy the hypotheses of Theorem 1 for this *n* and σ.

Lean: `Theory.no_weight_proof`. Note what the corollary asks of *P*. The copies are taken with their boundaries when points are counted, and each has
room to spare. A family that only satisfies the condition for interiors, or that touches the walls, is not enough.

Such a family is a *fractional packing*: *n* pieces fit "on average" at a size where they may not fit in fact. For such a problem one has to use
a different argument, for example one that follows several pieces at once.

Others have used this duality to show that weights fail for a particular problem. A note in [jlevy/squares](https://github.com/jlevy/squares/blob/main/docs/project/research/research-2026-09-10-x027-fractional-duality.md)
(10 September 2026) gives a fractional packing of total 11 for 11 unit squares in a square of side about 3.8288, so no weighted points of total less than 11 work at that side or above.
[evand/square-packing](https://github.com/evand/square-packing/blob/main/search/DUAL.md) (7 October 2026) reports the same for 12 unit squares at side 3.99 and above.
We have not published an example of our own here yet. A version of Theorem 1 for measures is also not formalised here.

## 4. From infinitely many placements to a finite check

The hypothesis of Theorem 1 is about all positions and angles. A certificate reduces it to finitely many exact computations.

1. The rotation by angle θ is written with *u* = tan(θ/2), so that sine and cosine are rational functions of *u*.
2. The range of *u* is cut into arcs. For each arc a tree divides the possible positions. At an inner node a point is either covered or
   lies beyond one of the edges of the piece, and each case is followed.
3. At a leaf, either the covered points already weigh enough, or three of the inequalities contradict each other for every *u* in the arc. This is a
   sign condition on a polynomial in *u* over the arc, tested with exact arithmetic in a number field such as ℚ(√2) or ℚ(√5, √(10−2√5)).

The checker that does this is a Lean function. The theorem that a positive answer implies the exact minimum is `Packing.K.least` in
[`Pack2/K5.lean`](Pack2/K5.lean), and `leastL` in [`Pack2/KL.lean`](Pack2/KL.lean) for the L-tromino. Lean's kernel evaluates the checker on each certificate (`decide +kernel`), so neither the
program that found the certificate nor a compiler has to be trusted.

## 5. One row of points: an exact value for every number of pieces

The certificates for 4, 5 and 6 octagons in a 2:1 rectangle turned out to use the same picture: *n* − 1 points at half height, equally spaced. That is no
accident. One argument gives all three, and the exact answer for every *n* in a range of rectangles.

**Theorem 5.** Let *K* be any set in the plane, and take a rectangle of width *L* and height *H* with a horizontal line across it. Suppose every copy of *K* in the
rectangle contains, in its interior, an open segment of this line of length δ > 0 that ends at least *e* from the left wall and starts at least *e* from the right
wall. If *n* ≥ 2 copies fit, then *L* ≥ (*n* − 2)δ + 2*e*.

*Proof.* Suppose *L* is smaller. Then *n* − 1 points on the line, starting a little less than *e* from the left wall with steps a little shorter than δ,
end less than *e* from the right wall. The segment of a copy cannot lie before the points or after them, and it is too long to lie between two neighbours. So
every copy has one of the *n* − 1 points in its interior, and two copies share one. ∎

Lean: `Theory.one_row`. It turns a question about *n* pieces into one about a single piece, and for a given height only the angle of that piece is left to vary.

**Theorem 6.** Let 11/3 ≤ *H* ≤ (5 + 3√2)/2 and *n* ≥ 1. The least width of a rectangle of height *H* that holds *n* regular octagons of side 1 is

(*n* − 1)·*d* + 1 + √2, where *d* = 3 + 2√2 − *H*.

*Proof.* For the packing, put the octagons upright, alternately on the floor and at the ceiling, each a step *d* to the right of the last. Neighbours touch along a
sloping side. Octagons two steps apart do not overlap, because 2*d* is at least the width 1 + √2 of an octagon, and this is exactly the upper limit on *H*.

For the lower bound use Theorem 5 at half height with δ = *d* and *e* = (1 + √2 + *d*)/2. An octagon turned by θ, with 0° ≤ θ ≤ 45°, is (1 + √2) cos θ + sin θ
high and equally wide. So its centre is at most (*H* − (1 + √2) cos θ − sin θ)/2 away from the middle line and at least (1 + √2)/2 from both side walls. What remains is that the points of the
line within *d*/2 of the centre, measured along the line, lie inside the octagon. That is four inequalities in θ, linear in *H*. A turn by 45° − θ gives the same four, so
θ ≤ 22.5° is enough. ∎

Lean: `Theory.octagons_in_rectangle`, with the details in [`Rows.lean`](Rows.lean). The proof uses no certificate, and Lean checks it in seconds.

**Containers of one shape.** For rectangles *q* times as wide as high, the least height is *s* = ((*n* − 1)(3 + 2√2) + 1 + √2)/(*n* − 1 + *q*) whenever this lies in the
range of Theorem 6 (Lean: `Theory.octagons_in_shape`). For *q* = 2 this is *s* = ((3*n* − 2) + (2*n* − 1)√2)/(*n* + 1), and *n* = 4, 5, 6 lie in the range
(`Theory.octagons_in_domino`). This is a second proof of three values in the table, independent of their certificates. For *q* = 1 and *n* = 2 it gives (4 + 3√2)/2 for two octagons in a
square, which [PolyPack](https://github.com/sinkomr/PolyPack) also proves.

**Why the pattern stops.** For *q* = 2 and *n* = 3 the height would be 3.518, below the range, and there turned octagons do better (3.514, theorem `octindom3`). For
*n* = 7 it would be 4.673, above (5 + 3√2)/2 ≈ 4.621, and octagons two steps apart would overlap. The upper limit is therefore the true end of this packing. The lower limit 11/3 was
chosen for convenience. Numerically the formula holds for every *n* down to a height of about 3.6411. Below that, a long zigzag of octagons turned by 22.5° is shorter.

**Other shapes.** The certificates for 4 and 6 hexagons in a 2:1 rectangle also use one equally spaced row at half height. A numerical evaluation of Theorem 5 agrees to three decimals with the listed values for 2, 4 and 6 hexagons in
a 2:1 rectangle and for 2 hexagons in a square. For 3, 5 and 7 hexagons in a 2:1 rectangle it gives less than the listed value. We have not proved a formula for hexagons.

We have not found Theorem 6 in earlier work, in a short search on 26 December 2026. The same question for equal circles in a strip is
older. Füredi (1991) calls the narrowest strips trivial and settles the next range of widths.

## 6. Earlier work and what differs here

| Source | Relation |
|---|---|
| Friedman, *Packing Unit Squares in Squares* (DS7) | Survey of the problem for squares, including unavoidable points |
| Stromquist (2003) | 10 and 11 unit squares in a square |
| Nagamochi (2005) | Scores on points, on segments by length and on regions by area; the centre argument for two squares |
| Karakuş (2026) | Counterexamples to a lemma of Nagamochi (2005). The published proof is incomplete; the bound itself is not disproved. |
| Bentz (2016) | Continuously varying sets of unavoidable points; 22 and 33 squares |
| Berthold, Kamp, Mexi, Pokutta, Polik (2026) | Global optimisation for packings, among them regular polygons in regular polygons |
| Lovász (1975) | Fractional packings and covers, the duality behind section 3 |
| [Burns](https://sam-burns.com/posts/proposing-better-lower-bound-for-n17-square-packing/) (6 August 2026) | 268 weighted points of total 16.9476 for 17 squares, checked with exact rational arithmetic |
| [Massaccesi](https://gus-massa.blogspot.com/2026/08/linear-programing-for-square-packing.html) (21 August 2026) | Weights for 17 squares found by linear programming |
| [Esummins/packing](https://github.com/Esummins/packing) (18 August 2026) | Weighted points from linear programming for 11 squares, with Lean theorems |
| [jlevy/squares](https://github.com/jlevy/squares) (2026) | Weighted points and further kinds of certificate for 11 squares; the duality note named in section 3 |
| [evand/square-packing](https://github.com/evand/square-packing) (2026) | Weighted points for 12 squares, with the method credited to Burns and Massaccesi; the duality note named in section 3 |
| [chelokot/square-packing-archive](https://github.com/chelokot/square-packing-archive) (2026) | Lean proofs for squares in squares, a counterexample to Nagamochi's lemma and a replacement argument for *n*² − 2 squares |
| [vltanh/lean4-squares-in-circles](https://github.com/vltanh/lean4-squares-in-circles) (2026) | Lean proofs for 1 to 8 unit squares in a disc |
| Zarzuelo (2026), Nakano (2026) and the repositories named in section 2 | Two pieces in a container with a centre of symmetry, for solids in three and more dimensions |
| Füredi (1991) | Densest packing of equal circles in a strip, for one range of widths |
| [wand125/square-packing](https://github.com/wand125/square-packing) | Weighted points, exact certificates and Lean proofs for squares in several containers |
| [PolyPack](https://github.com/sinkomr/PolyPack) | Lean proofs for regular polygons in regular polygons |

Here the pieces are octagons, hexagons, pentagons, dominoes and L-trominoes, and every result is an exact minimum proved in Lean from a statement that can be read in one file. The case of Nagamochi's
lemma shows why this matters. Lower bounds of this kind rest on long case distinctions, and Karakuş (2026) reports a gap in one that was published in 2005.
Full references are in [`references.bib`](references.bib).

## 7. Limits and open questions

- The method treats few pieces. The certificates grow quickly with *n*.
- The other half of the duality in section 3 is not formalised here. It holds for finite families by linear programming duality. For the infinite
  set of all placements it needs care, because copies with room to spare do not form a compact set and the borderline case can fail.
- Theorem 6 ends at the height (5 + 3√2)/2. For octagons in a 2:1 rectangle this leaves *n* ≥ 7 open here.
- Theorem 2 needs a symmetric container. We have no equally simple criterion for two pieces in a triangle, a pentagon or an L.
- No mathematician outside the project has reviewed this page.
