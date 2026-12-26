# Theory

This page states the general results behind the table, with short proofs. Each one names its Lean theorem. The files are
[`Theory.lean`](Theory.lean), written to be read, [`Rows.lean`](Rows.lean) and `Rows/` for section 5, and the checker in `PackAudit/` and `Pack2/`.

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
exact minimum. Twenty-three of the twenty-seven theorems in [`Optima.lean`](Optima.lean) are proved this way. The other four need a further step, described at the end of section 4.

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

The forward direction says that two copies do not fit if every copy has the centre in its interior. It is used for two squares by Nagamochi (2005) and for two
cubes in [wand125/square-packing](https://github.com/wand125/square-packing). Covering the centre with the boundary is not enough: two unit squares side by side fill a 2 × 1 rectangle, and both contain its centre. The converse is a direct consequence of the separation theorem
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
*a*²/4 + *b*². Since *b* ≤ *a* the second is the smaller one, or equal to it when *a* = *b*. It is attained with a long side centred on 0. ∎

Lean: `Theory.two_rectangles_in_disc`. For *a* = *b* = 1 it gives √5/2, and for *a* = 2, *b* = 1 it gives √2. Both values are listed in the Packing
Center as trivial. The case *a* = *b* = 1 already has a Lean proof in [vltanh/lean4-squares-in-circles](https://github.com/vltanh/lean4-squares-in-circles)
([Theorem 5.1](https://github.com/vltanh/lean4-squares-in-circles/blob/main/docs/proof/05-two.md), September 2026), which also shows that the packing is
unique. The theorem is here because it covers all side lengths at once.

**A bound from the width.** This one is about the Euclidean plane. Let *K* be convex with an interior, let *R* ≥ 0, and let *B* be symmetric about 0 with no point farther than *R* from 0. If two copies of *K* fit in *B*, then *R* is at least the least width of *K*,
the smallest distance between two parallel lines with *K* between them. Indeed, by Theorem 2 one copy fits without having 0 in its interior. A line through 0 has this copy on one side, and no point of *B* is farther than *R* from this line.

Lean: `Theory.two_pieces_strip`.

**Two pentagons.** The least width of a regular pentagon of side 1 is its height √(5 + 2√5)/2 ≈ 1.5388. The pieces have side 1. They may be turned and reflected freely and may touch, but their interiors must not meet. *s* is the side of the container. A regular hexagon of side *s* has circumradius *s*, and a regular octagon of side *s* has circumradius *s*/√(2 − √2). So two pentagons need
at least

| Container | Least side | ≈ |
|---|---|---|
| regular hexagon | √(5 + 2√5)/2 | 1.538842 |
| regular octagon | √(2 − √2)·√(5 + 2√5)/2 | 1.177778 |

and these sizes are enough: one pentagon stands on a line through the centre and its top is a corner of the container. The other one is its image under a half turn.

Lean: `Theory.two_pentagons_in_hexagon`, `Theory.two_pentagons_in_octagon`.

The same picture gives a candidate for every regular *n*-gon with odd *n* in a regular *m*-gon with even *m* > *n*: the side sin(π/*m*)/tan(π/(2*n*)). Only the two cases in the table are proved in Lean. For the others the two claims have different support.
That nothing smaller works follows from the bound above and the known fact that the least width of a regular *n*-gon of side 1 with odd *n* is its height 1/(2·tan(π/(2*n*))). That the pieces fit is not proved. We checked it only in
floating point, for odd *n* from 3 to 15 and even *m* up to 400.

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

**Four problems with zones.** For `hexinsqu4`, `hexinoct4`, `octinhex4` and `octintri4` we found no weights that satisfy the hypothesis of Theorem 1. There a copy with room to spare may cover less than 1, but only
if its centre and angle lie in one of a few small zones, and even then it covers at least some *w* < 1. All points together weigh less than 1 + 3*w*. Suppose four pieces fitted in a smaller container. Scale the picture up as in the
proof of Theorem 1. If one of the four copies inside the enlarged pieces were outside the zones, the four would cover at least 1 + 3*w*. So all four are in zones. For every way to choose the zones, Lean splits them into smaller boxes until in each box two
pieces must overlap or a piece must leave the container.

## 5. One row of points: an exact value for every number of pieces

The certificates for 4, 5 and 6 octagons in a 2:1 rectangle turned out to use the same picture: *n* − 1 points at half height, equally spaced. That is no
accident. One argument gives all three, and the exact answer for every *n* in a range of rectangles.

**Theorem 5.** Let *K* be any set in the plane, and take a rectangle of width *L* and height *H* with a horizontal line across it. Suppose every copy of *K* in the
rectangle contains, in its interior, an open segment of this line of length at least δ > 0 that ends at least *e* from the left wall and starts at least *e* from the right
wall. If *n* ≥ 2 copies fit, then *L* ≥ (*n* − 2)δ + 2*e*.

*Proof.* Suppose *L* is smaller. Then *n* − 1 points on the line, starting a little less than *e* from the left wall with steps a little shorter than δ,
end past the last place, *e* from the right wall, where a segment may start. The segment of a copy cannot lie before the points or after them, and it is too long to lie between two neighbours. So
every copy has one of the *n* − 1 points in its interior, and two copies share one. ∎

Lean: `Theory.one_row`. It turns a question about *n* pieces into one about a single piece. For a convex piece with an interior the check gets smaller still. At a fixed angle the length of the chord and the two distances in the theorem are smallest when the piece
touches the floor or the ceiling, so for a given height only the angle is left to vary. For a set that is not convex this need not hold.

**Theorem 6.** Let 11/3 ≤ *H* ≤ (5 + 3√2)/2 and *n* ≥ 1. The least width of a rectangle of height *H* that holds *n* regular octagons of side 1 is

(*n* − 1)·*d* + 1 + √2, where *d* = 3 + 2√2 − *H*.

*Proof outline.* One octagon needs the width 1 + √2, because it is at least that wide in every direction. Now let *n* ≥ 2. For the packing, put the octagons upright, alternately on the floor and at the ceiling, each a step *d* to the right of the last. Neighbours touch along a
sloping side. Octagons two steps apart do not overlap, because 2*d* is at least the width 1 + √2 of an octagon, and this is exactly the upper limit on *H*.

For the lower bound use Theorem 5 at half height with δ = *d* and *e* = (1 + √2 + *d*)/2. An octagon turned by θ, with 0° ≤ θ ≤ 45°, is (1 + √2) cos θ + sin θ
high and equally wide. So its centre is at most (*H* − (1 + √2) cos θ − sin θ)/2 away from the middle line and at least (1 + √2)/2 from both side walls. What remains is that the points of the
line less than *d*/2 from the centre, measured along the line, lie in the interior of the octagon. That is four inequalities in θ, linear in *H*. A turn by 45° − θ gives the same four, so
θ ≤ 22.5° is enough. We do not write these inequalities out here. They are `small1` to `small4` in [`Rows/Octagon.lean`](Rows/Octagon.lean), where Lean checks them.

Lean: `Theory.octagons_in_rectangle`, with the details in [`Rows/Octagon.lean`](Rows/Octagon.lean). The proof uses no certificate, and Lean checks it in seconds.

**Containers of one shape.** For rectangles *q* times as wide as high, the least height is *s* = ((*n* − 1)(3 + 2√2) + 1 + √2)/(*n* − 1 + *q*) whenever this lies in the
range of Theorem 6 (Lean: `Theory.octagons_in_shape`). For *q* = 2 this is *s* = ((3*n* − 2) + (2*n* − 1)√2)/(*n* + 1), and *n* = 4, 5, 6 lie in the range
(`Theory.octagons_in_domino`). This is a second proof of three values in the table, independent of their certificates. For *q* = 1 and *n* = 2 it gives (4 + 3√2)/2 for two octagons in a
square, which [PolyPack](https://github.com/sinkomr/PolyPack) also proves.

**Why the pattern stops.** For *q* = 2 and *n* = 3 the height would be 3.518, below the range, and there turned octagons do better (3.514, theorem `octindom3`). For
*n* = 7 it would be 4.673, above (5 + 3√2)/2 ≈ 4.621, and octagons two steps apart would overlap. For *n* ≥ 3 the upper limit is therefore the true end of this packing. The lower limit 11/3 was
chosen for convenience. A zigzag of octagons turned by 22.5° has the same step at a height of about 3.641103 and a shorter one just below that height, so there the formula fails for large *n*. At height
3.657 a numerical search with 2 to 7 octagons found nothing better than the formula. We have no proof below 11/3.

**Theorem 7.** Regular hexagons of side 1 have two formulas of the same kind.

(a) Let 5√3 − 6 ≤ *H* ≤ 7√3/4 and *n* ≥ 2. The least width of a rectangle of height *H* that holds *n* hexagons is (*n* − 1)(3 − *H*/√3) + 2.

(b) Let (12 − 3√3)/2 ≤ *H* < 2√3 and *n* ≥ 1. The least width is √3·((*n* − 1)(4 − *H*) + 1).

In decimals the ranges are 2.660 to 3.031 and 3.402 to 3.464. In (a) the hexagons lie flat, with two sides level. In (b) they stand on a corner. Both packings are zigzags in which
neighbours touch along a sloping side.

*Proof outline.* In (b) one hexagon needs the width √3, because it is at least that wide in every direction. For the packing, neighbours touch along a sloping side, and hexagons two steps apart do not overlap, because 2*d* is at least the width of a hexagon. For the lower bound with *n* ≥ 2 use again Theorem 5 at half height, with δ = *d* the step of the zigzag and *e* half of *d* plus half the width of a hexagon in it. By symmetry one side normal is within 30° of the
horizontal, so one angle θ from 0° to 30° is left. In (a) the points of the line at distance less than (*d* + 2 − *w*)/2 from the centre lie inside the hexagon, where *w* ≤ 2 is
the width of the turned hexagon. In (b) a segment around the centre is not enough. One of length *d* fits if its middle is moved sideways by
(7 − 2*H*)·sin θ·(cos θ − √3 sin θ)·(1 + sin θ), at most half of what the hexagon gains in width when it is turned. The size of the move does not depend on how high the hexagon sits. Its direction depends on which way the hexagon is turned and on whether its centre lies above or below the middle line. What remains are three inequalities in θ for each case. We do not write them out here. They are `flat1` to `flat3` and
`high1` to `high3` in [`Rows/Hexagon.lean`](Rows/Hexagon.lean), where Lean checks them.

Lean: `Theory.hexagons_in_rectangle` and `Theory.hexagons_in_higher_rectangle`, with the details in [`Rows/Hexagon.lean`](Rows/Hexagon.lean).

**Two hexagons.** For *n* = 2 the two formulas are 5 − *H*/√3 and √3(5 − *H*). For both of them we know every height at which they are right.

- 5 − *H*/√3 is the least width exactly for 5√3 − 6 ≤ *H* ≤ 7√3/4, as in (a), and at the two single heights √3 and 5√3 − 3.
- √3(5 − *H*) is the least width exactly for 13/4 ≤ *H* < 2√3 and at the single height 4. The range in (b) starts at (12 − 3√3)/2 ≈ 3.402, so for two hexagons it is longer.

No larger interval of heights will do for either formula. Just outside each of the four ends there are heights, as close to the end as you like, at which a packing is strictly narrower. The upper end 2√3 is itself outside.

Lean: `Theory.two_flat_hexagons`, `Theory.two_hexagons_on_corner`, `Theory.two_hexagon_intervals` and `Theory.two_hexagons_outside`, with the details in [`Rows/HexagonTwo.lean`](Rows/HexagonTwo.lean). There `high_two_iff` settles the second formula under the condition *H* < 5 − 2/√3, and `high_two_all` adds the heights from there on.

*Proof outline.* No hexagon fits below the height √3, and none fits into a width less than √3. At the height √3 both hexagons lie flat, side by side, and need the width 4. The first formula, height by height:

- √3 < *H* < 2: both flat hexagons turn a little, the opposite way from the case above 7√3/4.
- 2 ≤ *H* < 5√3 − 6: two hexagons that stand on a corner side by side need only the width 2√3, and 2√3 < 5 − *H*/√3 says exactly that *H* < 5√3 − 6.
- 7√3/4 < *H* < 2√3: fix the height *H*. Turn the first hexagon by a small angle θ ≥ 0, in radians, and keep it against the left wall and the floor. The second one is its image under a half turn about the centre of the rectangle. The two face each other with parallel sides, and a line in that direction separates them if
  the rectangle has the width *w*(θ) = 2 cos θ + [√3 − (*H* − √3 cos θ − sin θ)·sin(π/6 + θ)]/cos(π/6 + θ). At θ = 0 the centres are 3 − *H*/√3 > 1 apart across and *H* − √3 > 0 apart in height, so both hexagons are inside the four walls. Along the two facing sides the centres are 2*H*/√3 − 3 apart, which lies between 1/2 and 1. The sides have length 1, so they touch along a segment of positive length.
  All these inequalities are strict, so they still hold for every small enough θ > 0. Now *w*(0) = 5 − *H*/√3, and the right derivative is *w*′(0+) = (7√3 − 4*H*)/3 < 0. So a small turn makes the packing narrower. How small it has to be depends on *H*. (Lean uses one explicit angle for each *H* instead of the derivative.)
- 2√3 ≤ *H* < 3√3: two flat hexagons on top of each other need the width 2.
- *H* ≥ 4: two hexagons on a corner, on top of each other, have the width √3. No packing is narrower. The formula gives √3 only at *H* = 5√3 − 3. Below that height it gives more, and above it less than any packing needs.

The second formula, height by height:

- √3 ≤ *H* < 3: flat hexagons side by side need the width 4, and from the height 2 on hexagons on a corner need 2√3.
- 3 ≤ *H* < 13/4: both hexagons turn a little away from the corner position.
- 2√3 ≤ *H* < 5 − 2/√3: two flat hexagons on top of each other need the width 2.
- 5 − 2/√3 ≤ *H* < 4: two hexagons on a corner, on top of each other, turn a little. At *H* = 5 − 2/√3 the formula gives 2, so the flat pair is not enough there.
- *H* = 4: without the turn they have the width √3, which is also what the formula gives.
- *H* > 4: the formula gives less than √3, and no packing is that narrow.

The lower bound for 13/4 ≤ *H* < 2√3 uses the centre of the rectangle. One of the two hexagons does not have it in its interior. So the centre lies on or beyond one of the sides of this hexagon. For each of the three pairs of sides this is an inequality between the turn and the size of the rectangle.

For
*n* ≥ 3 the upper end of the range in (a) is 15√3/8, by Theorem 10 below. We do not know its true lower end.

In a 2:1 rectangle, (a) covers 4 hexagons and (b) covers 6 (`Theory.hexagons_in_domino`), a second proof of two more values in the table. At *H* = 2√3 two flat hexagons
fit on top of each other, so (b) cannot go further. For 3 hexagons in a 2:1 rectangle the formula in (a) gives the
listed value 2.5359, but the height is outside its range. That value is proved with a certificate (`hexindom3`).

For 5 hexagons the formula fails. It would give 3.2487113. If the first and the last hexagon are turned by about 0.17° in opposite directions, height 3.2487103 is enough, and
[Friedman's list](https://erich-friedman.github.io/packing/hexindom/) has 3.24870+, found by Yanis Gomes in October 2026. Theorem 10 below settles this case.

**The rule behind both.** The two zigzags are one construction. Take a convex piece *K* in the strip of height *H* and look at its *middle chord*, the segment in which it meets the line at
half height. Turn the piece by half a turn about the right end of this segment, turn the result about its right end, and go on. The chords then lie end to end along the line. The strip is mapped to itself.
Neighbours do not overlap, since a line that supports *K* at the common end separates them.

**Theorem 8.** Let a convex piece with an interior lie in the strip of height *H* with a middle chord of length *D* > 0. Let it reach at most *m* further to the left and to the right than this chord, and let it have no
horizontal chord longer than 2*D*. Let *n* ≥ 2.

(a) Suppose that for every copy in a rectangle of height *H* the interior of the copy contains an open segment of the middle line of length at least *D*. Then *n* copies fit in width *nD* + 2*m*, and they need at least the width *nD*. So the width per piece tends to *D* as *n* grows.

(b) Suppose in addition that these segments can be chosen so that each ends at least *D* + *m* from the left wall and starts at least *D* + *m* from the right wall. Then *nD* + 2*m* is the least width.

The interior matters. If the middle line only runs along a side of a copy, that side does not count, because two pieces can share it.

*Proof.* For the packing, copies an even number of steps apart are translates of each other by 2*D*, 4*D* and so on. If their interiors met, the piece would have a horizontal chord longer than 2*D*. Copies an odd number of steps apart
are separated by the supporting line at the right end of the chord. The neighbour lies on its far side, and moving the neighbour further to the right never brings it back across this line. For the lower bounds use Theorem 5 with δ = *D*, and with *e* = *D* in (a) or *e* = *D* + *m* in (b). ∎

Lean: `Theory.chain_growth` and `Theory.chain_exact`, with the packing in [`Rows/Chain.lean`](Rows/Chain.lean). In Theorems 6 and 7, *D* is the step *d* and *m* is half of what the width of the
piece exceeds *d*. The rule turns the search for such formulas into a question about one piece: which angle gives the shortest middle chord, and does the same angle also come closest to the wall.

**Where the rule seems to apply next.** For regular polygons with side 1 and an even number of sides, (b) gives further formulas. Let *b* be the distance between two opposite sides. We checked the conditions numerically on a grid of heights,
angles and positions. They are not proved in Lean, except that the case of squares agrees with the theorem in `StripLow.lean` named in section 6.
The lower ends are exact: at a smaller height the piece cannot stand so that its width is *b*. The upper ends come from the numerical check and are rounded down.

| Piece | Height of the rectangle | Least width by the rule |
|---|---|---|
| square | 1 to 1.828 | *n* |
| hexagon | 2 to 2.196 | *n*√3 |
| octagon | 1 + √2 to 3.093 | *n*(1 + √2) |
| decagon | 1 + √5 to 3.565 | *nb*, *b* ≈ 3.078 |
| dodecagon | 2 + √3 to 4.355 | *n*(2 + √3) |

**Theorem 9.** Let √5φ²/(1 + tan 54°) ≤ *H* ≤ φ³·sin 36° and *n* ≥ 2, where φ = (1 + √5)/2. The least width of a rectangle of height *H* that holds *n* regular
pentagons of side 1 is (*n* − 1)(φ³ − *H*·tan 54°) + φ.

The range is from about 2.463452 to about 2.489898. The packing is the chain of Theorem 8: pentagons alternately on the floor and, upside down, at the ceiling, each touching the next along a sloping side.

*Proof outline.* A pentagon standing on a side has a middle chord of length *D* = φ³ − *H*·tan 54° and is φ wide. The upper limit on *H* says exactly that 2*D* ≥ φ, so pentagons
two steps apart do not overlap. For the lower bound use Theorem 5 at half height with δ = *D* and *e* = (*D* + φ)/2. Reflections in the two axes of the rectangle leave turns by 0° ≤ θ ≤ 18°.
The segment runs from *e* to the left of the rightmost corner to *e* to the right of the leftmost corner. Its length is 2*e* − φ cos θ ≥ *D*. What remains is that its two ends lie in the pentagon:
five inequalities in θ, one for each side. One of them is an equality at θ = 0° for every *H*, and also at θ = 18° for the least *H*.

For *n* = 2 the lower limit *H*₀ is the true end. This part is proved in words only, not in Lean. Let *H* be a little less than *H*₀. Turn a pentagon by 18° so that a side lies flat against the right wall, and stand it on the floor. The second one is its image
under a half turn about the left end of its middle chord. The two need only the width *D* + φ − 4*g*(*H*₀ − *H*)/φ with *g* = (2φ − 1)·sin 36°/5, which is less than *D* + φ.

Lean: `Theory.pentagons_in_rectangle`, with the details in `Rows/Pentagon.lean`.

**Three or more pentagons.** For *n* ≥ 3 the formula of Theorem 9 holds on the longer range 2.26 ≤ *H* ≤ φ³·sin 36°.

*Proof outline.* Put *D* = φ³ − *H*·tan 54°. Below the range of Theorem 9 a pentagon with a side flat against the side wall no longer reaches (*D* + φ)/2 far at half height, so one piece at a time is not enough. Every piece is higher than *H*/2, so it has points above and below the line at half height.
Hence two pieces lie side by side: a line separates them, and it is not level, so at every height one is to the left of the other. In each piece choose a segment of length *D* at half height, with middle μ. The segments do not overlap, so
the middles are at least *D* apart. The key step is that μ is at least *D* + φ/2 away from a side wall whenever another piece stands between. Every piece except the leftmost satisfies this on the left, and every piece except the rightmost on the right.
So *n* − 2 middles lie in an interval of length *L* − 2*D* − φ and are *D* apart, which gives *L* ≥ (*n* − 1)*D* + φ.

For the key step let *u* be the amount by which *H* is below the range of Theorem 9, and look at the second piece. Reflections in the two axes of the rectangle bring it to a turn by 0° ≤ θ ≤ 18°. Let its lowest corner then be *v* above the floor.
If sin θ ≥ 0.6*u* or *v* ≥ 0.3*u* − sin θ/2, it contains a segment of length *D* + 2*u*·tan 18° at half height, and a piece at the wall reaches at half height at least (*D* + φ)/2 − *u*·tan 18° far. Take for μ the middle of the longer segment.
Otherwise the second piece is nearly upright and nearly on the floor. Then μ is ε·sin θ/2 to the right of its centre, where ε = 1, or ε = −1 if the reflections exchanged left and right.
The first piece can be on either side. It is measured at the height of the outermost corner of the second piece on that side, and there it reaches far enough.
Every condition says that a point lies in a pentagon. It is linear in *H* and in the height of the piece, so only the ends of the ranges matter, and there it is an inequality in θ alone.

The limit 2.26 is where this proof stops. We do not know where the formula begins to hold. A numerical search at a few heights between 2.14 and 2.24 found nothing narrower than the formula
at the sampled heights from 2.19 on for 3, 4 and 5 pentagons, and at 2.20, 2.22 and 2.24 for 7. It found something narrower at 2.18 for 3, 4 and 7 pentagons and at 2.1775 for 5. It does not say what happens between the sampled heights.

In a 2:1 rectangle Theorem 9 covers 5 pentagons and this range covers 4, a second proof of two values in the table.

Lean: `Theory.three_pentagons_in_rectangle`, `Theory.pentagons_in_domino`, with the details in `Rows/PentagonLow.lean`.

**Theorem 10.** Let 7√3/4 ≤ *H* ≤ 13/4 and *n* ≥ 3. Put *d* = 3 − *H*/√3, and for an angle θ from 0° to 30°

*t*(θ) = cos θ + [√3/2 + cos(30° − θ) − (*H* − √3/2 − cos(30° − θ))·sin(30° + θ)] / cos(30° + θ).

The least width of a rectangle of height *H* that holds *n* regular hexagons of side 1 is 2*M* + (*n* − 3)*d*, where *M* is the least value of *t*.

The range is from about 3.031 to 3.25. The packing is the zigzag of Theorem 7 (a) with one change: the first and the last hexagon are turned by the angle θ at which *t* is least, in opposite directions when *n* is odd
and in the same direction when *n* is even. The number *t*(θ) is the distance from the wall to the centre of the second hexagon when the first one touches the wall and the floor, and the second lies flat at the ceiling with a corner on the line through the upper right side of the first.
This line separates the two, so their interiors do not meet. They need not touch: for *H* = 7√3/4 and θ = 30° a strip of width 3(2 − √3)/4 ≈ 0.201 lies between them. At θ = 0 the number *t*(0) is 1 + *d*, and then the width is that of Theorem 7 (a).

**Corollary.** For *n* ≥ 3 and 5√3 − 6 ≤ *H* ≤ 13/4 the formula (*n* − 1)*d* + 2 of Theorem 7 (a) gives the least width exactly when *H* ≤ 15√3/8 ≈ 3.2476.

The number 15√3/8 is where the derivative of *t* at θ = 0, which is (2/√3)(15/4 − 2*H*/√3), changes its sign.

*Proof outline.* Every hexagon in the rectangle meets the middle line in a segment of length at least *d*. Mark one piece of length *d* in it and call its middle the mark of the hexagon. Two hexagons are separated by a line, and this line is not level, because both hexagons
have points above and below the middle line. So one of the two lies to the left of the other at every height, and their marks are at least *d* apart. The key lemma says that the marks can be chosen so that the mark of every hexagon with
another one to its left is at least *M* from the left wall, and the same holds on the right. Leave out the hexagon with the first mark and the one with the last. The other *n* − 2 marks lie between *M* and *L* − *M* and
are *d* apart, so *L* ≥ 2*M* + (*n* − 3)*d*.

The key lemma is about two hexagons only. Let θ₂ be the turn of the second one from lying flat, between −30° and 30°. If |sin θ₂| ≥ 0.17, that is |θ₂| ≥ arcsin 0.17 ≈ 9.788°, its chord has a length of at least *d* + 0.768·(5/4 − *d*). A segment of this length can be marked, and this makes up for what the first one can gain.
If |sin θ₂| ≤ 0.17 and its centre is at most 0.17 above or below the middle line, the discs inside the two hexagons are enough. If |sin θ₂| ≤ 0.17 and its centre is farther from the middle line, it is enough to look at the first hexagon on the floor or at the ceiling, and at the second one
with its centre 0.17 from the middle line or touching the floor or the ceiling. The discs settle the first of these two places. For the other one, in each of the few ways in which a corner of one hexagon can meet a side of the other, an inequality in the two angles remains. We do not write these out here.
Lean checks the three cases in [`Rows/HexagonPair.lean`](Rows/HexagonPair.lean#L908-L978).

**Five hexagons in a 2:1 rectangle.** Here the width is twice the height *s*. For 7√3/4 ≤ *s* ≤ 13/4 Theorem 10 says that five hexagons fit exactly when *s* ≥ *f*(θ) for some θ from 0° to 30°, with

*f*(θ) = ((cos θ + 3)*a* + (√3 + √3 cos θ + sin θ)(1 + *b*/2)) / ((1 + 1/√3)*a* + *b*), *a* = √3 cos θ − sin θ, *b* = cos θ + √3 sin θ.

Let *m* be the least value of *f* on these angles. Lean proves 3.2487102 < *m* < 3.2487103. So *m* is in the range of Theorem 10, and five hexagons fit at the height *m*. They do not fit at a height *s* < *m*. If they did, they would also fit in the 2:1 rectangle of height *s*′ = max(*s*, 7√3/4), which is at least as large.
Then *s*′ ≥ *f*(θ) ≥ *m* for some θ, but *s*′ < *m*. So *m* is the least height.

A numerical minimisation gives *m* ≈ 3.248710274875 at θ ≈ 0.1714°. For these approximations Lean proves only 3.2487102 < *m* < 3.2487103. The packing is not ours:
[Friedman's list](https://erich-friedman.github.io/packing/hexindom/) has 3.24870+, found by Yanis Gomes in October 2026.

For *n* ≥ 3 we do not know what happens between 13/4 and the lower end (12 − 3√3)/2 ≈ 3.402 of Theorem 7 (b), and we do not know the true lower end of Theorem 7 (a).

Lean: `Theory.hexagons_with_turned_ends`, `Theory.flat_hexagons_end`, `Theory.five_hexagons_in_domino`, with the details in `Rows/HexagonTips.lean` and `Rows/HexagonPair.lean`.

We have not found Theorems 6 to 10 in earlier work, in short searches on 26 and 27 December 2026. The same question for equal circles in a strip is
older. Points at half height have been used for unit squares in a low strip (see section 6). Füredi (1991) calls the narrowest strips trivial and settles the next range of widths.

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
| [evand/square-packing, `StripLow.lean`](https://github.com/evand/square-packing/blob/main/lean/Sqpack/StripLow.lean) (2026) | Points at half height for unit squares: a Lean proof that *n* squares in a strip of height 1 ≤ *H* < 2√2 − 1 need width *n*. The same argument as Theorem 5, for one shape |
| Zarzuelo (2026), Nakano (2026) and the repositories named in section 2 | Two pieces in a container with a centre of symmetry, for solids in three and more dimensions |
| Füredi (1991) | Densest packing of equal circles in a strip, for one range of widths |
| [wand125/square-packing](https://github.com/wand125/square-packing) | Weighted points, exact certificates and Lean proofs for squares in several containers |
| [PolyPack](https://github.com/sinkomr/PolyPack) | Lean proofs for regular polygons in regular polygons |

Here the pieces are octagons, hexagons, pentagons, dominoes and L-trominoes, and every result is an exact minimum proved in Lean from a statement that can be read in one file. The case of Nagamochi's
lemma shows why this matters. Lower bounds of this kind rest on long case distinctions, and Karakuş (2026) reports a gap in one that was published in 2005.
Full references are in [`references.bib`](references.bib).

## 7. Limits and open questions

- The certificates treat few pieces and grow quickly with *n*. Section 5 treats every *n*, but only for some heights.
- The other half of the duality in section 3 is not formalised here. It holds for finite families by linear programming duality. For the infinite
  set of all placements it needs care, because compactness is not given for free. The copies with room to spare do not form a closed set.
- Theorem 6 ends at the height (5 + 3√2)/2. For octagons in a 2:1 rectangle this leaves *n* ≥ 7 open here. Between the heights 13/4 and (12 − 3√3)/2 we have no formula for three or more hexagons, and the lower ends for three or more hexagons or pentagons are not known.
- Theorem 2 needs a symmetric container. We have no equally simple criterion for two pieces in a triangle, a pentagon or an L.
- No mathematician outside the project has reviewed this page.
