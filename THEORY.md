# Theory

This page states the general results behind the table, with short proofs. Each one names its Lean theorem. The files are
[`Theory.lean`](Theory.lean), written to be read, and the checker in `PackAudit/` and `Pack2/`.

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

The theorem with all weights equal is the classical method of unavoidable points. Weighted versions for squares are in earlier work; see section 5.

## 2. Two pieces

**Theorem 2.** Let *K* be convex and let *B* be symmetric about 0. Two copies of *K* fit in *B* if and only if one copy of *K* fits in *B* without
having 0 in its interior.

*Proof.* If two copies fit, their interiors are disjoint, so 0 is not in both. Conversely, let *A* be a copy in *B* with 0 outside its interior.
If the interior of *A* is empty, *A* can be used twice. Otherwise it is an open convex set, so a hyperplane through 0 has it strictly on one side. The interior of −*A* is strictly on the
other side, and −*A* lies in *B* because *B* is symmetric. So *A* and −*A* are two copies with disjoint interiors. In odd dimensions −*A* may be a mirror image of *A*, which is why reflections must be allowed. ∎

Lean: `Theory.two_pieces`, for every real normed space, with no condition on the dimension and no compactness.

The forward direction, in the form "if every copy covers the centre then two do not fit", is used for two squares by Nagamochi (2005) and for two
cubes in [wand125/square-packing](https://github.com/wand125/square-packing). The converse is a direct consequence of the separation theorem
for convex sets. We have not found the equivalence stated, and we make no claim that it is new. Its use is practical. It replaces a search over two pieces, with six parameters in the plane, by a search over
one piece, with three, and the answer it gives is exact.

**Theorem 3.** For 0 < *b* ≤ *a*, the smallest closed disc that holds two *a* × *b* rectangles has radius √((*a*/2)² + *b*²).

*Proof.* The disc is symmetric, so by Theorem 2 we need the smallest disc about 0 that holds one rectangle whose interior misses 0. In the
rectangle's own axes let 0 have coordinates (*p*, *q*), measured from the rectangle's centre. The farthest corner is at squared distance
(|*p*| + *a*/2)² + (|*q*| + *b*/2)². Missing the interior means |*p*| ≥ *a*/2 or |*q*| ≥ *b*/2, so this is at least *a*² + *b*²/4 or
*a*²/4 + *b*². Since *b* ≤ *a* the second is smaller. It is attained with a long side centred on 0. ∎

Lean: `Theory.two_rectangles_in_disc`. For *a* = *b* = 1 it gives √5/2, and for *a* = 2, *b* = 1 it gives √2. Both values are listed in the Packing
Center as trivial. The theorem is here because it covers all side lengths at once.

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
a different argument, for example one that follows several pieces at once. We have not published an example here yet. A version of Theorem 1 for measures is also not formalised here.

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

## 5. Earlier work and what differs here

| Source | Relation |
|---|---|
| Friedman, *Packing Unit Squares in Squares* (DS7) | Survey of the problem for squares, including unavoidable points |
| Stromquist (2003) | 10 and 11 unit squares in a square |
| Nagamochi (2005) | Unavoidable points together with segments and rectangles; the centre argument for two squares |
| Karakuş (2026) | Counterexamples to a lemma of Nagamochi (2005). The published proof is incomplete; the bound itself is not disproved. |
| Bentz (2016) | Continuously varying sets of unavoidable points; 22 and 33 squares |
| Berthold, Kamp, Mexi, Pokutta, Polik (2026) | Global optimisation for packings, among them regular polygons in regular polygons |
| Lovász (1975) | Fractional packings and covers, the duality behind section 3 |
| [wand125/square-packing](https://github.com/wand125/square-packing) | Weighted points, exact certificates and Lean proofs for squares in several containers |
| [PolyPack](https://github.com/sinkomr/PolyPack) | Lean proofs for regular polygons in regular polygons |

Here the pieces are octagons, hexagons, pentagons, dominoes and L-trominoes, and every result is an exact minimum proved in Lean from a statement that can be read in one file. The case of Nagamochi's
lemma shows why this matters. Lower bounds of this kind rest on long case distinctions, and Karakuş (2026) reports a gap in one that was published in 2005.
Full references are in [`references.bib`](references.bib).

## 6. Limits and open questions

- The method treats few pieces. The certificates grow quickly with *n*.
- The other half of the duality in section 3 is not formalised here. It holds for finite families by linear programming duality. For the infinite
  set of all placements it needs care, because copies with room to spare do not form a compact set and the borderline case can fail.
- For 4, 5 and 6 octagons in a 2:1 rectangle the minimum is *s*ₙ = ((3*n* − 2) + (2*n* − 1)√2)/(*n* + 1). The pattern cannot continue for long. The octagons
  have total area 2*n*(1 + √2) and the rectangle has area 2*s*², so *s*² ≥ *n*(1 + √2), and *s*ₙ breaks this for every *n* ≥ 11. We have not
  settled *n* = 7, 8, 9, 10.
- Theorem 2 needs a symmetric container. We have no equally simple criterion for two pieces in a triangle, a pentagon or an L.
- No mathematician outside the project has reviewed this page.
