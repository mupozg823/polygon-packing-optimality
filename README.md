# Twenty-seven containers that cannot get any smaller

[Public build: all twenty-seven values and all twenty-seven general theorems passed, each with two independent kernels](https://github.com/mupozg823/polygon-packing-optimality/actions/runs/52029526109). [What has been checked so far](#state-of-the-work)

How small can a container be and still hold *n* equal polygons, turned as you like and without overlap? This repository answers twenty-seven such
questions exactly. Each answer is a theorem in Lean 4: the packing fits at size *s*, and at no smaller size does any packing fit.

**[Move a piece and try to miss the pins](https://mupozg823.github.io/polygon-packing-optimality/)** · [한국어](README.ko.md)

Author: 박재석. [Who did what](#who-did-what)

## Follow one result to its proof

Take four regular octagons in a rectangle twice as wide as high.

<img alt="Four octagons in the smallest 2:1 rectangle, with three white points at half height" src="docs/figures/octindom4.svg" width="360">

1. **The claim.** The least height *s* at which four regular octagons of side 1 fit in a rectangle of height *s* and width 2*s* is $\dfrac{10+7\sqrt2}{5}$ ≈ 3.979899.
   The octagons may be turned and flipped, and they may touch each other and the walls. They may not overlap.
2. **The picture.** It shows a packing at that height, so *s* is enough. The three white points are the reason nothing smaller works: every octagon in this rectangle with a little
   room to spare covers one of them, and four octagons would need four. [Try to miss them](https://mupozg823.github.io/polygon-packing-optimality/#octindom4), or read [how the proof works](#how-a-proof-works).
3. **The claim in Lean.** [`octindom4`](Optima.lean#L83) says `IsLeast {s : ℝ | Fits 4 octagon (dom s)} ((10+7*√2)/5)`. The same file spells out `Fits`, `octagon` and `dom`.
4. **The certificate.** [`Pack2/D_octindom4.lean`](Pack2/D_octindom4.lean) holds the packing, the three points and the list of cases for every angle and position. The program that checks the list is itself proved correct, in [`Pack2/K5.lean`](Pack2/K5.lean).
5. **Check it.** With [Lean's installer](https://lean-lang.org/install) in place, this checks the one certificate and prints the statement and the axioms it uses:

   ```sh
   git clone https://github.com/mupozg823/polygon-packing-optimality
   cd polygon-packing-optimality
   lake exe cache get              # Mathlib, already compiled
   lake build Pack2.D_octindom4    # the certificate and the checker
   printf 'import Pack2.D_octindom4\n#check @Packing.D_octindom4.main\n#print axioms Packing.D_octindom4.main\n' | lake env lean --stdin
   ```

The table below gives the same links for all twenty-seven. For another one, put the path of its certificate after `lake build`, with a dot for the slash and without `.lean`.

## Results

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/figures/gallery-dark.svg">
  <img alt="The twenty-seven smallest containers with their packings, drawn at one scale, and the weighted points used in the proofs" src="docs/figures/gallery-light.svg">
</picture>

Octagons, hexagons and pentagons are regular with side 1, a domino is 1 × 2, and an L-tromino is three unit squares. Mirror images are allowed as well. For these pieces that changes nothing, because each of them is its own mirror image. The white points in the pictures
are the ones the proofs use.

<!-- table -->
### In a 2:1 rectangle

*s* is the short side.

| Pieces | Smallest *s*, exactly | ≈ | Packing found by | Theorem and certificate in Lean |
|---|---|---|---|---|
| [3 octagons](https://erich-friedman.github.io/packing/octindom/) | $\dfrac{3+\sqrt2+(2+\sqrt2)\sqrt{2-\sqrt2}}{2}$ | 3.513670 | Aapo Lipponen, July 2026 | [`octindom3`](Optima.lean#L82), [certificate](Pack2/D_octindom3.lean) |
| [4 octagons](https://erich-friedman.github.io/packing/octindom/) | $\dfrac{10+7\sqrt2}{5}$ | 3.979899 | Aapo Lipponen, July 2026 | [`octindom4`](Optima.lean#L83), [certificate](Pack2/D_octindom4.lean) |
| [5 octagons](https://erich-friedman.github.io/packing/octindom/) | $\dfrac{13+9\sqrt2}{6}$ | 4.287987 | Jonathan Viquerat, May 2026 | [`octindom5`](Optima.lean#L84), [certificate](Pack2/D_octindom5.lean) |
| [6 octagons](https://erich-friedman.github.io/packing/octindom/) | $\dfrac{16+11\sqrt2}{7}$ | 4.508050 | Jonathan Viquerat, May 2026 | [`octindom6`](Optima.lean#L85), [certificate](Pack2/D_octindom6.lean) |
| [3 hexagons](https://erich-friedman.github.io/packing/hexindom/) | $6-2\sqrt3$ | 2.535898 | Jonathan Viquerat, April 2026 | [`hexindom3`](Optima.lean#L88), [certificate](Pack2/D_hexindom3.lean) |
| [4 hexagons](https://erich-friedman.github.io/packing/hexindom/) | $22-11\sqrt3$ | 2.947441 | Jonathan Viquerat, April 2026 | [`hexindom4`](Optima.lean#L89), [certificate](Pack2/D_hexindom4.lean) |
| [6 hexagons](https://erich-friedman.github.io/packing/hexindom/) | $\dfrac{315-42\sqrt3}{71}$ | 3.412026 | Jonathan Viquerat, April 2026 | [`hexindom6`](Optima.lean#L90), [certificate](Pack2/D_hexindom6.lean) |
| [4 pentagons](https://erich-friedman.github.io/packing/penindom/) | $\dfrac{(723+363\sqrt5)\sqrt{10-2\sqrt5}-1220-236\sqrt5}{796}$ | 2.337396 | Jonathan Viquerat, May 2026 | [`penindom4`](Optima.lean#L92), [certificate](Pack2/D_penindom4.lean) |
| [5 pentagons](https://erich-friedman.github.io/packing/penindom/) | $\dfrac{(54+32\sqrt5)\sqrt{10-2\sqrt5}-105-\sqrt5}{76}$ | 2.473151 | Jonathan Viquerat, May 2026 | [`penindom5`](Optima.lean#L93), [certificate](Pack2/D_penindom5.lean) |

### In an L made of three squares

*s* is the side of one square.

| Pieces | Smallest *s*, exactly | ≈ | Packing found by | Theorem and certificate in Lean |
|---|---|---|---|---|
| [4 octagons](https://erich-friedman.github.io/packing/octinL/) | $\dfrac{6+5\sqrt2}{4}$ | 3.267767 | Jonathan Viquerat, June 2026 | [`octinl4`](Optima.lean#L78), [certificate](PackAudit/C_octinl4.lean) |
| [5 octagons](https://erich-friedman.github.io/packing/octinL/) | $\dfrac{5+4\sqrt2}{3}$ | 3.552285 | Jonathan Viquerat, June 2026 | [`octinl5`](Optima.lean#L79), [certificate](PackAudit/C_octinl5.lean) |
| [6 octagons](https://erich-friedman.github.io/packing/octinL/) | $2+\dfrac{4\sqrt2}{3}$ | 3.885618 | Jonathan Viquerat, June 2026 | [`octinl6`](Optima.lean#L80), [certificate](PackAudit/C_octinl6.lean) |
| [7 octagons](https://erich-friedman.github.io/packing/octinL/) | $2+\dfrac{3\sqrt2}{2}$ | 4.121320 | Jonathan Viquerat, June 2026 | [`octinl7`](Optima.lean#L81), [certificate](PackAudit/C_octinl7.lean) |
| [5 hexagons](https://erich-friedman.github.io/packing/hexinL/) | $\dfrac{3\sqrt3}{2}$ | 2.598076 | Jonathan Viquerat, June 2026 | [`hexinl5`](Optima.lean#L91), [certificate](PackAudit/C_hexinl5.lean) |

### In a square

*s* is the side.

| Pieces | Smallest *s*, exactly | ≈ | Packing found by | Theorem and certificate in Lean |
|---|---|---|---|---|
| [3 hexagons](https://erich-friedman.github.io/packing/hexinsqu/) | $\dfrac{54-9\sqrt3}{11}$ | 3.491958 | Maurizio Morandi, March 2026 | [`hexinsqu3`](Optima.lean#L97), [certificate](Pack2/D_hexinsqu3.lean) |
| [4 hexagons](https://erich-friedman.github.io/packing/hexinsqu/) | $\dfrac{7\sqrt2-\sqrt6}{2}$ | 3.725003 | Maurizio Morandi, March 2026 | [`hexinsqu4`](Optima.lean#L98), [certificate](Pack2/D_hexinsqu4.lean) |
| [5 hexagons](https://erich-friedman.github.io/packing/hexinsqu/) | $\dfrac{21-7\sqrt3}{2}$ | 4.437822 | Maurizio Morandi, March 2026 | [`hexinsqu5`](Optima.lean#L99), [certificate](Pack2/D_hexinsqu5.lean) |
| [3 L-trominoes](https://erich-friedman.github.io/packing/linsqu/) | $\dfrac{3+3\sqrt2}{2}$ | 3.621320 | Serhiy Grabarchuk, July 2005 | [`linsqu3`](Optima.lean#L96), [certificate](Pack2/D_linsqu3.lean) |

### In a regular hexagon or octagon

*s* is the side of the container.

| Pieces | Container | Smallest *s*, exactly | ≈ | Packing found by | Theorem and certificate in Lean |
|---|---|---|---|---|---|
| [5 hexagons](https://erich-friedman.github.io/packing/hexinhex/) | regular hexagon | $\dfrac{8}{3}$ | 2.666667 | Erich Friedman, March 2015 | [`hexinhex5`](Optima.lean#L100), [certificate](Pack2/D_hexinhex5.lean) |
| [4 octagons](https://erich-friedman.github.io/packing/octinhex/) | regular hexagon | $\dfrac{33+24\sqrt2-16\sqrt3-12\sqrt6}{3}$ | 3.278145 | Mohamed Metwalli, June 2026 | [`octinhex4`](Optima.lean#L102), [certificate](Pack2/D_octinhex4.lean) |
| [4 hexagons](https://erich-friedman.github.io/packing/hexinoct/) | regular octagon | $\dfrac{(22-\sqrt2-8\sqrt3+\sqrt6)\sqrt{2-\sqrt2}}{4}$ | 1.756301 | Jonathan Viquerat, May 2026 | [`hexinoct4`](Optima.lean#L101), [certificate](Pack2/D_hexinoct4.lean) |
| [3 octagons](https://erich-friedman.github.io/packing/octinoct/) | regular octagon | $5-2\sqrt2$ | 2.171573 | Ignacio Vallejo, March 2026 | [`octinoct3`](Optima.lean#L87), [certificate](Pack2/D_octinoct3.lean) |

### In triangles

*s* is the side; for the right triangle, one of the two equal sides.

| Pieces | Container | Smallest *s*, exactly | ≈ | Packing found by | Theorem and certificate in Lean |
|---|---|---|---|---|---|
| [4 octagons](https://erich-friedman.github.io/packing/octintri/) | equilateral triangle | $\dfrac{11\sqrt3+7\sqrt6-3\sqrt2-6}{3}$ | 8.652115 | Jonathan Viquerat, May 2026 | [`octintri4`](Optima.lean#L103), [certificate](Pack2/D_octintri4.lean) |
| [5 octagons](https://erich-friedman.github.io/packing/octintan/) | right isosceles triangle | $\dfrac{9+6\sqrt2}{2}$ | 8.742641 | Jonathan Viquerat, May 2026 | [`octintan5`](Optima.lean#L86), [certificate](Pack2/D_octintan5.lean) |
| [4 pentagons](https://erich-friedman.github.io/packing/penintan/) | right isosceles triangle | $\dfrac{3\sqrt5-11+(3+3\sqrt5)\sqrt{10-2\sqrt5}}{4}$ | 4.633390 | Jonathan Viquerat, May 2026 | [`penintan4`](Optima.lean#L104), [certificate](Pack2/D_penintan4.lean) |
| [4 dominoes](https://erich-friedman.github.io/packing/domintan/) | right isosceles triangle | $2+2\sqrt2$ | 4.828427 | Erich Friedman, May 2026. Same value listed earlier for [8 unit squares](https://erich-friedman.github.io/packing/squintan/): Erich Friedman, March 2005 | [`domintan4`](Optima.lean#L94), [certificate](PackAudit/C_domintan4.lean) |
| [5 dominoes](https://erich-friedman.github.io/packing/domintri/) | equilateral triangle | $2+2\sqrt3$ | 5.464102 | Jonathan Viquerat, April 2026. Same value listed earlier for [10 unit squares](https://erich-friedman.github.io/packing/squintri/): Erich Friedman, 1997 | [`domintri5`](Optima.lean#L95), [certificate](Pack2/D_domintri5.lean) |
<!-- /table -->

The packings were found by the people named and are listed at [Erich Friedman's Packing Center](https://erich-friedman.github.io/packing/). What this
repository adds is the proof that they are optimal. The same table is in [`data/theorems.csv`](data/theorems.csv).

## General theorems

[`Theory.lean`](Theory.lean) proves statements about whole classes of pieces and containers. [`THEORY.md`](THEORY.md) explains them, with short proofs in words.

- **Two pieces.** Two copies of a convex piece fit in a container with a centre of symmetry exactly when one copy fits without having that centre in its
  interior. This holds in every dimension, with mirror images counted as copies.
  Lean: [`two_pieces`](Theory.lean#L28).
- **Two rectangles in a disc.** For all 0 < *b* ≤ *a*, the smallest disc that holds two *a* × *b* rectangles has radius √((*a*/2)² + *b*²).
  Lean: [`two_rectangles_in_disc`](Theory.lean#L141).
- **Octagons in a rectangle, any number of them.** For heights *H* from 11/3 to (5 + 3√2)/2, the least width that holds *n* ≥ 1 regular octagons is
  (*n* − 1)(3 + 2√2 − *H*) + 1 + √2. The packing is a zigzag. The proof uses no certificate, and it gives 4, 5 and 6 octagons in a 2:1 rectangle a second time.
  Lean: [`octagons_in_rectangle`](Theory.lean#L246), [`octagons_in_domino`](Theory.lean#L254).
- **Hexagons in a rectangle, any number of them.** Here there are two zigzags. For heights from 5√3 − 6 to 7√3/4 and *n* ≥ 2 the least width is
  (*n* − 1)(3 − *H*/√3) + 2. For heights from (12 − 3√3)/2 up to, but not including, 2√3 and *n* ≥ 1 it is √3((*n* − 1)(4 − *H*) + 1). They give 4 and 6 hexagons in a 2:1 rectangle a second time.
  Lean: [`hexagons_in_rectangle`](Theory.lean#L262), [`hexagons_in_higher_rectangle`](Theory.lean#L267), [`hexagons_in_domino`](Theory.lean#L271).
- **Two hexagons.** For *n* = 2 the two formulas are 5 − *H*/√3 and √3(5 − *H*), and we know every height at which they are right. The first one gives the least width exactly for 5√3 − 6 ≤ *H* ≤ 7√3/4 and at the two single heights √3 and 5√3 − 3.
  The second one does so exactly for 13/4 ≤ *H* < 2√3, a longer range than above, and at the single height 4. No larger interval will do. [See it on the web page](https://mupozg823.github.io/polygon-packing-optimality/#pairs).
  Lean: [`two_flat_hexagons`](Theory.lean#L306), [`two_hexagons_on_corner`](Theory.lean#L311), [`two_hexagon_intervals`](Theory.lean#L314), [`two_hexagons_outside`](Theory.lean#L320).
- **Three or more hexagons.** For *n* ≥ 3 the first of these formulas holds from the height 5√3 − 6 up to 15√3/8. Above that, up to 13/4, a zigzag whose first and last hexagon are turned a little is the narrowest packing.
  This settles 5 hexagons in a 2:1 rectangle: the least height is the least value of an explicit function of the angle, and it lies between 3.2487102 and 3.2487103. Yanis Gomes found this packing (October 2026).
  Lean: [`flat_hexagons_end`](Theory.lean#L293), [`hexagons_with_turned_ends`](Theory.lean#L289), [`five_hexagons_in_domino`](Theory.lean#L301).
- **Pentagons in a rectangle, any number of them.** Let φ be the golden ratio. For heights from √5φ²/(1 + tan 54°) ≈ 2.463 to φ³ sin 36° ≈ 2.490 and *n* ≥ 2 the least width is (*n* − 1)(φ³ − *H* tan 54°) + φ.
  For *n* ≥ 3 this holds from the height 2.26 up to φ³ sin 36°. It gives 4 and 5 pentagons in a 2:1 rectangle a second time.
  Lean: [`pentagons_in_rectangle`](Theory.lean#L327), [`three_pentagons_in_rectangle`](Theory.lean#L331), [`pentagons_in_domino`](Theory.lean#L335).
- **Two pentagons.** The smallest regular hexagon that holds two regular pentagons of side 1 has side √(5 + 2√5)/2 ≈ 1.538842. The smallest regular octagon has side √(2 − √2)·√(5 + 2√5)/2 ≈ 1.177778.
  Both follow from a bound by the least width of the piece. Lean: [`two_pieces_strip`](Theory.lean#L372), [`two_pentagons_in_hexagon`](Theory.lean#L377), [`two_pentagons_in_octagon`](Theory.lean#L387).
- **When weighted points cannot work.** Suppose *m* copies of the piece have room to spare in the container and no point lies in more than *k* ≥ 1 of
  them. If *m* ≥ *nk*, no points and weights can have both properties used below: a total less than *n*, and weight at least 1 under every copy with room to spare. Proofs that use more than these two facts are not excluded.
  Lean: [`no_weight_proof`](Theory.lean#L104).

In Lean the rows of any length hold *n* + 1, *n* + 2 or *n* + 3 pieces, so that *n* can be any natural number. For some rows [`chain_exact`](Theory.lean#L235) gives a sufficient condition for any convex piece. The condition does not depend on the number of pieces, so it can only hold at heights where the formula is right for two pieces as well.
At the height 3.2 the first formula for hexagons is right for three of them but not for two. The longer ranges for three or more hexagons and pentagons use bounds on neighbouring pairs instead.

We do not claim that these are new. Others stated the equivalence for two pieces in November 2026, and two unit squares in a disc already had a Lean proof.
[`THEORY.md`](THEORY.md) names the sources.

### What is proved and what is not

| | |
|---|---|
| **Proved in Lean** | The twenty-seven smallest sizes in the table, and the twenty-seven statements in `Theory.lean`. The formulas for any number of pieces are proved only for the heights given with them. |
| **Computed, not proved** | The rows for decagons and dodecagons, and those for hexagons and octagons, in [the last table of section 5](THEORY.md#5-one-row-of-points-an-exact-value-for-every-number-of-pieces) of `THEORY.md`. (The row for squares agrees with a Lean theorem by others, named there.) The searches with octagons at height 3.657 and with pentagons below height 2.26 there. That two pieces fit in the general family of [section 2](THEORY.md#2-two-pieces), apart from the two pentagon cases above. On the web page, the curve over all angles, the coloured maps and the lightest places found. |
| **Proved in words, checked by a Python program** | The smallest square around [five pentagons](#five-pentagons-in-a-square). |
| **Rounded** | Every decimal after ≈. The theorems are about the exact expressions. |
| **No proof here** | 7 or more octagons in a 2:1 rectangle. The heights outside the ranges above, apart from the rows of the table. |
| **Found by others** | The packings, and so the sizes in the table. Our part is the proof that no smaller size works. |

## Five pentagons in a square

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/figures/five-pentagons-dark.svg">
  <img alt="Three pictures: the packing of five pentagons, the cells for their centres, and the four regions that rule out every place for the middle centre" src="docs/figures/five-pentagons-light.svg">
</picture>

The third picture enlarges the yellow cell for a square 1% smaller than the least one, at one turn of the middle pentagon. Each of the four regions holds the middle centres that one corner rules out, and together they cover the cell. The proof treats all turns.

The smallest square that holds five regular pentagons of side 1 has side

$$S=\frac{29+15\sqrt5}{4}-(6+3\sqrt5)\cos18^\circ\approx3.549034755.$$

**This proof is not in Lean** and was not given to `nanoda`. It is an argument in words, with a Python program that checks its finite cases in exact arithmetic. It is not one of the twenty-seven values in the table.

- **Known before:** that five pentagons fit. Jonathan Viquerat's packing of April 2026 is number 5 on [Friedman's page](https://erich-friedman.github.io/packing/peninsqu/), with the side 3.54903+. The answer shown at [MinMax Arena, P86, *n* = 5](https://minmaxarena.com/en/problems/pentagons-in-square/p86-n5-v1), read on 27 December 2026, has coordinates with square roots that reach *S* exactly. We do not know who wrote those expressions or when they first appeared. Our drawing agrees with the picture on Friedman's page, but that page gives no coordinates to compare.
- **Added here:** no smaller square works, for all positions and for all five turns chosen independently.
- **Not claimed:** that this is the earliest proof. We have not found an earlier one in the places we searched by 27 December 2026. [Berthold and others](https://arxiv.org/abs/2605.04850) report that solvers in floating-point arithmetic settled some small cases, and do not say which.

[Read the proof](PENTAGONS.md) ([Korean](five-pentagons/proof.md)) or [try it on the web page](https://mupozg823.github.io/polygon-packing-optimality/#five). To repeat the check you need Python 3.10 or later and nothing else. It takes a few seconds:

```sh
cd five-pentagons
sha256sum -c SHA256SUMS      # on macOS: shasum -a 256 -c SHA256SUMS
python3 -IBS verify.py       # the last line must begin with PASS
```

## Paper

*Exact smallest containers for two to six congruent pieces*, by 박재석: [English PDF](paper/packing-optimality-en.pdf), [Korean PDF](paper/packing-optimality-ko.pdf).

- It is a draft of 26 December 2026 and has not been refereed.
- Its tables also contain problems without a Lean proof. The evidence column of each table says what each value rests on.
- The repository has grown since then. For what is public now, this README is the current text, not the paper. [More about the draft](paper/README.md)

## How a proof works

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/figures/steps-dark.svg">
  <img alt="The argument in three pictures, for 4 octagons in a 2:1 rectangle" src="docs/figures/steps-light.svg">
</picture>

The first picture is an assumption, so it has to show pieces that overlap. [On the web page](https://mupozg823.github.io/polygon-packing-optimality/#why) you can step through it for every problem and try to fit all the pieces yourself.

The white points in the pictures carry weights. For twenty-three of the twenty-seven problems two facts about them are enough. The other four need one more step, described below.
The two facts are:

1. Every copy of the piece that lies inside the container of size *s* with a little room to spare, at any position and angle, covers points of total
   weight at least 1. (Room to spare: the copy could be enlarged slightly about its centre and still be inside. A copy that touches a wall has none.)
2. All the points together weigh less than *n*.

Suppose *n* pieces fitted in a smaller container. Enlarge the whole picture until the container has size *s*. Every piece is now slightly too large, and
around its own centre it contains a copy of the right size. That copy has room to spare, so it covers weight at least 1, and all of it lies strictly
inside the enlarged piece. The enlarged pieces do not overlap, so together they hold weight at least *n*. This contradicts the second fact.

The step from an enlarged piece to a smaller copy strictly inside it holds for every convex piece, as long as the centre of the enlargement is an interior point of the piece. The L-tromino is not convex. It has the
property the step needs: shrunk about the centre of its corner square, it lies in its own interior. [`Pack2/KL.lean`](Pack2/KL.lean) proves that case separately.

Six of the proofs are a plain pigeonhole argument: *n* − 1 points, and every piece covers one of them. These are 4, 5 and 6 octagons and 4 and 6
hexagons in a 2:1 rectangle, and 4 octagons in the L. (Their certificates still carry whole-number weights, but each single point is heavy enough.)

Four proofs need a further step: [4 hexagons in a square](Pack2/D_hexinsqu4.lean), [4 hexagons in an octagon](Pack2/D_hexinoct4.lean),
[4 octagons in a hexagon](Pack2/D_octinhex4.lean) and [4 octagons in an equilateral triangle](Pack2/D_octintri4.lean). We found no weights that settle these by the two facts alone. There a piece with room to spare may cover less than 1, but only
if its centre and angle lie in one of a few small zones, and even then it covers at least some *w* < 1. The points together weigh less than 1 + 3*w*. If one of the
four pieces were outside the zones, the four would cover at least 1 + 3*w*, so all four are in zones. For every way to choose the zones, Lean then splits them into smaller boxes until in each box
two pieces must overlap or a piece must leave the container. [The web page](https://mupozg823.github.io/polygon-packing-optimality/#hexinoct4) draws the zones.

The first fact is about infinitely many placements. A certificate divides the angles into arcs and, for each arc, covers all positions by regions in
which a known set of points is hit. The checker for these certificates is written in Lean and proved correct, and Lean's kernel runs it with exact
arithmetic. Depending on the problem, the numbers lie in ℚ(√2), ℚ(√3), ℚ(√2, √3), ℚ(√2, √(2−√2)), ℚ(√2, √3, √(2−√2)), ℚ(√5, √(10−2√5)) or ℚ(√2, √5, √(10−2√5)).

## Check it yourself

You need [Lean's installer](https://lean-lang.org/install) and about 11 GB of disk. The second kernel, `nanoda`, comes with the Lean version named in
[`lean-toolchain`](lean-toolchain), so there is nothing else to install for it.

```sh
git clone https://github.com/mupozg823/polygon-packing-optimality
cd polygon-packing-optimality
lake exe cache get
lake build                          # the table and the general theorems, about 15 hours on one of GitHub's machines
tools/second_kernel.sh octindom4    # one theorem again, with a separate kernel
python3 tools/check_numbers.py      # elementary numerical test (needs numpy)
```

The pictures and the numbers on the web page are read from the Lean files. This makes them again:

```sh
python3 tools/angles.py && python3 tools/figures.py && python3 tools/pages.py
```

The proofs differ a lot in size. On GitHub's machines fifteen of the twenty-seven take Lean less than two minutes each, once Mathlib is there. The largest, `penintan4`, has
417 files and takes about four and a half hours in Lean and two and a half in `nanoda`; `octinoct3` takes about three hours in Lean and `octinhex4` about two and a half. [`data/costs.csv`](data/costs.csv) lists files, size and time for all twenty-seven, read from [public run 51856146953](https://github.com/mupozg823/polygon-packing-optimality/actions/runs/51856146953). Compiling the
certificates needs up to 7 GB of memory for one process.

## What you have to trust

- **The statements.** For the table, [`Optima.lean`](Optima.lean) is the one file to read. It spells out every definition and all twenty-seven smallest sizes. The twenty-seven general theorems are in [`Theory.lean`](Theory.lean).
- **A proof checker.** Lean's kernel, and the axioms `propext`, `Classical.choice` and `Quot.sound`. The build fails if a proof uses any other axiom.
  There is no `sorry` and no `native_decide`. The public build also gives every theorem, with the definitions, to `nanoda`, a checker written in Rust that shares no code
  with Lean's kernel.

You need not trust the certificates or the programs that found them.

## State of the work

<!-- state -->
| Check | State on 27 December 2026 |
|---|---|
| Lean build | All twenty-seven values in the table and all twenty-seven general theorems in `Theory.lean` pass on the machine where they were written and on GitHub's machines, in [public run 52029526109](https://github.com/mupozg823/polygon-packing-optimality/actions/runs/52029526109) (commit `aceef88`, 75/75 jobs passed; no Lean files changed after `aceef88`). |
| Second kernel | `nanoda` accepts all twenty-seven values in `Optima.lean` and all twenty-seven general theorems in `Theory.lean` in the same [public run 52029526109](https://github.com/mupozg823/polygon-packing-optimality/actions/runs/52029526109). |
| General theorems | Both kernels checked all twenty-seven declarations in `Theory.lean` in [public run 52029526109](https://github.com/mupozg823/polygon-packing-optimality/actions/runs/52029526109) (commit `aceef88`), including the earlier fourteen and the thirteen added later: `hexagons_with_turned_ends`, `flat_hexagons_end`, `five_hexagons_in_domino`, `pentagons_in_rectangle`, `three_pentagons_in_rectangle`, `pentagons_in_domino`, `two_pieces_strip`, `two_pentagons_in_hexagon`, `two_pentagons_in_octagon`, `two_flat_hexagons`, `two_hexagons_on_corner`, `two_hexagon_intervals`, `two_hexagons_outside`, with only the three standard axioms. |
| Numerical test | Packings, side lengths and random placements agree with the statements for all twenty-seven. This is evidence about the statements, not a proof. |
| Cross-check by other AI models | On 27 December 2026 two models (GPT and Gemini) compared the statements, the picture data and the text, each without seeing the other's work. They found no fault in the statements or the data. They found mistakes in the explanations, which are corrected. This is not a proof and not an outside review. |
| Five pentagons in a square | The Python program finishes with `PASS` on a local machine (27 December 2026) and runs [in public](https://github.com/mupozg823/polygon-packing-optimality/actions/workflows/five-pentagons.yml) at every change. An AI agent that did not write the proof worked through its steps again and found no gap. Neither Lean nor `nanoda` has checked it. |
| Review by a mathematician outside the project | Not done. |
<!-- /state -->

To repeat a local check, run `lake build Theory` and then `tools/second_kernel.sh Theory.flat_hexagons_end`, or any other names from `Theory.lean` with `Theory.` in front.

As of 26 December 2026 we have not found an earlier proof of any of these twenty-seven minimum sizes, with one caution below. We searched the Packing Center, GitHub, arXiv, Zenodo,
Crossref, part of zbMATH, Stack Exchange and MinMax Arena. We did not search MathSciNet, printed books, puzzle magazines or the Lean Zulip. If you know of an earlier proof, please open an issue and we will credit it.

The caution: [Berthold, Kamp, Mexi, Pokutta and Pólik](https://arxiv.org/abs/2605.04850) (2026) report that global solvers in floating-point arithmetic proved optimality for one and two pieces and
for several cases with at most five, where pieces and containers are regular polygons with three to seven sides. They do not say which cases. `hexinsqu3`, `hexinsqu4`, `hexinsqu5` and
`hexinhex5` may be among them. The proofs here are exact and checked by Lean.

One listed decimal differs from ours: the Packing Center gives 4.63338+ for `penintan4`, and the exact minimum is about 4.6333900809. The difference can be as small as 0.0000001. We do not know its cause.

## Earlier work

- **The problems and packings:** Erich Friedman's Packing Center and the finders in the table.
- **Points that no piece can avoid:** an established method for squares, not ours. See Friedman's survey *Packing Unit Squares in Squares* (Electronic
  Journal of Combinatorics, DS7) and the papers it cites, among them Stromquist (2003) and Nagamochi (2005).
- **Weights:** Nagamochi (2005) gave scores to points, segments and area. In August 2026 [Burns](https://sam-burns.com/posts/proposing-better-lower-bound-for-n17-square-packing/)
  used weighted points for 17 squares, and [Massaccesi](https://gus-massa.blogspot.com/2026/08/linear-programing-for-square-packing.html) found weights by
  linear programming. [Esummins/packing](https://github.com/Esummins/packing), [evand/square-packing](https://github.com/evand/square-packing) and
  [jlevy/squares](https://github.com/jlevy/squares) use weighted points for 11 or 12 squares.
- **Lean proofs for related problems:** [wand125/square-packing](https://github.com/wand125/square-packing) for squares in several
  containers, [chelokot/square-packing-archive](https://github.com/chelokot/square-packing-archive) for squares in squares, and
  [PolyPack](https://github.com/sinkomr/PolyPack), which proves among others 2 and 5 octagons in a square.

## Files

| Path | Contents |
|---|---|
| `Optima.lean` | Definitions, the twenty-seven statements, axiom check |
| `five-pentagons/`, [`PENTAGONS.md`](PENTAGONS.md) | Five pentagons in a square: the proof in words, the Python program that checks it, and checksums. Not in Lean. |
| `Theory.lean`, `Rows.lean`, `Rows/`, `THEORY.md` | General theorems, and the method in words |
| `references.bib` | Earlier work, with identifiers |
| `Pack2/`, `PackAudit/` | The checker, its proof of correctness, and the certificates (`D_*`, `C_*`). Comments are in Korean. |
| `tools/` | Second kernel, numerical test, and the scripts that draw the pictures from the Lean files |
| `docs/` | The web page |
| [`paper/`](paper/README.md) | The draft paper in English and Korean (PDF) |

More results will be added to the table as they reach the same standard: a Lean theorem with the exact value.

## Who did what

- **박재석**, the author, chose the problems, set the direction of the research and the standard of checking, and directed the work.
- **AI agents (Claude)** wrote the search programs, the Lean code and the text under that direction.
- **Two other models (GPT and Gemini)** were asked to find faults in the claims.
- **The packings** were found by the people named in the table and are listed at [Erich Friedman's Packing Center](https://erich-friedman.github.io/packing/). They are not ours.

Licence: [Apache 2.0](LICENSE) for the code. It does not cover the two PDFs in `paper/`. To cite, see [`CITATION.cff`](CITATION.cff).
