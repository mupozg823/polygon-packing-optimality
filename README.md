# Twenty-seven containers that cannot get any smaller

[Public build: all twenty-seven values and fourteen general theorems passed, each with two independent kernels](https://github.com/mupozg823/polygon-packing-optimality/actions/runs/51892296313). [What has been checked so far](#state-of-the-work)

How small can a container be and still hold *n* equal polygons, turned as you like and without overlap? This repository answers twenty-seven such
questions exactly. Each answer is a theorem in Lean 4: the packing fits at size *s*, and at no smaller size does any packing fit.

**[Move a piece and try to miss the pins](https://mupozg823.github.io/polygon-packing-optimality/)** · [한국어](README.ko.md)

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/figures/gallery-dark.svg">
  <img alt="The twenty-seven smallest containers with their packings, drawn at one scale, and the weighted points used in the proofs" src="docs/figures/gallery-light.svg">
</picture>

## Results

Octagons, hexagons and pentagons are regular with side 1, a domino is 1 × 2, and an L-tromino is three unit squares. Mirror images are allowed as well. For these pieces that changes nothing, because each of them is its own mirror image. The white points in the pictures
are the ones the proofs use.

<!-- table -->
### In a 2:1 rectangle

*s* is the short side.

| Pieces | Smallest *s*, exactly | ≈ | Packing found by | Proof |
|---|---|---|---|---|
| [3 octagons](https://erich-friedman.github.io/packing/octindom/) | $\dfrac{3+\sqrt2+(2+\sqrt2)\sqrt{2-\sqrt2}}{2}$ | 3.513670 | Aapo Lipponen, July 2026 | [`octindom3`](Pack2/D_octindom3.lean) |
| [4 octagons](https://erich-friedman.github.io/packing/octindom/) | $\dfrac{10+7\sqrt2}{5}$ | 3.979899 | Aapo Lipponen, July 2026 | [`octindom4`](Pack2/D_octindom4.lean) |
| [5 octagons](https://erich-friedman.github.io/packing/octindom/) | $\dfrac{13+9\sqrt2}{6}$ | 4.287987 | Jonathan Viquerat, May 2026 | [`octindom5`](Pack2/D_octindom5.lean) |
| [6 octagons](https://erich-friedman.github.io/packing/octindom/) | $\dfrac{16+11\sqrt2}{7}$ | 4.508050 | Jonathan Viquerat, May 2026 | [`octindom6`](Pack2/D_octindom6.lean) |
| [3 hexagons](https://erich-friedman.github.io/packing/hexindom/) | $6-2\sqrt3$ | 2.535898 | Jonathan Viquerat, April 2026 | [`hexindom3`](Pack2/D_hexindom3.lean) |
| [4 hexagons](https://erich-friedman.github.io/packing/hexindom/) | $22-11\sqrt3$ | 2.947441 | Jonathan Viquerat, April 2026 | [`hexindom4`](Pack2/D_hexindom4.lean) |
| [6 hexagons](https://erich-friedman.github.io/packing/hexindom/) | $\dfrac{315-42\sqrt3}{71}$ | 3.412026 | Jonathan Viquerat, April 2026 | [`hexindom6`](Pack2/D_hexindom6.lean) |
| [4 pentagons](https://erich-friedman.github.io/packing/penindom/) | $\dfrac{(723+363\sqrt5)\sqrt{10-2\sqrt5}-1220-236\sqrt5}{796}$ | 2.337396 | Jonathan Viquerat, May 2026 | [`penindom4`](Pack2/D_penindom4.lean) |
| [5 pentagons](https://erich-friedman.github.io/packing/penindom/) | $\dfrac{(54+32\sqrt5)\sqrt{10-2\sqrt5}-105-\sqrt5}{76}$ | 2.473151 | Jonathan Viquerat, May 2026 | [`penindom5`](Pack2/D_penindom5.lean) |

### In an L made of three squares

*s* is the side of one square.

| Pieces | Smallest *s*, exactly | ≈ | Packing found by | Proof |
|---|---|---|---|---|
| [4 octagons](https://erich-friedman.github.io/packing/octinL/) | $\dfrac{6+5\sqrt2}{4}$ | 3.267767 | Jonathan Viquerat, June 2026 | [`octinl4`](PackAudit/C_octinl4.lean) |
| [5 octagons](https://erich-friedman.github.io/packing/octinL/) | $\dfrac{5+4\sqrt2}{3}$ | 3.552285 | Jonathan Viquerat, June 2026 | [`octinl5`](PackAudit/C_octinl5.lean) |
| [6 octagons](https://erich-friedman.github.io/packing/octinL/) | $2+\dfrac{4\sqrt2}{3}$ | 3.885618 | Jonathan Viquerat, June 2026 | [`octinl6`](PackAudit/C_octinl6.lean) |
| [7 octagons](https://erich-friedman.github.io/packing/octinL/) | $2+\dfrac{3\sqrt2}{2}$ | 4.121320 | Jonathan Viquerat, June 2026 | [`octinl7`](PackAudit/C_octinl7.lean) |
| [5 hexagons](https://erich-friedman.github.io/packing/hexinL/) | $\dfrac{3\sqrt3}{2}$ | 2.598076 | Jonathan Viquerat, June 2026 | [`hexinl5`](PackAudit/C_hexinl5.lean) |

### In a square

*s* is the side.

| Pieces | Smallest *s*, exactly | ≈ | Packing found by | Proof |
|---|---|---|---|---|
| [3 hexagons](https://erich-friedman.github.io/packing/hexinsqu/) | $\dfrac{54-9\sqrt3}{11}$ | 3.491958 | Maurizio Morandi, March 2026 | [`hexinsqu3`](Pack2/D_hexinsqu3.lean) |
| [4 hexagons](https://erich-friedman.github.io/packing/hexinsqu/) | $\dfrac{7\sqrt2-\sqrt6}{2}$ | 3.725003 | Maurizio Morandi, March 2026 | [`hexinsqu4`](Pack2/D_hexinsqu4.lean) |
| [5 hexagons](https://erich-friedman.github.io/packing/hexinsqu/) | $\dfrac{21-7\sqrt3}{2}$ | 4.437822 | Maurizio Morandi, March 2026 | [`hexinsqu5`](Pack2/D_hexinsqu5.lean) |
| [3 L-trominoes](https://erich-friedman.github.io/packing/linsqu/) | $\dfrac{3+3\sqrt2}{2}$ | 3.621320 | Serhiy Grabarchuk, July 2005 | [`linsqu3`](Pack2/D_linsqu3.lean) |

### In a regular hexagon or octagon

*s* is the side of the container.

| Pieces | Container | Smallest *s*, exactly | ≈ | Packing found by | Proof |
|---|---|---|---|---|---|
| [5 hexagons](https://erich-friedman.github.io/packing/hexinhex/) | regular hexagon | $\dfrac{8}{3}$ | 2.666667 | Erich Friedman, March 2015 | [`hexinhex5`](Pack2/D_hexinhex5.lean) |
| [4 octagons](https://erich-friedman.github.io/packing/octinhex/) | regular hexagon | $\dfrac{33+24\sqrt2-16\sqrt3-12\sqrt6}{3}$ | 3.278145 | Mohamed Metwalli, June 2026 | [`octinhex4`](Pack2/D_octinhex4.lean) |
| [4 hexagons](https://erich-friedman.github.io/packing/hexinoct/) | regular octagon | $\dfrac{(22-\sqrt2-8\sqrt3+\sqrt6)\sqrt{2-\sqrt2}}{4}$ | 1.756301 | Jonathan Viquerat, May 2026 | [`hexinoct4`](Pack2/D_hexinoct4.lean) |
| [3 octagons](https://erich-friedman.github.io/packing/octinoct/) | regular octagon | $5-2\sqrt2$ | 2.171573 | Ignacio Vallejo, March 2026 | [`octinoct3`](Pack2/D_octinoct3.lean) |

### In triangles

*s* is the side; for the right triangle, one of the two equal sides.

| Pieces | Container | Smallest *s*, exactly | ≈ | Packing found by | Proof |
|---|---|---|---|---|---|
| [4 octagons](https://erich-friedman.github.io/packing/octintri/) | equilateral triangle | $\dfrac{11\sqrt3+7\sqrt6-3\sqrt2-6}{3}$ | 8.652115 | Jonathan Viquerat, May 2026 | [`octintri4`](Pack2/D_octintri4.lean) |
| [5 octagons](https://erich-friedman.github.io/packing/octintan/) | right isosceles triangle | $\dfrac{9+6\sqrt2}{2}$ | 8.742641 | Jonathan Viquerat, May 2026 | [`octintan5`](Pack2/D_octintan5.lean) |
| [4 pentagons](https://erich-friedman.github.io/packing/penintan/) | right isosceles triangle | $\dfrac{3\sqrt5-11+(3+3\sqrt5)\sqrt{10-2\sqrt5}}{4}$ | 4.633390 | Jonathan Viquerat, May 2026 | [`penintan4`](Pack2/D_penintan4.lean) |
| [4 dominoes](https://erich-friedman.github.io/packing/domintan/) | right isosceles triangle | $2+2\sqrt2$ | 4.828427 | Erich Friedman, May 2026. Same value listed earlier for [8 unit squares](https://erich-friedman.github.io/packing/squintan/): Erich Friedman, March 2005 | [`domintan4`](PackAudit/C_domintan4.lean) |
| [5 dominoes](https://erich-friedman.github.io/packing/domintri/) | equilateral triangle | $2+2\sqrt3$ | 5.464102 | Jonathan Viquerat, April 2026. Same value listed earlier for [10 unit squares](https://erich-friedman.github.io/packing/squintri/): Erich Friedman, 1997 | [`domintri5`](Pack2/D_domintri5.lean) |
<!-- /table -->

The packings were found by the people named and are listed at [Erich Friedman's Packing Center](https://erich-friedman.github.io/packing/). What this
repository adds is the proof that they are optimal. The same table is in [`data/theorems.csv`](data/theorems.csv).

## General theorems

[`Theory.lean`](Theory.lean) proves statements about whole classes of pieces and containers. [`THEORY.md`](THEORY.md) explains them, with short proofs in words.

- **Two pieces.** Two copies of a convex piece fit in a container with a centre of symmetry exactly when one copy fits without having that centre in its
  interior. This holds in every dimension, with mirror images counted as copies.
- **Two rectangles in a disc.** For all 0 < *b* ≤ *a*, the smallest disc that holds two *a* × *b* rectangles has radius √((*a*/2)² + *b*²).
- **Octagons in a rectangle, any number of them.** For heights *H* from 11/3 to (5 + 3√2)/2, the least width that holds *n* ≥ 1 regular octagons is
  (*n* − 1)(3 + 2√2 − *H*) + 1 + √2. The packing is a zigzag. The proof uses no certificate, and it gives 4, 5 and 6 octagons in a 2:1 rectangle a second time.
- **Hexagons in a rectangle, any number of them.** Here there are two zigzags. For heights from 5√3 − 6 to 7√3/4 and *n* ≥ 2 the least width is
  (*n* − 1)(3 − *H*/√3) + 2. For heights from (12 − 3√3)/2 up to, but not including, 2√3 and *n* ≥ 1 it is √3((*n* − 1)(4 − *H*) + 1). They give 4 and 6 hexagons in a 2:1 rectangle a second time.
- **When weighted points cannot work.** Suppose *m* copies of the piece have room to spare in the container and no point lies in more than *k* ≥ 1 of
  them. If *m* ≥ *nk*, no points and weights can have both properties used below: a total less than *n*, and weight at least 1 under every copy with room to spare. Proofs that use more than these two facts are not excluded.

We do not claim that these are new. Others stated the equivalence for two pieces in November 2026, and two unit squares in a disc already had a Lean proof.
[`THEORY.md`](THEORY.md) names the sources.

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
lake exe cache get
lake build                          # all twenty-seven theorems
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

- **The statements.** [`Optima.lean`](Optima.lean) is the one file to read. It spells out every definition and all twenty-seven claims.
- **A proof checker.** Lean's kernel, and the axioms `propext`, `Classical.choice` and `Quot.sound`. The build fails if a proof uses any other axiom.
  There is no `sorry` and no `native_decide`. The public build also gives every theorem, with the definitions, to `nanoda`, a checker written in Rust that shares no code
  with Lean's kernel.

You need not trust the certificates or the programs that found them.

## State of the work

<!-- state -->
| Check | State on 26 December 2026 |
|---|---|
| Lean build | All twenty-seven pass on the machine where they were written and on GitHub's machines, in [public run 51892296313](https://github.com/mupozg823/polygon-packing-optimality/actions/runs/51892296313) (commit 4541912). In its first attempt one job could not download the Lean installer (HTTP 503). The second attempt ran that job, and the ones that wait for it, on the same commit. |
| Second kernel | `nanoda` accepts all twenty-seven in the same run. |
| General theorems | The same run accepts all fourteen statements in `Theory.lean` with both kernels. |
| Numerical test | Packings, side lengths and random placements agree with the statements for all twenty-seven. This is evidence about the statements, not a proof. |
| Cross-check by other AI models | On 27 December 2026 two models (GPT and Gemini) compared the statements, the picture data and the text, each without seeing the other's work. They found no fault in the statements or the data. They found mistakes in the explanations, which are corrected. This is not a proof and not an outside review. |
| Review by a mathematician outside the project | Not done. |
<!-- /state -->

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
| `Theory.lean`, `Rows.lean`, `Rows/`, `THEORY.md` | General theorems, and the method in words |
| `references.bib` | Earlier work, with identifiers |
| `Pack2/`, `PackAudit/` | The checker, its proof of correctness, and the certificates (`D_*`, `C_*`). Comments are in Korean. |
| `tools/` | Second kernel, numerical test, and the scripts that draw the pictures from the Lean files |
| `docs/` | The web page |

More results will be added as they reach the same standard: a Lean theorem with the exact value.

## Who did what

A person chose the problems, the approach and the standard of checking, and directed the work. AI agents (Claude) wrote the search programs, the Lean
code and the text under that direction. Two other models (GPT and Gemini) were asked to find faults in the claims.

Licence: [Apache 2.0](LICENSE). To cite, see [`CITATION.cff`](CITATION.cff).
