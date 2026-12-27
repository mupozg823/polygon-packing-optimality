# Five regular pentagons in a square

Author: 박재석. See [who did what](README.md#who-did-what). The same proof in Korean: [`five-pentagons/proof.md`](five-pentagons/proof.md).

**Theorem.** Five regular pentagons of side 1, each placed and turned as you like, without overlap, fit in a square of side *s* exactly when

$$s\ \ge\ S=\frac{29+15\sqrt5}{4}-(6+3\sqrt5)\cos18^\circ=3.549034755212990\ldots$$

Touching is allowed. *S* is the only zero of 4*x*⁴ − 116*x*³ + 114*x*² + 754*x* + 439 between 3.549034755212990 and 3.549034755212991.

**What kind of proof this is.** The steps below are proved in words. Where a step says that the program checks something, it is a finite list of cases, done with integers, fractions and exact algebraic numbers in [`five-pentagons/`](five-pentagons).
Lean and `nanoda` have not checked this proof. [The web page](https://mupozg823.github.io/polygon-packing-optimality/#five) shows the steps in pictures that you can move. The pictures use rounded numbers and are not part of the proof.

**What was known.** That five pentagons fit at this size is not our result. Jonathan Viquerat's packing of April 2026 is number 5 on [Friedman's page](https://erich-friedman.github.io/packing/peninsqu/), with the side 3.54903+.
The answer shown at [MinMax Arena, P86, *n* = 5](https://minmaxarena.com/en/problems/pentagons-in-square/p86-n5-v1), read on 27 December 2026, reaches *S* exactly with square roots. Its score display changed on 24 December 2026, which does not tell when the exact expressions were posted, and we do not know who wrote them.
What is added here is the lower bound. We do not claim that it is the earliest proof.

**Notation.** Angles are in degrees. Put *T* = *S*/2, *R* = 1/(2 sin 36), *r* = *R* cos 36 and n(*a*) = (cos *a*, sin *a*). If one side of a pentagon has the outward normal n(*b*), we call *b* its phase. In the direction n(*a*) it reaches the distance *h*(*a* − *b*) from its centre, where

$$h(v)=R\cos\bigl((v \bmod 72)-36\bigr).$$

So *h* is even, its least value is *r* and its greatest is *R*. A reflected pentagon is also a turned one. We fix the sides of the square and put its centre at the origin.

## 1. The square is big enough

Put the middle pentagon at (*P*, 0) with phase 0, where *P* = (*r* − *h*(54))/(cos 54 + sin 54). For *k* = 0, 1, 2, 3 let *b* = 270, 270, 180, 180. Place a pentagon of phase *b* + 180 with its centre at (*T* − *h*(180 − *b*), *T* − *h*(270 − *b*)) and turn it by 90*k* about the origin.
It then touches two walls. Lines with the normals n(54), n(144), n(216) and n(306) separate the four outer pentagons from the middle one, each with equality. As *T* > 2*R*, every outer pentagon stays in its own quarter of the square, and |*P*| + *R* < *T* keeps the middle one inside.
The program checks all 20 wall conditions, eight of them equalities, and all ten pairs. It also checks that these are the places given at MinMax Arena, after a change of scale and a quarter turn.

## 2. Where the five centres are

Suppose from now on that five pentagons fit in a square of side *s* < *S*. Since *T* < 1.775 and *r* > 0.688, every centre lies in [−1.087, 1.087]². Two centres are at least 2*r* > 1.376 apart.

Divide this region into nine cells: the middle cell [−0.25, 0.25]², and the four quarter turns of [0.25, 1.087] × [0, 1.087] and of [0, 0.25] × [0.25, 1.087]. Each is less than 1.376 across, so no cell holds two centres. There are 126 ways to choose five cells. In 16 of them the middle cell is used and there is one cell in each quarter.
The program rules out the other 110, which are 56 without the middle cell and 54 with it.

**The test for two centres.** Write *h*ₚ(*v*) for the distance that the pentagon with centre *p* reaches in the direction *v*. For a wall with outward normal *w* = n(*d*) and for *v* = n(*a*),

$$h_p(v)+h_p(w)\ \ge\ r+h(a-d).$$

To see this, let the phase vary. As long as the same corners are furthest out, the sum on the left is positive and its second derivative is a negative multiple of it. So the least value occurs where *v* or *w* is the normal of a side, and there it equals the right side. The wall gives *h*ₚ(*w*) ≤ *T* − *w*·*p*. So for all *p* in a box *A*

$$h_p(v)\ \ge\ L_A(v)=0.688+\max\Bigl(0,\ \max_w\bigl\{h(a-d)+\min_{p\in A}w\cdot p-1.775\bigr\}\Bigr).$$

Two convex pieces without overlap have a line between them, also when they touch. So centres in the boxes *A* and *B* are possible only if some direction *v* satisfies

$$\max_{p\in A}v\cdot p-L_A(-v)+\max_{q\in B}(-v)\cdot q-L_B(v)\ \ge\ 0.$$

The program covers all directions by 128 closed sectors and bounds the left side on each one, rounding outwards. It drops a choice of boxes when some pair fails in every sector, or when the largest possible distance of some pair is below 1.376. Otherwise it cuts the longest side of a box in two and goes on with both halves.
It makes 75,374 cuts and ends with 75,484 dropped choices. None is left, and 75,484 = 75,374 + 110 confirms that no half was skipped.

So one centre lies in the middle cell and one lies in each quarter. In either coordinate the middle centre and an outer one differ by at most 1.337. If one of the two differences were at most 0.25, the distance would be at most √(1.337² + 0.25²) < 1.376. So both differences are larger than 0.25 and have the signs of the quarter.
For the same reason a line between the two pieces has a normal with these signs, neither of them zero: otherwise the centres would be at most 1.337 < 2*r* apart along the normal.

## 3. What a corner costs

Look at the quarter *k*, turned back by 90*k*. The line between the middle pentagon and the outer one there has a normal n(*a*) with 0 < *a* < 90. Let *b* + 180 be the phase of the outer pentagon. The two walls and this line together cost at least

$$E(a)=\min_b\bigl[h(a-b)+\cos a\,h(180-b)+\sin a\,h(270-b)\bigr].$$

As in section 2 the least value occurs where one of the three terms is at the normal of a side, that is for *b* = *a*, 180 or 270. For *j* = 0, 36, 54, 90 put *E*ⱼ = *r* + cos *j* · *h*(180 − *j*) + sin *j* · *h*(270 − *j*), and between neighbours *l* and *u*

$$D(a)=\frac{E_l\sin(u-a)+E_u\sin(a-l)}{\sin(u-l)}.$$

Then *E*(*a*) ≥ *D*(*a*). For *b* = 180 and 270 the cost is linear in n(*a*) between neighbours, so the two ends are enough. For *b* = *a* write a direction as (*X*, *Y*) = n(*l*) + *t* n(*u*) with *t* ≥ 0, put *d*² = *X*² + *Y*² and *H*₍w₎ = *h*(*w* − *l*) + *t* *h*(*w* − *u*). The claim becomes

$$r d^2+X H_{180}+Y H_{270}\ \ge\ d\,(E_l+tE_u).$$

Both sides are positive. The difference of their squares is a polynomial in *t* of degree at most 4, and the program finds that none of its coefficients is negative.

## 4. One corner always fails

Let *p* be the middle centre and θ its phase. A quarter turn of the square changes the phase by 18 modulo 72, and a reflection changes its sign, so 0 ≤ θ ≤ 9 is enough. With *N* = n(*a* + 90*k*), the two walls and the line give

$$N\cdot p+F<0,\qquad F=D(a)+h(a+90k-\theta)-T(\cos a+\sin a).$$

The strict sign comes from *s*/2 < *T*. Between the angles where *D* or *h* changes its formula, the left side is linear in *N*. A direction in between is a positive combination of the two ends, so the inequality also holds at one of the ends. The ends 0 and 90 are impossible, because *T* + 0.25 < *E*₀ + *r*. This leaves the following angles *a* in the four quarters:

| *k* | angles |
|---|---|
| 0 | 36, 54, θ, 72 + θ |
| 1 | 36, 54, 54 + θ |
| 2 | 36, 54, 36 + θ |
| 3 | 36, 54, 18 + θ |

That is 4 · 3 · 3 · 3 = 108 combinations. In each one we want three of the four inequalities that contradict each other. For three directions put λᵢ = det(*N*ⱼ, *N*ₖ), taken cyclically. Then Σλᵢ*N*ᵢ = 0 always holds. If no λᵢ is negative, one is positive and Σλᵢ*F*ᵢ ≥ 0, then adding the three inequalities gives 0 ≤ Σλᵢ*F*ᵢ < 0, which is impossible.

This has to hold for every θ at once. Substitute tan(θ/2) = *t*/(12(1 + *t*)) with *t* ≥ 0, which covers 0 ≤ θ ≤ 9 because cos 9 > 143/145. After multiplication by the positive polynomial *B* = 144 + 288*t* + 145*t*², all λᵢ and *F*ᵢ are polynomials in *t* of degree at most 2.
The program accepts three directions only if no coefficient of any *B*λᵢ is negative, all coefficients of one of them are positive, and no coefficient of *B*²Σλᵢ*F*ᵢ is negative. This settles all *t* ≥ 0, not only sample values. It accepts 83 of 135 triples, and each of the 108 combinations contains an accepted one. ∎

## Check it yourself

You need Python 3.10 or later. There is nothing to install and no input file.

```sh
cd five-pentagons
sha256sum -c SHA256SUMS      # on macOS: shasum -a 256 -c SHA256SUMS
python3 -IBS verify.py       # the last line must begin with PASS
```

[`field5.py`](five-pentagons/field5.py) computes with the numbers *a* + *bg* + *cg*² + *dg*³, where *g* = 2 cos 18 is a root of *g*⁴ − 5*g*² + 5. It decides the sign of a number from an exact interval and stops if it cannot. [`centres.py`](five-pentagons/centres.py) does section 2 with integers. [`verify.py`](five-pentagons/verify.py) does the rest.
No mathematician outside the project has reviewed this proof.
