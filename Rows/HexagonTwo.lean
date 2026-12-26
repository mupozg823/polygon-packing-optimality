import Rows.HexagonTips
/-!
# Two regular hexagons in a rectangle: where the two formulas hold

For two hexagons of side 1 the formulas of `Rows/Hexagon.lean` read `5 - H/√3` (lying flat) and `√3*(5-H)` (on a corner). This file determines for which heights `H` they give the least width.

* `flat_two_iff`: the first one is right exactly for `5√3-6 ≤ H ≤ 7√3/4` and at the two single heights `√3` and `5√3-3`.
* `high_two_iff`: below the height `5-2/√3` the second one is right exactly for `13/4 ≤ H < 2√3`. `Rows/Hexagon.lean` starts at `(12-3√3)/2`, so for two hexagons the range is longer.
* `high_two_all`: without that condition on the height there is one more solution, `H = 4`.
* `flat_two_max`, `high_two_max`: no larger interval will do.
* `flat_two_near`, `high_two_near`, `high_two_right`: strictly narrower packings at heights outside, as close to the ends as you like. The upper end `2√3` of the second range is itself outside.

The packings are pairs that are images of each other under a half turn. For the lower bounds, one of two pieces with separate interiors does not have the centre of the rectangle in its interior.
-/
open Real Packing Set
namespace Rows.HexTwo
open Rows.Hexagon Rows.Tips

/-! ## Packings -/

/-- Two hexagons with the same turn, kept apart by a line. -/
theorem pair {C S L H a b m : ℝ} (o1 o2 : ℂ) (hu : C^2+S^2 = 1) (ht : √3 * |S| ≤ C)
    (h1 : (C ≤ o1.re ∧ o1.re ≤ L-C) ∧ (√3*C+|S|)/2 ≤ o1.im ∧ o1.im ≤ H-(√3*C+|S|)/2) (h2 : (C ≤ o2.re ∧ o2.re ≤ L-C) ∧ (√3*C+|S|)/2 ≤ o2.im ∧ o2.im ≤ H-(√3*C+|S|)/2)
    (hab : a ≠ 0 ∨ b ≠ 0) (sep : ∀ x y, P √3 C S x y → |a*x+b*y| ≤ m) (far : 2*m ≤ a*(o2.re-o1.re)+b*(o2.im-o1.im)) : Fits 2 hexagon (rect L H) := by
  obtain ⟨f, hf⟩ := place hu o1
  obtain ⟨g, hg⟩ := place hu o2
  have sub : ∀ (o : ℂ) (f : ℂ ≃ᵢ ℂ), (∀ z, z ∈ f '' hexagon ↔ P √3 C S (z.re-o.re) (z.im-o.im)) →
      ((C ≤ o.re ∧ o.re ≤ L-C) ∧ (√3*C+|S|)/2 ≤ o.im ∧ o.im ≤ H-(√3*C+|S|)/2) → f '' hexagon ⊆ rect L H := fun o f hf h z hz => by
    obtain ⟨p, q⟩ := P_box hu ht ((hf z).1 hz)
    rw [abs_le] at p q
    exact ⟨by linarith [h.1.1], by linarith [h.1.2], by linarith [h.2.1], by linarith [h.2.2]⟩
  have d : Disjoint (interior (f '' hexagon)) (interior (g '' hexagon)) := by
    refine apart (m := a*o1.re+b*o1.im+m) hab (fun z hz => ?_) (fun z hz => ?_)
    · have := (abs_le.1 (sep _ _ ((hf z).1 hz))).2; linarith
    · have := (abs_le.1 (sep _ _ ((hg z).1 hz))).1; linarith
  refine ⟨![f, g], fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i
    · exact sub o1 f hf h1
    · exact sub o2 g hg h2
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact d
    · exact d.symm
    · exact absurd rfl hij

/-- The first hexagon touches the left wall and the floor, the second one is its image under a half turn about the centre of the rectangle. -/
theorem half {C S L H : ℝ} (hu : C^2+S^2 = 1) (ht : √3 * |S| ≤ C) (hL : 2*C ≤ L) (hH : √3*C+|S| ≤ H)
    (far : 2*√3 ≤ (L-2*C)*(√3*C-S)+(H-(√3*C+|S|))*(C+√3*S)) : Fits 2 hexagon (rect L H) := by
  obtain ⟨hr, r1, r2⟩ := three
  have w := half_width hu ht
  have a0 : √3*C-S ≠ 0 := by
    have := le_abs_self S
    have := mul_le_mul_of_nonneg_right r1.le (abs_nonneg S)
    have := mul_le_mul_of_nonneg_right r1.le (by linarith [abs_nonneg S] : 0 ≤ C)
    intro h; linarith [abs_nonneg S]
  refine pair (a := √3*C-S) (b := C+√3*S) (m := √3) ⟨C, (√3*C+|S|)/2⟩ ⟨L-C, H-(√3*C+|S|)/2⟩ hu ht ⟨⟨le_rfl, by simp only; linarith⟩, le_rfl, by simp only; linarith⟩
    ⟨⟨by simp only; linarith, le_rfl⟩, by simp only; linarith, le_rfl⟩ (Or.inl a0) (fun x y h => h.2.1) ?_
  simp only; linarith

theorem corner_unit : (√3/2)^2+(1/2:ℝ)^2 = 1 ∧ √3 * |(1/2:ℝ)| ≤ √3/2 ∧ √3*(√3/2)+|(1/2:ℝ)| = 2 := by
  have hr := three.1
  rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- On a corner, side by side. -/
theorem side {H : ℝ} (h : 2 ≤ H) : Fits 2 hexagon (rect (2*√3) H) := by
  obtain ⟨u, t, g⟩ := corner_unit
  refine pair (a := 1) (b := 0) (m := √3/2) ⟨√3/2, 1⟩ ⟨3*(√3/2), 1⟩ u t ?_ ?_ (by simp) (fun x y p => by simpa using (P_box u t p).1) (by simp only; linarith) <;>
    rw [g] <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only <;> linarith [three.2.1]

/-- On a corner, one above the other. -/
theorem tower {H : ℝ} (h : 4 ≤ H) : Fits 2 hexagon (rect √3 H) := by
  obtain ⟨u, t, g⟩ := corner_unit
  refine pair (a := 0) (b := 1) (m := 1) ⟨√3/2, 1⟩ ⟨√3/2, 3⟩ u t ?_ ?_ (by simp) (fun x y p => by have := (P_box u t p).2; rw [g] at this; simpa using this) (by simp only; linarith) <;>
    rw [g] <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only <;> linarith [three.2.1]

/-- Lying flat, side by side. -/
theorem flat_side {H : ℝ} (h : √3 ≤ H) : Fits 2 hexagon (rect 4 H) := by
  have u : (1:ℝ)^2+0^2 = 1 := by norm_num
  have t : √3 * |(0:ℝ)| ≤ 1 := by simp
  refine pair (a := 1) (b := 0) (m := 1) ⟨1, √3/2⟩ ⟨3, √3/2⟩ u t ?_ ?_ (by simp) (fun x y p => by simpa using (P_box u t p).1) (by norm_num) <;>
    rw [abs_zero] <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only <;> linarith

/-- Lying flat, one above the other. -/
theorem flat_tower {H : ℝ} (h : 2*√3 ≤ H) : Fits 2 hexagon (rect 2 H) := by
  have u : (1:ℝ)^2+0^2 = 1 := by norm_num
  have t : √3 * |(0:ℝ)| ≤ 1 := by simp
  refine pair (a := 0) (b := 1) (m := √3/2) ⟨1, √3/2⟩ ⟨1, 3*(√3/2)⟩ u t ?_ ?_ (by simp) (fun x y p => by have := (P_box u t p).2; simpa using this) (by simp only; linarith) <;>
    rw [abs_zero] <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only <;> linarith [three.2.1]

/-- Room to spare in `half` gives a smaller width. -/
theorem narrower {C S W H : ℝ} (hu : C^2+S^2 = 1) (ht : √3 * |S| ≤ C) (hW : 2*C < W) (hH : √3*C+|S| ≤ H)
    (far : 2*√3 < (W-2*C)*(√3*C-S)+(H-(√3*C+|S|))*(C+√3*S)) : ∃ L < W, Fits 2 hexagon (rect L H) := by
  have w := half_width hu ht
  obtain ⟨e, he⟩ : ∃ e, e = min (((W-2*C)*(√3*C-S)+(H-(√3*C+|S|))*(C+√3*S)-2*√3)/2) (W-2*C) := ⟨_, rfl⟩
  have e0 : 0 < e := by rw [he]; exact lt_min (by linarith) (by linarith)
  have e1 : 2*e ≤ (W-2*C)*(√3*C-S)+(H-(√3*C+|S|))*(C+√3*S)-2*√3 := by have := min_le_left (((W-2*C)*(√3*C-S)+(H-(√3*C+|S|))*(C+√3*S)-2*√3)/2) (W-2*C); rw [← he] at this; linarith
  have e2 : e ≤ W-2*C := he ▸ min_le_right _ _
  refine ⟨W-e, by linarith, half hu ht (by linarith) hH ?_⟩
  have := mul_le_mul_of_nonneg_left (by linarith [neg_abs_le S] : √3*C-S ≤ 2) e0.le
  linarith

/-- The gain from a small turn. Here `s` is its sine and `d` the distance to the critical height, up to a factor. -/
theorem gain {r c s d : ℝ} (r2 : r < 1.7321) (r0 : 0 < r) (hu : c^2+s^2 = 1) (c0 : 0.866 ≤ c) (d0 : 0 < d) (hs : s = d/2) : 0 < s*(d+2*(1-c)) - 5*(r*(1-c)) + 2*(r*s^2) := by
  have c1 : c ≤ 1 := by nlinarith
  have k : (1-c)*1.866 ≤ s^2 := by nlinarith
  have s0 : 0 < s := by linarith
  have p := mul_le_mul_of_nonneg_left k r0.le
  have q := mul_pos s0 s0
  have q1 := mul_le_mul_of_nonneg_right r2.le q.le
  have q2 := mul_nonneg s0.le (sub_nonneg.2 c1)
  obtain rfl : d = 2*s := by linarith
  nlinarith

theorem root {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1/2) : ∃ c, c^2+s^2 = 1 ∧ √3/2 ≤ c ∧ c ≤ 1 ∧ √3*s ≤ c := by
  obtain ⟨hr, r1, r2⟩ := three
  have q : s^2 ≤ 1/4 := by nlinarith
  have c0 : √3/2 ≤ √(1-s^2) := Real.le_sqrt_of_sq_le (by rw [div_pow, hr]; linarith)
  refine ⟨√(1-s^2), by rw [Real.sq_sqrt (by linarith)]; ring, c0, Real.sqrt_le_iff.2 ⟨by norm_num, by linarith [sq_nonneg s]⟩, ?_⟩
  nlinarith

/-- **Just above, and up to 2√3.** Turning both flat hexagons by a small angle is narrower. -/
theorem above {H : ℝ} (h1 : 7*√3/4 < H) (h2 : H < 2*√3) : ∃ L < 5-H/√3, Fits 2 hexagon (rect L H) := by
  obtain ⟨hr, r1, r2⟩ := three
  obtain ⟨D, hD⟩ : ∃ D, D = 3-H/√3 := ⟨_, rfl⟩
  have hH : H = √3*(3-D) := by rw [hD]; field_simp; ring
  have D1 : 1 < D := by by_contra! h; nlinarith
  have D2 : D < 5/4 := by by_contra! h; nlinarith
  obtain ⟨s, hs⟩ : ∃ s, s = (5-4*D)/2 := ⟨_, rfl⟩
  obtain ⟨c, hu, c0, c1, ht⟩ := root (s := s) (by linarith) (by linarith)
  have s0 : 0 ≤ s := by linarith
  have ht' : √3 * |s| ≤ c := by rwa [abs_of_nonneg s0]
  rw [show 5-H/√3 = 2+D by rw [hD]; ring]
  refine narrower (C := c) (S := s) hu ht' (by linarith) (by linarith [(half_width hu ht').2]) ?_
  have g := gain (r := √3) r2 (by linarith) hu (by linarith) (by linarith : 0 < 5-4*D) hs
  have e : (2+D-2*c)*(√3*c-s)+(H-(√3*c+|s|))*(c+√3*s) - 2*√3 = s*(5-4*D+2*(1-c)) - 5*(√3*(1-c)) + 2*(√3*s^2) := by
    rw [abs_of_nonneg s0, hH]; linear_combination (-3*√3)*hu + (3*s-D*s-s*c)*hr
  linarith

/-- **Between √3 and 2.** Turning both flat hexagons the other way is narrower. -/
theorem below {H : ℝ} (h1 : √3 < H) (h2 : H < 2) : ∃ L < 5-H/√3, Fits 2 hexagon (rect L H) := by
  obtain ⟨hr, r1, r2⟩ := three
  obtain ⟨D, hD⟩ : ∃ D, D = 3-H/√3 := ⟨_, rfl⟩
  have hH : H = √3*(3-D) := by rw [hD]; field_simp; ring
  have D1 : 1.84 < D := by by_contra! h; nlinarith
  obtain ⟨s, hs⟩ : ∃ s, s = H-√3 := ⟨_, rfl⟩
  have s0 : 0 < s := by linarith
  obtain ⟨c, hu, c0, c1, ht⟩ := root (s := s) (by linarith) (by linarith)
  have ab : |(-s)| = s := by rw [abs_neg, abs_of_pos s0]
  have k : (1-c)*1.866 ≤ s^2 := by nlinarith
  rw [show 5-H/√3 = 2+D by rw [hD]; ring]
  refine narrower (C := c) (S := -s) (by rwa [neg_sq]) (by rwa [ab]) (by linarith) (by rw [ab]; nlinarith) ?_
  have e : (2+D-2*c)*(√3*c-(-s))+(H-(√3*c+|(-s)|))*(c+√3*(-s)) - 2*√3 = s*(4*D-7) - 5*(√3*(1-c)) + 4*(√3*s^2) := by
    rw [ab, hH]; linear_combination (-3*√3)*hu + (-3*s+D*s+s*c)*hr
  have p := mul_le_mul_of_nonneg_left k (by linarith : 0 ≤ √3)
  have p2 := mul_pos s0 (by linarith : 0 < 4*D-7)
  have p3 := mul_nonneg (by linarith : 0 ≤ √3) (sq_nonneg s)
  linarith

/-! ## Lower bounds -/

theorem one {L H : ℝ} (h : Fits 2 hexagon (rect L H)) : √3 ≤ L ∧ √3 ≤ H := by
  obtain ⟨hr, r1, r2⟩ := three
  obtain ⟨f, hin, -⟩ := h
  obtain ⟨C, S, o, p⟩ := piece (hin 0)
  have w := half_width p.unit p.turn
  have := (arc hr r1 r2 (by rw [sq_abs]; exact p.unit : C^2+|S|^2 = 1) (abs_nonneg S) p.turn).2.1
  exact ⟨by linarith [p.left, p.right], by linarith [p.low, p.high]⟩

/-- **The centre.** One of the two pieces does not have the centre of the rectangle in its interior. `s` is the size of its turn; `p` and `q` say how much narrower and lower than the rectangle it is. -/
theorem centre {L H : ℝ} (h : Fits 2 hexagon (rect L H)) : ∃ C s p q : ℝ, C^2+s^2 = 1 ∧ 0 ≤ s ∧ √3*s ≤ C ∧ 0 ≤ p ∧ 0 ≤ q ∧ p = L-2*C ∧ q = H-(√3*C+s) ∧
    (√3 ≤ C*q+s*p ∨ 2*√3 ≤ (√3*C-s)*p+(C+√3*s)*q ∨ 2*√3 ≤ (√3*C+s)*p+(C-√3*s)*q) := by
  obtain ⟨hr, r1, r2⟩ := three
  obtain ⟨f, hin, hd⟩ := h
  -- a piece with the centre strictly between all its sides has it in its interior
  have key : ∃ i, ∃ C S : ℝ, ∃ o : ℂ, Piece (f i '' hexagon) L H C S o ∧
      ¬ (|C*(H/2-o.im)-S*(L/2-o.re)| < √3/2 ∧ |(√3*C-S)*(L/2-o.re)+(C+√3*S)*(H/2-o.im)| < √3 ∧ |(√3*C+S)*(L/2-o.re)-(C-√3*S)*(H/2-o.im)| < √3) := by
    by_contra! hc
    have mem : ∀ i, (⟨L/2, H/2⟩ : ℂ) ∈ interior (f i '' hexagon) := fun i => by
      obtain ⟨C, S, o, p⟩ := piece (hin i)
      refine mem_interior.2 ⟨{z | |C*(z.im-o.im)-S*(z.re-o.re)| < √3/2 ∧ |(√3*C-S)*(z.re-o.re)+(C+√3*S)*(z.im-o.im)| < √3 ∧ |(√3*C+S)*(z.re-o.re)-(C-√3*S)*(z.im-o.im)| < √3},
        fun z hz => (p.mem z).2 ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩, ?_, hc i C S o p⟩
      have op : ∀ (g : ℂ → ℝ) (m : ℝ), Continuous g → IsOpen {z | |g z| < m} := fun g m hg => isOpen_lt hg.abs continuous_const
      have cr := Complex.continuous_re; have ci := Complex.continuous_im
      exact (op (fun z => C*(z.im-o.im)-S*(z.re-o.re)) _ (by fun_prop)).inter ((op (fun z => (√3*C-S)*(z.re-o.re)+(C+√3*S)*(z.im-o.im)) _ (by fun_prop)).inter
        (op (fun z => (√3*C+S)*(z.re-o.re)-(C-√3*S)*(z.im-o.im)) _ (by fun_prop)))
    exact Set.disjoint_left.1 (hd 0 1 (by decide)) (mem 0) (mem 1)
  obtain ⟨i, C, S, o, p, hn⟩ := key
  have hu : C^2+|S|^2 = 1 := by rw [sq_abs]; exact p.unit
  have w := half_width p.unit p.turn
  have s0 := abs_nonneg S
  have C0 := (arc hr r1 r2 hu s0 p.turn).2.1
  have u : |L/2-o.re| ≤ (L-2*C)/2 := abs_le.2 ⟨by linarith [p.right], by linarith [p.left]⟩
  have v : |H/2-o.im| ≤ (H-(√3*C+|S|))/2 := abs_le.2 ⟨by linarith [p.high], by linarith [p.low]⟩
  have a0 : 0 ≤ √3*C-|S| := by nlinarith
  have b0 : 0 ≤ C-√3*|S| := by linarith [p.turn]
  have b1 : 0 ≤ C+√3*|S| := by have := p.turn; nlinarith
  refine ⟨C, |S|, _, _, hu, s0, p.turn, by linarith [abs_nonneg (L/2-o.re)], by linarith [abs_nonneg (H/2-o.im)], rfl, rfl, ?_⟩
  generalize L/2-o.re = x at *; generalize H/2-o.im = y at *
  -- the triangle inequality for each pair of sides
  have tri : ∀ a b a' b' m : ℝ, |a| = a' → |b| = b' → m ≤ |a*x+b*y| → 2*m ≤ a'*(L-2*C)+b'*(H-(√3*C+|S|)) := fun a b a' b' m ha hb hm => by
    have t := abs_add_le (a*x) (b*y)
    rw [abs_mul, abs_mul, ha, hb] at t
    have t1 := mul_le_mul_of_nonneg_left u (ha ▸ abs_nonneg a : 0 ≤ a')
    have t2 := mul_le_mul_of_nonneg_left v (hb ▸ abs_nonneg b : 0 ≤ b')
    linarith
  rw [not_and_or, not_and_or, not_lt, not_lt, not_lt] at hn
  rcases hn with h | h | h
  · left
    have := tri (-S) C |S| C (√3/2) (abs_neg S) (abs_of_nonneg (by linarith)) (by rwa [show -S*x+C*y = C*y-S*x by ring])
    linarith
  · right
    rcases abs_cases S with ⟨e, hS⟩ | ⟨e, hS⟩
    · left; rw [e] at a0 b0 b1 tri ⊢; exact tri _ _ _ _ _ (abs_of_nonneg a0) (abs_of_nonneg b1) h
    · right; rw [e] at a0 b0 b1 tri ⊢
      exact tri (√3*C-S) (C+√3*S) _ _ _ (by rw [abs_of_nonneg (by linarith)]; ring) (by rw [abs_of_nonneg (by linarith)]; ring) h
  · right
    rw [show (√3*C+S)*x-(C-√3*S)*y = (√3*C+S)*x+(-(C-√3*S))*y by ring] at h
    rcases abs_cases S with ⟨e, hS⟩ | ⟨e, hS⟩
    · right; rw [e] at a0 b0 b1 tri ⊢; exact tri _ _ _ _ _ (abs_of_nonneg (by linarith)) (by rw [abs_neg, abs_of_nonneg b0]) h
    · left; rw [e] at a0 b0 b1 tri ⊢
      exact tri (√3*C+S) (-(C-√3*S)) _ _ _ (by rw [abs_of_nonneg (by linarith)]; ring) (by rw [abs_neg, abs_of_nonneg (by linarith)]; ring) h

/-- At the height √3 only flat hexagons fit, side by side. -/
theorem least_low : IsLeast {L : ℝ | Fits 2 hexagon (rect L √3)} 4 := by
  refine ⟨flat_side le_rfl, fun L hL => ?_⟩
  obtain ⟨hr, r1, r2⟩ := three
  obtain ⟨C, s, p, q, hu, s0, ht, p0, q0, hp, hq, h⟩ := centre hL
  obtain ⟨s1, C1, C2, C3⟩ := arc hr r1 r2 hu s0 ht
  have s2 : s = 0 := by
    have a : s ≤ √3*(1-C) := by linarith
    have b : (1-C)*1.866 ≤ s^2 := by nlinarith
    by_contra hne
    have : 0 < s := lt_of_le_of_ne s0 (Ne.symm hne)
    nlinarith
  subst s2
  obtain rfl : C = 1 := by nlinarith
  have : q = 0 := by linarith
  subst this
  rcases h with h | h | h
  · linarith
  · nlinarith
  · nlinarith

section
variable {r κ t H p q L : ℝ}
/-! The three cases of `centre` for the second formula. The turn is measured from the hexagon on a corner: `κ` and `t` are the cosine and the sine of 30° minus the turn. -/

theorem high_a (hr : r^2 = 3) (r1 : 1.732 < r) (r2 : r < 1.7321) (hu : κ^2+t^2 = 1) (t0 : 0 ≤ t) (t1 : t ≤ 1/2) (k0 : 0.866 ≤ κ) (hH : 13/4 ≤ H)
    (hL : p = L-(r*κ+t)) (hq : q = H-2*κ) (h : 2*r ≤ (κ+r*t)*p+(r*κ-t)*q) : r*(5-H) ≤ L := by
  have k1 : κ ≤ 1 := by nlinarith
  have a0 : 0 < κ+r*t := by nlinarith
  have m1 := mul_nonneg (sub_nonneg.2 k1) (by nlinarith : 0 ≤ 3*r-2*t-2*(r*κ))
  have m2 := mul_nonneg t0 (sub_nonneg.2 hH)
  refine le_of_mul_le_mul_left ?_ a0
  subst hL hq
  have e : (κ+r*t)*L - (κ+r*t)*(r*(5-H)) = ((κ+r*t)*(L-(r*κ+t))+(r*κ-t)*(H-2*κ) - 2*r) + (1-κ)*(3*r-2*t-2*(r*κ)) + 4*(t*(H-13/4)) := by
    linear_combination r*hu + (κ*t - 5*t + t*H)*hr
  linarith

theorem high_b (hr : r^2 = 3) (r1 : 1.732 < r) (r2 : r < 1.7321) (hu : κ^2+t^2 = 1) (t1 : t ≤ 1/2) (k0 : 0.866 ≤ κ) (hH : 13/4 ≤ H)
    (hL : p = L-(r*κ+t)) (hq : q = H-2*κ) (h : 2*r ≤ (2*κ)*p+(2*t)*q) : r*(5-H) ≤ L := by
  have k1 : κ ≤ 1 := by nlinarith
  refine le_of_mul_le_mul_left ?_ (by linarith : 0 < κ)
  subst hL hq
  have m1 := mul_nonneg (by nlinarith : 0 ≤ r*κ-t) (sub_nonneg.2 hH)
  have m2 := mul_nonneg (sub_nonneg.2 t1) (by linarith : 0 ≤ 13/4-3*κ)
  have m3 : 0 ≤ r*(1+κ^2-7/4*κ) + (3*κ-13/4)/2 := by
    have : 0.1+0.7*(κ-0.866) ≤ 1+κ^2-7/4*κ + 0.13 := by nlinarith
    have : 0 ≤ 1+κ^2-7/4*κ := by nlinarith [sq_nonneg (κ-7/8)]
    nlinarith [mul_nonneg (sub_nonneg.2 r1.le) this, sq_nonneg (κ-0.866)]
  linarith

theorem high_c {C s : ℝ} (hr : r^2 = 3) (r1 : 1.732 < r) (r2 : r < 1.7321) (hu : C^2+s^2 = 1) (s0 : 0 ≤ s) (ht : r*s ≤ C) (hH : H < 2*r)
    (hL : p = L-2*C) (hq : q = H-(r*C+s)) (h : r ≤ C*q+s*p) : r*(5-H) ≤ L := by
  obtain ⟨s1, C1, C2, C3⟩ := arc hr r1 r2 hu s0 ht
  subst hL hq
  rcases s0.eq_or_lt with rfl | s0
  · obtain rfl : C = 1 := by nlinarith
    linarith
  refine le_of_mul_le_mul_left ?_ s0
  have m1 := mul_nonneg (sub_nonneg.2 ht) (sub_nonneg.2 hH.le)
  have F : 0 ≤ r*(1-C)^2 + s*(3*C+6-5*r) := by
    rcases le_total 0 (3*C+6-5*r) with g | g
    · have := mul_nonneg s0.le g; have := mul_nonneg (by linarith : 0 ≤ r) (sq_nonneg (1-C)); linarith
    · obtain ⟨e, he⟩ : ∃ e, e = C-r/2 := ⟨_, rfl⟩
      obtain ⟨σ, hσ⟩ : ∃ σ, σ = 1/2-s := ⟨_, rfl⟩
      obtain rfl : C = r/2+e := by linarith
      obtain rfl : s = 1/2-σ := by linarith
      have σ1 : σ ≤ 0.2 := by nlinarith
      have e0 : 0 ≤ e := by linarith
      have n1 := mul_nonneg e0 (by linarith : 0 ≤ 9/2-2*r-3*σ)
      have n2 := mul_nonneg (by linarith : 0 ≤ σ) (by linarith : 0 ≤ 7/2*r-6)
      have n3 := mul_nonneg (by linarith : 0 ≤ r) (sq_nonneg e)
      linarith [(by linear_combination (r/4+e-1)*hr : r*(1-(r/2+e))^2 + (1/2-σ)*(3*(r/2+e)+6-5*r) = e*(9/2-2*r-3*σ) + σ*(7/2*r-6) + r*e^2)]
  have e : s*L - s*(r*(5-H)) = (C*(H-(r*C+s))+s*(L-2*C)-r) + (C-r*s)*(2*r-H) + (r*(1-C)^2 + s*(3*C+6-5*r)) := by
    linear_combination (2*s)*hr
  linarith
end

/-- **On a corner, from 13/4 on.** -/
theorem high_two {H : ℝ} (h1 : 13/4 ≤ H) (h2 : H < 2*√3) : IsLeast {L : ℝ | Fits 2 hexagon (rect L H)} (√3*(5-H)) := by
  obtain ⟨hr, r1, r2⟩ := three
  constructor
  · obtain ⟨u, t, g⟩ := corner_unit
    refine half u t (by nlinarith) (by linarith) ?_
    rw [g]; exact le_of_eq (by linear_combination (-(√3*(4-H)/2))*hr)
  · intro L hL
    obtain ⟨C, s, p, q, hu, s0, ht, p0, q0, hp, hq, h⟩ := centre hL
    obtain ⟨s1, C1, C2, C3⟩ := arc hr r1 r2 hu s0 ht
    obtain ⟨κ, hκ⟩ : ∃ κ, κ = (√3*C+s)/2 := ⟨_, rfl⟩
    obtain ⟨t, ht'⟩ : ∃ t, t = (C-√3*s)/2 := ⟨_, rfl⟩
    have hC : 2*C = √3*κ+t := by rw [hκ, ht']; linear_combination (-(C/2))*hr
    have hs : 2*s = κ-√3*t := by rw [hκ, ht']; linear_combination (-(s/2))*hr
    have hu' : κ^2+t^2 = 1 := by rw [hκ, ht']; linear_combination hu + (C^2/4+s^2/4)*hr
    have t1 : t ≤ 1/2 := by rw [ht']; nlinarith
    have k0 : 0.866 ≤ κ := by rw [hκ]; nlinarith
    rcases h with h | h | h
    · exact high_c hr r1 r2 hu s0 ht h2 hp hq h
    · refine high_a (p := p) (q := q) hr r1 r2 hu' (by linarith) t1 k0 h1 (by rw [← hC]; exact hp) (by rw [hκ]; linarith) (h.trans (le_of_eq ?_))
      rw [hκ, ht']; linear_combination (s/2*p - C/2*q)*hr
    · refine high_b (p := p) (q := q) hr r1 r2 hu' t1 k0 h1 (by rw [← hC]; exact hp) (by rw [hκ]; linarith) (h.trans (le_of_eq ?_))
      rw [hκ, ht']; ring

/-- Below 13/4 a pair turned a little from the corner position is narrower. -/
theorem high_below {H : ℝ} (h1 : 3 ≤ H) (h2 : H < 13/4) : ∃ L < √3*(5-H), Fits 2 hexagon (rect L H) := by
  obtain ⟨hr, r1, r2⟩ := three
  obtain ⟨t, ht⟩ : ∃ t, t = (13-4*H)/2 := ⟨_, rfl⟩
  obtain ⟨κ, hu, k0, k1, hk⟩ := root (s := t) (by linarith) (by linarith)
  have t0 : 0 ≤ t := by linarith
  have S0 : 0 ≤ (κ-√3*t)/2 := by linarith
  have ab := abs_of_nonneg S0
  have hw : √3*((√3*κ+t)/2)+(κ-√3*t)/2 = 2*κ := by linear_combination (κ/2)*hr
  refine narrower (C := (√3*κ+t)/2) (S := (κ-√3*t)/2) (by linear_combination hu + (κ^2/4+t^2/4)*hr) (by rw [ab]; nlinarith) (by nlinarith) (by rw [ab]; linarith) ?_
  have g := gain (r := √3) r2 (by linarith) hu (by linarith) (by linarith : 0 < 13-4*H) ht
  rw [ab, hw]
  have e : (√3*(5-H)-2*((√3*κ+t)/2))*(√3*((√3*κ+t)/2)-(κ-√3*t)/2)+(H-2*κ)*((√3*κ+t)/2+√3*((κ-√3*t)/2)) - 2*√3 = t*(13-4*H+2*(1-κ)) - 5*(√3*(1-κ)) + 2*(√3*t^2) := by
    linear_combination (-(√3^3/2) - 3*√3/2)*hu + (-(H*κ*√3/2) - 3*H*t/2 + 5*κ*√3/2 - κ*t/2 + √3*t^2/2 - √3/2 + 5*t)*hr
  linarith

/-! ## The exact ranges -/

/-- **Two flat hexagons.** The formula `5 - H/√3` gives the least width exactly for `5√3-6 ≤ H ≤ 7√3/4`, and at the two single heights `√3` and `5√3-3`. -/
theorem flat_two_iff {H : ℝ} : IsLeast {L : ℝ | Fits 2 hexagon (rect L H)} (5-H/√3) ↔ H = √3 ∨ (5*√3-6 ≤ H ∧ H ≤ 7*√3/4) ∨ H = 5*√3-3 := by
  obtain ⟨hr, r1, r2⟩ := three
  have r0 : 0 < √3 := by linarith
  have q : H/√3 = √3*H/3 := by rw [div_eq_iff r0.ne']; linear_combination (-(H/3))*hr
  constructor
  · rintro ⟨hf, hl⟩
    have no : ∀ L, Fits 2 hexagon (rect L H) → ¬ L < 5-H/√3 := fun L h => not_lt.2 (hl h)
    obtain ⟨w1, w2⟩ := one hf
    rcases w2.eq_or_lt with e | h1
    · exact Or.inl e.symm
    rcases lt_or_ge H 2 with h2 | h2
    · obtain ⟨L, a, b⟩ := below h1 h2; exact absurd a (no L b)
    rcases lt_or_ge H (5*√3-6) with h3 | h3
    · exact absurd (by rw [q]; nlinarith) (no _ (side h2))
    rcases le_or_gt H (7*√3/4) with h4 | h4
    · exact Or.inr (Or.inl ⟨h3, h4⟩)
    rcases lt_or_ge H (2*√3) with h5 | h5
    · obtain ⟨L, a, b⟩ := above h4 h5; exact absurd a (no L b)
    rcases lt_or_ge H (3*√3) with h6 | h6
    · exact absurd (by rw [q]; nlinarith) (no _ (flat_tower h5))
    have := not_lt.1 (no _ (tower (by linarith)))
    have e : 5-H/√3 = √3 := le_antisymm this w1
    rw [q] at e
    right; right; nlinarith
  · rintro (rfl | ⟨h1, h2⟩ | rfl)
    · rw [div_self r0.ne']; norm_num; exact least_low
    · have := hexagons_flat 0 h1 h2
      push_cast at this
      rwa [show ((0:ℝ)+1)*(3-H/√3)+2 = 5-H/√3 by ring] at this
    · rw [show 5-(5*√3-3)/√3 = √3 by rw [q]; linear_combination (-(5/3))*hr]
      exact ⟨tower (by linarith), fun L hL => (one hL).1⟩

/-- **Two hexagons on a corner.** Below the height `5-2/√3` the formula `√3*(5-H)` gives the least width exactly for `13/4 ≤ H < 2√3`. -/
theorem high_two_iff {H : ℝ} (h : H < 5-2/√3) : IsLeast {L : ℝ | Fits 2 hexagon (rect L H)} (√3*(5-H)) ↔ 13/4 ≤ H ∧ H < 2*√3 := by
  obtain ⟨hr, r1, r2⟩ := three
  have q : 2/√3 = 2*√3/3 := by rw [div_eq_iff (by linarith)]; linear_combination (-(2/3))*hr
  rw [q] at h
  refine ⟨fun ⟨hf, hl⟩ => ?_, fun ⟨h1, h2⟩ => high_two h1 h2⟩
  have no : ∀ L, Fits 2 hexagon (rect L H) → ¬ L < √3*(5-H) := fun L h => not_lt.2 (hl h)
  obtain ⟨-, w⟩ := one hf
  by_contra hc
  rcases lt_or_ge H (13/4) with h1 | h1
  · rcases lt_or_ge H 2 with h2 | h2
    · exact no _ (flat_side w) (by nlinarith)
    rcases lt_or_ge H 3 with h3 | h3
    · exact no _ (side h2) (by nlinarith)
    · obtain ⟨L, a, b⟩ := high_below h3 h1; exact no L b a
  · exact no _ (flat_tower (not_lt.1 fun h2 => hc ⟨h1, h2⟩)) (by nlinarith)

/-- No larger interval of heights will do for the first formula. -/
theorem flat_two_max {I : Set ℝ} (hI : I.OrdConnected) (sub : Icc (5*√3-6) (7*√3/4) ⊆ I) (all : ∀ H ∈ I, IsLeast {L : ℝ | Fits 2 hexagon (rect L H)} (5-H/√3)) :
    I = Icc (5*√3-6) (7*√3/4) := by
  obtain ⟨hr, r1, r2⟩ := three
  have a : 5*√3-6 ∈ I := sub ⟨le_rfl, by linarith⟩
  have b : 7*√3/4 ∈ I := sub ⟨by linarith, le_rfl⟩
  refine Subset.antisymm (fun H hH => ?_) sub
  rcases flat_two_iff.1 (all H hH) with h | h | h
  · rcases flat_two_iff.1 (all 2 (hI.out hH a ⟨by linarith, by linarith⟩)) with h | h | h
    · linarith
    · linarith [h.1]
    · linarith
  · exact h
  · rcases flat_two_iff.1 (all 5 (hI.out b hH ⟨by linarith, by linarith⟩)) with h | h | h
    · linarith
    · linarith [h.2]
    · linarith

/-- No larger interval of heights will do for the second formula. -/
theorem high_two_max {I : Set ℝ} (hI : I.OrdConnected) (sub : Ico (13/4) (2*√3) ⊆ I) (all : ∀ H ∈ I, IsLeast {L : ℝ | Fits 2 hexagon (rect L H)} (√3*(5-H))) :
    I = Ico (13/4) (2*√3) := by
  obtain ⟨hr, r1, r2⟩ := three
  have q : 2/√3 = 2*√3/3 := by rw [div_eq_iff (by linarith)]; linear_combination (-(2/3))*hr
  have a : (13/4:ℝ) ∈ I := sub ⟨le_rfl, by linarith⟩
  refine Subset.antisymm (fun H hH => ?_) sub
  rcases lt_or_ge H (5-2/√3) with h | h
  · exact (high_two_iff h).1 (all H hH)
  · rw [q] at h
    have := (high_two_iff (H := 3.5) (by rw [q]; linarith)).1 (all _ (hI.out a hH ⟨by norm_num, by linarith⟩))
    linarith [this.2]

/-! ## Close to the ends -/

/-- As close to both ends of `[5√3-6, 7√3/4]` as you like there are heights outside, with a strictly narrower packing. -/
theorem flat_two_near {ε : ℝ} (h : 0 < ε) : (∃ H, 5*√3-6-ε < H ∧ H < 5*√3-6 ∧ ∃ L < 5-H/√3, Fits 2 hexagon (rect L H)) ∧
    ∃ H, 7*√3/4 < H ∧ H < 7*√3/4+ε ∧ ∃ L < 5-H/√3, Fits 2 hexagon (rect L H) := by
  obtain ⟨hr, r1, r2⟩ := three
  have m1 := min_le_left (ε/2) (0.1:ℝ); have m2 := min_le_right (ε/2) (0.1:ℝ)
  have m0 : 0 < min (ε/2) (0.1:ℝ) := lt_min (by linarith) (by norm_num)
  generalize min (ε/2) (0.1:ℝ) = δ at *
  refine ⟨⟨5*√3-6-δ, by linarith, by linarith, 2*√3, ?_, side (by linarith)⟩, ⟨7*√3/4+δ, by linarith, by linarith, above (by linarith) (by linarith)⟩⟩
  rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', div_lt_iff₀ (by linarith)]
  nlinarith
/-- The same for `[13/4, 2√3)`. Its upper end is not included: at `2√3` two flat hexagons on top of each other are narrower. -/
theorem high_two_near {ε : ℝ} (h : 0 < ε) : (∃ H, 13/4-ε < H ∧ H < 13/4 ∧ ∃ L < √3*(5-H), Fits 2 hexagon (rect L H)) ∧
    ∃ L < √3*(5-2*√3), Fits 2 hexagon (rect L (2*√3)) := by
  obtain ⟨hr, r1, r2⟩ := three
  have m1 := min_le_left (ε/2) (0.1:ℝ); have m2 := min_le_right (ε/2) (0.1:ℝ)
  have m0 : 0 < min (ε/2) (0.1:ℝ) := lt_min (by linarith) (by norm_num)
  generalize min (ε/2) (0.1:ℝ) = δ at *
  exact ⟨⟨13/4-δ, by linarith, by linarith, high_below (by linarith) (by linarith)⟩, 2, by linarith, flat_tower le_rfl⟩
/-- Strictly above `2√3`, as close to it as you like, there are heights with a strictly narrower packing. -/
theorem high_two_right {ε : ℝ} (h : 0 < ε) : ∃ H, 2*√3 < H ∧ H < 2*√3+ε ∧ ∃ L < √3*(5-H), Fits 2 hexagon (rect L H) := by
  obtain ⟨hr, r1, r2⟩ := three
  have m1 := min_le_left (ε/2) (0.1:ℝ); have m2 := min_le_right (ε/2) (0.1:ℝ)
  have m0 : 0 < min (ε/2) (0.1:ℝ) := lt_min (by linarith) (by norm_num)
  generalize min (ε/2) (0.1:ℝ) = δ at *
  exact ⟨2*√3+δ, by linarith, by linarith, 2, by nlinarith, flat_tower (by linarith)⟩

/-! ## The second formula at every height -/

/-- Like `half`, with the turn to the other side: the two hexagons face each other with the sides that were level. -/
theorem half' {C s L H : ℝ} (hu : C^2+s^2 = 1) (s0 : 0 ≤ s) (C0 : 0 < C) (ht : √3*s ≤ C) (hL : 2*C ≤ L) (hH : √3*C+s ≤ H)
    (far : √3 ≤ C*(H-(√3*C+s))+s*(L-2*C)) : Fits 2 hexagon (rect L H) := by
  have ab : |(-s)| = s := by rw [abs_neg, abs_of_nonneg s0]
  refine pair (C := C) (S := -s) (a := s) (b := C) (m := √3/2) ⟨C, (√3*C+s)/2⟩ ⟨L-C, H-(√3*C+s)/2⟩ (by rwa [neg_sq]) (by rwa [ab]) ?_ ?_ (Or.inr C0.ne')
    (fun x y h => by have := h.1; rwa [show C*y - -s*x = s*x+C*y by ring] at this) (by simp only; linarith) <;>
    rw [ab] <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only <;> linarith

/-- Below the height 4 two hexagons on top of each other, turned a little, are narrower. This includes the height `5-2/√3`, where the formula gives 2 and two flat hexagons on top of each other are exactly as wide. -/
theorem high_tower {H : ℝ} (h1 : 15/4 ≤ H) (h2 : H < 4) : ∃ L < √3*(5-H), Fits 2 hexagon (rect L H) := by
  obtain ⟨hr, r1, r2⟩ := three
  obtain ⟨t, ht⟩ : ∃ t, t = √3*(4-H)/2 := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; have := mul_pos (by linarith : 0 < √3) (sub_pos.2 h2); linarith
  have t1 : t ≤ 1/4 := by nlinarith
  obtain ⟨κ, hu, k0, k1, hk⟩ := root t0.le (by linarith)
  have k : (1-κ)*1.866 ≤ t^2 := by nlinarith
  have m1 := mul_le_mul_of_nonneg_left k (by linarith : 0 ≤ √3)
  have m2 := mul_nonneg t0.le (by linarith : 0 ≤ 4*H-15)
  have m3 := mul_nonneg (sub_nonneg.2 r1.le) (sq_nonneg t)
  have m4 : t^2 ≤ t/4 := by nlinarith
  have m5 := mul_le_mul_of_nonneg_left k1 (by linarith : 0 ≤ √3)
  have m6 : √3*κ ≤ √3 := by linarith
  have hw : √3*((√3*κ+t)/2)+(κ-√3*t)/2 = 2*κ := by linear_combination (κ/2)*hr
  have m7 := mul_nonneg (by linarith [mul_nonneg (by linarith : 0 ≤ √3) t0.le] : 0 ≤ 1-(κ-√3*t)/2-1/2) (sq_nonneg t)
  refine ⟨√3*(5-H)-t^2, by have := pow_pos t0 2; linarith, half' (C := (√3*κ+t)/2) (s := (κ-√3*t)/2) (by linear_combination hu + (κ^2/4+t^2/4)*hr) (by linarith) (by nlinarith) (by nlinarith) (by linarith) (by rw [hw]; linarith) ?_⟩
  rw [hw]
  have e : (√3*κ+t)/2*(H-2*κ)+(κ-√3*t)/2*(√3*(5-H)-t^2-2*((√3*κ+t)/2)) - √3 = (t*(4*H-15) - 5*(√3*(1-κ)) + 4*(√3*t^2))/2 - (κ-√3*t)/2*t^2 := by
    linear_combination (-(3*√3/2))*hu + (-(t*(5-H)/2) + κ*t/2)*hr
  linarith

/-- **Two hexagons on a corner, every height.** The formula `√3*(5-H)` gives the least width exactly for `13/4 ≤ H < 2√3` and at the single height 4. -/
theorem high_two_all {H : ℝ} : IsLeast {L : ℝ | Fits 2 hexagon (rect L H)} (√3*(5-H)) ↔ (13/4 ≤ H ∧ H < 2*√3) ∨ H = 4 := by
  obtain ⟨hr, r1, r2⟩ := three
  constructor
  · intro h
    rcases lt_or_ge H (5-2/√3) with h1 | h1
    · exact Or.inl ((high_two_iff h1).1 h)
    right
    rw [show 2/√3 = 2*√3/3 by rw [div_eq_iff (by linarith)]; linear_combination (-(2/3))*hr] at h1
    rcases lt_trichotomy H 4 with h2 | h2 | h2
    · obtain ⟨L, a, b⟩ := high_tower (by linarith) h2
      exact absurd a (not_lt.2 (h.2 b))
    · exact h2
    · have := (one h.1).1
      nlinarith
  · rintro (⟨h1, h2⟩ | rfl)
    · exact high_two h1 h2
    · rw [show √3*(5-4) = √3 by ring]
      exact ⟨tower le_rfl, fun L hL => (one hL).1⟩
end Rows.HexTwo
