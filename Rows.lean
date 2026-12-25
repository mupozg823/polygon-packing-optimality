import PackAudit.Shapes
import Mathlib.Topology.Algebra.Module.FiniteDimension
/-!
# One row of points

The proofs behind the last four statements of `Theory.lean`. `Optima.lean` proves single values with certificates. Here one short argument gives
the exact minimum for every number of pieces, with no certificate. `THEORY.md` explains it in words.
-/
open Real Packing Set
namespace Rows

/-- The rectangle of width `a` and height `b` with a corner at 0. `rect (2*s) s` is the container `dom s`, `rect s s` is `squ s`. -/
def rect (a b : ℝ) : Set ℂ := {z | 0 ≤ z.re ∧ z.re ≤ a ∧ 0 ≤ z.im ∧ z.im ≤ b}

/-- **The row lemma.** Suppose that every copy of `K` in the rectangle `rect L H` contains in its interior an open segment of length `δ`
on the line at height `y`, which ends at least `e` from the left wall and starts at least `e` from the right wall.
Then `n + 2` copies need `L ≥ n*δ + 2*e`. Nothing is asked of the shape `K`. -/
theorem row_bound {K : Set ℂ} {L H y δ e : ℝ} (hδ : 0 < δ) {n : ℕ}
    (chord : ∀ f : ℂ ≃ᵢ ℂ, f '' K ⊆ rect L H → ∃ x, e ≤ x + δ ∧ x ≤ L - e ∧ ∀ t, x < t → t < x + δ → (⟨t, y⟩ : ℂ) ∈ interior (f '' K))
    (h : Fits (n+2) K (rect L H)) : n*δ + 2*e ≤ L := by
  by_contra! hL
  obtain ⟨f, hin, hd⟩ := h
  -- slightly closer points, slightly nearer to the walls
  set g := n*δ + 2*e - L with hg
  have g0 : 0 < g := by linarith
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨η, η0, hη, hηδ⟩ : ∃ η, 0 < η ∧ (n+2)*η < g ∧ η < δ := by
    refine ⟨min (g/(2*(n+2))) (δ/2), lt_min (by positivity) (by linarith), ?_, (min_le_right _ _).trans_lt (by linarith)⟩
    calc (n+2)*min (g/(2*(n+2))) (δ/2) ≤ (n+2)*(g/(2*(n+2))) := by gcongr; exact min_le_left _ _
      _ = g/2 := by field_simp
      _ < g := by linarith
  let p : ℕ → ℝ := fun j => (e-η) + j*(δ-η)
  have hit : ∀ i, ∃ j : Fin (n+1), (⟨p j, y⟩ : ℂ) ∈ interior (f i '' K) := by
    intro i
    obtain ⟨x, h1, h2, h3⟩ := chord (f i) (hin i)
    have last : x < p n := by
      have : p n = (e-η) + n*(δ-η) := rfl
      rw [this]; nlinarith
    classical
    have ex : ∃ j, x < p j := ⟨n, last⟩
    refine ⟨⟨Nat.find ex, Nat.lt_succ_of_le (Nat.find_min' ex last)⟩, h3 _ (Nat.find_spec ex) ?_⟩
    change p (Nat.find ex) < x + δ
    rcases Nat.eq_zero_or_pos (Nat.find ex) with h0 | h0
    · rw [h0]; have : p 0 = e-η := by simp [p]
      rw [this]; linarith
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
      have := Nat.find_min ex (m := m) (by omega)
      rw [hm]
      have e1 : p (m+1) = p m + (δ-η) := by simp only [p]; push_cast; ring
      change p (m+1) < _
      rw [e1]; linarith
  choose j hj using hit
  obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt j (by simp)
  exact Set.disjoint_left.1 (hd a b hab) (hj a) (he ▸ hj b)

/-- A set on one side of a line has its interior strictly on that side. -/
theorem strict_side {A : Set ℂ} {a b c : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) (h : ∀ z ∈ A, a*z.re + b*z.im ≤ c) :
    ∀ z ∈ interior A, a*z.re + b*z.im < c := by
  let φ : ℂ →L[ℝ] ℝ := a • Complex.reCLM + b • Complex.imCLM
  have hφ : ∀ z, φ z = a*z.re + b*z.im := fun z => by simp [φ]
  have sq : 0 < a*a + b*b := by
    rcases hab with h | h
    · have := mul_self_pos.2 h; nlinarith [mul_self_nonneg b]
    · have := mul_self_pos.2 h; nlinarith [mul_self_nonneg a]
  have sur : Function.Surjective φ := fun t => ⟨⟨t/(a*a+b*b)*a, t/(a*a+b*b)*b⟩, by
    rw [hφ, show a*(t/(a*a+b*b)*a) + b*(t/(a*a+b*b)*b) = t/(a*a+b*b)*(a*a+b*b) by ring, div_mul_cancel₀ _ sq.ne']⟩
  have op : IsOpen (φ '' interior A) := (φ.toLinearMap.isOpenMap_of_finiteDimensional sur) _ isOpen_interior
  have sub : φ '' interior A ⊆ Iio c := by
    rw [← interior_Iic]
    refine interior_maximal ?_ op
    rintro _ ⟨z, hz, rfl⟩
    rw [hφ]; exact h z (interior_subset hz)
  intro z hz
  have := sub ⟨z, hz, rfl⟩
  rwa [hφ] at this

/-! ## Regular octagons -/

theorem oct_mem {z : ℂ} : z ∈ octagon ↔ |z.re| ≤ (1+√2)/2 ∧ |z.im| ≤ (1+√2)/2 ∧ |z.re+z.im| ≤ 1+√2/2 ∧ |z.re-z.im| ≤ 1+√2/2 := by
  rw [octagon_eq]; rfl

section
variable {r C S d A B : ℝ}

theorem small_bounds (r1 : 1.4142 < r) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hC : (1+r)*S ≤ C) : C ≤ 1 ∧ S ≤ 0.383 ∧ 0.92 ≤ C ∧ C ≤ 1 - S^2/2 := by
  have h : 2.4142*S ≤ C := by nlinarith
  have h' : (2.4142*S)*(2.4142*S) ≤ C*C := mul_self_le_mul_self (by linarith) h
  have C1 : C ≤ 1 := by nlinarith
  have S1 : S ≤ 0.383 := by nlinarith
  exact ⟨C1, S1, by nlinarith, by nlinarith⟩

theorem small1 (r1 : 1.4142 < r) (r2 : r < 1.4143) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hC : (1+r)*S ≤ C)
    (d2 : d ≤ 3+2*r-11/3) (hA : A < d) (hB : B ≤ 3+2*r-d - (1+r)*C - S) : A*C + B*S < 1+r := by
  obtain ⟨C1, S1, C0, C2⟩ := small_bounds r1 hu hS hC
  have a1 := mul_le_mul_of_nonneg_right hB hS
  have a2 := mul_le_mul_of_nonneg_right hA.le (by linarith : 0 ≤ C)
  have a3 := mul_le_mul_of_nonneg_right d2 (by linarith : 0 ≤ C-S)
  have a4 : 0 ≤ (r-1.4142)*(C*S) := mul_nonneg (by linarith) (mul_nonneg (by linarith) hS)
  have a5 : (3+2*r-11/3)*C ≤ 2.162*C := by nlinarith
  have a6 : C*(2.162-2.4142*S) ≤ (1-S^2/2)*(2.162-2.4142*S) := mul_le_mul_of_nonneg_right C2 (by linarith)
  have a7 : 0 ≤ (0.383-S)*(S*(0.383-S)) := mul_nonneg (by linarith) (mul_nonneg hS (by linarith))
  nlinarith

theorem small2 (r1 : 1.4142 < r) (r2 : r < 1.4143) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hC : (1+r)*S ≤ C)
    (d1 : (1+r)/2 ≤ d) (hA : A < d) (hB : B ≤ 3+2*r-d - (1+r)*C - S) : A*S + B*C < 1+r := by
  obtain ⟨C1, S1, C0, C2⟩ := small_bounds r1 hu hS hC
  have a1 := mul_le_mul_of_nonneg_right hB (by linarith : 0 ≤ C)
  have a2 := mul_le_mul_of_nonneg_right hA.le hS
  have a3 := mul_le_mul_of_nonneg_right d1 (by linarith : 0 ≤ C-S)
  have a4 : (1-C)*S ≤ 0.08*0.383 := by nlinarith
  have a5 : 0 ≤ (1-C)*(1-C) := mul_self_nonneg _
  have e : (1+r)/2*S + (3+2*r-(1+r)/2 - (1+r)*C - S)*C = (1+r) - (1-r)*(-1)/2 + (r-1)/2*S + (1-C)*S + (r-1)/2*(1-C) - (1+r)*((1-C)*(1-C)) := by ring
  nlinarith

theorem small3 (r1 : 1.4142 < r) (r2 : r < 1.4143) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hC : (1+r)*S ≤ C)
    (d2 : d ≤ 3+2*r-11/3) (hA : A < d) (hB : B ≤ 3+2*r-d - (1+r)*C - S) : A*(C+S) + B*(C-S) < 2+r := by
  obtain ⟨C1, S1, C0, C2⟩ := small_bounds r1 hu hS hC
  have a1 := mul_le_mul_of_nonneg_right hB (by linarith : 0 ≤ C-S)
  have a2 := mul_lt_mul_of_pos_right hA (by linarith : 0 < C+S)
  set t := 11/3 - (1+r) - (1+r)/2 + (3+2*r-11/3-d) with ht
  have t0 : 0.045 ≤ t := by linarith
  -- the angle must not pay for itself: this is where the lower end of the range of heights enters
  have key : (1-C)*((2+r)*C - (1+r) - r*S) ≤ 2*S*t := by
    have h1 : (1-C)*(1+C) = S^2 := by linarith
    have h2 : S*(1 - 1.4142*S - 1.7*S^2) ≤ 0.17 := by nlinarith [mul_nonneg hS (sq_nonneg (S-0.3)), sq_nonneg (S-0.3)]
    have h4 : (2+r)*C - (1+r) - r*S ≤ 1 - 1.4142*S - 1.7*S^2 := by nlinarith
    have h5 : (1-C)*(1+C)*((2+r)*C - (1+r) - r*S) ≤ S*0.17 := by
      rw [h1]
      have := mul_le_mul_of_nonneg_left h4 (sq_nonneg S)
      have := mul_le_mul_of_nonneg_left h2 hS
      linarith
    have h6 : S*0.17 ≤ 2*S*t*(1+C) := by
      have : 0.17 ≤ 2*t*(1+C) := by nlinarith
      nlinarith
    have h7 : (1-C)*((2+r)*C - (1+r) - r*S)*(1+C) ≤ 2*S*t*(1+C) := by linarith
    exact le_of_mul_le_mul_right h7 (by linarith)
  have e : d*(C+S) + (3+2*r-d - (1+r)*C - S)*(C-S) = 2+r + (1-C)*((2+r)*C - (1+r) - r*S) - 2*S*t + (C^2+S^2-1) := by rw [ht]; ring
  linarith

theorem small4 (r1 : 1.4142 < r) (r2 : r < 1.4143) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hC : (1+r)*S ≤ C)
    (d1 : (1+r)/2 ≤ d) (hA : A < d) (hB : B ≤ 3+2*r-d - (1+r)*C - S) : A*(C-S) + B*(C+S) < 2+r := by
  obtain ⟨C1, S1, C0, C2⟩ := small_bounds r1 hu hS hC
  have a1 := mul_le_mul_of_nonneg_right hB (by linarith : 0 ≤ C+S)
  have a2 := mul_lt_mul_of_pos_right hA (by linarith : 0 < C-S)
  have b1 : r*C ≤ 1.4143 := by nlinarith
  have b2 : (2+r)*S ≤ 1.4 := by nlinarith
  have key : 0 ≤ (1-C)*((3+r) - r*C - (2+r)*S) := mul_nonneg (by linarith) (by linarith)
  have a3 := mul_nonneg hS (by linarith : 0 ≤ d-(1+r)/2)
  have e : d*(C-S) + (3+2*r-d - (1+r)*C - S)*(C+S) = 2+r - (1-C)*((3+r) - r*C - (2+r)*S) - 2*(S*(d-(1+r)/2)) - (C^2+S^2-1) := by ring
  linarith
end

/-- The same four inequalities for every angle up to 45°, with signs. The second half of the range follows from the first by an eighth of a turn. -/
theorem cover {r C S d a b : ℝ} (hr : r^2 = 2) (r1 : 1.4142 < r) (r2 : r < 1.4143) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C)
    (d1 : (1+r)/2 ≤ d) (d2 : d ≤ 3+2*r-11/3) (ha : 2*|a| < d) (hb : 2*|b| ≤ 3+2*r-d - (1+r)*C - S) :
    C * |a| + S * |b| < (1+r)/2 ∧ S * |a| + C * |b| < (1+r)/2 ∧ (C+S) * |a| + (C-S) * |b| < 1+r/2 ∧ (C-S) * |a| + (C+S) * |b| < 1+r/2 := by
  rcases le_total ((1+r)*S) C with h | h
  · have q1 := small1 r1 r2 hu hS h d2 ha hb
    have q2 := small2 r1 r2 hu hS h d1 ha hb
    have q3 := small3 r1 r2 hu hS h d2 ha hb
    have q4 := small4 r1 r2 hu hS h d1 ha hb
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · -- C' = (C+S)/r, S' = (C-S)/r, written with r/2 in place of 1/r
    have hu' : (r/2*(C+S))^2 + (r/2*(C-S))^2 = 1 := by linear_combination (C^2+S^2)/2*hr + hu
    have hS' : 0 ≤ r/2*(C-S) := mul_nonneg (by linarith) (by linarith)
    have hC' : (1+r)*(r/2*(C-S)) ≤ r/2*(C+S) := by
      have : 0 ≤ r/2*((C+S)-(1+r)*(C-S)) := by
        refine mul_nonneg (by linarith) ?_
        have e : r*((C+S)-(1+r)*(C-S)) = 2*((1+r)*S-C) := by linear_combination (S-C)*hr
        nlinarith
      linarith
    have hb' : 2*|b| ≤ 3+2*r-d - (1+r)*(r/2*(C+S)) - r/2*(C-S) := by
      have e : (1+r)*(r/2*(C+S)) + r/2*(C-S) = (1+r)*C + S := by linear_combination (C+S)/2*hr
      linarith
    have q1 := small1 r1 r2 hu' hS' hC' d2 ha hb'
    have q2 := small2 r1 r2 hu' hS' hC' d1 ha hb'
    have q3 := small3 r1 r2 hu' hS' hC' d2 ha hb'
    have q4 := small4 r1 r2 hu' hS' hC' d1 ha hb'
    have r0 : 0 < r := by linarith
    refine ⟨?_, ?_, ?_, ?_⟩ <;> refine lt_of_mul_lt_mul_left ?_ r0.le
    · have e : r*(1+r)/2 = 1 + r/2 := by linear_combination hr/2
      nlinarith
    · have e : r*(1+r)/2 = 1 + r/2 := by linear_combination hr/2
      nlinarith
    · have e : r*((C+S) * |a|+(C-S) * |b|) = 2 * |a| * (r/2*(C+S)) + 2 * |b| * (r/2*(C-S)) := by ring
      have e' : r*(1+r/2) = 1+r := by linear_combination hr/2
      rw [e, e']; exact q1
    · have e : r*((C-S) * |a|+(C+S) * |b|) = 2 * |a| * (r/2*(C-S)) + 2 * |b| * (r/2*(C+S)) := by ring
      have e' : r*(1+r/2) = 1+r := by linear_combination hr/2
      rw [e, e']; exact q2

/-- Strict form of `Oct4.Oct`: the open octagon turned by (C,S) about c. -/
def In (C S : ℝ) (a b : ℝ) : Prop := |C*a+S*b| < (1+√2)/2 ∧ |C*b-S*a| < (1+√2)/2 ∧ |(C-S)*a+(C+S)*b| < 1+√2/2 ∧ |(C+S)*a-(C-S)*b| < 1+√2/2

/-- All angles: only the sizes of cosine and sine matter. -/
theorem cover_all {C S d a b : ℝ} (hu : C^2+S^2 = 1) (d1 : (1+√2)/2 ≤ d) (d2 : d ≤ 3+2*√2-11/3) (ha : 2*|a| < d)
    (hb : 2*|b| ≤ 3+2*√2-d - (1+√2) * |C| - |S|) (hb' : 2*|b| ≤ 3+2*√2-d - (1+√2) * |S| - |C|) : In C S a b := by
  have hr : √2^2 = 2 := sq_sqrt (by norm_num)
  have r1 : 1.4142 < √2 := by rw [lt_sqrt (by norm_num)]; norm_num
  have r2 : √2 < 1.4143 := by rw [sqrt_lt' (by norm_num)]; norm_num
  have h1 : |C|^2 + |S|^2 = 1 := by rwa [sq_abs, sq_abs]
  have tri : ∀ x y : ℝ, |x*a+y*b| ≤ |x| * |a| + |y| * |b| := fun x y => by rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
  have t1 := tri C S
  have t2 := tri (-S) C
  have t3 := tri (C-S) (C+S)
  have t4 := tri (C+S) (-(C-S))
  rw [abs_neg] at t2 t4
  rw [show -S*a+C*b = C*b-S*a by ring] at t2
  rw [show (C+S)*a+(-(C-S))*b = (C+S)*a-(C-S)*b by ring] at t4
  have pm : (|C+S| = |C|+|S| ∧ |C-S| = |(|C|-|S|)|) ∨ (|C-S| = |C|+|S| ∧ |C+S| = |(|C|-|S|)|) := by
    rcases abs_cases C with ⟨e, _⟩ | ⟨e, _⟩ <;> rcases abs_cases S with ⟨f, _⟩ | ⟨f, _⟩ <;> rw [e, f]
    · left; exact ⟨abs_of_nonneg (by linarith), rfl⟩
    · right; exact ⟨by rw [abs_of_nonneg (by linarith)]; ring, by ring_nf⟩
    · right; refine ⟨by rw [abs_of_nonpos (by linarith)]; ring, ?_⟩; rw [← abs_neg]; ring_nf
    · left; refine ⟨by rw [abs_of_nonpos (by linarith)]; ring, ?_⟩; rw [← abs_neg]; ring_nf
  rcases le_total |S| |C| with h | h
  · obtain ⟨q1, q2, q3, q4⟩ := cover hr r1 r2 h1 (abs_nonneg S) h d1 d2 ha hb
    rw [abs_of_nonneg (by linarith : 0 ≤ |C|-|S|)] at pm
    rcases pm with ⟨e, f⟩ | ⟨e, f⟩ <;> rw [e, f] at t3 t4 <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · obtain ⟨q1, q2, q3, q4⟩ := cover hr r1 r2 (by linarith) (abs_nonneg C) h d1 d2 ha hb'
    rw [abs_of_nonpos (by linarith : |C|-|S| ≤ 0)] at pm
    rcases pm with ⟨e, f⟩ | ⟨e, f⟩ <;> rw [e, f] at t3 t4 <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- A placed octagon in coordinates. -/
theorem placed (f : ℂ ≃ᵢ ℂ) : ∃ C S : ℝ, ∃ c : ℂ, C^2+S^2 = 1 ∧ ∀ z, z ∈ f '' octagon ↔ Oct4.Oct C S (xy c) (xy z) := by
  obtain ⟨b, t, c, h⟩ := iso_move f
  refine ⟨cos t, sin t, xy.symm c, cos_sq_add_sin_sq t, fun z => ?_⟩
  rw [xy.apply_symm_apply, ← xy.injective.mem_set_image, image_octagon h, Oct4.image_eq]; rfl

theorem in_interior {f : ℂ ≃ᵢ ℂ} {C S : ℝ} {c : ℂ} (h : ∀ z, z ∈ f '' octagon ↔ Oct4.Oct C S (xy c) (xy z)) {z : ℂ}
    (hz : In C S (z.re-c.re) (z.im-c.im)) : z ∈ interior (f '' octagon) := by
  refine mem_interior.2 ⟨{z | In C S (z.re-c.re) (z.im-c.im)}, fun w hw => (h w).2 ⟨hw.1.le, hw.2.1.le, hw.2.2.1.le, hw.2.2.2.le⟩, ?_, hz⟩
  have o : ∀ (g : ℂ → ℝ) (m : ℝ), Continuous g → IsOpen {z | |g z| < m} := fun g m hg => isOpen_lt hg.abs continuous_const
  have cr := Complex.continuous_re; have ci := Complex.continuous_im
  exact (o (fun z => C*(z.re-c.re)+S*(z.im-c.im)) _ (by fun_prop)).inter ((o (fun z => C*(z.im-c.im)-S*(z.re-c.re)) _ (by fun_prop)).inter
    ((o (fun z => (C-S)*(z.re-c.re)+(C+S)*(z.im-c.im)) _ (by fun_prop)).inter (o (fun z => (C+S)*(z.re-c.re)-(C-S)*(z.im-c.im)) _ (by fun_prop))))

/-- How far an octagon in the rectangle stays from the four walls. -/
theorem room {f : ℂ ≃ᵢ ℂ} {C S L H : ℝ} {c : ℂ} (hu : C^2+S^2 = 1) (h : ∀ z, z ∈ f '' octagon ↔ Oct4.Oct C S (xy c) (xy z))
    (hin : f '' octagon ⊆ rect L H) : ∀ m, (m = ((1+√2) * |C| + |S|)/2 ∨ m = ((1+√2) * |S| + |C|)/2) →
      m ≤ c.re ∧ c.re ≤ L-m ∧ m ≤ c.im ∧ c.im ≤ H-m := by
  have s0 : 0 < √2 := by positivity
  have sg : ∀ x : ℝ, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ σ*x = |x| := fun x => by
    rcases abs_cases x with ⟨e, _⟩ | ⟨e, _⟩
    · exact ⟨1, Or.inl rfl, by rw [e]; ring⟩
    · exact ⟨-1, Or.inr rfl, by rw [e]; ring⟩
  -- the point with local coordinates (p, q)
  have pt : ∀ p q : ℝ, |p| ≤ (1+√2)/2 → |q| ≤ (1+√2)/2 → |p+q| ≤ 1+√2/2 → |p-q| ≤ 1+√2/2 →
      0 ≤ c.re + (C*p-S*q) ∧ c.re + (C*p-S*q) ≤ L ∧ 0 ≤ c.im + (S*p+C*q) ∧ c.im + (S*p+C*q) ≤ H := by
    intro p q h1 h2 h3 h4
    have : (⟨c.re + (C*p-S*q), c.im + (S*p+C*q)⟩ : ℂ) ∈ f '' octagon := by
      rw [h]
      simp only [Oct4.Oct, xy_apply]
      have e1 : C*(c.re+(C*p-S*q)-c.re)+S*(c.im+(S*p+C*q)-c.im) = p := by linear_combination p*hu
      have e2 : C*(c.im+(S*p+C*q)-c.im)-S*(c.re+(C*p-S*q)-c.re) = q := by linear_combination q*hu
      have e3 : (C-S)*(c.re+(C*p-S*q)-c.re)+(C+S)*(c.im+(S*p+C*q)-c.im) = p+q := by linear_combination e1+e2
      have e4 : (C+S)*(c.re+(C*p-S*q)-c.re)-(C-S)*(c.im+(S*p+C*q)-c.im) = p-q := by linear_combination e1-e2
      rw [e1, e2, e3, e4]; exact ⟨h1, h2, h3, h4⟩
    exact hin this
  obtain ⟨σ, hσ, eσ⟩ := sg C
  obtain ⟨τ, hτ, eτ⟩ := sg S
  have big : ∀ x y : ℝ, (x = 1 ∨ x = -1) → (y = 1 ∨ y = -1) → |x*((1+√2)/2)| ≤ (1+√2)/2 ∧ |y/2| ≤ (1+√2)/2 ∧ |x*((1+√2)/2)+y/2| ≤ 1+√2/2 ∧ |x*((1+√2)/2)-y/2| ≤ 1+√2/2 := by
    rintro x y (rfl | rfl) (rfl | rfl) <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith
  have use1 : ∀ x y : ℝ, (x = 1 ∨ x = -1) → (y = 1 ∨ y = -1) → _ := fun x y hx hy =>
    let ⟨a, b, c, d⟩ := big x y hx hy; pt (x*((1+√2)/2)) (y/2) a b c d
  have use2 : ∀ x y : ℝ, (x = 1 ∨ x = -1) → (y = 1 ∨ y = -1) → _ := fun x y hx hy =>
    let ⟨a, b, c, d⟩ := big y x hy hx
    pt (x/2) (y*((1+√2)/2)) b a (by rw [add_comm]; exact c) (by rw [abs_sub_comm]; exact d)
  have nσ : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> simp
  have nτ : -τ = 1 ∨ -τ = -1 := by rcases hτ with rfl | rfl <;> simp
  rintro m (rfl | rfl)
  · have x1 := use1 (-σ) τ nσ hτ
    have x2 := use1 σ (-τ) hσ nτ
    have y1 := use2 (-τ) (-σ) nτ nσ
    have y2 := use2 τ σ hτ hσ
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
  · have x1 := use2 (-σ) τ nσ hτ
    have x2 := use2 σ (-τ) hσ nτ
    have y1 := use1 (-τ) (-σ) nτ nσ
    have y2 := use1 τ σ hτ hσ
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- **Octagons in a rectangle, for every number of them.** Let the rectangle have height `H` with `11/3 ≤ H ≤ (5+3√2)/2`.
The least width that holds `n + 1` regular octagons of side 1 is `n*(3+2√2-H) + 1+√2`. -/
theorem octagons (n : ℕ) {H : ℝ} (h1 : 11/3 ≤ H) (h2 : H ≤ (5+3*√2)/2) :
    IsLeast {L : ℝ | Fits (n+1) octagon (rect L H)} (n*(3+2*√2-H) + (1+√2)) := by
  have hr : √2^2 = 2 := sq_sqrt (by norm_num)
  have r1 : 1.4142 < √2 := by rw [lt_sqrt (by norm_num)]; norm_num
  have r2 : √2 < 1.4143 := by rw [sqrt_lt' (by norm_num)]; norm_num
  obtain ⟨d, hd⟩ : ∃ d, d = 3+2*√2-H := ⟨_, rfl⟩
  have d1 : (1+√2)/2 ≤ d := by linarith
  have d2 : d ≤ 3+2*√2-11/3 := by linarith
  rw [← hd]
  constructor
  · -- the zigzag
    let c : ℕ → ℂ := fun i => ⟨(1+√2)/2 + i*d, if Even i then (1+√2)/2 else H-(1+√2)/2⟩
    have inv : ∀ (w z : ℂ), z ∈ (IsometryEquiv.addRight w) '' octagon ↔ z - w ∈ octagon := by
      intro w z; constructor
      · rintro ⟨x, hx, rfl⟩; simpa using hx
      · intro h; exact ⟨z-w, h, by simp⟩
    have im : ∀ i, (c i).im = (1+√2)/2 ∨ (c i).im = H-(1+√2)/2 := fun i => by
      by_cases h : Even i
      · left; simp [c, h]
      · right; simp [c, h]
    refine ⟨fun i => IsometryEquiv.addRight (c i), fun i => ?_, ?_⟩
    · intro z hz
      obtain ⟨a, b, -, -⟩ := oct_mem.1 ((inv _ _).1 hz)
      rw [abs_le] at a b
      simp only [Complex.sub_re, Complex.sub_im] at a b
      have i1 : ((i:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 i.2
      have i0 : (0:ℝ) ≤ ((i:ℕ):ℝ) := Nat.cast_nonneg _
      have p1 := mul_le_mul_of_nonneg_right i1 (by linarith : 0 ≤ d)
      have p0 := mul_nonneg i0 (by linarith : 0 ≤ d)
      have e : (c i).re = (1+√2)/2 + ((i:ℕ):ℝ)*d := rfl
      rw [e] at a
      refine ⟨by linarith, by linarith, ?_, ?_⟩ <;> rcases im i with h | h <;> rw [h] at b <;> linarith
    · have main : ∀ i j : ℕ, i < j → Disjoint (interior ((IsometryEquiv.addRight (c i)) '' octagon)) (interior ((IsometryEquiv.addRight (c j)) '' octagon)) := by
        intro i j hij
        rw [Set.disjoint_left]
        intro z hz hz'
        have side : ∀ (k : ℕ) (a b m : ℝ), (a ≠ 0 ∨ b ≠ 0) → (∀ w ∈ octagon, a*w.re+b*w.im ≤ m) → z ∈ interior ((IsometryEquiv.addRight (c k)) '' octagon) →
            a*(z.re-(c k).re) + b*(z.im-(c k).im) < m := by
          intro k a b m hab hw hk
          have := strict_side (c := m + (a*(c k).re + b*(c k).im)) hab (fun w hw' => by
            have := hw _ ((inv _ _).1 hw')
            simp only [Complex.sub_re, Complex.sub_im] at this
            linarith) z hk
          linarith
        have ei : (c i).re = (1+√2)/2 + (i:ℝ)*d := rfl
        have ej : (c j).re = (1+√2)/2 + (j:ℝ)*d := rfl
        rcases Nat.lt_or_ge (i+1) j with h | h
        · -- two or more steps apart: a vertical line
          have a := side i 1 0 ((1+√2)/2) (by simp) (fun w hw => by have := (abs_le.1 (oct_mem.1 hw).1).2; linarith) hz
          have b := side j (-1) 0 ((1+√2)/2) (by simp) (fun w hw => by have := (abs_le.1 (oct_mem.1 hw).1).1; linarith) hz'
          have h' : (i:ℝ)+2 ≤ j := by exact_mod_cast h
          have := mul_le_mul_of_nonneg_right h' (by linarith : 0 ≤ d)
          rw [ei] at a; rw [ej] at b
          linarith
        · -- neighbours: a sloping line
          obtain rfl : j = i+1 := by omega
          rw [Nat.cast_add, Nat.cast_one] at ej
          by_cases he : Even i
          · have hi : (c i).im = (1+√2)/2 := by simp [c, he]
            have hj : (c (i+1)).im = H-(1+√2)/2 := by simp [c, Nat.even_add_one, he]
            have a := side i 1 1 (1+√2/2) (by simp) (fun w hw => by have := (abs_le.1 (oct_mem.1 hw).2.2.1).2; linarith) hz
            have b := side (i+1) (-1) (-1) (1+√2/2) (by simp) (fun w hw => by have := (abs_le.1 (oct_mem.1 hw).2.2.1).1; linarith) hz'
            rw [ei, hi] at a; rw [ej, hj] at b
            linarith
          · have hi : (c i).im = H-(1+√2)/2 := by simp [c, he]
            have hj : (c (i+1)).im = (1+√2)/2 := by simp [c, Nat.even_add_one, he]
            have a := side i 1 (-1) (1+√2/2) (by simp) (fun w hw => by have := (abs_le.1 (oct_mem.1 hw).2.2.2).2; linarith) hz
            have b := side (i+1) (-1) 1 (1+√2/2) (by simp) (fun w hw => by have := (abs_le.1 (oct_mem.1 hw).2.2.2).1; linarith) hz'
            rw [ei, hi] at a; rw [ej, hj] at b
            linarith
      intro i j hij
      rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h) : (i:ℕ) ≠ j) with h | h
      · exact main _ _ h
      · exact (main _ _ h).symm
  · -- no smaller width
    intro L hL
    have wide : ∀ C S : ℝ, C^2+S^2 = 1 → ∃ m, (m = ((1+√2) * |C| + |S|)/2 ∨ m = ((1+√2) * |S| + |C|)/2) ∧ (1+√2)/2 ≤ m := by
      have aux : ∀ x y : ℝ, 0 ≤ y → y ≤ x → x^2+y^2 = 1 → 1+√2 ≤ (1+√2)*x+y := by
        intro x y h0 h h1
        have p : (1+√2)^2 ≤ ((1+√2)*x+y)^2 := by
          have := mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h)) (by linarith : 0 ≤ 1+√2)
          have e : ((1+√2)*x+y)^2 - (1+√2)^2 = 2*(y*(x-y)*(1+√2)) := by linear_combination (1+√2)^2*h1 - y^2*hr
          linarith
        exact le_of_sq_le_sq p (by nlinarith)
      intro C S hu
      have hu' : |C|^2 + |S|^2 = 1 := by rwa [sq_abs, sq_abs]
      rcases le_total |S| |C| with h | h
      · exact ⟨_, Or.inl rfl, by have := aux _ _ (abs_nonneg S) h hu'; linarith⟩
      · exact ⟨_, Or.inr rfl, by have := aux _ _ (abs_nonneg C) h (by linarith); linarith⟩
    rcases n with _ | k
    · obtain ⟨f, hin, -⟩ := hL
      obtain ⟨C, S, c, hu, hf⟩ := placed (f 0)
      obtain ⟨m, hm, hw⟩ := wide C S hu
      obtain ⟨a, b, -, -⟩ := room hu hf (hin 0) m hm
      push_cast; linarith
    · have := row_bound (y := H/2) (δ := d) (e := (1+√2)/2 + d/2) (by linarith) (n := k) ?_ hL
      · push_cast; linarith
      intro f hin
      obtain ⟨C, S, c, hu, hf⟩ := placed f
      obtain ⟨m, hm, hw⟩ := wide C S hu
      obtain ⟨a, b, -, -⟩ := room hu hf hin m hm
      refine ⟨c.re - d/2, by linarith, by linarith, fun t t1 t2 => in_interior hf (cover_all hu d1 d2 ?_ ?_ ?_)⟩
      · have : |t - c.re| < d/2 := abs_lt.2 ⟨by linarith, by linarith⟩
        change 2*|t - c.re| < d; linarith
      · obtain ⟨-, -, u, v⟩ := room hu hf hin _ (Or.inl rfl)
        have : |H/2 - c.im| ≤ H/2 - ((1+√2) * |C| + |S|)/2 := abs_le.2 ⟨by linarith, by linarith⟩
        change 2*|H/2 - c.im| ≤ _; linarith
      · obtain ⟨-, -, u, v⟩ := room hu hf hin _ (Or.inr rfl)
        have : |H/2 - c.im| ≤ H/2 - ((1+√2) * |S| + |C|)/2 := abs_le.2 ⟨by linarith, by linarith⟩
        change 2*|H/2 - c.im| ≤ _; linarith

/-- The same for a container of fixed shape, `q` times as wide as high. For `q = 2` this gives 4, 5 and 6 octagons in `dom`, for `q = 1` two octagons in a square. -/
theorem octagons_ratio (n : ℕ) {q s : ℝ} (hq : 0 < q) (hs : s*(n+q) = n*(3+2*√2) + (1+√2)) (h1 : 11/3 ≤ s) (h2 : s ≤ (5+3*√2)/2) :
    IsLeast {s : ℝ | Fits (n+1) octagon (rect (q*s) s)} s := by
  have main := octagons n h1 h2
  have e : (n:ℝ)*(3+2*√2-s) + (1+√2) = q*s := by linear_combination -hs
  rw [e] at main
  refine ⟨main.1, fun t ht => ?_⟩
  by_contra! hlt
  obtain ⟨f, hin, hd⟩ := ht
  have : q*s ≤ q*t := main.2 ⟨f, fun i z hz => by
    obtain ⟨a, b, c, d⟩ := hin i hz
    exact ⟨a, b, c, d.trans hlt.le⟩, hd⟩
  exact absurd (le_of_mul_le_mul_left this hq) (not_le.2 hlt)
end Rows
