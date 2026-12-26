import Rows.Pentagon
import Mathlib.Analysis.Complex.Convex
/-!
# Two regular pentagons in a regular hexagon or octagon

`strip` holds for every convex piece and every container that is symmetric about 0. One of the two copies lies on one side of a line through 0, and the container reaches
at most its circumradius from 0. So the piece fits in a strip as high as this circumradius. A regular pentagon needs at least its own height, `√(5+2√5)/2`. In both containers this bound is
reached: the pentagon stands on the line and its top is a corner of the container.
-/
open Real Packing Set
namespace Rows.Two

/-- A line through 0 with a convex set on one side of it, when 0 is not an interior point. -/
theorem side {A : Set ℂ} (cv : Convex ℝ A) (ne : (interior A).Nonempty) (h0 : (0 : ℂ) ∉ interior A) : ∃ a b : ℝ, a^2+b^2 = 1 ∧ ∀ z ∈ A, 0 ≤ a*z.re+b*z.im := by
  obtain ⟨φ, hφ⟩ := geometric_hahn_banach_open_point cv.interior isOpen_interior h0
  rw [map_zero] at hφ
  have lin : ∀ z : ℂ, φ z = z.re * φ 1 + z.im * φ Complex.I := by
    intro z
    have : z = z.re • (1:ℂ) + z.im • Complex.I := by simp
    conv_lhs => rw [this]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hA : ∀ z ∈ A, φ z ≤ 0 := fun z hz => by
    refine closure_minimal (s := interior A) (t := {w | φ w ≤ 0}) (fun w hw => (hφ w hw).le) (isClosed_le φ.continuous continuous_const) ?_
    rw [cv.closure_interior_eq_closure_of_nonempty_interior ne]; exact subset_closure hz
  obtain ⟨N, hN⟩ : ∃ N, N = √((φ 1)^2+(φ Complex.I)^2) := ⟨_, rfl⟩
  have N2 : N^2 = (φ 1)^2+(φ Complex.I)^2 := by rw [hN]; exact sq_sqrt (by positivity)
  have N0 : 0 < N := by
    rw [hN]; refine sqrt_pos.2 ?_
    by_contra! h
    have a : φ 1 = 0 := by nlinarith [sq_nonneg (φ 1), sq_nonneg (φ Complex.I)]
    have b : φ Complex.I = 0 := by nlinarith [sq_nonneg (φ 1), sq_nonneg (φ Complex.I)]
    obtain ⟨z, hz⟩ := ne
    have := hφ z hz
    rw [lin, a, b] at this; simp at this
  refine ⟨-(φ 1)/N, -(φ Complex.I)/N, ?_, fun z hz => ?_⟩
  · rw [div_pow, div_pow, ← add_div, neg_sq, neg_sq, ← N2]; exact div_self (by positivity)
  · have := hA z hz
    rw [lin] at this
    have : -(φ 1)/N*z.re + -(φ Complex.I)/N*z.im = -(z.re * φ 1 + z.im * φ Complex.I)/N := by ring
    rw [this]; exact div_nonneg (by linarith) N0.le

/-- The turn by the unit number with coordinates `p`, `q`. -/
theorem turn {p q : ℝ} (h : p^2+q^2 = 1) : ∃ g : ℂ ≃ᵢ ℂ, ∀ z, (g z).re = p*z.re - q*z.im ∧ (g z).im = p*z.im + q*z.re := by
  have nn : ‖(⟨p, q⟩ : ℂ)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← h, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  refine ⟨(rotation ⟨⟨p, q⟩, mem_sphere_zero_iff_norm.2 nn⟩).toIsometryEquiv, fun z => ?_⟩
  have im : (rotation ⟨⟨p, q⟩, mem_sphere_zero_iff_norm.2 nn⟩).toIsometryEquiv z = (⟨p, q⟩:ℂ)*z := rfl
  rw [im, Complex.mul_re, Complex.mul_im]; exact ⟨rfl, rfl⟩

theorem inner_le {a b x y R : ℝ} (h : a^2+b^2 = 1) (R0 : 0 ≤ R) (hz : x^2+y^2 ≤ R^2) : a*x+b*y ≤ R := by
  refine abs_le_of_sq_le_sq' ?_ R0 |>.2
  nlinarith [sq_nonneg (a*y-b*x)]

/-- One of two copies in a symmetric container, seen from the line that separates them, lies in a strip as high as the container reaches from its centre. -/
theorem strip {K B : Set ℂ} (cv : ∀ f : ℂ ≃ᵢ ℂ, Convex ℝ (f '' K)) (ne : (interior K).Nonempty) {R : ℝ} (R0 : 0 ≤ R) (hR : ∀ z ∈ B, z.re^2+z.im^2 ≤ R^2)
    (h : ∃ f : ℂ ≃ᵢ ℂ, f '' K ⊆ B ∧ (0 : ℂ) ∉ interior (f '' K)) : ∃ g : ℂ ≃ᵢ ℂ, ∀ z ∈ g '' K, 0 ≤ z.im ∧ z.im ≤ R := by
  obtain ⟨f, hin, h0⟩ := h
  have ne' : (interior (f '' K)).Nonempty := by
    have := f.toHomeomorph.image_interior K
    change f '' interior K = interior (f '' K) at this
    rw [← this]; exact ne.image _
  obtain ⟨a, b, hu, hs⟩ := side (cv f) ne' h0
  obtain ⟨g, hg⟩ := turn (p := b) (q := a) (by linarith)
  refine ⟨f.trans g, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hz' := mem_image_of_mem f hz
  change 0 ≤ (g (f z)).im ∧ (g (f z)).im ≤ R
  rw [(hg _).2]
  exact ⟨by linarith [hs _ hz'], by linarith [inner_le hu R0 (hR _ (hin hz'))]⟩

local notation "φ" => goldenRatio
local notation "α" => sin (π/5)
open Rows.Pentagon

theorem pentagon_convex : Convex ℝ pentagon := by
  have : pentagon = ⋂ k : Fin 5, {z : ℂ | z.re*cos (2*π*k/5 - π/2) + z.im*sin (2*π*k/5 - π/2) ≤ 1/(2*Real.tan (π / 5))} := by
    ext z; simp only [mem_iInter]; rfl
  rw [this]
  refine convex_iInter fun k => ?_
  intro x hx y hy s t hs ht hst
  simp only [mem_ofPred_eq] at hx hy ⊢
  obtain rfl : t = 1-s := by linarith
  have a := mul_le_mul_of_nonneg_left hx hs; have b := mul_le_mul_of_nonneg_left hy ht
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  linarith

theorem image_convex (f : ℂ ≃ᵢ ℂ) : Convex ℝ (f '' pentagon) := by
  have := pentagon_convex.affine_image (f.toRealAffineIsometryEquiv.toAffineEquiv : ℂ →ᵃ[ℝ] ℂ)
  simpa using this

theorem pentagon_interior : (interior pentagon).Nonempty := by
  obtain ⟨hf, f1, f2, ha, a0⟩ := golden
  have r0 : 0 < α*(3*φ+1)/5 := by positivity
  have := in_interior (A := pentagon) (f := φ) (a := α) (c := 1) (s := 0) (ε := 1) (δ := 1) (o := 0) (fun z => by rw [mem]; simp) (z := 0) (by simp [Qo, r0])
  exact ⟨0, this⟩

/-- A regular pentagon is at least as high as it is when it stands on a side. -/
theorem height (g : ℂ ≃ᵢ ℂ) {R : ℝ} (h : ∀ z ∈ g '' pentagon, 0 ≤ z.im ∧ z.im ≤ R) : α*φ^2 ≤ R := by
  obtain ⟨hf, f1, f2, ha, a0⟩ := golden
  obtain ⟨c, s, ε, δ, o, hu, hs, hc, h18, hε, hδ, hm⟩ := placed g
  have ee : ε*ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have dd : δ*δ = 1 := by rcases hδ with rfl | rfl <;> norm_num
  have pt : ∀ x y, Q φ α c s x y → 0 ≤ o.im+δ*y ∧ o.im+δ*y ≤ R := fun x y hq => by
    refine h ⟨o.re+ε*x, o.im+δ*y⟩ ((hm _).2 ?_)
    simp only [add_sub_cancel_left]
    rwa [← mul_assoc, ← mul_assoc, ee, dd, one_mul, one_mul]
  have t1 := pt _ _ (low hf f1 ha hu a0)
  have t2 := pt _ _ (top hf f1 ha hu a0)
  obtain ⟨a1, a2⟩ := consts hf f1 f2 ha a0
  obtain ⟨s1, -, c1, -⟩ := arc hf f1 f2 ha hu hs a0 hc h18
  have key : α*φ^2 ≤ 2*α*(2+φ)/5*c + (s/2 + α*(3*φ+1)/5*c) := by
    have e : 2*α*(2+φ)/5*c + (s/2 + α*(3*φ+1)/5*c) - α*φ^2 = s/2 - α*(φ+1)*(1-c) := by linear_combination (-α)*hf
    have b1 : α*(φ+1) ≤ 1.54 := by nlinarith
    have b2 := mul_le_mul_of_nonneg_right b1 (by linarith : 0 ≤ 1-c)
    have b3 : 1-c ≤ s^2 := by nlinarith
    have b4 : s^2 ≤ 0.3091*s := by nlinarith
    linarith
  rcases hδ with rfl | rfl <;> linarith [t1.1, t1.2, t2.1, t2.2]

/-- A pentagon that stands on the line through 0, with the corner opposite in the direction (q,p). -/
theorem stand {p q : ℝ} (h : p^2+q^2 = 1) : ∃ g : ℂ ≃ᵢ ℂ, ∀ w ∈ g '' pentagon, ∃ x y : ℝ, w.re = p*x+q*y ∧ w.im = p*y-q*x ∧ 0 ≤ y ∧
    |x| ≤ φ/2 ∧ α*|x|+φ/2*y ≤ φ/2*(α*φ^2) := by
  obtain ⟨hf, f1, f2, ha, a0⟩ := golden
  obtain ⟨g, hg⟩ := turn (p := p) (q := -q) (by linarith)
  refine ⟨(IsometryEquiv.addRight (⟨0, α*(3*φ+1)/5⟩ : ℂ)).trans g, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨h0, h1, h2, h3, h4⟩ := (mem z).1 hz
  change ∃ x y : ℝ, (g (z+⟨0, α*(3*φ+1)/5⟩)).re = _ ∧ (g (z+⟨0, α*(3*φ+1)/5⟩)).im = _ ∧ _
  refine ⟨z.re, z.im+α*(3*φ+1)/5, ?_, ?_, by linarith, ?_, ?_⟩
  · rw [(hg _).1]; simp only [Complex.add_re, Complex.add_im, add_zero]; ring
  · rw [(hg _).2]; simp only [Complex.add_re, Complex.add_im, add_zero]; ring
  · have := (S_width hf f1 a0 (rfl : α*(3*φ+1)/5 = α*(3*φ+1)/5) ⟨z.re, z.im+α*(3*φ+1)/5⟩ ⟨by simp only; linarith, by simp only; linarith, by simp only; linarith, by simp only; linarith, by simp only; linarith⟩)
    exact abs_le.2 ⟨this.2, this.1⟩
  · have e : φ/2*(α*φ^2) = α*(3*φ+1)/5 + φ/2*(α*(3*φ+1)/5) := by linear_combination (α*φ/2+α/5)*hf
    rcases abs_cases z.re with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h, e] <;> linarith

/-- The height of a regular pentagon that stands on a side. -/
theorem tall : √(5+2*√5)/2 = α*φ^2 := by
  obtain ⟨hf, f1, f2, ha, a0⟩ := golden
  have h5 : √5 = 2*φ-1 := by change _ = 2*((1+√5)/2)-1; ring
  have : 5+2*√5 = (2*(α*φ^2))^2 := by
    rw [h5]; linear_combination (-(φ^4))*ha - ((3-φ)*(φ^2+φ+2)-3)*hf
  rw [this, sqrt_sq (by positivity)]; ring

theorem outside {p q : ℝ} (h : p^2+q^2 = 1) {A : Set ℂ} (hA : ∀ w ∈ A, ∃ x y : ℝ, w.re = p*x+q*y ∧ w.im = p*y-q*x ∧ 0 ≤ y) : (0 : ℂ) ∉ interior A := by
  intro h0
  have := strict_side (A := A) (a := -q) (b := -p) (c := 0) (by by_contra! hh; rw [neg_eq_zero, neg_eq_zero] at hh; rw [hh.1, hh.2] at h; norm_num at h) (fun w hw => by
    obtain ⟨x, y, e1, e2, hy⟩ := hA w hw
    rw [e1, e2]; have : -q*(p*x+q*y)+ -p*(p*y-q*x) = -y := by linear_combination (-y)*h
    linarith) 0 h0
  simp at this

theorem hex_ball {s : ℝ} {z : ℂ} (hz : z ∈ hex s) : z.re^2+z.im^2 ≤ s^2 := by
  have hr : √3^2 = 3 := sq_sqrt (by norm_num)
  obtain ⟨h1, h2, h3⟩ := hz
  have h4 : √3*|z.re| ≤ √3*s-|z.im| := by
    rw [abs_le] at h2 h3
    rcases abs_cases z.re with ⟨e, _⟩ | ⟨e, _⟩ <;> rcases abs_cases z.im with ⟨e', _⟩ | ⟨e', _⟩ <;> rw [e, e'] <;> linarith only [h2, h3]
  have h5 := pow_le_pow_left₀ (by positivity) h4 2
  have h6 := mul_nonneg (abs_nonneg z.im) (sub_nonneg.2 h1)
  rw [mul_pow, hr, sub_sq, mul_pow, hr] at h5
  rw [← sq_abs z.re, ← sq_abs z.im]
  linarith only [h5, h6]

theorem oct_ball {s : ℝ} {z : ℂ} (hz : z ∈ oct s) : z.re^2+z.im^2 ≤ ((1+√2)/2*s)^2+(s/2)^2 := by
  obtain ⟨h1, h2, h3, h4⟩ := hz
  have h5 : |z.re|+|z.im| ≤ (2+√2)/2*s := by
    rw [abs_le] at h3 h4
    rcases abs_cases z.re with ⟨e, _⟩ | ⟨e, _⟩ <;> rcases abs_cases z.im with ⟨e', _⟩ | ⟨e', _⟩ <;> rw [e, e'] <;> linarith only [h3, h4]
  rw [← sq_abs z.re, ← sq_abs z.im]
  have x0 := abs_nonneg z.re; have y0 := abs_nonneg z.im
  rcases le_total |z.re| (s/2) with h | h
  · linarith only [pow_le_pow_left₀ x0 h 2, pow_le_pow_left₀ y0 h2 2]
  · have h6 := pow_le_pow_left₀ y0 (by linarith only [h5] : |z.im| ≤ (1+√2)/2*s+s/2-|z.re|) 2
    have h7 := mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h1)
    linarith only [h6, h7]

theorem slope {f a X y h : ℝ} (f1 : 1.618 < f) (f2 : f < 1.6181) (a1 : 0.5877 < a) (X0 : 0 ≤ X) (k : a*X+f/2*y ≤ f/2*h) : 0 ≤ h-y ∧ X ≤ 1.4*(h-y) := by
  have i1 := mul_le_mul_of_nonneg_right a1.le X0
  have i2 : 0 ≤ h-y := nonneg_of_mul_nonneg_right (by linarith only [k, i1, X0] : 0 ≤ f/2*(h-y)) (by linarith only [f1])
  have i3 := mul_le_mul_of_nonneg_right f2.le i2
  exact ⟨i2, by linarith only [k, i1, i3, i2]⟩

theorem hexagon_case : (∃ g : ℂ ≃ᵢ ℂ, g '' pentagon ⊆ hex (α*φ^2) ∧ (0 : ℂ) ∉ interior (g '' pentagon)) ∧
    ∀ s, (∃ g : ℂ ≃ᵢ ℂ, g '' pentagon ⊆ hex s ∧ (0 : ℂ) ∉ interior (g '' pentagon)) → α*φ^2 ≤ s := by
  obtain ⟨hf, f1, f2, ha, a0⟩ := golden
  obtain ⟨a1, a2⟩ := consts hf f1 f2 ha a0
  have hr : √3^2 = 3 := sq_sqrt (by norm_num)
  have r1 : 1.732 < √3 := by rw [lt_sqrt (by norm_num)]; norm_num
  constructor
  · obtain ⟨g, hg⟩ := stand (p := 0) (q := 1) (by norm_num)
    refine ⟨g, fun w hw => ?_, outside (p := 0) (q := 1) (by norm_num) fun w hw => ?_⟩
    · obtain ⟨x, y, e1, e2, y0, x1, k⟩ := hg w hw
      obtain ⟨h, hh⟩ : ∃ h, h = α*φ^2 := ⟨_, rfl⟩
      rw [← hh] at k ⊢
      have h1 : 1.538 ≤ h := by rw [hh, hf]; nlinarith
      obtain ⟨k0, k1⟩ := slope f1 f2 a1 (abs_nonneg x) k
      have k2 : |x| ≤ √3*(h-y) := by linarith only [k1, k0, mul_le_mul_of_nonneg_right r1.le k0]
      have := abs_le.1 k2; have := abs_le.1 x1
      have := mul_nonneg (by linarith : 0 ≤ √3) y0
      have := mul_le_mul_of_nonneg_right r1.le (by linarith : 0 ≤ h)
      change |w.im| ≤ √3/2*h ∧ |√3*w.re + w.im| ≤ √3*h ∧ |√3*w.re - w.im| ≤ √3*h
      rw [e1, e2]
      refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;> linarith
    · obtain ⟨x, y, e1, e2, y0, -⟩ := hg w hw; exact ⟨x, y, e1, e2, y0⟩
  · rintro s ⟨g, hin, h0⟩
    have s0 : 0 ≤ s := by
      obtain ⟨z, hz⟩ := pentagon_interior
      have := (hin (mem_image_of_mem g (interior_subset hz))).1
      have := (abs_nonneg _).trans this
      exact nonneg_of_mul_nonneg_right this (by linarith only [r1])
    obtain ⟨g', h'⟩ := strip (K := pentagon) (B := hex s) image_convex pentagon_interior s0 (fun z hz => hex_ball hz) ⟨g, hin, h0⟩
    exact height g' h'

theorem octagon_case : (∃ g : ℂ ≃ᵢ ℂ, g '' pentagon ⊆ oct (√(2-√2)*(α*φ^2)) ∧ (0 : ℂ) ∉ interior (g '' pentagon)) ∧
    ∀ s, (∃ g : ℂ ≃ᵢ ℂ, g '' pentagon ⊆ oct s ∧ (0 : ℂ) ∉ interior (g '' pentagon)) → √(2-√2)*(α*φ^2) ≤ s := by
  obtain ⟨hf, f1, f2, ha, a0⟩ := golden
  obtain ⟨a1, a2⟩ := consts hf f1 f2 ha a0
  have hr : √2^2 = 2 := sq_sqrt (by norm_num)
  have r1 : 1.414 < √2 := by rw [lt_sqrt (by norm_num)]; norm_num
  have r2 : √2 < 1.415 := by rw [sqrt_lt' (by norm_num)]; norm_num
  obtain ⟨p, hp⟩ : ∃ p, p = √(2-√2)/2 := ⟨_, rfl⟩
  have p0 : 0 < p := by rw [hp]; exact half_pos (sqrt_pos.2 (by linarith))
  have p2 : 4*p^2 = 2-√2 := by rw [hp, div_pow, sq_sqrt (by linarith)]; ring
  rw [show √(2-√2) = 2*p by rw [hp]; ring]
  constructor
  · have hu : p^2+((1+√2)*p)^2 = 1 := by linear_combination (1+√2/2)*p2 + (p^2-1/2)*hr
    obtain ⟨g, hg⟩ := stand hu
    refine ⟨g, fun w hw => ?_, outside hu fun w hw => ?_⟩
    · obtain ⟨x, y, e1, e2, y0, x1, k⟩ := hg w hw
      obtain ⟨h, hh⟩ : ∃ h, h = α*φ^2 := ⟨_, rfl⟩
      rw [← hh] at k ⊢
      have h1 : 1.538 ≤ h := by rw [hh, hf]; nlinarith
      obtain ⟨k0, k1⟩ := slope f1 f2 a1 (abs_nonneg x) k
      have k2 : |x| ≤ (1+√2)*(h-y) := by linarith only [k1, k0, mul_le_mul_of_nonneg_right r1.le k0]
      have k3 : (1+√2)*|x|+y ≤ (1+√2)*h := by
        have i1 := mul_le_mul_of_nonneg_left x1 (by linarith only [r1] : 0 ≤ √2)
        have i2 := mul_le_mul_of_nonneg_left (by linarith only [h1, f2] : φ/2 ≤ h-0.72) (by linarith only [r1] : 0 ≤ √2)
        linarith only [i1, i2, k1, k0, x1, r1, f2, h1]
      have t0 : 0 ≤ √2*p := by positivity
      have k4 : |x+(1+√2)*y| ≤ (1+√2)*h := by
        rw [abs_le] at k2 x1 ⊢
        have := mul_nonneg (by linarith : 0 ≤ 1+√2) y0
        have := mul_nonneg (by linarith : 0 ≤ 1+√2) (by linarith : 0 ≤ h)
        have := mul_le_mul_of_nonneg_right r1.le (by linarith : 0 ≤ h)
        constructor <;> linarith
      have k4' : |-x+(1+√2)*y| ≤ (1+√2)*h := by
        rw [abs_le] at k2 x1 ⊢
        have := mul_nonneg (by linarith : 0 ≤ 1+√2) y0
        have := mul_nonneg (by linarith : 0 ≤ 1+√2) (by linarith : 0 ≤ h)
        have := mul_le_mul_of_nonneg_right r1.le (by linarith : 0 ≤ h)
        constructor <;> linarith
      have m1 := mul_le_mul_of_nonneg_left (le_abs_self x) (by linarith : 0 ≤ 1+√2)
      have m2 := mul_le_mul_of_nonneg_left (neg_abs_le x) (by linarith : 0 ≤ 1+√2)
      have k5 : |y-(1+√2)*x| ≤ (1+√2)*h := abs_le.2 ⟨by linarith, by linarith⟩
      have k6 : |y+(1+√2)*x| ≤ (1+√2)*h := abs_le.2 ⟨by linarith, by linarith⟩
      change |w.re| ≤ (1+√2)/2*(2*p*h) ∧ |w.im| ≤ (1+√2)/2*(2*p*h) ∧ |w.re + w.im| ≤ (2+√2)/2*(2*p*h) ∧ |w.re - w.im| ≤ (2+√2)/2*(2*p*h)
      rw [e1, e2, show p*x+(1+√2)*p*y = p*(x+(1+√2)*y) by ring, show p*y-(1+√2)*p*x = p*(y-(1+√2)*x) by ring,
        show p*(x+(1+√2)*y)+p*(y-(1+√2)*x) = √2*p*(-x+(1+√2)*y) by linear_combination (-(p*y))*hr,
        show p*(x+(1+√2)*y)-p*(y-(1+√2)*x) = √2*p*(y+(1+√2)*x) by linear_combination (-(p*x))*hr,
        show (1+√2)/2*(2*p*h) = p*((1+√2)*h) by ring, show (2+√2)/2*(2*p*h) = √2*p*((1+√2)*h) by linear_combination (-(p*h))*hr]
      simp only [abs_mul, abs_of_pos p0, abs_of_pos (by positivity : 0 < √2*p)]
      have q : ∀ {u v m : ℝ}, 0 ≤ m → |u| ≤ v → m*|u| ≤ m*v := fun hm h => mul_le_mul_of_nonneg_left h hm
      exact ⟨q p0.le k4, q p0.le k5, by simpa only [abs_mul, abs_of_pos p0, abs_of_pos (by positivity : 0 < √2)] using q t0 k4',
        by simpa only [abs_mul, abs_of_pos p0, abs_of_pos (by positivity : 0 < √2)] using q t0 k6⟩
    · obtain ⟨x, y, e1, e2, y0, -⟩ := hg w hw; exact ⟨x, y, e1, e2, y0⟩
  · rintro s ⟨g, hin, h0⟩
    have s0 : 0 ≤ s := by
      obtain ⟨z, hz⟩ := pentagon_interior
      have := (hin (mem_image_of_mem g (interior_subset hz))).1
      have := (abs_nonneg _).trans this
      exact nonneg_of_mul_nonneg_right this (by linarith only [r1])
    have e : (s/(2*p))^2 = ((1+√2)/2*s)^2+(s/2)^2 := by
      rw [div_pow, div_eq_iff (by positivity)]; linear_combination (-(s^2*(2+√2)/2))*p2 + (s^2/2 - p^2*s^2)*hr
    obtain ⟨g', h'⟩ := strip (K := pentagon) (B := oct s) (R := s/(2*p)) image_convex pentagon_interior (by positivity) (fun z hz => by rw [e]; exact oct_ball hz) ⟨g, hin, h0⟩
    have := height g' h'
    rw [le_div_iff₀ (by positivity)] at this
    linarith
end Rows.Two
