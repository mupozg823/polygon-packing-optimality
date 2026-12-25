import PackAudit.Sites
import PackAudit.Oct4
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
/-! `Statement.lean` 의 정의로 옮긴 최종 정리. 아래쪽은 자리 정리로, 위쪽은 `Oct4.upper` 의 배치로 얻는다. -/
namespace Packing
open Oct4 Set

/-- 꼭짓점의 볼록 껍질 = 부등식 여덟 개 -/
theorem octagon_eq : octagon = {z | ((z.re, z.im) : Pack.Pt) ∈ O0} := by
  have hp := r2pos; have h2 := r2sq
  apply Subset.antisymm
  · refine convexHull_min ?_ ?_
    · rintro z (⟨h, k⟩ | ⟨h, k⟩) <;>
      · change _ = _ at h
        rcases (abs_eq (by positivity)).1 h with h | h <;> rcases (abs_eq (by positivity)).1 k with k | k <;>
          simp only [O0, mem_ofPred_eq, h, k, abs_le] <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · intro x hx y hy a b ha hb hab
      obtain ⟨x1, x2, x3, x4⟩ := hx; obtain ⟨y1, y2, y3, y4⟩ := hy
      simp only [abs_le] at x1 x2 x3 x4 y1 y2 y3 y4
      have hb' : b = 1-a := by linarith
      subst hb'
      simp only [O0, mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul, abs_le]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
  · have hc : Convex ℝ octagon := convex_convexHull ℝ _
    -- 선분: 두 점이 들어 있으면 그 사이도 들어 있다
    have seg : ∀ (p q z : ℂ) (a : ℝ), p ∈ octagon → q ∈ octagon → 0 ≤ a → a ≤ 1 → z.re = a*p.re+(1-a)*q.re → z.im = a*p.im+(1-a)*q.im → z ∈ octagon := by
      intro p q z a hp hq h0 h1 e1 e2
      have := hc hp hq h0 (sub_nonneg.2 h1) (by ring)
      rwa [show a • p + (1-a) • q = z from Complex.ext (by simp [e1]) (by simp [e2])] at this
    have vert : ∀ x y : ℝ, (|x| = 1/2 ∧ |y| = (1+r2)/2) ∨ (|x| = (1+r2)/2 ∧ |y| = 1/2) → (⟨x, y⟩ : ℂ) ∈ octagon :=
      fun x y h => subset_convexHull ℝ _ h
    have ah : |(1+r2)/2| = (1+r2)/2 := abs_of_pos (by linarith)
    have a2 : |(1/2:ℝ)| = 1/2 := abs_of_pos (by norm_num)
    -- 높이 y 의 양 끝점
    have ends : ∀ y, |y| ≤ (1+r2)/2 → ∃ w, 0 < w ∧ (∀ x, |x| ≤ (1+r2)/2 → |x+y| ≤ 1+r2/2 → |x-y| ≤ 1+r2/2 → |x| ≤ w) ∧
        (⟨w, y⟩ : ℂ) ∈ octagon ∧ (⟨-w, y⟩ : ℂ) ∈ octagon := by
      intro y hy
      rw [abs_le] at hy
      by_cases c1 : 1/2 ≤ y
      · refine ⟨1+r2/2-y, by linarith, fun x _ h3 h4 => ?_, ?_, ?_⟩
        · rw [abs_le] at *; constructor <;> linarith
        · refine seg ⟨(1+r2)/2, 1/2⟩ ⟨1/2, (1+r2)/2⟩ _ (((1+r2)/2-y)*(2/r2)) (vert _ _ (Or.inr ⟨ah, a2⟩)) (vert _ _ (Or.inl ⟨a2, ah⟩)) (mul_nonneg (by linarith) (by positivity)) ?_ ?_ ?_
          · rw [mul_div_assoc', div_le_one hp]; linarith
          · simp only; field_simp; ring
          · simp only; field_simp; ring
        · refine seg ⟨-((1+r2)/2), 1/2⟩ ⟨-(1/2), (1+r2)/2⟩ _ (((1+r2)/2-y)*(2/r2)) (vert _ _ (Or.inr ⟨by rw [abs_neg, ah], a2⟩)) (vert _ _ (Or.inl ⟨by rw [abs_neg, a2], ah⟩)) (mul_nonneg (by linarith) (by positivity)) ?_ ?_ ?_
          · rw [mul_div_assoc', div_le_one hp]; linarith
          · simp only; field_simp; ring
          · simp only; field_simp; ring
      by_cases c2 : y ≤ -(1/2)
      · refine ⟨1+r2/2+y, by linarith, fun x _ h3 h4 => ?_, ?_, ?_⟩
        · rw [abs_le] at *; constructor <;> linarith
        · refine seg ⟨(1+r2)/2, -(1/2)⟩ ⟨1/2, -((1+r2)/2)⟩ _ (((1+r2)/2+y)*(2/r2)) (vert _ _ (Or.inr ⟨ah, by rw [abs_neg, a2]⟩)) (vert _ _ (Or.inl ⟨a2, by rw [abs_neg, ah]⟩)) (mul_nonneg (by linarith) (by positivity)) ?_ ?_ ?_
          · rw [mul_div_assoc', div_le_one hp]; linarith
          · simp only; field_simp; ring
          · simp only; field_simp; ring
        · refine seg ⟨-((1+r2)/2), -(1/2)⟩ ⟨-(1/2), -((1+r2)/2)⟩ _ (((1+r2)/2+y)*(2/r2)) (vert _ _ (Or.inr ⟨by rw [abs_neg, ah], by rw [abs_neg, a2]⟩)) (vert _ _ (Or.inl ⟨by rw [abs_neg, a2], by rw [abs_neg, ah]⟩)) (mul_nonneg (by linarith) (by positivity)) ?_ ?_ ?_
          · rw [mul_div_assoc', div_le_one hp]; linarith
          · simp only; field_simp; ring
          · simp only; field_simp; ring
      push Not at c1 c2
      refine ⟨(1+r2)/2, by linarith, fun x h _ _ => h, ?_, ?_⟩
      · exact seg ⟨(1+r2)/2, 1/2⟩ ⟨(1+r2)/2, -(1/2)⟩ _ (y+1/2) (vert _ _ (Or.inr ⟨ah, a2⟩)) (vert _ _ (Or.inr ⟨ah, by rw [abs_neg, a2]⟩)) (by linarith) (by linarith) (by simp only; ring) (by simp only; ring)
      · exact seg ⟨-((1+r2)/2), 1/2⟩ ⟨-((1+r2)/2), -(1/2)⟩ _ (y+1/2) (vert _ _ (Or.inr ⟨by rw [abs_neg, ah], a2⟩)) (vert _ _ (Or.inr ⟨by rw [abs_neg, ah], by rw [abs_neg, a2]⟩)) (by linarith) (by linarith) (by simp only; ring) (by simp only; ring)
    rintro z ⟨h1, h3, h4, h5⟩
    obtain ⟨w, w0, hw, e1, e2⟩ := ends z.im h3
    have := abs_le.1 (hw z.re h1 h4 h5)
    refine seg _ _ z ((z.re+w)/(2*w)) e1 e2 (div_nonneg (by linarith) (by linarith)) ?_ ?_ ?_
    · rw [div_le_one (by linarith)]; linarith
    · simp only; field_simp; ring
    · simp only; ring

/-- 복소평면과 좌표평면 -/
noncomputable def xy : ℂ ≃ₜ Pack.Pt := Complex.equivRealProdCLM.toHomeomorph
theorem xy_apply (z : ℂ) : xy z = (z.re, z.im) := rfl

/-- 평면의 합동 변환은 모두 `move`(뒤집기, 돌리기, 옮기기)다 -/
theorem iso_move (f : ℂ ≃ᵢ ℂ) : ∃ b t c, ∀ z, xy (f z) = move b t c (xy z) := by
  let g : ℂ ≃ᵢ ℂ := f.trans (IsometryEquiv.addRight (-(f 0)))
  have g0 : g 0 = 0 := by change f 0 + -(f 0) = 0; ring
  have hg : ∀ z, f z = f 0 + g z := fun z => by change f z = f 0 + (f z + -(f 0)); ring
  obtain ⟨a, ha⟩ := linear_isometry_complex (g.toRealLinearIsometryEquivOfMapZero g0)
  have hc : (a:ℂ) = Complex.exp (Complex.arg a * Complex.I) := by
    conv_lhs => rw [← Circle.exp_arg a]
    exact Circle.coe_exp _
  have re : (a:ℂ).re = Real.cos (Complex.arg a) := by rw [hc, Complex.exp_ofReal_mul_I_re, ← hc]
  have im : (a:ℂ).im = Real.sin (Complex.arg a) := by rw [hc, Complex.exp_ofReal_mul_I_im, ← hc]
  rcases ha with ha | ha
  · refine ⟨false, Complex.arg a, xy (f 0), fun z => ?_⟩
    have h : g z = a * z := by have := congrArg (fun F => F z) ha; simpa using this
    rw [hg, h]
    simp only [xy_apply, move, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, re, im]
    ext <;> simp; ring
  · refine ⟨true, Complex.arg a + Real.pi, xy (f 0), fun z => ?_⟩
    have h : g z = a * (starRingEnd ℂ) z := by have := congrArg (fun F => F z) ha; simpa using this
    rw [hg, h]
    simp only [xy_apply, move, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, re, im, Complex.conj_re, Complex.conj_im,
      Real.cos_add_pi, Real.sin_add_pi, ite_true]
    ext <;> simp only <;> ring

/-- 거꾸로 `move` 는 모두 합동 변환이다 -/
theorem move_iso (b : Bool) (t : ℝ) (c : Pack.Pt) : ∃ f : ℂ ≃ᵢ ℂ, ∀ z, xy (f z) = move b t c (xy z) := by
  cases b
  · refine ⟨(rotation (Circle.exp t)).toIsometryEquiv.trans (IsometryEquiv.addRight ⟨c.1, c.2⟩), fun z => ?_⟩
    change xy (Circle.exp t * z + ⟨c.1, c.2⟩) = _
    simp [xy_apply, move, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    constructor <;> ring
  · refine ⟨(Complex.conjLIE.trans (rotation (Circle.exp (t+Real.pi)))).toIsometryEquiv.trans (IsometryEquiv.addRight ⟨c.1, c.2⟩), fun z => ?_⟩
    change xy (Circle.exp (t+Real.pi) * (starRingEnd ℂ) z + ⟨c.1, c.2⟩) = _
    simp only [xy_apply, move, Circle.coe_exp, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.conj_re, Complex.conj_im, Real.cos_add_pi, Real.sin_add_pi, ite_true]
    ext <;> simp only <;> ring

theorem image_octagon {f : ℂ ≃ᵢ ℂ} {b t c} (h : ∀ z, xy (f z) = move b t c (xy z)) :
    xy '' (f '' octagon) = move b t c '' O0 := by
  rw [octagon_eq]; ext p; constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨xy z, hz, (h z).symm⟩
  · rintro ⟨q, hq, rfl⟩
    refine ⟨_, ⟨xy.symm q, ?_, rfl⟩, ?_⟩
    · change xy (xy.symm q) ∈ O0; rwa [xy.apply_symm_apply]
    · rw [h, xy.apply_symm_apply]

theorem ell_iff {s : ℝ} {A : Set ℂ} : A ⊆ ell s ↔ xy '' A ⊆ Lbox s := by
  rw [image_subset_iff]; rfl

/-- 두 정의가 같다 -/
theorem fits_iff (n : ℕ) (s : ℝ) : Fits n octagon (ell s) ↔ Oct4.Packs n s := by
  have tr : ∀ (f g : ℂ ≃ᵢ ℂ), Disjoint (interior (f '' octagon)) (interior (g '' octagon)) ↔
      interior (xy '' (f '' octagon)) ∩ interior (xy '' (g '' octagon)) = ∅ := fun f g => by
    rw [← xy.image_interior, ← xy.image_interior, ← image_inter xy.injective, image_eq_empty, disjoint_iff_inter_eq_empty]
  constructor
  · rintro ⟨f, hin, hd⟩
    choose b t c h using fun i => iso_move (f i)
    refine ⟨b, t, c, fun i => ?_, fun i j hij => ?_⟩
    · rw [← image_octagon (h i)]; exact ell_iff.1 (hin i)
    · rw [← image_octagon (h i), ← image_octagon (h j)]; exact (tr _ _).1 (hd i j hij)
  · rintro ⟨b, t, c, hin, hd⟩
    choose f h using fun i => move_iso (b i) (t i) (c i)
    refine ⟨f, fun i => ?_, fun i j hij => ?_⟩
    · rw [ell_iff, image_octagon (h i)]; exact hin i
    · rw [tr, image_octagon (h i), image_octagon (h j)]; exact hd i j hij

/-- 딱 맞는 L 에 든 정팔각형은 자리 셋 가운데 하나를 담는다 -/
theorem octagon_core (f : ℂ ≃ᵢ ℂ) (hf : f '' octagon ⊆ ell ((6+5*r2)/4)) : ∃ j, xy.symm (site j) ∈ f '' octagon := by
  obtain ⟨b, t, c, h⟩ := iso_move f
  obtain ⟨C, S, hu, hS, hCS, H⟩ := sector (Real.cos t) (Real.sin t) (by linarith [Real.sin_sq_add_cos_sq t])
  have him : xy '' (f '' octagon) = {p | Oct C S c p} := by
    rw [image_octagon h, Oct4.image_eq]; ext p; exact H c p
  have hsub := ell_iff.1 hf
  rw [him] at hsub
  obtain ⟨⟨b1, b2, b3, b4⟩, hc⟩ := conditions hu hS hCS c hsub
  obtain ⟨j, hj⟩ := core hu hS hCS c b1 b2 b3 b4 hc
  refine ⟨j, ?_⟩
  have : site j ∈ xy '' (f '' octagon) := by rw [him]; exact hj
  obtain ⟨z, hz, e⟩ := this
  rwa [← e, xy.symm_apply_apply]

theorem zero_mem_interior : (0:ℂ) ∈ interior octagon := by
  have hp := r2pos
  rw [mem_interior]
  refine ⟨{z | |z.re| < 1/2} ∩ {z | |z.im| < 1/2}, ?_, ?_, by simp⟩
  · rintro z ⟨h1, h2⟩
    simp only [mem_ofPred_eq, abs_lt] at h1 h2
    rw [octagon_eq]
    simp only [O0, mem_ofPred_eq, abs_le]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · exact (isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop))

/-- 최종 정리 -/
theorem oct4 : Oct4Claim := by
  constructor
  · exact (fits_iff 4 _).2 (Oct4.upper le_rfl)
  · intro s hs
    by_contra h; push Not at h
    have s0 : 0 < s := by
      by_contra hn; push Not at hn
      obtain ⟨f, hin, -⟩ := hs
      have z : ∀ x ∈ octagon, f 0 x = 0 := fun x hx => by
        obtain ⟨h1, h2, -⟩ := hin 0 ⟨x, hx, rfl⟩
        exact Complex.ext (abs_nonpos_iff.1 (h1.trans hn)) (abs_nonpos_iff.1 (h2.trans hn))
      have m : ∀ e : ℝ, |e| = 1/2 → (⟨e, (1+r2)/2⟩ : ℂ) ∈ octagon := fun e he =>
        subset_convexHull ℝ _ (Or.inl ⟨he, abs_of_pos (by have := r2pos; linarith)⟩)
      have := (f 0).injective ((z _ (m (1/2) (by norm_num))).trans (z _ (m (-(1/2)) (by norm_num))).symm)
      have := congrArg Complex.re this
      norm_num at this
    refine not_fits_of_sites (convex_convexHull ℝ _) zero_mem_interior ?_ (by norm_num : 3 < 4) (fun j => xy.symm (site j)) octagon_core s0 h hs
    rintro s s0 - x ⟨h1, h2, h3⟩
    have l0 : 0 < (6+5*r2)/4/s := div_pos (by have := r2pos; linarith) s0
    have e : (6+5*r2)/4/s*s = (6+5*r2)/4 := div_mul_cancel₀ _ s0.ne'
    refine ⟨?_, ?_, fun h => h3 ?_⟩
    · rw [Complex.smul_re, smul_eq_mul, abs_mul, abs_of_pos l0]; exact (mul_le_mul_of_nonneg_left h1 l0.le).trans e.le
    · rw [Complex.smul_im, smul_eq_mul, abs_mul, abs_of_pos l0]; exact (mul_le_mul_of_nonneg_left h2 l0.le).trans e.le
    · rw [Complex.smul_re, Complex.smul_im, smul_eq_mul, smul_eq_mul] at h
      exact ⟨(mul_pos_iff_of_pos_left l0).1 h.1, (mul_pos_iff_of_pos_left l0).1 h.2⟩
end Packing
