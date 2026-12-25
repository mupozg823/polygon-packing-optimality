import Pack2.KData
/-! 나머지 그릇(정육각형, 정오각형, L)과 조각(정삼각형, 직각이등변삼각형)의 보조정리. -/
namespace Packing.K
open Real
open Packing.Cert (Grow strip abs_sc)
variable {F : Fd} {p : Prob F}
/-- t 는 √3 -/
def hexW (F : Fd) (t : F.α) (q : Int) (S : F.α) : List (F.α × F.α × F.α) :=
  let T := F.mul t S; let u := F.mul (F.z q) t; let v := F.mul (F.z (-q)) t
  [(F.z 0,F.z (2*q),T), (F.z 0,F.z (-2*q),T), (u,F.z q,T), (u,F.z (-q),T), (v,F.z q,T), (v,F.z (-q),T)]
theorem C_hex {t : F.α} (ht : F.v t = √3) {q : Int} {S : F.α} (hq : 0 < q) (h : p.walls = hexW F t q S) (he : p.ell = false) : hex (F.v S/q) = Cset p := by
  have q0 : (0:ℝ) < q := by exact_mod_cast hq
  ext z; simp only [hex, Cset, h, he, hexW, F.v_z, F.v_mul, ht, Set.mem_ofPred_eq, List.forall_mem_cons, List.not_mem_nil, strip q0]
  push_cast
  have e1 : (q:ℝ)*(√3/2*(F.v S/q)) = √3*F.v S/2 := by field_simp
  have e2 : (q:ℝ)*(√3*(F.v S/q)) = √3*F.v S := by field_simp
  rw [e1, e2]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩, e, f⟩; refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ h => h.elim⟩, by simp⟩ <;> linarith
  · rintro ⟨⟨a, b, c, d, e, f, -⟩, -⟩; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
def ellW (F : Fd) (q : Int) (S : F.α) : List (F.α × F.α × F.α) :=
  [(F.z q,F.z 0,S), (F.z (-q),F.z 0,S), (F.z 0,F.z q,S), (F.z 0,F.z (-q),S)]
theorem C_ell {q : Int} {S : F.α} (hq : 0 < q) (h : p.walls = ellW F q S) (he : p.ell = true) : ell (F.v S/q) = Cset p := by
  have q0 : (0:ℝ) < q := by exact_mod_cast hq
  have e1 : (q:ℝ)*(F.v S/q) = F.v S := by field_simp
  ext z; simp only [ell, Cset, h, he, ellW, F.v_z, Set.mem_ofPred_eq, List.forall_mem_cons, List.not_mem_nil, strip q0, e1]
  push_cast
  constructor
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩, e⟩; refine ⟨⟨?_, ?_, ?_, ?_, fun _ h => h.elim⟩, fun _ => e⟩ <;> linarith
  · rintro ⟨⟨a, b, c, d, -⟩, e⟩; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, e trivial⟩ <;> linarith
/-- 정오각형 그릇의 벽: 조각의 변에 q 를, 거리에 S 를 곱한다 -/
def penW (F : Fd) (a r : F.α) (q : Int) (S : F.α) : List (F.α × F.α × F.α) :=
  (penE F a r).map fun e => (F.mul (F.z q) e.1, F.mul (F.z q) e.2.1, F.mul e.2.2 S)
theorem pen_scale {s : ℝ} (hs : 0 < s) (z : ℂ) : z ∈ pen s ↔ (⟨z.re/s, z.im/s⟩ : ℂ) ∈ pentagon := by
  simp only [pen, pentagon, Set.mem_ofPred_eq]
  refine forall_congr' fun k => ?_
  generalize cos (2*π*(k:ℕ)/5 - π/2) = c; generalize sin (2*π*(k:ℕ)/5 - π/2) = d; generalize Real.tan (π/5) = t
  rw [show z.re/s*c + z.im/s*d = (z.re*c+z.im*d)/s by ring, div_le_iff₀ hs, show 1/(2*t)*s = s/(2*t) by ring]
theorem C_pen {a r : F.α} (ha : F.v a = √5) (hr : F.v r = √(10-2*√5)) {q : Int} {S : F.α} (hq : 0 < q) (hS : 0 < F.v S) (h : p.walls = penW F a r q S) (he : p.ell = false) :
    pen (F.v S/q) = Cset p := by
  have q0 : (0:ℝ) < q := by exact_mod_cast hq
  let p0 : Prob F := { p with edges := penE F a r }
  have K0 : pentagon = Kset p0 := K_pen ha hr rfl
  ext z; rw [pen_scale (div_pos hS q0), K0]
  simp only [Kset, Cset, h, he, penW, p0, Set.mem_ofPred_eq, List.forall_mem_map, F.v_mul, F.v_z]
  have key : ∀ x y w : ℝ, x*(z.re/(F.v S/q)) + y*(z.im/(F.v S/q)) ≤ w ↔ q*x*z.re + q*y*z.im ≤ w*F.v S := fun x y w => by
    rw [show x*(z.re/(F.v S/q)) + y*(z.im/(F.v S/q)) = (q*x*z.re + q*y*z.im)/F.v S by field_simp, div_le_iff₀ hS]
  simp only [key]; simp
theorem g_pen : Grow pen where
  sc l s _ hl z h k := by
    have := mul_le_mul_of_nonneg_left (h k) hl.le
    simp only [Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    rw [show l*s/(2*Real.tan (π/5)) = l*(s/(2*Real.tan (π/5))) by ring]; linarith
  mono s t h z hz k := (hz k).trans (div_le_div_of_nonneg_right h (by
    have : 0 < Real.tan (π/5) := tan_pos_of_pos_of_lt_pi_div_two (by positivity) (by linarith [pi_pos])
    positivity))

/-! ## 정삼각형 조각과 직각이등변삼각형 조각. 거울 대칭 축이 y 축이고 무게중심이 원점인 자리로 옮겨 쓴다 -/
theorem of_iso {n : ℕ} {K K0 : Set ℂ} {B : ℝ → Set ℂ} {σ : ℝ} (g : ℂ ≃ᵢ ℂ) (h : K = g '' K0) (hl : IsLeast {s | Fits n K0 (B s)} σ) :
    IsLeast {s | Fits n K (B s)} σ := by
  have : ∀ s, Fits n K (B s) ↔ Fits n K0 (B s) := fun s => by
    subst h; constructor
    · rintro ⟨f, h1, h2⟩
      refine ⟨fun i => g.trans (f i), fun i => ?_, fun i j hij => ?_⟩
      · have := h1 i; rwa [← Set.image_comp] at this
      · have := h2 i j hij; rwa [← Set.image_comp, ← Set.image_comp] at this
    · rintro ⟨f, h1, h2⟩
      have e : ∀ i, (g.symm.trans (f i)) '' (g '' K0) = f i '' K0 := fun i => by
        rw [← Set.image_comp]; congr 1; ext x; simp
      exact ⟨fun i => g.symm.trans (f i), fun i => by rw [e]; exact h1 i, fun i j hij => by rw [e, e]; exact h2 i j hij⟩
  simpa only [this] using hl
def triC : Set ℂ := {z | -(6*z.im) ≤ √3 ∧ 3*√3*z.re + 3*z.im ≤ √3 ∧ -(3*√3*z.re) + 3*z.im ≤ √3}
def tanC : Set ℂ := {z | -(6*z.im) ≤ √2 ∧ 3*z.re + 3*z.im ≤ √2 ∧ -(3*z.re) + 3*z.im ≤ √2}
theorem tri_iso : ∃ g : ℂ ≃ᵢ ℂ, tri 1 = g '' triC := by
  refine ⟨IsometryEquiv.addRight (⟨1/2, √3/6⟩ : ℂ), ?_⟩
  have h3 : √3*√3 = 3 := mul_self_sqrt (by norm_num)
  have ap : ∀ z : ℂ, (IsometryEquiv.addRight (⟨1/2, √3/6⟩ : ℂ)) z = ⟨z.re + 1/2, z.im + √3/6⟩ := fun z => rfl
  ext z; constructor
  · rintro ⟨a, b, c⟩
    refine ⟨⟨z.re - 1/2, z.im - √3/6⟩, ⟨?_, ?_, ?_⟩, ?_⟩
    · simp only; linarith
    · simp only; linarith
    · simp only; linarith
    · rw [ap]; apply Complex.ext <;> simp
  · rintro ⟨y, ⟨a, b, c⟩, rfl⟩
    rw [ap]; refine ⟨?_, ?_, ?_⟩ <;> simp only <;> linarith
theorem tan_iso : ∃ g : ℂ ≃ᵢ ℂ, tan 1 = g '' tanC := by
  have h2 : √2*√2 = 2 := mul_self_sqrt (by norm_num)
  have s0 : 0 < √2 := by positivity
  have hn : ‖(⟨-(√2/2), √2/2⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_mk]; linear_combination h2/2
  obtain ⟨w, hw⟩ : ∃ w : Circle, (w : ℂ) = ⟨-(√2/2), √2/2⟩ := ⟨(⟨_, mem_sphere_zero_iff_norm.2 hn⟩ : Metric.sphere (0:ℂ) 1), rfl⟩
  refine ⟨(rotation w).toIsometryEquiv.trans (IsometryEquiv.addRight (⟨1/3, 1/3⟩ : ℂ)), ?_⟩
  have ap : ∀ z : ℂ, ((rotation w).toIsometryEquiv.trans (IsometryEquiv.addRight (⟨1/3, 1/3⟩ : ℂ))) z = ⟨-(√2/2)*z.re - √2/2*z.im + 1/3, √2/2*z.re - √2/2*z.im + 1/3⟩ := fun z => by
    change rotation w z + (⟨1/3, 1/3⟩ : ℂ) = _
    rw [rotation_apply, hw]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re]
    · simp only [Complex.add_im, Complex.mul_im]; ring
  ext z; constructor
  · rintro ⟨a, b, c⟩
    refine ⟨⟨√2/2*(z.im - z.re), √2/2*(2/3 - z.re - z.im)⟩, ⟨?_, ?_, ?_⟩, ?_⟩
    · nlinarith
    · nlinarith
    · nlinarith
    · rw [ap]; apply Complex.ext
      · simp only; linear_combination (z.re/2 - 1/6)*h2
      · simp only; linear_combination (z.im/2 - 1/6)*h2
  · rintro ⟨y, ⟨a, b, c⟩, rfl⟩
    rw [ap]; refine ⟨?_, ?_, ?_⟩ <;> simp only
    · nlinarith
    · nlinarith
    · nlinarith
/-- t 는 √3 -/
def triE (F : Fd) (t : F.α) : List (F.α × F.α × F.α) := let u := F.mul (F.z 3) t; [(F.z 0,F.z (-6),t), (u,F.z 3,t), (F.neg u,F.z 3,t)]
/-- t 는 √2 -/
def tanE (F : Fd) (t : F.α) : List (F.α × F.α × F.α) := [(F.z 0,F.z (-6),t), (F.z 3,F.z 3,t), (F.z (-3),F.z 3,t)]
theorem K_tri {t : F.α} (ht : F.v t = √3) (h : p.edges = triE F t) : triC = Kset p := by
  ext z; simp only [triC, Kset, h, triE, F.v_z, F.v_neg, F.v_mul, ht, Set.mem_ofPred_eq, List.forall_mem_cons, List.not_mem_nil]
  push_cast
  constructor
  · rintro ⟨a, b, c⟩; refine ⟨?_, ?_, ?_, fun _ h => h.elim⟩ <;> linarith
  · rintro ⟨a, b, c, -⟩; refine ⟨?_, ?_, ?_⟩ <;> linarith
theorem K_tan {t : F.α} (ht : F.v t = √2) (h : p.edges = tanE F t) : tanC = Kset p := by
  ext z; simp only [tanC, Kset, h, tanE, F.v_z, ht, Set.mem_ofPred_eq, List.forall_mem_cons, List.not_mem_nil]
  push_cast
  constructor
  · rintro ⟨a, b, c⟩; refine ⟨?_, ?_, ?_, fun _ h => h.elim⟩ <;> linarith
  · rintro ⟨a, b, c, -⟩; refine ⟨?_, ?_, ?_⟩ <;> linarith
end Packing.K
