import Pack2.K4
import Pack2.Shapes2
import Pack2.Defs2
/-! 일반 수 체계 위의 도형 보조정리와, 하계와 상계를 합치는 정리. -/
namespace Packing.K
open Real
open Packing.Cert (Grow strip)
variable {F : Fd} {p : Prob F}

/-! ## 그릇. S/q 가 크기다 -/
def domW (F : Fd) (q : Int) (S : F.α) : List (F.α × F.α × F.α) :=
  [(F.z (-q),F.z 0,F.z 0), (F.z 0,F.z (-q),F.z 0), (F.z q,F.z 0,F.add S S), (F.z 0,F.z q,S)]
def squW (F : Fd) (q : Int) (S : F.α) : List (F.α × F.α × F.α) :=
  [(F.z (-q),F.z 0,F.z 0), (F.z 0,F.z (-q),F.z 0), (F.z q,F.z 0,S), (F.z 0,F.z q,S)]
def tanW (F : Fd) (q : Int) (S : F.α) : List (F.α × F.α × F.α) :=
  [(F.z (-q),F.z 0,F.z 0), (F.z 0,F.z (-q),F.z 0), (F.z q,F.z q,S)]
/-- t 는 √3 -/
def triW (F : Fd) (t : F.α) (q : Int) (S : F.α) : List (F.α × F.α × F.α) :=
  [(F.z 0,F.z (-q),F.z 0), (F.neg (F.mul (F.z q) t),F.z q,F.z 0), (F.mul (F.z q) t,F.z q,F.mul t S)]
theorem C_dom {q : Int} {S : F.α} (hq : 0 < q) (h : p.walls = domW F q S) (he : p.ell = false) : dom (F.v S/q) = Cset p := by
  have q0 : (0:ℝ) < q := by exact_mod_cast hq
  have e2 : ∀ x : ℝ, 2*(x/q) = 2*x/q := fun x => by ring
  ext z; simp only [dom, Cset, h, he, domW, F.v_z, F.v_add, Set.mem_ofPred_eq, List.forall_mem_cons, List.not_mem_nil, e2, le_div_iff₀ q0]
  push_cast
  constructor
  · rintro ⟨a, b, c, d⟩
    have a := mul_nonneg q0.le a; have c := mul_nonneg q0.le c
    refine ⟨⟨?_, ?_, ?_, ?_, fun _ h => h.elim⟩, by simp⟩ <;> linarith
  · rintro ⟨⟨a, b, c, d, -⟩, -⟩
    refine ⟨le_of_mul_le_mul_left ?_ q0, ?_, le_of_mul_le_mul_left ?_ q0, ?_⟩ <;> linarith
theorem C_squ {q : Int} {S : F.α} (hq : 0 < q) (h : p.walls = squW F q S) (he : p.ell = false) : squ (F.v S/q) = Cset p := by
  have q0 : (0:ℝ) < q := by exact_mod_cast hq
  ext z; simp only [squ, Cset, h, he, squW, F.v_z, Set.mem_ofPred_eq, List.forall_mem_cons, List.not_mem_nil, le_div_iff₀ q0]
  push_cast
  constructor
  · rintro ⟨a, b, c, d⟩
    have a := mul_nonneg q0.le a; have c := mul_nonneg q0.le c
    refine ⟨⟨?_, ?_, ?_, ?_, fun _ h => h.elim⟩, by simp⟩ <;> linarith
  · rintro ⟨⟨a, b, c, d, -⟩, -⟩
    refine ⟨le_of_mul_le_mul_left ?_ q0, ?_, le_of_mul_le_mul_left ?_ q0, ?_⟩ <;> linarith
theorem C_tan {q : Int} {S : F.α} (hq : 0 < q) (h : p.walls = tanW F q S) (he : p.ell = false) : tan (F.v S/q) = Cset p := by
  have q0 : (0:ℝ) < q := by exact_mod_cast hq
  ext z; simp only [tan, Cset, h, he, tanW, F.v_z, Set.mem_ofPred_eq, List.forall_mem_cons, List.not_mem_nil, le_div_iff₀ q0]
  push_cast
  constructor
  · rintro ⟨a, b, c⟩
    have a := mul_nonneg q0.le a; have b := mul_nonneg q0.le b
    refine ⟨⟨?_, ?_, ?_, fun _ h => h.elim⟩, by simp⟩ <;> linarith
  · rintro ⟨⟨a, b, c, -⟩, -⟩
    refine ⟨le_of_mul_le_mul_left ?_ q0, le_of_mul_le_mul_left ?_ q0, ?_⟩ <;> linarith
theorem C_tri {t : F.α} (ht : F.v t = √3) {q : Int} {S : F.α} (hq : 0 < q) (h : p.walls = triW F t q S) (he : p.ell = false) : tri (F.v S/q) = Cset p := by
  have q0 : (0:ℝ) < q := by exact_mod_cast hq
  ext z; simp only [tri, Cset, h, he, triW, F.v_z, F.v_mul, F.v_neg, ht, Set.mem_ofPred_eq, List.forall_mem_cons, List.not_mem_nil]
  push_cast
  have e : (q:ℝ)*(√3*(F.v S/q - z.re)) = √3*F.v S - q*√3*z.re := by field_simp
  constructor
  · rintro ⟨a, b, c⟩
    have a := mul_nonneg q0.le a; have b := mul_le_mul_of_nonneg_left b q0.le; have c := mul_le_mul_of_nonneg_left c q0.le
    rw [e] at c
    refine ⟨⟨?_, ?_, ?_, fun _ h => h.elim⟩, by simp⟩ <;> linarith
  · rintro ⟨⟨a, b, c, -⟩, -⟩
    refine ⟨?_, ?_, ?_⟩ <;> refine le_of_mul_le_mul_left ?_ q0
    · linarith
    · linarith
    · rw [e]; linarith

/-- t 는 √2 -/
def octW (F : Fd) (t : F.α) (q : Int) (S : F.α) : List (F.α × F.α × F.α) :=
  let A := F.mul (F.add (F.z 1) t) S; let B := F.mul (F.add (F.z 2) t) S
  [(F.z (2*q),F.z 0,A), (F.z (-2*q),F.z 0,A), (F.z 0,F.z (2*q),A), (F.z 0,F.z (-2*q),A),
   (F.z (2*q),F.z (2*q),B), (F.z (-2*q),F.z (-2*q),B), (F.z (2*q),F.z (-2*q),B), (F.z (-2*q),F.z (2*q),B)]
theorem C_oct {t : F.α} (ht : F.v t = √2) {q : Int} {S : F.α} (hq : 0 < q) (h : p.walls = octW F t q S) (he : p.ell = false) : oct (F.v S/q) = Cset p := by
  have q0 : (0:ℝ) < q := by exact_mod_cast hq
  ext z; simp only [oct, Cset, h, he, octW, F.v_z, F.v_mul, F.v_add, ht, Set.mem_ofPred_eq, List.forall_mem_cons, List.not_mem_nil, strip q0]
  push_cast
  have e1 : (q:ℝ)*((1+√2)/2*(F.v S/q)) = (1+√2)*F.v S/2 := by field_simp
  have e2 : (q:ℝ)*((2+√2)/2*(F.v S/q)) = (2+√2)*F.v S/2 := by field_simp
  rw [e1, e2]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩, ⟨e, f⟩, g, i⟩; refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ h => h.elim⟩, by simp⟩ <;> linarith
  · rintro ⟨⟨a, b, c, d, e, f, g, i, -⟩, -⟩; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-! ## 조각 -/
def squE (F : Fd) : List (F.α × F.α × F.α) := [(F.z 2,F.z 0,F.z 1), (F.z 0,F.z 2,F.z 1), (F.z (-2),F.z 0,F.z 1), (F.z 0,F.z (-2),F.z 1)]
def domE (F : Fd) : List (F.α × F.α × F.α) := [(F.z 1,F.z 0,F.z 1), (F.z 0,F.z 2,F.z 1), (F.z (-1),F.z 0,F.z 1), (F.z 0,F.z (-2),F.z 1)]
/-- t 는 √3 -/
def hexE (F : Fd) (t : F.α) : List (F.α × F.α × F.α) :=
  [(F.z 0,F.z 2,t), (F.z 0,F.z (-2),t), (t,F.z 1,t), (t,F.z (-1),t), (F.neg t,F.z 1,t), (F.neg t,F.z (-1),t)]
/-- t 는 √2 -/
def octE (F : Fd) (t : F.α) : List (F.α × F.α × F.α) :=
  let h := F.add (F.z 1) t
  [(F.z 2,F.z 0,h), (t,t,h), (F.z 0,F.z 2,h), (F.neg t,t,h), (F.z (-2),F.z 0,h), (F.neg t,F.neg t,h), (F.z 0,F.z (-2),h), (t,F.neg t,h)]
/-- a 는 √5, r 은 √(10-2√5). 변마다 8√5 를 곱했다 -/
def penE (F : Fd) (a r : F.α) : List (F.α × F.α × F.α) :=
  let s1 := F.mul (F.add (F.z 5) a) r; let c1 := F.add (F.z 10) (F.mul (F.z (-2)) a)
  let s2 := F.mul (F.mul (F.z 2) a) r; let c2 := F.add (F.z 10) (F.mul (F.z 2) a); let h := F.mul (F.add (F.z 3) a) r
  [(F.z 0,F.mul (F.z (-8)) a,h), (s1,F.neg c1,h), (s2,c2,h), (F.neg s2,c2,h), (F.neg s1,F.neg c1,h)]
theorem K_squ (h : p.edges = squE F) : box 1 1 = Kset p := by
  ext z; simp only [box, Kset, h, squE, F.v_z, Set.mem_ofPred_eq, abs_le, List.forall_mem_cons, List.not_mem_nil]
  push_cast
  constructor
  · rintro ⟨⟨a, b⟩, c, d⟩; refine ⟨?_, ?_, ?_, ?_, fun _ h => h.elim⟩ <;> linarith
  · rintro ⟨a, b, c, d, -⟩; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
theorem K_dom (h : p.edges = domE F) : box 2 1 = Kset p := by
  ext z; simp only [box, Kset, h, domE, F.v_z, Set.mem_ofPred_eq, abs_le, List.forall_mem_cons, List.not_mem_nil]
  push_cast
  constructor
  · rintro ⟨⟨a, b⟩, c, d⟩; refine ⟨?_, ?_, ?_, ?_, fun _ h => h.elim⟩ <;> linarith
  · rintro ⟨a, b, c, d, -⟩; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
theorem K_hex {t : F.α} (ht : F.v t = √3) (h : p.edges = hexE F t) : hexagon = Kset p := by
  ext z; simp only [hexagon, Kset, h, hexE, F.v_z, F.v_neg, ht, Set.mem_ofPred_eq, abs_le, List.forall_mem_cons, List.not_mem_nil]
  push_cast
  constructor
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩, e, f⟩; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ h => h.elim⟩ <;> linarith
  · rintro ⟨a, b, c, d, e, f, -⟩; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
theorem K_oct {t : F.α} (ht : F.v t = √2) (h : p.edges = octE F t) : octagon = Kset p := by
  have s0 : (0:ℝ) < √2 := by positivity
  have s2 : √2*√2 = 2 := mul_self_sqrt (by norm_num)
  rw [octagon_eq]
  ext z; simp only [Oct4.O0, Oct4.r2, Kset, h, octE, F.v_z, F.v_neg, F.v_add, ht, Set.mem_ofPred_eq, abs_le, List.forall_mem_cons, List.not_mem_nil]
  push_cast
  constructor
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩, ⟨e, f⟩, g, i⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ h => h.elim⟩ <;> nlinarith
  · rintro ⟨a, b, c, d, e, f, g, i, -⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

/-! 36° 의 값: cos 36° = (1+√5)/4, sin 36° = √(10-2√5)/4 -/
theorem s5 : √5*√5 = 5 := mul_self_sqrt (by norm_num)
theorem s5_lt : √5 < 9/4 := by rw [sqrt_lt' (by norm_num)]; norm_num
theorem s5_gt : 2 < √5 := by rw [lt_sqrt (by norm_num)]; norm_num
theorem rh : √(10-2*√5)*√(10-2*√5) = 10-2*√5 := mul_self_sqrt (by linarith [s5_lt])
theorem rh_pos : 0 < √(10-2*√5) := sqrt_pos.2 (by linarith [s5_lt])
theorem sin36 : sin (π/5) = √(10-2*√5)/4 := by
  have h0 : 0 < sin (π/5) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  have h1 := sin_sq_add_cos_sq (π/5); rw [cos_pi_div_five] at h1
  have h2 : sin (π/5)^2 = (√(10-2*√5)/4)^2 := by linear_combination h1 - rh/16 - s5/16
  exact (sq_eq_sq₀ h0.le (by positivity)).1 h2
theorem K_pen {a r : F.α} (ha : F.v a = √5) (hr : F.v r = √(10-2*√5)) (h : p.edges = penE F a r) : pentagon = Kset p := by
  have c1 := cos_pi_div_five; have s1 := sin36
  have h5 := s5; have hrr := rh; have r0 := rh_pos; have g5 := s5_gt; have l5 := s5_lt
  set A := √5 with hA; set R := √(10-2*A) with hR
  have c2 : cos (2*(π/5)) = (A-1)/4 := by rw [cos_two_mul, c1]; linear_combination h5/8
  have s2 : sin (2*(π/5)) = (1+A)*R/8 := by rw [sin_two_mul, c1, s1]; ring
  have c4 : cos (4*(π/5)) = -(1+A)/4 := by rw [show 4*(π/5) = π-π/5 by ring, cos_pi_sub, c1]; ring
  have s4 : sin (4*(π/5)) = R/4 := by rw [show 4*(π/5) = π-π/5 by ring, sin_pi_sub, s1]
  have c6 : cos (6*(π/5)) = -(1+A)/4 := by rw [show 6*(π/5) = π/5+π by ring, cos_add_pi, c1]; ring
  have s6 : sin (6*(π/5)) = -(R/4) := by rw [show 6*(π/5) = π/5+π by ring, sin_add_pi, s1]
  have c8 : cos (8*(π/5)) = (A-1)/4 := by rw [show 8*(π/5) = 2*π-2*(π/5) by ring, cos_two_pi_sub, c2]
  have s8 : sin (8*(π/5)) = -((1+A)*R/8) := by rw [show 8*(π/5) = 2*π-2*(π/5) by ring, sin_two_pi_sub, s2]
  have ht : 1/(2*Real.tan (π/5)) = (3+A)*R/(8*A) := by
    have a1 : 0 < 1+A := by linarith
    have : 1/(2*Real.tan (π/5)) = (1+A)/(2*R) := by rw [tan_eq_sin_div_cos, c1, s1]; field_simp
    rw [this, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (12:ℝ)*h5 - (2*(3+A))*hrr
  have e : ∀ x : ℝ, cos (x-π/2) = sin x ∧ sin (x-π/2) = -cos x := fun x => ⟨cos_sub_pi_div_two x, sin_sub_pi_div_two x⟩
  have k8 : 0 < 8*A := by linarith
  ext z
  have hp : z ∈ pentagon ↔ ∀ k : Fin 5, z.re*sin (2*(k:ℕ)*(π/5)) - z.im*cos (2*(k:ℕ)*(π/5)) ≤ (3+A)*R/(8*A) := by
    simp only [pentagon, Set.mem_ofPred_eq, ht, e]
    refine forall_congr' fun k => ?_
    rw [show 2*π*(k:ℕ)/5 = 2*(k:ℕ)*(π/5) by ring]; constructor <;> intro h <;> linarith
  rw [hp]
  simp only [Kset, h, penE, F.v_z, F.v_neg, F.v_add, F.v_mul, ha, hr, Set.mem_ofPred_eq, List.forall_mem_cons, List.not_mem_nil, le_div_iff₀ k8]
  push_cast
  constructor
  · intro H
    have h0 := H 0; have h1 := H 1; have h2 := H 2; have h3 := H 3; have h4 := H 4
    norm_num at h0 h1 h2 h3 h4
    rw [s2, c2] at h1; rw [s4, c4] at h2; rw [s6, c6] at h3; rw [s8, c8] at h4
    refine ⟨?_, ?_, ?_, ?_, ?_, fun _ h => h.elim⟩
    · linarith
    · linear_combination h1 - (z.re*R - 2*z.im)*h5
    · linear_combination h2 - (2*z.im)*h5
    · linear_combination h3 - (2*z.im)*h5
    · linear_combination h4 + (z.re*R + 2*z.im)*h5
  · rintro ⟨h0, h1, h2, h3, h4, -⟩ k
    fin_cases k <;> norm_num
    · linarith
    · rw [s2, c2]; linear_combination h1 + (z.re*R - 2*z.im)*h5
    · rw [s4, c4]; linear_combination h2 + (2*z.im)*h5
    · rw [s6, c6]; linear_combination h3 + (2*z.im)*h5
    · rw [s8, c8]; linear_combination h4 - (z.re*R + 2*z.im)*h5

/-- 하계 증서(수 체계 F)와 배치(수 체계 G)를 합친다. 둘의 수 체계는 달라도 된다 -/
theorem least {G : Fd} {p' : Prob G} {H : F.α × F.α} {M n : Nat} {arcs : List (ArcC F)} {D : Nat} {l : List (Pose G)} (hh : headOK p H M n = true)
    (hc : chain F ((F.z 1),(F.z 0)) H arcs = true) (ha : ∀ a ∈ arcs, arcOK p a = true) (hp : placeOK p' D l = true) (hl : l.length = n)
    {K : Set ℂ} (hK : K = Kset p) (hK' : K = Kset p') {B : ℝ → Set ℂ} (g : Grow B) {σ : ℝ} (hB : B σ = Cset p) (hB' : B σ = Cset p') (σ0 : 0 < σ) :
    IsLeast {s | Fits n K (B s)} σ :=
  ⟨by change Fits n K (B σ); rw [hK', hB', ← hl]; exact upper hp, fun _ h => lower hh hc ha hK hB.le g.sc g.mono σ0 h⟩
end Packing.K
