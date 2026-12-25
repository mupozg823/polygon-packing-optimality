import Pack2.J8
import Pack2.Num
/-! 마무리 틀: 최적 배치 q* 둘레에서 닿는 줄의 비음수 결합이 폭을 15/16 배로 거듭 줄인다. 남는 것은 q* 하나이고 벽에 닿으므로 모순.
q* 의 자리와 코사인·사인, 닿는 줄의 상수 0 은 수체 F 에서 정확히 셈한다. -/
namespace Packing.J
open Real
open Packing.K (Fd)

theorem tstar {p : Int} (hp : |p| ≤ 3298534883328) {c s : ℝ} (h1 : c^2 + s^2 = 1) (hc : |c*2^56 - (cosI p:ℝ)| ≤ 2^17) (hs : |s*2^56 - (sinI p:ℝ)| ≤ 2^17) :
    ∃ t : ℝ, cos t = c ∧ sin t = s ∧ |t*2^41 - (p:ℝ)| ≤ 32 := by
  obtain ⟨k1, k2⟩ := trig_ok hp
  set θ := (p:ℝ)/2^41 with hθ
  have e0 : (0:ℝ) < 2^56 := by positivity
  have d1 : |c - cos θ| ≤ 1/2^38 := by
    have a : |c - (cosI p:ℝ)/2^56| ≤ 2^17/2^56 := by
      have : c - (cosI p:ℝ)/2^56 = (c*2^56 - cosI p)/2^56 := by field_simp
      rw [this, abs_div, abs_of_pos e0]; gcongr
    have := abs_le.1 a; have := abs_le.1 k1; rw [abs_le]; norm_num at *; constructor <;> linarith
  have d2 : |s - sin θ| ≤ 1/2^38 := by
    have a : |s - (sinI p:ℝ)/2^56| ≤ 2^17/2^56 := by
      have : s - (sinI p:ℝ)/2^56 = (s*2^56 - sinI p)/2^56 := by field_simp
      rw [this, abs_div, abs_of_pos e0]; gcongr
    have := abs_le.1 a; have := abs_le.1 k2; rw [abs_le]; norm_num at *; constructor <;> linarith
  have cs := cos_sq_add_sin_sq θ
  have c1 := abs_cos_le_one θ
  have s1 := abs_sin_le_one θ
  set u := s*cos θ - c*sin θ with hu
  set w := c*cos θ + s*sin θ with hw
  have uw : u^2 + w^2 = 1 := by have : u^2 + w^2 = (c^2+s^2)*(cos θ^2 + sin θ^2) := by rw [hu, hw]; ring
                                rw [this, h1, cs, one_mul]
  have u0 : |u| ≤ 2/2^38 := by
    have e : u = (s - sin θ)*cos θ - (c - cos θ)*sin θ := by rw [hu]; ring
    rw [e]; refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_mul]
    have := mul_le_mul d2 c1 (abs_nonneg _) (by positivity); have := mul_le_mul d1 s1 (abs_nonneg _) (by positivity); linarith
  have w0 : 0 ≤ w := by
    have e : w = 1 + (c - cos θ)*cos θ + (s - sin θ)*sin θ := by rw [hw]; linear_combination cs
    have a1 : |(c - cos θ)*cos θ| ≤ 1/2^38*1 := by rw [abs_mul]; exact mul_le_mul d1 c1 (abs_nonneg _) (by positivity)
    have a2 : |(s - sin θ)*sin θ| ≤ 1/2^38*1 := by rw [abs_mul]; exact mul_le_mul d2 s1 (abs_nonneg _) (by positivity)
    have := abs_le.1 a1; have := abs_le.1 a2; rw [e]; norm_num at *; linarith
  have ub := abs_le.1 u0
  have u1 : -1 ≤ u ∧ u ≤ 1 := by norm_num at ub; constructor <;> linarith [ub.1, ub.2]
  have s2 : sin (arcsin u) = u := sin_arcsin u1.1 u1.2
  have c2 : cos (arcsin u) = w := by rw [cos_arcsin, show 1 - u^2 = w^2 by linarith, sqrt_sq w0]
  refine ⟨θ + arcsin u, ?_, ?_, ?_⟩
  · rw [cos_add, s2, c2, hu, hw]; linear_combination c*cs
  · rw [sin_add, s2, c2, hu, hw]; linear_combination s*cs
  · have : |arcsin u| ≤ 2*|u| := by
      have key : ∀ v, 0 ≤ v → v ≤ 1 → arcsin v ≤ 2*v := fun v h0 h1 => by
        have a := mul_le_sin (arcsin_nonneg.2 h0) (arcsin_le_pi_div_two v)
        rw [sin_arcsin (by linarith) h1] at a
        have p4 := pi_le_four; have p0 := pi_pos
        have : 2/π*arcsin v ≥ 1/2*arcsin v := mul_le_mul_of_nonneg_right (by rw [div_le_div_iff₀ two_pos p0]; linarith) (arcsin_nonneg.2 h0)
        linarith
      rcases le_total 0 u with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (arcsin_nonneg.2 h)]; exact key u h u1.2
      · have := key (-u) (by linarith) (by linarith [u1.1]); rw [arcsin_neg] at this
        rw [abs_of_nonpos h, abs_of_nonpos (arcsin_nonpos.2 h)]; exact this
    have e : (θ + arcsin u)*2^41 - p = arcsin u*2^41 := by rw [hθ]; field_simp; ring
    rw [e, abs_mul, abs_of_pos (show (0:ℝ) < 2^41 by positivity)]
    have : |arcsin u| ≤ 4/2^38 := by linarith
    have := mul_le_mul_of_nonneg_right this (show (0:ℝ) ≤ 2^41 by positivity)
    norm_num at *; linarith

/-! ### 수체의 셈 -/
section
variable (F : Fd)
local infixl:65 " ⊞ " => F.add
local infixl:70 " ⊡ " => F.mul
local prefix:max "⊟" => F.neg
def aF (x : F.α) (k : F.α → Bool) : Bool := match F.nn x with | true => k x | false => F.nn ⊟x && F.f ⊟x k
def pF (x : F.α) (k : F.α → Bool) : Bool := match F.nn x with | true => k x | false => F.nn ⊟x && F.f (F.z 0) k
theorem aF_ok {x k} (h : aF F x k = true) : ∃ y, k y = true ∧ |F.v x| = F.v y := by
  unfold aF at h; split at h
  · rename_i h1; exact ⟨x, h, abs_of_nonneg (F.nn_ok h1)⟩
  · rw [Bool.and_eq_true, F.f_eq] at h
    have := F.nn_ok h.1; rw [F.v_neg] at this
    exact ⟨_, h.2, by rw [F.v_neg]; exact abs_of_nonpos (by linarith)⟩
theorem pF_ok {x k} (h : pF F x k = true) : ∃ y, k y = true ∧ F.v x ≤ F.v y ∧ 0 ≤ F.v y := by
  unfold pF at h; split at h
  · rename_i h1; exact ⟨x, h, le_rfl, F.nn_ok h1⟩
  · rw [Bool.and_eq_true, F.f_eq] at h
    have := F.nn_ok h.1; rw [F.v_neg] at this
    exact ⟨_, h.2, by rw [F.v_z]; push_cast; linarith, by rw [F.v_z]; simp⟩

abbrev A3 := F.α × F.α × F.α
abbrev FRow := List (Nat × A3 F) × F.α
/-- 조각의 최적 자세: 자리, 코사인, 사인, 각의 어림(1/2^41) -/
abbrev FQ := F.α × F.α × F.α × F.α × Int
def gg (a b c : F.α) (k : A3 F → Bool) : Bool := F.f a fun a => F.f b fun b => F.f c fun c => k (a, b, c)
theorem gg_eq (a b c k) : gg F a b c k = k (a, b, c) := by simp only [gg, F.f_eq]
def Zn (n : Nat) : F.α := F.z (Int.ofNat n)

theorem ofN (n : ℕ) : ((Int.ofNat n : Int):ℝ) = (n:ℝ) := by simp
/-- 벽에 닿는 줄. D 는 폭의 역수 -/
def wallF (D : Nat) (i : Nat) (q : FQ F) (V : F.α × F.α) (u : A3 F) (k : FRow F → Bool) : Bool :=
  F.f (q.2.2.1 ⊡ V.1 ⊞ ⊟(q.2.2.2.1 ⊡ V.2)) fun w1 => F.f (q.2.2.2.1 ⊡ V.1 ⊞ q.2.2.1 ⊡ V.2) fun w2 =>
  F.f (u.1 ⊡ w1 ⊞ u.2.1 ⊡ w2) fun mu => F.f (u.2.1 ⊡ w1 ⊞ ⊟(u.1 ⊡ w2)) fun mp =>
  F.f (u.1 ⊡ q.1 ⊞ u.2.1 ⊡ q.2.1 ⊞ mu ⊞ ⊟u.2.2) F.nn && pF F mu fun M => aF F mp fun P =>
  F.f (Zn F (3*D*D) ⊡ M ⊞ Zn F D ⊡ P) fun Q => gg F ⊟u.1 ⊟u.2.1 ⊟mp fun A => k ([(i, A)], Q)
/-- 짝이 닿는 줄: 조각 i 의 변 N, 조각 j 의 꼭짓점 V -/
def pairF (D : Nat) (h : F.α) (i j : Nat) (p q : FQ F) (N V : F.α × F.α) (k : FRow F → Bool) : Bool :=
  F.f (p.2.2.1 ⊡ N.1 ⊞ ⊟(p.2.2.2.1 ⊡ N.2)) fun n1 => F.f (p.2.2.2.1 ⊡ N.1 ⊞ p.2.2.1 ⊡ N.2) fun n2 =>
  F.f (q.2.2.1 ⊡ V.1 ⊞ ⊟(q.2.2.2.1 ⊡ V.2)) fun w1 => F.f (q.2.2.2.1 ⊡ V.1 ⊞ q.2.2.1 ⊡ V.2) fun w2 =>
  F.f (q.1 ⊞ ⊟p.1) fun X => F.f (q.2.1 ⊞ ⊟p.2.1) fun Y =>
  F.f (n1 ⊡ w1 ⊞ n2 ⊡ w2) fun mu => F.f (n2 ⊡ w1 ⊞ ⊟(n1 ⊡ w2)) fun mp => F.f (n1 ⊡ X ⊞ n2 ⊡ Y) fun q0 => F.f (n1 ⊡ Y ⊞ ⊟(n2 ⊡ X)) fun q1 =>
  F.f (h ⊞ ⊟(q0 ⊞ mu)) F.nn && F.f ⊟mu fun mu' => pF F mu' fun M => aF F mp fun P => aF F n1 fun a1 => aF F n2 fun a2 => aF F q1 fun aq => F.f (a1 ⊞ a2) fun nn =>
  F.f (Zn F 2 ⊡ nn ⊞ ⊟(Zn F D ⊡ q0)) fun m => pF F m fun M' =>
  F.f (Zn F (12*D*D) ⊡ (M ⊞ nn) ⊞ Zn F (8*D) ⊡ P ⊞ Zn F (3*D) ⊡ M' ⊞ Zn F D ⊡ aq ⊞ Zn F 2 ⊡ nn) fun Q =>
  gg F ⊟n1 ⊟n2 (q1 ⊞ ⊟mp) fun A => gg F n1 n2 mp fun B => k ([(i, A), (j, B)], Q)

def v2 (a : F.α × F.α) : ℝ × ℝ := (F.v a.1, F.v a.2)
def v3 (a : A3 F) : ℝ × ℝ × ℝ := (F.v a.1, F.v a.2.1, F.v a.2.2)
def dF (A : A3 F) (z : ℝ × ℝ × ℝ) : ℝ := F.v A.1*z.1 + F.v A.2.1*z.2.1 + F.v A.2.2*z.2.2
noncomputable def evF : List (Nat × A3 F) → (ℕ → ℝ × ℝ × ℝ) → ℝ
  | [], _ => 0
  | (i, A)::L, z => dF F A (z i) + evF L z
/-- 폭 l/D 안 -/
def Sm (D : ℝ) (l : ℝ) (z : ℝ × ℝ × ℝ) : Prop := |z.1| ≤ l/D ∧ |z.2.1| ≤ l/D ∧ |z.2.2| ≤ l/D
/-- 줄이 맞다 -/
def ROK (n : ℕ) (D : ℕ) (z : ℕ → ℝ × ℝ × ℝ) (R : FRow F) : Prop := ∀ l : ℝ, 0 ≤ l → l ≤ 1 → (∀ i < n, Sm D l (z i)) → 0 ≤ evF F R.1 z + l^2*(F.v R.2/(6*D^4))
/-- 자세의 어긋남 -/
def dz (q : FQ F) (ts x y t : ℝ) : ℝ × ℝ × ℝ := (x - F.v q.1, y - F.v q.2.1, t - ts)

theorem wallF_ok {D n i : ℕ} (D0 : 0 < D) (hi : i < n) {q V u k} {x y t ts : ℝ} {z} (hz : z i = dz F q ts x y t) (hc : cos ts = F.v q.2.2.1) (hs : sin ts = F.v q.2.2.2.1)
    (H : (v3 F u).1*(x + r1 t (v2 F V)) + (v3 F u).2.1*(y + r2 t (v2 F V)) ≤ (v3 F u).2.2) (h : wallF F D i q V u k = true) : ∃ R, k R = true ∧ ROK F n D z R := by
  simp only [wallF, F.f_eq, Bool.and_eq_true] at h
  obtain ⟨h0, h⟩ := h
  obtain ⟨M, h, M1, M2⟩ := pF_ok F h
  obtain ⟨P, h, P1⟩ := aF_ok F h
  rw [gg_eq] at h
  refine ⟨_, h, fun l l0 l1 hl => ?_⟩
  have h0 := F.nn_ok h0
  have D0' : (0:ℝ) < D := by exact_mod_cast D0
  have hi' := hl i hi; rw [hz] at hi'
  obtain ⟨_, _, h3⟩ := hi'
  simp only [dz] at h3
  have e1 : r1 ts (v2 F V) = F.v q.2.2.1*F.v V.1 - F.v q.2.2.2.1*F.v V.2 := by simp only [r1, v2, hc, hs]
  have e2 : r2 ts (v2 F V) = F.v q.2.2.2.1*F.v V.1 + F.v q.2.2.1*F.v V.2 := by simp only [r2, v2, hc, hs]
  have key := wall_lin (u1 := (v3 F u).1) (u2 := (v3 F u).2.1) (H := (v3 F u).2.2) (V := v2 F V) (l := l) (a := 1/D) (α := t - ts) (mx := F.v q.1) (my := F.v q.2.1) (dx := x - F.v q.1) (dy := y - F.v q.2.1) (by rw [mul_one_div]; exact h3) l0 l1 (by positivity)
    (by rw [add_sub_cancel, add_sub_cancel, add_sub_cancel]; exact H) (M := F.v M) (by rw [e1, e2]; simp only [F.v_add, F.v_mul, F.v_neg, v3] at M1 ⊢; linarith only [M1]) M2
  rw [e1, e2] at key
  simp only [F.v_add, F.v_mul, F.v_neg] at h0 P1
  rw [show F.v u.2.1*(F.v q.2.2.1*F.v V.1 + -(F.v q.2.2.2.1*F.v V.2)) + -(F.v u.1*(F.v q.2.2.2.1*F.v V.1 + F.v q.2.2.1*F.v V.2))
    = (v3 F u).2.1*(F.v q.2.2.1*F.v V.1 - F.v q.2.2.2.1*F.v V.2) - (v3 F u).1*(F.v q.2.2.2.1*F.v V.1 + F.v q.2.2.1*F.v V.2) by simp only [v3]; ring] at P1
  rw [P1] at key
  simp only [evF, dF, hz, dz, F.v_add, F.v_mul, F.v_neg, Zn, F.v_z, add_zero]
  have q1 : (1/(D:ℝ))^2/2*F.v M + (1/(D:ℝ))^3/6*F.v P = (3*(D:ℝ)*D*F.v M + D*F.v P)/(6*D^4) := by field_simp; ring
  rw [q1] at key
  simp only [v3] at key
  have e3 : ((Int.ofNat (3*D*D) : Int):ℝ) = 3*(D:ℝ)*D := by rw [ofN]; push_cast; ring
  have e4 : ((Int.ofNat D : Int):ℝ) = (D:ℝ) := by simp
  rw [e3, e4]; linarith

theorem pairF_ok {D n i j : ℕ} (D0 : 0 < D) (hi : i < n) (hj : j < n) {h' p q N V k} {xi yi ti xj yj tj si sj : ℝ} {z} (hzi : z i = dz F p si xi yi ti) (hzj : z j = dz F q sj xj yj tj)
    (hc : cos si = F.v p.2.2.1) (hs : sin si = F.v p.2.2.2.1) (hc' : cos sj = F.v q.2.2.1) (hs' : sin sj = F.v q.2.2.2.1)
    (H : F.v h' ≤ r1 ti (v2 F N)*(xj - xi + r1 tj (v2 F V)) + r2 ti (v2 F N)*(yj - yi + r2 tj (v2 F V))) (h : pairF F D h' i j p q N V k = true) : ∃ R, k R = true ∧ ROK F n D z R := by
  simp only [pairF, F.f_eq, Bool.and_eq_true] at h
  obtain ⟨h0, h⟩ := h
  obtain ⟨M, h, M1, M2⟩ := pF_ok F h
  obtain ⟨P, h, P1⟩ := aF_ok F h
  obtain ⟨a1, h, A1⟩ := aF_ok F h
  obtain ⟨a2, h, A2⟩ := aF_ok F h
  obtain ⟨aq, h, AQ⟩ := aF_ok F h
  obtain ⟨M', h, M3, M4⟩ := pF_ok F h
  rw [gg_eq, gg_eq] at h
  refine ⟨_, h, fun l l0 l1 hl => ?_⟩
  have h0 := F.nn_ok h0
  have D0' : (0:ℝ) < D := by exact_mod_cast D0
  have hi' := hl i hi; rw [hzi] at hi'
  have hj' := hl j hj; rw [hzj] at hj'
  obtain ⟨g1, g2, g3⟩ := hi'
  obtain ⟨g4, g5, g6⟩ := hj'
  simp only [dz] at g1 g2 g3 g4 g5 g6
  have e1 : r1 si (v2 F N) = F.v p.2.2.1*F.v N.1 + -(F.v p.2.2.2.1*F.v N.2) := by simp only [r1, v2, hc, hs]; ring
  have e2 : r2 si (v2 F N) = F.v p.2.2.2.1*F.v N.1 + F.v p.2.2.1*F.v N.2 := by simp only [r2, v2, hc, hs]
  have e3 : r1 sj (v2 F V) = F.v q.2.2.1*F.v V.1 + -(F.v q.2.2.2.1*F.v V.2) := by simp only [r1, v2, hc', hs']; ring
  have e4 : r2 sj (v2 F V) = F.v q.2.2.2.1*F.v V.1 + F.v q.2.2.1*F.v V.2 := by simp only [r2, v2, hc', hs']
  simp only [F.v_add, F.v_mul, F.v_neg] at h0 M1 P1 A1 A2 AQ M3
  rw [← e1, ← e2, ← e3, ← e4] at h0 M1 P1
  rw [← e1] at A1; rw [← e2] at A2; rw [← e1, ← e2] at AQ M3
  set n1 := r1 si (v2 F N); set n2 := r2 si (v2 F N); set w1 := r1 sj (v2 F V); set w2 := r2 sj (v2 F V)
  have dl : l/(D:ℝ) + l/D = l*(2/D) := by ring
  have key := pair_lin (l := l) (a := 1/D) (b := 1/D) (ex := 2/D) (ey := 2/D) (αi := ti - si) (αj := tj - sj) (ti := si) (tj := sj) (N := v2 F N) (V := v2 F V) (h := F.v h')
    (Dx := F.v q.1 + -F.v p.1) (Dy := F.v q.2.1 + -F.v p.2.1) (dx := (xj - F.v q.1) - (xi - F.v p.1)) (dy := (yj - F.v q.2.1) - (yi - F.v p.2.1)) (M := F.v M) (M' := F.v M'/D)
    (by rw [mul_one_div]; exact g3) (by rw [mul_one_div]; exact g6) l0 l1 (by positivity) (by positivity)
    (by have := abs_sub (xj - F.v q.1) (xi - F.v p.1); linarith) (by have := abs_sub (yj - F.v q.2.1) (yi - F.v p.2.1); linarith) (by positivity) (by positivity)
    (by rw [add_sub_cancel, add_sub_cancel]; refine H.trans (le_of_eq ?_); ring) M1 M2 (by
      have two : ((Int.ofNat 2 : Int):ℝ) = 2 := by rw [ofN]; push_cast; ring
      have dd : ((Int.ofNat D : Int):ℝ) = (D:ℝ) := by simp
      rw [Zn, Zn, F.v_z, F.v_z, two, dd, ← A1, ← A2] at M3
      rw [le_div_iff₀ D0']
      refine le_trans (le_of_eq ?_) M3
      change (|n1| *(2/D) + |n2| *(2/D) - (n1*_ + n2*_))*D = _
      field_simp; ring) (div_nonneg M4 D0'.le)
  change 0 ≤ n1*_ + n2*_ + (ti - si)*((n1*_ - n2*_) - (n2*w1 - n1*w2)) + (tj - sj)*(n2*w1 - n1*w2) + ((n1*_ + n2*_) + (n1*w1 + n2*w2) - F.v h')
      + l^2*((1/(D:ℝ)+1/D)^2/2*F.v M + (1/(D:ℝ)+1/D)^3/6*|n2*w1 - n1*w2| + 1/(D:ℝ)*(|n2| *(2/D) + |n1| *(2/D)) + (1/(D:ℝ))^2/2*(F.v M'/D) + (1/(D:ℝ))^3/6*(|n1*_ - n2*_| + (|n2| *(2/D) + |n1| *(2/D)))) at key
  rw [show n2*w1 + -(n1*w2) = n2*w1 - n1*w2 by ring] at P1
  rw [show n1*(F.v q.2.1 + -F.v p.2.1) + -(n2*(F.v q.1 + -F.v p.1)) = n1*(F.v q.2.1 + -F.v p.2.1) - n2*(F.v q.1 + -F.v p.1) by ring] at AQ
  rw [P1, A1, A2, AQ] at key
  have qq : (1/(D:ℝ)+1/D)^2/2*F.v M + (1/(D:ℝ)+1/D)^3/6*F.v P + 1/(D:ℝ)*(F.v a2*(2/D) + F.v a1*(2/D)) + (1/(D:ℝ))^2/2*(F.v M'/D) + (1/(D:ℝ))^3/6*(F.v aq + (F.v a2*(2/D) + F.v a1*(2/D)))
      = (12*(D:ℝ)*D*(F.v M + (F.v a1 + F.v a2)) + 8*D*F.v P + 3*D*F.v M' + D*F.v aq + 2*(F.v a1 + F.v a2))/(6*D^4) := by field_simp; ring
  rw [qq] at key
  have f1 : ((Int.ofNat (12*D*D) : Int):ℝ) = 12*(D:ℝ)*D := by rw [ofN]; push_cast; ring
  have f2 : ((Int.ofNat (8*D) : Int):ℝ) = 8*(D:ℝ) := by rw [ofN]; push_cast; ring
  have f3 : ((Int.ofNat (3*D) : Int):ℝ) = 3*(D:ℝ) := by rw [ofN]; push_cast; ring
  have f4 : ((Int.ofNat D : Int):ℝ) = (D:ℝ) := by simp
  have f5 : ((Int.ofNat 2 : Int):ℝ) = 2 := by rw [ofN]; push_cast; ring
  simp only [evF, dF, hzi, hzj, dz, F.v_add, F.v_mul, F.v_neg, Zn, F.v_z, add_zero, f1, f2, f3, f4, f5]
  rw [← e1, ← e2, ← e3, ← e4]
  linarith

/-! ### 결합과 되풀이 -/
def addA (p : F.α) (A B : A3 F) (k : A3 F → Bool) : Bool := gg F (p ⊡ A.1 ⊞ B.1) (p ⊡ A.2.1 ⊞ B.2.1) (p ⊡ A.2.2 ⊞ B.2.2) k
/-- 조각마다의 세 수 목록 S 에 줄을 더한다 -/
def addI (p : F.α) (A : A3 F) : Nat → List (A3 F) → (List (A3 F) → Bool) → Bool
  | _, [], _ => false
  | 0, B::S, k => addA F p A B fun B => k (B::S)
  | i+1, B::S, k => addI p A i S fun S => k (B::S)
def addR (p : F.α) : List (Nat × A3 F) → List (A3 F) → (List (A3 F) → Bool) → Bool
  | [], S, k => k S
  | (i, A)::L, S, k => addI F p A i S fun S => addR p L S k
noncomputable def evS : List (A3 F) → (ℕ → ℝ × ℝ × ℝ) → ℕ → ℝ
  | [], _, _ => 0
  | A::S, z, i => dF F A (z i) + evS S z (i+1)
theorem addI_ok {p A i S k} (h : addI F p A i S k = true) : ∃ S', k S' = true ∧ S'.length = S.length ∧ ∀ z s, evS F S' z s = F.v p*dF F A (z (s+i)) + evS F S z s := by
  induction S generalizing i k with
  | nil => simp [addI] at h
  | cons B S ih =>
    cases i with
    | zero =>
      rw [addI, addA, gg_eq] at h
      refine ⟨_, h, rfl, fun z s => ?_⟩
      simp only [evS, dF, F.v_add, F.v_mul, add_zero]; ring
    | succ i =>
      obtain ⟨S', h1, h2, h3⟩ := ih h
      refine ⟨_, h1, by simp [h2], fun z s => ?_⟩
      simp only [evS, h3]; rw [show s+1+i = s+(i+1) by omega]; ring
theorem addR_ok {p L S k} (h : addR F p L S k = true) : ∃ S', k S' = true ∧ S'.length = S.length ∧ ∀ z, evS F S' z 0 = F.v p*evF F L z + evS F S z 0 := by
  induction L generalizing S with
  | nil => exact ⟨S, h, rfl, fun z => by simp [evF]⟩
  | cons a L ih =>
    obtain ⟨i, A⟩ := a
    obtain ⟨S1, h1, h2, h3⟩ := addI_ok F h
    obtain ⟨S2, g1, g2, g3⟩ := ih h1
    refine ⟨S2, g1, g2.trans h2, fun z => ?_⟩
    rw [g3, h3, zero_add]; simp only [evF]; ring
def combF : List Nat → List (FRow F) → List (A3 F) → F.α → (List (A3 F) → F.α → Bool) → Bool
  | [], _, S, Q, k => k S Q
  | _::_, [], S, Q, k => k S Q
  | 0::ps, _::Rs, S, Q, k => combF ps Rs S Q k
  | (p+1)::ps, R::Rs, S, Q, k => F.f (Zn F (p+1)) fun q => F.f (q ⊡ R.2 ⊞ Q) fun Q => addR F q R.1 S fun S => combF ps Rs S Q k
/-- 결합한 식의 뜻 -/
def SOKF (n D : ℕ) (z : ℕ → ℝ × ℝ × ℝ) (S : List (A3 F)) (Q : F.α) : Prop := ∀ l : ℝ, 0 ≤ l → l ≤ 1 → (∀ i < n, Sm D l (z i)) → 0 ≤ evS F S z 0 + l^2*(F.v Q/(6*D^4))
theorem combF_ok {n D z ps Rs S Q k} (hR : ∀ R ∈ Rs, ROK F n D z R) (hS : SOKF F n D z S Q) (h : combF F ps Rs S Q k = true) : ∃ S' Q', k S' Q' = true ∧ S'.length = S.length ∧ SOKF F n D z S' Q' := by
  induction ps generalizing Rs S Q with
  | nil => exact ⟨S, Q, h, rfl, hS⟩
  | cons p ps ih =>
    cases Rs with
    | nil => cases p <;> exact ⟨S, Q, h, rfl, hS⟩
    | cons R Rs =>
      cases p with
      | zero => exact ih (fun R h => hR R (List.mem_cons_of_mem _ h)) hS h
      | succ p =>
        simp only [combF, F.f_eq] at h
        obtain ⟨S1, h1, h2, h3⟩ := addR_ok F h
        obtain ⟨S2, Q2, g1, g2, g3⟩ := ih (fun R h => hR R (List.mem_cons_of_mem _ h)) (fun l l0 l1 hl => by
          have a := hR R (List.mem_cons_self ..) l l0 l1 hl
          have b := hS l l0 l1 hl
          have c : 0 ≤ F.v (Zn F (p+1)) := by rw [Zn, F.v_z, ofN]; positivity
          have := mul_nonneg c a
          rw [h3, F.v_add, F.v_mul]
          have e : l^2*((F.v (Zn F (p+1))*F.v R.2 + F.v Q)/(6*D^4)) = F.v (Zn F (p+1))*(l^2*(F.v R.2/(6*D^4))) + l^2*(F.v Q/(6*D^4)) := by ring
          rw [e]; linarith) h1
        exact ⟨S2, Q2, g1, g2.trans h2, g3⟩
/-- 절댓값의 합 -/
def absF : List (A3 F) → F.α → (F.α → Bool) → Bool
  | [], C, k => k C
  | A::S, C, k => aF F A.1 fun a => aF F A.2.1 fun b => aF F A.2.2 fun c => F.f (C ⊞ (a ⊞ (b ⊞ c))) fun C => absF S C k
def abA (A : A3 F) : ℝ := |F.v A.1| + |F.v A.2.1| + |F.v A.2.2|
theorem dF_le {A z} {D l : ℝ} (h : Sm D l z) : dF F A z ≤ abA F A*(l/D) := by
  have := mul_abs_le (a := F.v A.1) h.1; have := mul_abs_le (a := F.v A.2.1) h.2.1; have := mul_abs_le (a := F.v A.2.2) h.2.2
  simp only [dF, abA]; linarith
theorem absF_ok {S C k} (h : absF F S C k = true) : ∃ G, k G = true ∧ ∀ (D l : ℝ) z s, (∀ i < S.length, Sm D l (z (s+i))) → evS F S z s ≤ (F.v G - F.v C)*(l/D) ∧
    ∀ i A, S[i]? = some A → evS F S z s ≤ (F.v G - F.v C - abA F A)*(l/D) + dF F A (z (s+i)) := by
  induction S generalizing C with
  | nil => exact ⟨C, h, fun D l z s _ => ⟨by simp [evS], fun i A h => by simp at h⟩⟩
  | cons A S ih =>
    obtain ⟨a, h, ha⟩ := aF_ok F h
    obtain ⟨b, h, hb⟩ := aF_ok F h
    obtain ⟨c, h, hc⟩ := aF_ok F h
    rw [F.f_eq] at h
    obtain ⟨G, h1, h2⟩ := ih h
    refine ⟨G, h1, fun D l z s hz => ?_⟩
    obtain ⟨g1, g2⟩ := h2 D l z (s+1) (fun i hi => by have := hz (i+1) (by simpa using hi); rw [show s+1+i = s+(i+1) by omega]; exact this)
    have g0 := dF_le F (A := A) (by have := hz 0 (by simp); rwa [add_zero] at this)
    have e : abA F A = F.v a + F.v b + F.v c := by simp only [abA, ha, hb, hc]
    simp only [F.v_add] at g1 g2
    refine ⟨by simp only [evS]; rw [e] at g0; linarith, fun i B hB => ?_⟩
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hB; subst hB; simp only [evS, add_zero]; rw [e]; linarith
    | succ i =>
      have := g2 i B (by simpa using hB)
      rw [show s+1+i = s+(i+1) by omega] at this
      simp only [evS]; rw [e] at g0; linarith

def selF (c : Nat) (A : A3 F) (k : F.α → Bool) : Bool := match c with
  | 0 => k A.1
  | 1 => k ⊟A.1
  | 2 => k A.2.1
  | 3 => k ⊟A.2.1
  | 4 => k A.2.2
  | 5 => k ⊟A.2.2
  | _ => false
/-- 좌표 하나의 끝 하나가 15/16 배로 준다 -/
def cutF (D : Nat) (Rs : List (FRow F)) (z0 : List (A3 F)) (i c : Nat) (ps : List Nat) : Bool :=
  combF F ps Rs z0 (F.z 0) fun S Q => absF F S (F.z 0) fun G => nth S i fun A => selF F c A fun s => F.f s fun s => F.nn Q && F.pos s &&
    F.f (Zn F (6*D*D*D) ⊡ (Zn F 15 ⊡ s ⊞ ⊟(Zn F 16 ⊡ (G ⊞ ⊟s))) ⊞ ⊟(Zn F 16 ⊡ Q)) F.nn
def end1 (c : Nat) (z : ℝ × ℝ × ℝ) : ℝ := match c with | 0 => -z.1 | 1 => z.1 | 2 => -z.2.1 | 3 => z.2.1 | 4 => -z.2.2 | _ => z.2.2
theorem cutF_ok {n D i c : ℕ} (D0 : 0 < D) {Rs z z0 ps} (hR : ∀ R ∈ Rs, ROK F n D z R) (hz0 : z0.length = n) (hz1 : ∀ s, evS F z0 z s = 0) (h : cutF F D Rs z0 i c ps = true)
    {l : ℝ} (l0 : 0 ≤ l) (l1 : l ≤ 1) (hl : ∀ i < n, Sm D l (z i)) : end1 c (z i) ≤ 15/16*l/D := by
  obtain ⟨S, Q, h, hS, h0⟩ := combF_ok F hR (fun l l0 l1 hl => by rw [hz1, F.v_z]; simp) h
  obtain ⟨G, h, h1⟩ := absF_ok F h
  obtain ⟨A, a1, h⟩ := nth_ok h
  have D0' : (0:ℝ) < D := by exact_mod_cast D0
  have b0 := h0 l l0 l1 hl
  have b1 := (h1 D l z 0 (fun i hi => by rw [zero_add]; exact hl i (by rw [← hz0, ← hS]; exact hi))).2 i A a1
  rw [zero_add, F.v_z, Int.cast_zero, sub_zero] at b1
  have hi : i < n := by rw [← hz0, ← hS]; exact (List.getElem?_eq_some_iff.1 a1).1
  obtain ⟨m1, m2, m3⟩ := hl i hi
  have e1 := mul_abs_le (a := F.v A.1) m1; have e2 := mul_abs_le (a := F.v A.2.1) m2; have e3 := mul_abs_le (a := F.v A.2.2) m3
  -- 고른 좌표만 남긴 식
  have fin : ∀ (s : F.α) (e : ℝ), (F.f s fun s => F.nn Q && F.pos s && F.f (Zn F (6*D*D*D) ⊡ (Zn F 15 ⊡ s ⊞ ⊟(Zn F 16 ⊡ (G ⊞ ⊟s))) ⊞ ⊟(Zn F 16 ⊡ Q)) F.nn) = true →
      (0 ≤ (F.v G - F.v s)*(l/D) - F.v s*e + l^2*(F.v Q/(6*D^4))) → e ≤ 15/16*l/D := fun s e h hh => by
    rw [F.f_eq, F.f_eq, Bool.and_eq_true, Bool.and_eq_true] at h
    have Q0 := F.nn_ok h.1.1
    have s0 := F.pos_ok h.1.2
    have q := F.nn_ok h.2
    simp only [F.v_add, F.v_mul, F.v_neg, Zn, F.v_z, ofN] at q
    push_cast at q
    have hh' := mul_nonneg hh (show (0:ℝ) ≤ 6*D^4 by positivity)
    have t1 : ((F.v G - F.v s)*(l/D) - F.v s*e + l^2*(F.v Q/(6*D^4)))*(6*D^4) = 6*(D:ℝ)^3*l*(F.v G - F.v s) - 6*(D:ℝ)^4*(F.v s*e) + l^2*F.v Q := by field_simp
    rw [t1] at hh'
    have ql := mul_nonneg q l0
    have u1 := mul_nonneg (mul_nonneg l0 (sub_nonneg.2 l1)) Q0
    have fin2 : 0 ≤ (6*(D:ℝ)^3*F.v s)*(15*l - 16*(D:ℝ)*e) := by linarith
    have := nonneg_of_mul_nonneg_right fin2 (by positivity)
    rw [le_div_iff₀ D0']; linarith
  simp only [abA, dF] at b1
  match c, h with
  | 0, h =>
    refine fin _ _ h ?_
    have p0 : |F.v A.1| = F.v A.1 := abs_of_pos (by simp only [selF, F.f_eq, Bool.and_eq_true] at h; exact F.pos_ok h.1.2)
    simp only [end1]; rw [p0] at b1; linarith
  | 1, h =>
    refine fin _ _ h ?_
    have p0 : |F.v A.1| = F.v ⊟A.1 := by
      have : 0 < F.v ⊟A.1 := by simp only [selF, F.f_eq, Bool.and_eq_true] at h; exact F.pos_ok h.1.2
      rw [F.v_neg] at *; exact abs_of_neg (by linarith)
    simp only [end1]; rw [p0] at b1; rw [F.v_neg] at *; linarith
  | 2, h =>
    refine fin _ _ h ?_
    have p0 : |F.v A.2.1| = F.v A.2.1 := abs_of_pos (by simp only [selF, F.f_eq, Bool.and_eq_true] at h; exact F.pos_ok h.1.2)
    simp only [end1]; rw [p0] at b1; linarith
  | 3, h =>
    refine fin _ _ h ?_
    have p0 : |F.v A.2.1| = F.v ⊟A.2.1 := by
      have : 0 < F.v ⊟A.2.1 := by simp only [selF, F.f_eq, Bool.and_eq_true] at h; exact F.pos_ok h.1.2
      rw [F.v_neg] at *; exact abs_of_neg (by linarith)
    simp only [end1]; rw [p0] at b1; rw [F.v_neg] at *; linarith
  | 4, h =>
    refine fin _ _ h ?_
    have p0 : |F.v A.2.2| = F.v A.2.2 := abs_of_pos (by simp only [selF, F.f_eq, Bool.and_eq_true] at h; exact F.pos_ok h.1.2)
    simp only [end1]; rw [p0] at b1; linarith
  | 5, h =>
    refine fin _ _ h ?_
    have p0 : |F.v A.2.2| = F.v ⊟A.2.2 := by
      have : 0 < F.v ⊟A.2.2 := by simp only [selF, F.f_eq, Bool.and_eq_true] at h; exact F.pos_ok h.1.2
      rw [F.v_neg] at *; exact abs_of_neg (by linarith)
    simp only [end1]; rw [p0] at b1; rw [F.v_neg] at *; linarith
  | _+6, h => simp [selF] at h

/-- 모든 끝을 차례로 -/
def allC (D : Nat) (Rs : List (FRow F)) (z0 : List (A3 F)) : Nat → List (List Nat × List Nat × List Nat × List Nat × List Nat × List Nat) → Bool
  | i, [] => Nat.beq i z0.length
  | i, (a, b, c, d, e, f)::P => cutF F D Rs z0 i 0 a && cutF F D Rs z0 i 1 b && cutF F D Rs z0 i 2 c && cutF F D Rs z0 i 3 d && cutF F D Rs z0 i 4 e && cutF F D Rs z0 i 5 f && allC D Rs z0 (i+1) P
theorem allC_ok {n D : ℕ} (D0 : 0 < D) {Rs z z0} (hR : ∀ R ∈ Rs, ROK F n D z R) (hz0 : z0.length = n) (hz1 : ∀ s, evS F z0 z s = 0) {i P} (h : allC F D Rs z0 i P = true)
    {l : ℝ} (l0 : 0 ≤ l) (l1 : l ≤ 1) (hl : ∀ i < n, Sm D l (z i)) : ∀ j, i ≤ j → j < n → Sm D (15/16*l) (z j) := by
  induction P generalizing i with
  | nil => intro j h1 h2; have := Nat.eq_of_beq_eq_true h; omega
  | cons a P ih =>
    obtain ⟨a, b, c, d, e, f⟩ := a
    simp only [allC, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, he⟩, hf⟩, h⟩ := h
    intro j h1 h2
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · have a := cutF_ok F D0 hR hz0 hz1 ha l0 l1 hl; have b := cutF_ok F D0 hR hz0 hz1 hb l0 l1 hl; have c := cutF_ok F D0 hR hz0 hz1 hc l0 l1 hl
      have d := cutF_ok F D0 hR hz0 hz1 hd l0 l1 hl; have e := cutF_ok F D0 hR hz0 hz1 he l0 l1 hl; have f := cutF_ok F D0 hR hz0 hz1 hf l0 l1 hl
      simp only [end1] at a b c d e f
      exact ⟨abs_le.2 ⟨by linarith, b⟩, abs_le.2 ⟨by linarith, d⟩, abs_le.2 ⟨by linarith, f⟩⟩
    · exact ih h j h1 h2
theorem allC_zero {n D : ℕ} (D0 : 0 < D) {Rs z z0} (hR : ∀ R ∈ Rs, ROK F n D z R) (hz0 : z0.length = n) (hz1 : ∀ s, evS F z0 z s = 0) {P} (h : allC F D Rs z0 0 P = true)
    (hl : ∀ i < n, Sm D 1 (z i)) : ∀ i < n, z i = (0, 0, 0) := by
  have key : ∀ k : ℕ, ∀ i < n, Sm D ((15/16:ℝ)^k) (z i) := by
    intro k
    induction k with
    | zero => rw [pow_zero]; exact hl
    | succ k ih => intro i hi; rw [pow_succ']; exact allC_ok F D0 hR hz0 hz1 h (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) ih i (Nat.zero_le _) hi
  have lim : Filter.Tendsto (fun k : ℕ => (15/16:ℝ)^k/D) Filter.atTop (nhds 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (15/16:ℝ)) (by norm_num) (by norm_num)).div_const (D:ℝ); rwa [zero_div] at this
  have z0 : ∀ x : ℝ, (∀ k : ℕ, |x| ≤ (15/16:ℝ)^k/D) → x = 0 := fun x hx => abs_nonpos_iff.1 (ge_of_tendsto' lim hx)
  intro i hi
  exact Prod.ext (z0 _ fun k => (key k i hi).1) (Prod.ext (z0 _ fun k => (key k i hi).2.1) (z0 _ fun k => (key k i hi).2.2))
end
end Packing.J
