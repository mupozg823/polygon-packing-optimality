import PackAudit.CertRun
import PackAudit.Weights
import PackAudit.Quad
/-! 증서 하나로 하계 정리를 얻는다. 여기까지가 검산기의 건전성 전부다. -/
namespace Packing.Cert
open Real

/-! ## 계산하는 쪽: 겉 검사 -/
def zeq (x y : Z2) : Bool := ile x.1 y.1 && ile y.1 x.1 && ile x.2 y.2 && ile y.2 x.2
def cmul (d : Nat) (x y : Z2 × Z2) : Z2 × Z2 := (zadd (zmul d x.1 y.1) (zneg (zmul d x.2 y.2)), zadd (zmul d x.1 y.2) (zmul d x.2 y.1))
def crs (d : Nat) (x y : Z2 × Z2) : Z2 := zadd (zmul d x.1 y.2) (zneg (zmul d x.2 y.1))
def cpow (d : Nat) (H : Z2 × Z2) : Nat → Z2 × Z2
  | 0 => ((1,0),(0,0))
  | n+1 => cmul d H (cpow d H n)
/-- H(반각 방향)만큼 돌리면 변의 모임이 그대로다 -/
def symOK (p : Prob) (H : Z2 × Z2) : Bool :=
  let q := cmul p.d H H; let r := zadd (zmul p.d H.1 H.1) (zmul p.d H.2 H.2)
  p.edges.all fun e => p.edges.any fun e' =>
    zeq (zadd (zmul p.d e.1 q.1) (zneg (zmul p.d e.2.1 q.2))) (zmul p.d r e'.1) &&
    zeq (zadd (zmul p.d e.1 q.2) (zmul p.d e.2.1 q.1)) (zmul p.d r e'.2.1) && zeq e.2.2 e'.2.2
def mirOK (p : Prob) : Bool :=
  p.edges.all fun e => p.edges.any fun e' => zeq (zneg e.1) e'.1 && zeq e.2.1 e'.2.1 && zeq e.2.2 e'.2.2
/-- 겉 검사: 분모, 대칭, 꼭짓점이 조각 안, 무게의 합 -/
def headOK (p : Prob) (H : Z2 × Z2) (M n : Nat) : Bool :=
  Nat.ble 1 p.L && symOK p H && mirOK p && zpos p.d H.2 &&
  zeq (cpow p.d H M).2 (0,0) && zpos p.d (zneg (cpow p.d H M).1) &&
  (p.edges.all fun e => zpos p.d e.2.2) && (p.walls.all fun N => zpos p.d (zadd (zmul p.d N.1 N.1) (zmul p.d N.2.1 N.2.1))) &&
  (p.verts.all fun V => p.edges.all fun e =>
    znn p.d (zadd (zmul p.d (p.L,0) e.2.2) (zneg (zadd (zmul p.d e.1 V.1) (zmul p.d e.2.1 V.2))))) &&
  Nat.blt ((p.sites.map (·.2)).sum) (n*p.need)
abbrev ArcC := (Z2 × Z2) × (Z2 × Z2) × List Ins
def chain (d : Nat) (P H : Z2 × Z2) : List ArcC → Bool
  | [] => false
  | [a] => zeq P.1 a.1.1 && zeq P.2 a.1.2 && zeq a.2.1.1 H.1 && zeq a.2.1.2 H.2 && zpos d (crs d a.1 a.2.1)
  | a::b::l => zeq P.1 a.1.1 && zeq P.2 a.1.2 && zpos d (crs d a.1 a.2.1) && chain d a.2.1 H (b::l)
def arcOK (p : Prob) (a : ArcC) : Bool :=
  let A := mkArc p.d a.1 a.2.1
  fP A.C fun C => fP A.S fun S => fP A.R fun R => run p ⟨C, S, R⟩ a.2.2 [⟨[], [], 0⟩]

/-! ## 뜻 -/
theorem zeq_ok {d x y} (h : zeq x y = true) : val d x = val d y := by
  simp only [zeq, Bool.and_eq_true, ile_iff] at h
  have e1 : x.1 = y.1 := by omega
  have e2 : x.2 = y.2 := by omega
  rw [show x = y from Prod.ext e1 e2]

/-- 조각 -/
def Kset (p : Prob) : Set ℂ := {z | ∀ e ∈ p.edges, val p.d e.1*z.re + val p.d e.2.1*z.im ≤ val p.d e.2.2}
/-- 그릇 -/
def Cset (p : Prob) : Set ℂ := {z | (∀ N ∈ p.walls, val p.d N.1*z.re + val p.d N.2.1*z.im ≤ val p.d N.2.2) ∧
  (p.ell = true → ¬ (0 < z.re ∧ 0 < z.im))}
/-- 반각 방향 (m,k) 로 돌리고 c 로 옮긴 조각에 (x,y) 가 든다 -/
def Pl (p : Prob) (m k c1 c2 x y : ℝ) : Prop := ∀ e ∈ p.edges,
  (val p.d e.1*(m^2-k^2) - val p.d e.2.1*(2*m*k))*(x-c1) + (val p.d e.1*(2*m*k) + val p.d e.2.1*(m^2-k^2))*(y-c2) ≤ val p.d e.2.2*(m^2+k^2)

theorem Pl_scale {p m k c1 c2 x y a} (ha : 0 < a) (h : Pl p m k c1 c2 x y) : Pl p (a*m) (a*k) c1 c2 x y := fun e he => by
  have := mul_le_mul_of_nonneg_left (h e he) (sq_nonneg a)
  nlinarith

theorem Pl_sym {p H m k c1 c2 x y} (hs : symOK p H = true) (h : Pl p m k c1 c2 x y) :
    Pl p (val p.d H.1*m - val p.d H.2*k) (val p.d H.1*k + val p.d H.2*m) c1 c2 x y := fun e he => by
  simp only [symOK, List.all_eq_true, List.any_eq_true, Bool.and_eq_true] at hs
  obtain ⟨e', he', ⟨h1, h2⟩, h3⟩ := hs e he
  have h1 := zeq_ok (d := p.d) h1; have h2 := zeq_ok (d := p.d) h2; have h3 := zeq_ok (d := p.d) h3
  simp only [cmul, val_add, val_neg, val_mul] at h1 h2
  set a := val p.d H.1; set b := val p.d H.2
  have := mul_le_mul_of_nonneg_left (h e' he') (by positivity : 0 ≤ a^2+b^2)
  rw [h3]
  have e1 : val p.d e.1*((a*m-b*k)^2-(a*k+b*m)^2) - val p.d e.2.1*(2*(a*m-b*k)*(a*k+b*m)) =
      (a^2+b^2)*(val p.d e'.1*(m^2-k^2) - val p.d e'.2.1*(2*m*k)) := by linear_combination (m^2-k^2)*h1 - (2*m*k)*h2
  have e2 : val p.d e.1*(2*(a*m-b*k)*(a*k+b*m)) + val p.d e.2.1*((a*m-b*k)^2-(a*k+b*m)^2) =
      (a^2+b^2)*(val p.d e'.1*(2*m*k) + val p.d e'.2.1*(m^2-k^2)) := by linear_combination (2*m*k)*h1 + (m^2-k^2)*h2
  rw [e1, e2]; linarith

/-- 되풀이해 -H 로 돌린 반각 방향 -/
noncomputable def back (a b m k : ℝ) : Nat → ℝ × ℝ
  | 0 => (m, k)
  | n+1 => let w := back a b m k n; (a*w.1 + b*w.2, a*w.2 - b*w.1)
theorem back_pow (d : Nat) (H : Z2 × Z2) (m k : ℝ) : ∀ n, back (val d H.1) (val d H.2) m k n =
    (val d (cpow d H n).1*m + val d (cpow d H n).2*k, val d (cpow d H n).1*k - val d (cpow d H n).2*m)
  | 0 => by simp [back, cpow, val]
  | n+1 => by
    simp only [back, back_pow d H m k n, cpow, cmul, val_add, val_neg, val_mul]
    ext <;> simp only <;> ring
theorem Pl_back {p H m k c1 c2 x y} (hs : symOK p H = true) (h0 : 0 < val p.d H.2) : ∀ n,
    Pl p (back (val p.d H.1) (val p.d H.2) m k n).1 (back (val p.d H.1) (val p.d H.2) m k n).2 c1 c2 x y → Pl p m k c1 c2 x y
  | 0, h => h
  | n+1, h => by
    refine Pl_back hs h0 n ?_
    have h := Pl_sym hs h
    simp only [back] at h
    set a := val p.d H.1; set b := val p.d H.2; set w := back a b m k n
    have hp : 0 < a^2+b^2 := by positivity
    have := Pl_scale (inv_pos.2 hp) h
    convert this using 1 <;> field_simp <;> ring

/-- 반각 방향을 [1, H) 로 옮긴다 -/
theorem reduce {d : Nat} {H : Z2 × Z2} {M : Nat} (h0 : 0 < val d H.2) (hz : val d (cpow d H M).2 = 0) (hn : val d (cpow d H M).1 < 0)
    {m k : ℝ} (hk : 0 < k ∨ (k = 0 ∧ 0 < m)) : ∃ n, 0 ≤ (back (val d H.1) (val d H.2) m k n).2 ∧
      0 < (back (val d H.1) (val d H.2) m k n).1*val d H.2 - (back (val d H.1) (val d H.2) m k n).2*val d H.1 := by
  by_contra hc
  push Not at hc
  have all : ∀ n, 0 ≤ (back (val d H.1) (val d H.2) m k n).2 := by
    intro n; induction n with
    | zero => rcases hk with h | ⟨h, _⟩; exact h.le; exact h.ge
    | succ n ih => have := hc n ih; simp only [back]; linarith
  have h1 := all M
  rw [back_pow] at h1; simp only [hz, zero_mul, sub_zero] at h1
  rcases hk with h | ⟨h, h'⟩
  · have := mul_neg_of_neg_of_pos hn h; linarith
  · have := hc 0 (all 0); simp only [back, h, zero_mul, sub_zero] at this
    have := mul_pos h' h0; linarith

theorem chain_ok {d : Nat} {H : Z2 × Z2} {m k : ℝ} (hH : 0 < m*val d H.2 - k*val d H.1) : ∀ l P, chain d P H l = true →
    0 ≤ val d P.1*k - val d P.2*m → ∃ a ∈ l, ∃ t u : ℝ, 0 < t ∧ 0 ≤ u ∧ m = t*(val d a.1.1 + u*val d a.2.1.1) ∧ k = t*(val d a.1.2 + u*val d a.2.1.2) := by
  have split : ∀ (a : ArcC), zpos d (crs d a.1 a.2.1) = true → 0 ≤ val d a.1.1*k - val d a.1.2*m → 0 < m*val d a.2.1.2 - k*val d a.2.1.1 →
      ∃ t u : ℝ, 0 < t ∧ 0 ≤ u ∧ m = t*(val d a.1.1 + u*val d a.2.1.1) ∧ k = t*(val d a.1.2 + u*val d a.2.1.2) := by
    intro a h1 h2 h3
    have h1 := zpos_ok h1
    simp only [crs, val_add, val_neg, val_mul] at h1
    set K := val d a.1.1*val d a.2.1.2 + -(val d a.1.2*val d a.2.1.1) with hK
    refine ⟨(m*val d a.2.1.2 - k*val d a.2.1.1)/K, (val d a.1.1*k - val d a.1.2*m)/(m*val d a.2.1.2 - k*val d a.2.1.1),
      div_pos h3 h1, div_nonneg h2 h3.le, ?_, ?_⟩ <;> field_simp <;> rw [hK] <;> ring
  intro l
  induction l with
  | nil => intro P h; cases h
  | cons a l ih =>
    intro P h h0
    cases l with
    | nil =>
      simp only [chain, Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
      rw [zeq_ok (d := d) h1, zeq_ok (d := d) h2] at h0
      rw [← zeq_ok (d := d) h3, ← zeq_ok (d := d) h4] at hH
      exact ⟨a, List.mem_cons_self .., split a h5 h0 hH⟩
    | cons b l =>
      simp only [chain, Bool.and_eq_true] at h
      obtain ⟨⟨⟨h1, h2⟩, h5⟩, h6⟩ := h
      rw [zeq_ok (d := d) h1, zeq_ok (d := d) h2] at h0
      by_cases hc : 0 < m*val d a.2.1.2 - k*val d a.2.1.1
      · exact ⟨a, List.mem_cons_self .., split a h5 h0 hc⟩
      · obtain ⟨x, hx, r⟩ := ih a.2.1 h6 (by linarith)
        exact ⟨x, List.mem_cons_of_mem _ hx, r⟩

theorem mkArc_ok (d : Nat) (P Q : Z2 × Z2) (u : ℝ) : let m := val d P.1 + u*val d Q.1; let k := val d P.2 + u*val d Q.2
    ev d (mkArc d P Q).C u = m^2-k^2 ∧ ev d (mkArc d P Q).S u = 2*m*k ∧ ev d (mkArc d P Q).R u = m^2+k^2 := by
  simp only [mkArc, ev_sub, ev_add, ev_mul, ev]
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem Kset_convex (p : Prob) : Convex ℝ (Kset p) := by
  intro x hx y hy a b ha hb hab e he
  have h1 := mul_le_mul_of_nonneg_left (hx e he) ha
  have h2 := mul_le_mul_of_nonneg_left (hy e he) hb
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  have : b = 1-a := by linarith
  subst this; linarith
theorem Kset_zero {p : Prob} (h : ∀ e ∈ p.edges, 0 < val p.d e.2.2) : (0:ℂ) ∈ interior (Kset p) := by
  have : IsOpen {z : ℂ | ∀ e ∈ p.edges, val p.d e.1*z.re + val p.d e.2.1*z.im < val p.d e.2.2} := by
    have : {z : ℂ | ∀ e ∈ p.edges, val p.d e.1*z.re + val p.d e.2.1*z.im < val p.d e.2.2} =
        ⋂ e ∈ {e | e ∈ p.edges}, {z : ℂ | val p.d e.1*z.re + val p.d e.2.1*z.im < val p.d e.2.2} := by ext; simp
    rw [this]
    exact (List.finite_toSet p.edges).isOpen_biInter fun e _ => isOpen_lt (by fun_prop) (by fun_prop)
  exact mem_interior.2 ⟨_, fun z hz e he => (hz e he).le, this, fun e he => by simpa using h e he⟩

/-- 놓인 조각의 점은 합동 변환의 상에 든다 -/
theorem mem_of_Pl {p : Prob} (hm : mirOK p = true) (f : ℂ ≃ᵢ ℂ) : ∃ m k c1 c2 : ℝ, (0 < k ∨ (k = 0 ∧ 0 < m)) ∧ f 0 = ⟨c1, c2⟩ ∧
    ∀ x y, Pl p m k c1 c2 x y → (⟨x, y⟩ : ℂ) ∈ f '' Kset p := by
  obtain ⟨b, t, c, h⟩ := iso_move f
  have key : ∃ m k : ℝ, (0 < k ∨ (k = 0 ∧ 0 < m)) ∧ m^2-k^2 = cos t ∧ 2*m*k = sin t ∧ m^2+k^2 = 1 := by
    have a1 : cos (t/2)^2 - sin (t/2)^2 = cos t := by
      have h1 := cos_two_mul (t/2); rw [mul_div_cancel₀ t two_ne_zero] at h1
      have h2 := cos_sq_add_sin_sq (t/2); linarith
    have a2 : 2*cos (t/2)*sin (t/2) = sin t := by
      have := sin_two_mul (t/2); rw [mul_div_cancel₀ t two_ne_zero] at this; rw [this]; ring
    have a3 := cos_sq_add_sin_sq (t/2)
    rcases lt_trichotomy (sin (t/2)) 0 with h | h | h
    · exact ⟨-cos (t/2), -sin (t/2), Or.inl (by linarith), by linarith [a1], by linarith [a2], by linarith [a3]⟩
    · rcases lt_trichotomy (cos (t/2)) 0 with h' | h' | h'
      · exact ⟨-cos (t/2), -sin (t/2), Or.inr ⟨by rw [h, neg_zero], by linarith⟩, by linarith [a1], by linarith [a2], by linarith [a3]⟩
      · rw [h, h'] at a3; norm_num at a3
      · exact ⟨cos (t/2), sin (t/2), Or.inr ⟨h, h'⟩, a1, a2, a3⟩
    · exact ⟨cos (t/2), sin (t/2), Or.inl h, a1, a2, a3⟩
  obtain ⟨m, k, hk, e1, e2, e3⟩ := key
  have f0 : f 0 = ⟨c.1, c.2⟩ := by
    apply xy.injective; rw [h]; cases b <;> simp [xy_apply, Oct4.move]
  refine ⟨m, k, c.1, c.2, hk, f0, fun x y hP => ?_⟩
  have hu := cos_sq_add_sin_sq t
  set X := cos t*(x-c.1) + sin t*(y-c.2) with hX
  set Y := cos t*(y-c.2) - sin t*(x-c.1) with hY
  have hK : ∀ e ∈ p.edges, val p.d e.1*X + val p.d e.2.1*Y ≤ val p.d e.2.2 := fun e he => by
    have := hP e he; rw [e1, e2, e3] at this; rw [hX, hY]; linarith
  refine ⟨⟨if b then -X else X, Y⟩, ?_, ?_⟩
  · intro e he
    cases b
    · exact hK e he
    · simp only [mirOK, List.all_eq_true, List.any_eq_true, Bool.and_eq_true] at hm
      obtain ⟨e', he', ⟨h1, h2⟩, h3⟩ := hm e he
      have := hK e' he'
      rw [← zeq_ok (d := p.d) h1, ← zeq_ok (d := p.d) h2, ← zeq_ok (d := p.d) h3, val_neg] at this
      simp only [ite_true]; linarith
  · apply xy.injective
    rw [h]; simp only [xy_apply, Oct4.move]
    have r1 : c.1 + (cos t*X - sin t*Y) = x := by rw [hX, hY]; linear_combination (x-c.1)*hu
    have r2 : c.2 + (sin t*X + cos t*Y) = y := by rw [hX, hY]; linear_combination (y-c.2)*hu
    cases b <;> simp only [ite_true, Bool.false_eq_true, ite_false, neg_neg, r1, r2]

noncomputable def siteC (p : Prob) (j : Nat) : ℂ := match p.sites[j]? with
  | some s => ⟨val p.d s.1.1/p.L, val p.d s.1.2/p.L⟩ | none => 0
def siteW (p : Prob) (j : Nat) : ℕ := match p.sites[j]? with | some s => s.2 | none => 0

theorem core {p : Prob} {H : Z2 × Z2} {M n : Nat} {arcs : List ArcC} (hh : headOK p H M n = true)
    (hc : chain p.d ((1,0),(0,0)) H arcs = true) (ha : ∀ a ∈ arcs, arcOK p a = true) (f : ℂ ≃ᵢ ℂ) (hf : ∃ r : ℝ, 1 < r ∧ ∀ x ∈ Kset p, f 0 + r • (f x - f 0) ∈ Cset p) :
    ∃ T ⊆ Finset.range p.sites.length, (∀ j ∈ T, siteC p j ∈ f '' Kset p) ∧ p.need ≤ ∑ j ∈ T, siteW p j := by
  simp only [headOK, Bool.and_eq_true] at hh
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hL, hs⟩, hm⟩, h2⟩, hz⟩, hn⟩, hE⟩, hN⟩, hV⟩, -⟩ := hh
  obtain ⟨r, r1, hf⟩ := hf
  have L0 : (0:ℝ) < p.L := by exact_mod_cast Nat.le_of_ble_eq_true hL
  have h2 := zpos_ok h2
  have hz : val p.d (cpow p.d H M).2 = 0 := by rw [zeq_ok (d := p.d) hz]; simp [val]
  have hn : val p.d (cpow p.d H M).1 < 0 := by have := zpos_ok hn; rw [val_neg] at this; linarith
  obtain ⟨m0, k0, c1, c2, hk, f0, hmem⟩ := mem_of_Pl hm f
  obtain ⟨N, w1, w2⟩ := reduce h2 hz hn hk
  obtain ⟨a, ha', t, u, t0, u0, em, ek⟩ := chain_ok w2 arcs _ hc (by simpa [val] using w1)
  obtain ⟨eC, eS, eR⟩ := mkArc_ok p.d a.1 a.2.1 u
  set m := val p.d a.1.1 + u*val p.d a.2.1.1; set k := val p.d a.1.2 + u*val p.d a.2.1.2
  have hin : ∀ x y, Pl p m k c1 c2 x y → (⟨x, y⟩ : ℂ) ∈ f '' Kset p := fun x y h => by
    refine hmem x y (Pl_back hs h2 N ?_)
    rw [em, ek]; exact Pl_scale t0 h
  have R0 : 0 < m^2+k^2 := by
    rcases eq_or_ne m 0 with h | h
    · rcases eq_or_ne k 0 with h' | h'
      · rw [h, mul_zero] at em; rw [h', mul_zero] at ek; rw [em, ek] at w2; simp at w2
      · positivity
    · positivity
  have hf' : ∀ x y : ℝ, (⟨x, y⟩ : ℂ) ∈ f '' Kset p → (⟨c1 + r*(x-c1), c2 + r*(y-c2)⟩ : ℂ) ∈ Cset p := fun x y ⟨z, hz, e⟩ => by
    have := hf z hz
    rw [e, f0] at this
    convert this using 1
    apply Complex.ext <;> simp
  -- 중심은 벽 안쪽에 순부등식으로 든다
  have cen : ∀ N1 N2 H : ℝ, 0 < N1^2+N2^2 → (∀ x y : ℝ, Pl p m k c1 c2 x y → N1*(c1 + r*(x-c1)) + N2*(c2 + r*(y-c2)) ≤ H) →
      N1*c1 + N2*c2 < H := fun N1 N2 H hN h => by
    obtain ⟨T, T0, hT⟩ := small_all (p.edges.map fun e => (val p.d e.1*(m^2-k^2) - val p.d e.2.1*(2*m*k), val p.d e.1*(2*m*k) + val p.d e.2.1*(m^2-k^2),
      val p.d e.2.2*(m^2+k^2))) (fun e δ => δ*(e.1*N1+e.2.1*N2) ≤ e.2.2) (by
        simp only [List.forall_mem_map]; intro e he
        have h0 := mul_pos (zpos_ok ((List.all_eq_true.1 hE) e he)) R0
        set a := (val p.d e.1*(m^2-k^2) - val p.d e.2.1*(2*m*k))*N1 + (val p.d e.1*(2*m*k) + val p.d e.2.1*(m^2-k^2))*N2
        refine ⟨val p.d e.2.2*(m^2+k^2)/(|a|+1), by positivity, fun δ d0 hd => ?_⟩
        rw [le_div_iff₀ (by positivity)] at hd
        have := mul_le_mul_of_nonneg_left (le_abs_self a) d0.le
        linarith)
    have hT := hT T T0 le_rfl; simp only [List.forall_mem_map] at hT
    have := h (c1+T*N1) (c2+T*N2) fun e he => by have := hT e he; linarith
    have p1 : 0 < r*T*(N1^2+N2^2) := by positivity
    nlinarith
  have str : ∀ N1 N2 H v1 v2 : ℝ, N1*c1 + N2*c2 < H → N1*(c1+r*v1) + N2*(c2+r*v2) ≤ H → N1*(c1+v1) + N2*(c2+v2) < H := fun N1 N2 H v1 v2 h1 h2 => by
    by_contra hc; push Not at hc
    have : 0 < N1*v1+N2*v2 := by linarith
    nlinarith
  have vtxP : ∀ V ∈ p.verts, Pl p m k c1 c2 (c1 + (val p.d V.1*(m^2-k^2) - val p.d V.2*(2*m*k))/(p.L*(m^2+k^2))) (c2 + (val p.d V.1*(2*m*k) + val p.d V.2*(m^2-k^2))/(p.L*(m^2+k^2))) := fun V hv e he => by
    simp only [List.all_eq_true] at hV
    have := znn_ok (hV V hv e he)
    simp only [val_add, val_neg, val_mul, val_int] at this; push_cast at this
    have e0 : (val p.d e.1*(m^2-k^2) - val p.d e.2.1*(2*m*k))*(c1 + (val p.d V.1*(m^2-k^2) - val p.d V.2*(2*m*k))/(p.L*(m^2+k^2))-c1)
      + (val p.d e.1*(2*m*k) + val p.d e.2.1*(m^2-k^2))*(c2 + (val p.d V.1*(2*m*k) + val p.d V.2*(m^2-k^2))/(p.L*(m^2+k^2))-c2)
      = (val p.d e.1*val p.d V.1 + val p.d e.2.1*val p.d V.2)*(m^2+k^2)/p.L := by field_simp; ring
    rw [e0, div_le_iff₀ L0]
    have := mul_nonneg this R0.le; linarith
  have wal : ∀ N1 N2 H : Z2, ∀ V : Z2 × Z2, val p.d N1*(c1 + (val p.d V.1*(m^2-k^2) - val p.d V.2*(2*m*k))/(p.L*(m^2+k^2))) +
      val p.d N2*(c2 + (val p.d V.1*(2*m*k) + val p.d V.2*(m^2-k^2))/(p.L*(m^2+k^2))) < val p.d H →
      Wal p (m^2-k^2) (2*m*k) (m^2+k^2) c1 c2 N1 N2 H V := fun N1 N2 H V h => by
    unfold Wal
    have := mul_lt_mul_of_pos_left h (mul_pos L0 R0)
    have e0 : (p.L*(m^2+k^2))*(val p.d N1*(c1 + (val p.d V.1*(m^2-k^2) - val p.d V.2*(2*m*k))/(p.L*(m^2+k^2))) +
      val p.d N2*(c2 + (val p.d V.1*(2*m*k) + val p.d V.2*(m^2-k^2))/(p.L*(m^2+k^2)))) =
      val p.d N1*(p.L*(m^2+k^2)*c1 + (val p.d V.1*(m^2-k^2) - val p.d V.2*(2*m*k))) + val p.d N2*(p.L*(m^2+k^2)*c2 + (val p.d V.1*(2*m*k) + val p.d V.2*(m^2-k^2))) := by
      field_simp
    linarith
  have base : Base p (m^2-k^2) (2*m*k) (m^2+k^2) c1 c2 := by
    refine ⟨fun N hNm V hv => wal _ _ _ _ (str _ _ _ _ _ (cen _ _ _ ?_ fun x y h => (hf' x y (hin x y h)).1 N hNm) ?_), fun hell => ?_⟩
    · have := zpos_ok ((List.all_eq_true.1 hN) N hNm); simp only [val_add, val_mul] at this; linarith
    · have := (hf' _ _ (hin _ _ (vtxP V hv))).1 N hNm; simpa only [add_sub_cancel_left] using this
    set l : List (ℝ × ℝ × ℝ) := p.edges.map fun e => (val p.d e.1*(m^2-k^2) - val p.d e.2.1*(2*m*k), val p.d e.1*(2*m*k) + val p.d e.2.1*(m^2-k^2),
      r*(val p.d e.2.2*(m^2+k^2)) + (val p.d e.1*(m^2-k^2) - val p.d e.2.1*(2*m*k))*c1 + (val p.d e.1*(2*m*k) + val p.d e.2.1*(m^2-k^2))*c2) with hl
    have r0 : 0 < r := by linarith
    have big : ∀ x y, Pl p m k c1 c2 x y → ∀ e ∈ l, e.1*(c1+r*(x-c1))+e.2.1*(c2+r*(y-c2)) ≤ e.2.2 := fun x y h => by
      rw [hl]; simp only [List.forall_mem_map]; intro e he
      have := mul_le_mul_of_nonneg_left (h e he) r0.le; linarith
    have small : ∀ x y, (∀ e ∈ l, e.1*x+e.2.1*y ≤ e.2.2) → (⟨x, y⟩ : ℂ) ∈ Cset p := fun x y h => by
      have : Pl p m k c1 c2 (c1+(x-c1)/r) (c2+(y-c2)/r) := fun e he => by
        rw [hl] at h; simp only [List.forall_mem_map] at h
        have := h e he
        have e0 : (val p.d e.1*(m^2-k^2) - val p.d e.2.1*(2*m*k))*(c1+(x-c1)/r-c1) + (val p.d e.1*(2*m*k) + val p.d e.2.1*(m^2-k^2))*(c2+(y-c2)/r-c2)
          = ((val p.d e.1*(m^2-k^2) - val p.d e.2.1*(2*m*k))*(x-c1) + (val p.d e.1*(2*m*k) + val p.d e.2.1*(m^2-k^2))*(y-c2))/r := by field_simp; ring
        rw [e0, div_le_iff₀ r0]; linarith
      have := hf' _ _ (hin _ _ this)
      convert this using 2 <;> field_simp <;> ring
    have one : ∀ N1 N2 : Z2, 0 < (val p.d N1)^2+(val p.d N2)^2 → (∀ x y, (∀ e ∈ l, e.1*x+e.2.1*y ≤ e.2.2) → val p.d N1*x + val p.d N2*y ≤ 0) →
        ∀ V ∈ p.verts, Wal p (m^2-k^2) (2*m*k) (m^2+k^2) c1 c2 N1 N2 (0,0) V := fun N1 N2 h0 h V hv => by
      have z0 : val p.d (0,0) = 0 := by simp [val]
      have h' := fun x y hP => h _ _ (big x y hP)
      refine wal _ _ _ _ (str _ _ _ _ _ (by rw [z0]; exact cen _ _ _ h0 h') ?_)
      have := h' _ _ (vtxP V hv); rw [z0]; simpa only [add_sub_cancel_left] using this
    have v1 : val p.d (1,0) = 1 := by simp [val]
    have v0 : val p.d (0,0) = 0 := by simp [val]
    rcases quad l (fun x y hx hy h => (small x y h).2 hell ⟨hx, hy⟩) with h | h | ⟨e, he, a1, a2, a3⟩
    · exact Or.inl (one _ _ (by rw [v1, v0]; norm_num) fun x y hh => by rw [v1, v0]; have := h x y hh; linarith)
    · exact Or.inr (Or.inl (one _ _ (by rw [v1, v0]; norm_num) fun x y hh => by rw [v1, v0]; have := h x y hh; linarith))
    · rw [hl] at he; obtain ⟨E, hE', rfl⟩ := List.mem_map.1 he
      refine Or.inr (Or.inr ⟨E, hE', a1, a2, ?_⟩)
      have h0 := mul_pos (zpos_ok ((List.all_eq_true.1 hE) E hE')) R0
      have h1 := mul_pos (sub_pos.2 r1) h0
      have := mul_lt_mul_of_pos_left (show val p.d E.2.2*(m^2+k^2) + (val p.d E.1*(m^2-k^2) - val p.d E.2.1*(2*m*k))*c1 + (val p.d E.1*(2*m*k) + val p.d E.2.1*(m^2-k^2))*c2 < 0 by simp only at a3; linarith) L0
      linarith
  have ok : run p (mkArc p.d a.1 a.2.1) a.2.2 [⟨[], [], 0⟩] = true := by have := ha a ha'; simpa only [arcOK, fP_eq] using this
  obtain ⟨T, nd, hT, hw⟩ := run_ok u0 eC eS eR R0 base _ _ ok _ (List.mem_singleton.2 rfl)
    ⟨List.nodup_nil, (by intro _ h; cases h), (by intro _ h; cases h), ⟨fun h => by simp at h, fun h => by simp at h, fun e h => by simp only at h; omega⟩⟩
  refine ⟨T.toFinset, fun j hj => Finset.mem_range.2 (hT j (List.mem_toFinset.1 hj)).1, fun j hj => ?_, ?_⟩
  · obtain ⟨h1, h3⟩ := hT j (List.mem_toFinset.1 hj)
    have h3 := h3 _ (List.getElem?_eq_getElem h1)
    simp only [siteC, List.getElem?_eq_getElem h1]
    refine hin _ _ fun e he => ?_
    have := h3 e he; unfold Inn at this
    have e0 : (val p.d e.1*(m^2-k^2) - val p.d e.2.1*(2*m*k))*(val p.d (p.sites[j]).1.1/p.L-c1) +
      (val p.d e.1*(2*m*k) + val p.d e.2.1*(m^2-k^2))*(val p.d (p.sites[j]).1.2/p.L-c2) =
      ((val p.d e.1*(m^2-k^2) - val p.d e.2.1*(2*m*k))*(val p.d (p.sites[j]).1.1-p.L*c1) +
      (val p.d e.1*(2*m*k) + val p.d e.2.1*(m^2-k^2))*(val p.d (p.sites[j]).1.2-p.L*c2))/p.L := by field_simp
    rw [e0, div_le_iff₀ L0]; linarith
  · rw [List.sum_toFinset _ nd]
    have : ∀ T, wsum p T = (T.map (siteW p)).sum := by
      intro T; induction T with
      | nil => rfl
      | cons a l ih => simp only [wsum, List.map_cons, List.sum_cons, ih]; rfl
    rw [← this]; exact hw

theorem sum_sites : ∀ l : List ((Z2 × Z2) × Nat), ∑ j ∈ Finset.range l.length, (match l[j]? with | some s => s.2 | none => 0) = (l.map (·.2)).sum
  | [] => by simp
  | a::l => by
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, List.map_cons, List.sum_cons]
    rw [sum_sites l, add_comm]

/-- 하계 정리: 증서가 통과하면 σ 보다 작은 그릇에는 n 개가 들어가지 않는다 -/
theorem lower {p : Prob} {H : Z2 × Z2} {M n : Nat} {arcs : List ArcC} (hh : headOK p H M n = true)
    (hc : chain p.d ((1,0),(0,0)) H arcs = true) (ha : ∀ a ∈ arcs, arcOK p a = true)
    {K : Set ℂ} (hK : K = Kset p) {B : ℝ → Set ℂ} {σ : ℝ} (hB : B σ ⊆ Cset p)
    (sc : ∀ l s, 0 < s → 0 < l → ∀ x ∈ B s, l • x ∈ B (l*s)) (mono : ∀ s t, s ≤ t → B s ⊆ B t) (σ0 : 0 < σ)
    {s : ℝ} (h : Fits n K (B s)) : σ ≤ s := by
  subst hK
  by_contra hs; push Not at hs
  have hh' := hh
  simp only [headOK, Bool.and_eq_true] at hh'
  obtain ⟨⟨⟨⟨-, he⟩, -⟩, -⟩, tot⟩ := hh'
  have tot := Nat.lt_of_lt_of_eq (Nat.le_of_ble_eq_true tot) rfl
  have big : ∃ s', 0 < s' ∧ s' < σ ∧ Fits n (Kset p) (B s') := by
    obtain ⟨f, h1, h2⟩ := h
    exact ⟨max s (σ/2), lt_max_of_lt_right (by linarith), max_lt hs (by linarith),
      f, fun i => (h1 i).trans (mono _ _ (le_max_left ..)), h2⟩
  obtain ⟨s', p1, p2, h⟩ := big
  refine not_fits_of_weights (Kset_convex p) (Kset_zero fun e h => zpos_ok ((List.all_eq_true.1 he) e h)) (B := B) (σ := σ) ?_
    (Finset.range p.sites.length) (siteC p) (siteW p) (need := p.need) (n := n) ?_ (fun f ⟨r, r1, hf⟩ => core hh hc ha f ⟨r, r1, fun x hx => hB (hf x hx)⟩) p1 p2 h
  · intro s h0 _ x hx
    have := sc (σ/s) s h0 (div_pos σ0 h0) x hx
    rwa [div_mul_cancel₀ _ h0.ne'] at this
  · have e : ∑ j ∈ Finset.range p.sites.length, siteW p j = (p.sites.map (·.2)).sum := by
      exact sum_sites p.sites
    rw [e]; exact tot
end Packing.Cert
