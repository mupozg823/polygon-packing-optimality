import Pack2.J11
import Mathlib.Data.Fin.Tuple.Sort
/-! 조립: 배치에서 자세로, 무게로 모두 칸 안에 가두고, 칸 조합마다 닫는다. -/
namespace Packing.J
open Real Set

/-- 줄의 도형에 대한 사실 -/
structure Geo (R : EnvR) (m : ℕ) (per : ℝ) : Prop where
  len : R.N.length = m
  h0 : 0 < R.h
  unit : ∀ e ∈ R.N, e.1^2 + e.2^2 = 1
  wun : ∀ w ∈ R.W, w.1^2 + w.2.1^2 = 1
  mir : Mir R.N
  vert : ∀ v ∈ R.V, ∀ e ∈ R.N, e.1*v.1 + e.2*v.2 ≤ R.h
  per0 : 0 < per
  rot : ∀ e ∈ R.N, ∃ e' ∈ R.N, e = (r1 per e', r2 per e')
  rot' : ∀ e ∈ R.N, ∃ e' ∈ R.N, e = (r1 (-per) e', r2 (-per) e')

def RotP (N : List (ℝ × ℝ)) (φ : ℝ) : Prop := ∀ e ∈ N, ∃ e' ∈ N, e = (r1 φ e', r2 φ e')
theorem r1_comp (t φ : ℝ) (p : ℝ × ℝ) : r1 (t+φ) p = r1 t (r1 φ p, r2 φ p) := by simp only [r1, r2, cos_add, sin_add]; ring
theorem r2_comp (t φ : ℝ) (p : ℝ × ℝ) : r2 (t+φ) p = r2 t (r1 φ p, r2 φ p) := by simp only [r1, r2, cos_add, sin_add]; ring
theorem RotP.add {N φ ψ} (h1 : RotP N φ) (h2 : RotP N ψ) : RotP N (φ+ψ) := fun e he => by
  obtain ⟨e1, m1, rfl⟩ := h1 e he
  obtain ⟨e2, m2, rfl⟩ := h2 e1 m1
  exact ⟨e2, m2, by rw [r1_comp, r2_comp]⟩
theorem RotP.zero (N) : RotP N 0 := fun e he => ⟨e, he, by simp [r1, r2]⟩
theorem Geo.rotk {R m per} (g : Geo R m per) (k : ℤ) : RotP R.N (k*per) := by
  induction k using Int.induction_on with
  | zero => rw [Int.cast_zero, zero_mul]; exact RotP.zero _
  | succ k ih => have := ih.add g.rot; convert this using 1; push_cast; ring
  | pred k ih => have := ih.add g.rot'; convert this using 1; push_cast; ring

variable {R : EnvR} {m : ℕ} {per : ℝ}
theorem Cfg.shift {W n x y t} {φ : ℕ → ℝ} (H : Cfg R.N R.h [] W n x y t) (hφ : ∀ i, RotP R.N (φ i)) : Cfg R.N R.h [] W n x y (fun i => t i + φ i) := by
  have kp : ∀ i, ∀ z ∈ KP R.N R.h, (⟨r1 (φ i) (z.re, z.im), r2 (φ i) (z.re, z.im)⟩ : ℂ) ∈ KP R.N R.h := fun i z hz e he => by
    obtain ⟨e', h1, rfl⟩ := hφ i e he
    have a := hz e' h1; have d := rot_dot (φ i) e' (z.re, z.im); simp only at a d ⊢; linarith only [a, d]
  have ins : ∀ i z, Ins R.N R.h (x i) (y i) (t i + φ i) z → Ins R.N R.h (x i) (y i) (t i) z := fun i z hz e he => by
    obtain ⟨e', h1, rfl⟩ := hφ i e he
    have := hz e' h1; rwa [r1_comp, r2_comp] at this
  refine ⟨fun i _ w hw => by simp at hw, fun i hi w hw z hz => ?_, fun i hi j hj ij z hz => H.dis i hi j hj ij z ⟨ins i z hz.1, ins j z hz.2⟩⟩
  rw [r1_comp, r2_comp]; have a := H.str i hi w hw ⟨r1 (φ i) (z.re, z.im), r2 (φ i) (z.re, z.im)⟩ (kp i z hz); exact a
theorem Cfg.re {W n n' x y t} (H : Cfg R.N R.h [] W n x y t) (f : ℕ → ℕ) (h1 : ∀ i < n', f i < n) (h2 : ∀ i < n', ∀ j < n', i ≠ j → f i ≠ f j) :
    Cfg R.N R.h [] W n' (fun i => x (f i)) (fun i => y (f i)) (fun i => t (f i)) :=
  ⟨fun i _ w hw => by simp at hw, fun i hi w hw z hz => H.str (f i) (h1 i hi) w hw z hz, fun i hi j hj ij z hz => H.dis (f i) (h1 i hi) (f j) (h1 j hj) (h2 i hi j hj ij) z hz⟩

theorem Geo.v_mem (g : Geo R m per) {v} (h : v ∈ R.V) : (⟨v.1, v.2⟩ : ℂ) ∈ KP R.N R.h := fun e he => g.vert v h e he
theorem Geo.sep (g : Geo R m per) {n x y t} (H : Cfg R.N R.h [] R.W n x y t) {i j : ℕ} (hi : i < n) (hj : j < n) (ij : i ≠ j) :
    ∃ e ∈ List.range (2*m), SepE R m x y t e i j := by
  rcases sep_pose g.h0 (H.dis i hi j hj ij) with ⟨e, he, B⟩ | ⟨e, he, B⟩
  · have em : e < m := by rw [← g.len]; exact he
    refine ⟨e, List.mem_range.2 (by omega), ?_⟩
    rw [SepE, if_pos em]
    exact ⟨_, List.getElem?_eq_getElem he, fun v hv => by have a := B ⟨v.1, v.2⟩ (g.v_mem hv); exact a⟩
  · have em : e < m := by rw [← g.len]; exact he
    refine ⟨m+e, List.mem_range.2 (by omega), ?_⟩
    rw [SepE, if_neg (by omega), Nat.add_sub_cancel_left]
    exact ⟨_, List.getElem?_eq_getElem he, fun v hv => by have a := B ⟨v.1, v.2⟩ (g.v_mem hv); exact a⟩
theorem Geo.fx (g : Geo R m per) {n x y t} (H : Cfg R.N R.h [] R.W n x y t) : Fx R n x y t := by
  refine ⟨fun i hi w hw v hv => by have a := H.str i hi w hw ⟨v.1, v.2⟩ (g.v_mem hv); exact a, fun i hi w hw => ?_, fun i hi j hj ij => ?_⟩
  · obtain ⟨z, hz, e1, e2⟩ := disc_mem g.h0 g.unit (t i) w.1 w.2.1 (g.wun w hw)
    have := H.str i hi w hw z hz; rw [e1, e2] at this
    have u := g.wun w hw
    have : w.1*(x i + R.h*w.1) + w.2.1*(y i + R.h*w.2.1) = w.1*x i + w.2.1*y i + R.h*(w.1^2 + w.2.1^2) := by ring
    rw [u] at this; linarith
  · rcases sep_pose g.h0 (H.dis i hi j hj ij) with ⟨e, he, B⟩ | ⟨e, he, B⟩
    · exact bey_circ g.h0 g.unit (List.getElem_mem he) B
    · have := bey_circ g.h0 g.unit (List.getElem_mem he) B; linarith

/-- 처음 상태: 모든 짝에 모든 변 -/
def full (PL : List (Nat × Nat)) (m : Nat) : List (Nat × List Nat) := toF (mkS PL (PL.map fun _ => List.range (2*m))) 0
theorem full_mem {PL m} : ∀ (q0 : ℕ) q l, (q, l) ∈ toF (mkS PL (PL.map fun _ => List.range (2*m))) q0 → l = List.range (2*m) ∧ ∃ i ij, q = q0+i ∧ PL[i]? = some ij := by
  induction PL with
  | nil => intro q0 q l h; simp [mkS, toF] at h
  | cons a PL ih =>
    obtain ⟨i, j⟩ := a
    intro q0 q l h
    simp only [List.map_cons, mkS, toF] at h
    rcases List.mem_cons.1 h with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨rfl, 0, _, rfl, rfl⟩
    · obtain ⟨h1, i', ij, h2, h3⟩ := ih (q0+1) q l h; exact ⟨h1, i'+1, ij, by omega, by simpa using h3⟩
/-- 칸들과 남은 변의 상태에 배치가 없다 -/
def Cl (R : EnvR) (m n : ℕ) (PL : List (Nat × Nat)) (f : Fr) : Prop := ∀ x y t, Fx R n x y t → FrOK R m n x y t PL f
theorem Geo.close (g : Geo R m per) {n PL B} (h : Cl R m n PL (B, full PL m)) (hPL : ∀ ij ∈ PL, ij.1 < n ∧ ij.2 < n ∧ ij.1 ≠ ij.2)
    {x y t} (H : Cfg R.N R.h [] R.W n x y t) (hB : InA n B x y t) : False := by
  refine h x y t (g.fx H) hB (fun q l hq => ?_)
  obtain ⟨rfl, i, ij, h2, h3⟩ := full_mem 0 q l hq
  rw [zero_add] at h2; subst h2
  obtain ⟨a, b, c⟩ := hPL ij (List.mem_of_getElem? h3)
  exact ⟨ij, h3, g.sep H a b c⟩

/-! ### 무게 -/
theorem wt_sum {n x y t} (H : Cfg R.N R.h [] R.W n x y t) (A : List At) : ∑ i ∈ Finset.range n, wt R (x i) (y i) (t i) A ≤ (A.map At.w).sum := by
  classical
  induction A with
  | nil => simp [wt]
  | cons a A ih =>
    simp only [wt, List.map_cons, List.sum_cons, Finset.sum_add_distrib]
    refine Nat.add_le_add ?_ ih
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    have : (Finset.filter (fun i => InsA R (x i) (y i) (t i) a) (Finset.range n)).card ≤ 1 := by
      refine Finset.card_le_one.2 fun i hi j hj => ?_
      rw [Finset.mem_filter, Finset.mem_range] at hi hj
      by_contra ij
      exact H.dis i hi.1 j hj.1 ij ⟨(a.x:ℝ)/2^41, (a.y:ℝ)/2^41⟩ ⟨hi.2, hj.2⟩
    exact (Nat.mul_le_mul_right _ this).trans (by rw [one_mul])
theorem all_reps {D : CV} {n x y t} (H : Cfg R.N R.h [] R.W n x y t) (G : ∀ i < n, Good R D per (x i) (y i) (t i)) (hl : D.low ≤ D.need)
    (hs : (D.A.map At.w).sum < D.need + (n-1)*D.low) : ∀ i < n, ∃ (r : ℕ) (c : Bx), D.reps[r]? = some c ∧ ∃ k : ℤ, InB c (x i) (y i) (t i + k*per) := by
  intro i hi
  rcases G i hi with h | h
  · exfalso
    have a := wt_sum H D.A
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.2 hi)] at a
    have b : ((Finset.range n).erase i).card • D.low ≤ ∑ j ∈ (Finset.range n).erase i, wt R (x j) (y j) (t j) D.A := Finset.card_nsmul_le_sum _ _ _ fun j hj => by
      have := G j (Finset.mem_range.1 (Finset.mem_of_mem_erase hj))
      rcases this with h | h
      exacts [hl.trans h, h.1]
    rw [Finset.card_erase_of_mem (Finset.mem_range.2 hi), Finset.card_range, smul_eq_mul] at b
    omega
  · exact h.2

/-! ### 칸 조합 -/
/-- [lo, K) 의 수로 된 길이 n 의 커지지 않는 줄이 아닌(작은 것부터인) 목록 모두 -/
def allc (K : Nat) : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | n+1, lo => ((List.range K).filter fun a => Nat.ble lo a).flatMap fun a => (allc K n a).map (a :: ·)
theorem allc_mem {K : ℕ} : ∀ {n lo : ℕ} {c : List ℕ}, c.length = n → c.Pairwise (· ≤ ·) → (∀ a ∈ c, lo ≤ a ∧ a < K) → c ∈ allc K n lo
  | 0, lo, c, h, _, _ => by rw [List.length_eq_zero_iff.1 h]; simp [allc]
  | n+1, lo, [], h, _, _ => by simp at h
  | n+1, lo, a::c, h, hp, hb => by
    rw [List.pairwise_cons] at hp
    have ha := hb a (List.mem_cons_self ..)
    simp only [allc, List.mem_flatMap, List.mem_filter, List.mem_range, Nat.ble_eq, List.mem_map]
    exact ⟨a, ⟨ha.2, ha.1⟩, c, allc_mem (by simpa using h) hp.2 (fun b hbc => ⟨hp.1 b hbc, (hb b (List.mem_cons_of_mem _ hbc)).2⟩), rfl⟩
def badc (bad : List (Nat × Nat)) : List Nat → Bool
  | [] => false
  | a::c => c.any (fun b => bad.any fun p => Nat.beq p.1 a && Nat.beq p.2 b) || badc bad c
theorem badc_ok {bad c} (h : badc bad c = true) : ∃ i j a b : ℕ, i < j ∧ c[i]? = some a ∧ c[j]? = some b ∧ (a, b) ∈ bad := by
  induction c with
  | nil => simp [badc] at h
  | cons a c ih =>
    simp only [badc, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨b, hb, p, hp, h1, h2⟩ | h
    · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hb
      refine ⟨0, j+1, a, b, by omega, rfl, by simpa using hj, ?_⟩
      rw [← Nat.eq_of_beq_eq_true h1, ← Nat.eq_of_beq_eq_true h2]; exact hp
    · obtain ⟨i, j, a', b, h1, h2, h3, h4⟩ := ih h
      exact ⟨i+1, j+1, a', b, by omega, by simpa using h2, by simpa using h3, h4⟩
def getB (l : List Bx) (r : Nat) : Bx := (l[r]?).getD ⟨0, 0, 0, 0, 0, 0⟩

/-- 하계 -/
theorem joint_lower (g : Geo R m per) {n : ℕ} {D : CV} {T0 T1 : ℤ} (hT : per*2^40 ≤ T1 - T0) (cov : ∀ x y θ, Val R x y θ → (T0:ℝ) ≤ θ*2^40 → θ*2^40 ≤ T1 → Good R D per x y θ)
    (hl : D.low ≤ D.need) (hs : (D.A.map At.w).sum < D.need + (n-1)*D.low) {PL : List (Nat × Nat)} (hPL : ∀ ij ∈ PL, ij.1 < n ∧ ij.2 < n ∧ ij.1 ≠ ij.2)
    {done : List (List Nat)} {bad : List (Nat × Nat)} (hc : ((allc D.reps.length n 0).all fun c => badc bad c || done.contains c) = true)
    (hd : ∀ c ∈ done, Cl R m n PL (c.map (getB D.reps), full PL m)) (hb : ∀ p ∈ bad, Cl R m 2 [(0,1)] ([getB D.reps p.1, getB D.reps p.2], full [(0,1)] m))
    {B : Set ℂ} (hB : ∀ z ∈ B, ∀ w ∈ R.W, w.1*z.re + w.2.1*z.im < w.2.2) : ¬ Fits n (KP R.N R.h) B := fun hF => by
  obtain ⟨x, y, t, H⟩ := cfg_of_fits (W := []) (W' := R.W) g.mir (fun z _ w hw => by simp at hw) hB hF
  -- 회전을 한 주기 안으로
  have k1 : ∀ i, ∃ k : ℤ, (T0:ℝ) ≤ (t i + k*per)*2^40 ∧ (t i + k*per)*2^40 ≤ T1 := fun i => by
    have p0 := g.per0
    refine ⟨⌈((T0:ℝ)/2^40 - t i)/per⌉, ?_, ?_⟩
    · have := Int.le_ceil (((T0:ℝ)/2^40 - t i)/per); rw [div_le_iff₀ p0] at this
      have e : (T0:ℝ)/2^40 ≤ t i + ⌈((T0:ℝ)/2^40 - t i)/per⌉*per := by linarith
      rwa [div_le_iff₀ (by positivity)] at e
    · have := (sub_le_iff_le_add.2 (Int.ceil_lt_add_one (((T0:ℝ)/2^40 - t i)/per)).le); rw [le_div_iff₀ p0] at this
      have e : t i + ⌈((T0:ℝ)/2^40 - t i)/per⌉*per ≤ (T0:ℝ)/2^40 + per := by linarith
      have := mul_le_mul_of_nonneg_right e (show (0:ℝ) ≤ 2^40 by positivity)
      have e2 : ((T0:ℝ)/2^40 + per)*2^40 = T0 + per*2^40 := by rw [add_mul, div_mul_cancel₀ _ (show (2:ℝ)^40 ≠ 0 by positivity)]
      linarith
  choose k hk using k1
  have H1 := H.shift (φ := fun i => k i*per) (fun i => g.rotk (k i))
  have Hv : ∀ i < n, Val R (x i) (y i) (t i + k i*per) := fun i hi w hw v hv => by have a := (H1.str i hi w hw ⟨v.1, v.2⟩ (g.v_mem hv)).le; exact a
  -- 모두 칸 안
  have rp := all_reps (D := D) H1 (fun i hi => cov _ _ _ (Hv i hi) (hk i).1 (hk i).2) hl hs
  have rp' : ∀ i, ∃ (r : ℕ) (k' : ℤ), i < n → r < D.reps.length ∧ InB (getB D.reps r) (x i) (y i) (t i + k i*per + k'*per) := fun i => by
    by_cases hi : i < n
    · obtain ⟨r, c, h1, k', h2⟩ := rp i hi
      exact ⟨r, k', fun _ => ⟨(List.getElem?_eq_some_iff.1 h1).1, by rw [getB, h1]; exact h2⟩⟩
    · exact ⟨0, 0, fun h => absurd h hi⟩
  choose r k' hr using rp'
  have H2 := H1.shift (φ := fun i => k' i*per) (fun i => g.rotk (k' i))
  -- 작은 번호부터 늘어놓는다
  let s : Equiv.Perm (Fin n) := Tuple.sort fun i : Fin n => r i
  have mono : Monotone ((fun i : Fin n => r i) ∘ s) := Tuple.monotone_sort _
  let f : ℕ → ℕ := fun i => if hi : i < n then (s ⟨i, hi⟩ : ℕ) else 0
  have f1 : ∀ i < n, f i < n := fun i hi => by simp only [f, hi, dite_true]; exact (s ⟨i, hi⟩).2
  have f2 : ∀ i < n, ∀ j < n, i ≠ j → f i ≠ f j := fun i hi j hj ij h => by
    simp only [f, hi, hj, dite_true] at h
    exact ij (Fin.mk.inj_iff.1 (s.injective (Fin.ext h)))
  let c : List ℕ := List.ofFn fun i : Fin n => r (s i)
  have cl : c.length = n := List.length_ofFn
  have ci : ∀ i a, c[i]? = some a → i < n ∧ a = r (f i) := fun i a h => by
    obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 h
    have hi : i < n := by rw [← cl]; exact h1
    refine ⟨hi, ?_⟩
    rw [← h2, List.getElem_ofFn]; simp only [f, hi, dite_true]
  have cm : c ∈ allc D.reps.length n 0 := allc_mem cl (by
    rw [List.pairwise_ofFn]; exact fun i j hij => mono hij.le) (fun a ha => by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ha
    obtain ⟨h1, rfl⟩ := ci i a hi
    exact ⟨Nat.zero_le _, (hr _ (f1 i h1)).1⟩)
  have := List.all_eq_true.1 hc c cm
  rcases Bool.or_eq_true_iff.1 this with h | h
  · obtain ⟨i, j, a, b, ij, h1, h2, h3⟩ := badc_ok h
    obtain ⟨i1, rfl⟩ := ci i a h1; obtain ⟨j1, rfl⟩ := ci j b h2
    let q : ℕ → ℕ := fun l => match l with | 0 => f i | _ => f j
    refine g.close (hb _ h3) (by simp) (H2.re q ?_ ?_) ?_
    · intro l _; rcases l with _ | l; exacts [f1 i i1, f1 j j1]
    · intro l hl l' hl' ne
      have e := f2 i i1 j j1 ij.ne
      match l, l', hl, hl', ne with
      | 0, 0, _, _, ne => exact absurd rfl ne
      | 0, 1, _, _, _ => exact e
      | 1, 0, _, _, _ => exact e.symm
      | 1, 1, _, _, ne => exact absurd rfl ne
    · intro l b hb'
      match l, hb' with
      | 0, hb' => simp only [List.getElem?_cons_zero, Option.some.injEq] at hb'; subst hb'; exact ⟨by omega, (hr _ (f1 i i1)).2⟩
      | 1, hb' => simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hb'; subst hb'; exact ⟨by omega, (hr _ (f1 j j1)).2⟩
      | l+2, hb' => simp at hb'
  · refine g.close (hd c (by simpa using h)) hPL (H2.re f f1 f2) ?_
    intro i b hb'
    rw [List.getElem?_map] at hb'
    obtain ⟨a, h1, rfl⟩ := Option.map_eq_some_iff.1 hb'
    obtain ⟨i1, rfl⟩ := ci i a h1
    exact ⟨i1, (hr _ (f1 i i1)).2⟩
end Packing.J
