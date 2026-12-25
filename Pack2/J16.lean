import Pack2.J15
/-! 그릇의 대칭(네 방향 돌리기와 거울)으로 칸 조합을 줄인다. -/
namespace Packing.J
open Real Set
variable {R : EnvR} {m : ℕ} {per : ℝ}
/-- 칸들에 배치가 없다 -/
def NoC (R : EnvR) (n : ℕ) (B : List Bx) : Prop := ∀ x y t, Cfg R.N R.h [] R.W n x y t → InA n B x y t → False
theorem Geo.noc (g : Geo R m per) {n PL B} (h : Cl R m n PL (B, full PL m)) (hPL : ∀ ij ∈ PL, ij.1 < n ∧ ij.2 < n ∧ ij.1 ≠ ij.2) : NoC R n B :=
  fun _ _ _ H hB => g.close h hPL H hB
/-- 하계. 조합마다 배치가 없다는 것만 쓴다 -/
theorem joint_lower2 (g : Geo R m per) {n : ℕ} {D : CV} {T0 T1 : ℤ} (hT : per*2^40 ≤ T1 - T0) (cov : ∀ x y θ, Val R x y θ → (T0:ℝ) ≤ θ*2^40 → θ*2^40 ≤ T1 → Good R D per x y θ)
    (hl : D.low ≤ D.need) (hs : (D.A.map At.w).sum < D.need + (n-1)*D.low)
    {done : List (List Nat)} {bad : List (Nat × Nat)} (hc : ((allc D.reps.length n 0).all fun c => badc bad c || done.contains c) = true)
    (hd : ∀ c ∈ done, NoC R n (c.map (getB D.reps))) (hb : ∀ p ∈ bad, Cl R m 2 [(0,1)] ([getB D.reps p.1, getB D.reps p.2], full [(0,1)] m))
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
  · refine hd c (by simpa using h) _ _ _ (H2.re f f1 f2) ?_
    intro i b hb'
    rw [List.getElem?_map] at hb'
    obtain ⟨a, h1, rfl⟩ := Option.map_eq_some_iff.1 hb'
    obtain ⟨i1, rfl⟩ := ci i a h1
    exact ⟨i1, (hr _ (f1 i i1)).2⟩

/-- 벽이 φ 만큼 돌려도 같다 -/
def RotW (W : List (ℝ × ℝ × ℝ)) (φ : ℝ) : Prop := ∀ w ∈ W, (r1 (-φ) (w.1, w.2.1), r2 (-φ) (w.1, w.2.1), w.2.2) ∈ W
def MirW (W : List (ℝ × ℝ × ℝ)) : Prop := ∀ w ∈ W, (-w.1, w.2.1, w.2.2) ∈ W
theorem Cfg.rot {n x y t} (H : Cfg R.N R.h [] R.W n x y t) {φ : ℝ} (hW : RotW R.W φ) :
    Cfg R.N R.h [] R.W n (fun i => r1 φ (x i, y i)) (fun i => r2 φ (x i, y i)) (fun i => t i + φ) := by
  have cs := sin_sq_add_cos_sq φ
  refine ⟨fun i _ w hw => by simp at hw, fun i hi w hw z hz => ?_, fun i hi j hj ij z hz => ?_⟩
  · have a := H.str i hi _ (hW w hw) z hz
    simp only [r1, r2, cos_add, sin_add, cos_neg, sin_neg] at a ⊢
    refine lt_of_eq_of_lt ?_ a; ring
  · have ins : ∀ i, Ins R.N R.h (r1 φ (x i, y i)) (r2 φ (x i, y i)) (t i + φ) z → Ins R.N R.h (x i) (y i) (t i) ⟨r1 (-φ) (z.re, z.im), r2 (-φ) (z.re, z.im)⟩ := fun i h e he => by
      have a := h e he
      simp only [r1, r2, cos_add, sin_add, cos_neg, sin_neg] at a ⊢
      refine lt_of_eq_of_lt ?_ a
      linear_combination ((-(cos (t i)*e.1-sin (t i)*e.2)*x i - (sin (t i)*e.1+cos (t i)*e.2)*y i))*(-cs)
    exact H.dis i hi j hj ij _ ⟨ins i hz.1, ins j hz.2⟩
theorem Cfg.mir {n x y t} (H : Cfg R.N R.h [] R.W n x y t) (hN : Mir R.N) (hW : MirW R.W) :
    Cfg R.N R.h [] R.W n (fun i => -x i) y (fun i => -t i) := by
  refine ⟨fun i _ w hw => by simp at hw, fun i hi w hw z hz => ?_, fun i hi j hj ij z hz => ?_⟩
  · have kz : (⟨-z.re, z.im⟩ : ℂ) ∈ KP R.N R.h := fun e he => by have := hz _ (hN e he); simp only at this ⊢; linarith
    have a := H.str i hi _ (hW w hw) _ kz
    simp only [r1, r2, cos_neg, sin_neg] at a ⊢
    refine lt_of_eq_of_lt ?_ a; ring
  · have ins : ∀ i, Ins R.N R.h (-x i) (y i) (-t i) z → Ins R.N R.h (x i) (y i) (t i) ⟨-z.re, z.im⟩ := fun i h e he => by
      have a := h _ (hN e he)
      simp only [r1, r2, cos_neg, sin_neg] at a ⊢
      refine lt_of_eq_of_lt ?_ a; ring
    exact H.dis i hi j hj ij _ ⟨ins i hz.1, ins j hz.2⟩

theorem RotW.add {W φ ψ} (h1 : RotW W φ) (h2 : RotW W ψ) : RotW W (φ+ψ) := fun w hw => by
  have a := h1 _ (h2 w hw)
  rw [← r1_comp, ← r2_comp, show -φ + -ψ = -(φ+ψ) by ring] at a
  exact a
theorem RotW.zero (W) : RotW W 0 := fun w hw => by simpa [r1, r2] using hw
/-- 벽이 90 도 돌려도 같다 -/
def QW (W : List (ℝ × ℝ × ℝ)) : Prop := ∀ w ∈ W, (w.2.1, -w.1, w.2.2) ∈ W
theorem QW.rot {W} (h : QW W) : ∀ r : ℕ, RotW W (r*(π/2))
  | 0 => by rw [Nat.cast_zero, zero_mul]; exact RotW.zero W
  | r+1 => by
    have h1 : RotW W (π/2) := fun w hw => by simpa [r1, r2] using h w hw
    have := (h.rot r).add h1
    rwa [show (r:ℝ)*(π/2) + π/2 = ((r+1:ℕ):ℝ)*(π/2) by push_cast; ring] at this
def qwC {F : Packing.K.Fd} (L : LD F) : Bool := L.W.all fun w => L.W.any fun w' => eqF F w'.1 w.2.1 && eqF F w'.2.1 (F.neg w.1) && eqF F w'.2.2 w.2.2
def mwC {F : Packing.K.Fd} (L : LD F) : Bool := L.W.all fun w => L.W.any fun w' => eqF F w'.1 (F.neg w.1) && eqF F w'.2.1 w.2.1 && eqF F w'.2.2 w.2.2
theorem qw_ok {F : Packing.K.Fd} {L : LD F} (h : qwC L = true) : QW L.R.W := fun w hw => by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hw
  simp only [qwC, List.all_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨b, hb, ⟨h1, h2⟩, h3⟩ := h a ha
  refine List.mem_map.2 ⟨b, hb, ?_⟩
  simp only [v3, eqF_ok h1, eqF_ok h2, eqF_ok h3, F.v_neg]
theorem mw_ok {F : Packing.K.Fd} {L : LD F} (h : mwC L = true) : MirW L.R.W := fun w hw => by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hw
  simp only [mwC, List.all_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨b, hb, ⟨h1, h2⟩, h3⟩ := h a ha
  refine List.mem_map.2 ⟨b, hb, ?_⟩
  simp only [v3, eqF_ok h1, eqF_ok h2, eqF_ok h3, F.v_neg]

/-- 칸을 90 도 돌린 것(각은 그대로) -/
def qB (b : Bx) : Bx := ⟨-b.y1, -b.y0, b.x0, b.x1, b.t0, b.t1⟩
def rB : Nat → Bx → Bx
  | 0, b => b
  | r+1, b => qB (rB r b)
def mB (b : Bx) : Bx := ⟨-b.x1, -b.x0, b.y0, b.y1, -b.t1, -b.t0⟩
theorem mB_ok {b x y t} (h : InB b x y t) : InB (mB b) (-x) y (-t) := by
  obtain ⟨a, b', c, d, e, f⟩ := h
  constructor <;> simp only [mB] <;> push_cast <;> linarith
theorem rB_ok {b x y t} (h : InB b x y t) : ∀ r : ℕ, InB (rB r b) (r1 (r*(π/2)) (x, y)) (r2 (r*(π/2)) (x, y)) t
  | 0 => by simpa [rB, r1, r2] using h
  | r+1 => by
    obtain ⟨a, b', c, d, e, f⟩ := rB_ok h r
    have e1 : ((r+1:ℕ):ℝ)*(π/2) = r*(π/2) + π/2 := by push_cast; ring
    have c1 : r1 (((r+1:ℕ):ℝ)*(π/2)) (x, y) = -r2 (r*(π/2)) (x, y) := by rw [e1, r1_add, cos_pi_div_two, sin_pi_div_two]; ring
    have c2 : r2 (((r+1:ℕ):ℝ)*(π/2)) (x, y) = r1 (r*(π/2)) (x, y) := by rw [e1, r2_add, cos_pi_div_two, sin_pi_div_two]; ring
    rw [c1, c2]
    constructor <;> simp only [rB, qB] <;> push_cast <;> linarith
/-- 각을 주기의 q/4 배 옮겨 b 가 c 에 드는가. P 는 주기*2^40 의 내림 -/
def inS (P q : Int) (b c : Bx) : Bool :=
  decide (c.x0 ≤ b.x0) && decide (b.x1 ≤ c.x1) && decide (c.y0 ≤ b.y0) && decide (b.y1 ≤ c.y1) &&
  decide (4*c.t0 ≤ 4*b.t0 + q*P) && decide (4*c.t0 ≤ 4*b.t0 + q*(P+1)) && decide (4*b.t1 + q*P ≤ 4*c.t1) && decide (4*b.t1 + q*(P+1) ≤ 4*c.t1)
theorem inS_ok {P q : Int} {b c x y t} (hP : (P:ℝ) ≤ per*2^40 ∧ per*2^40 ≤ P + 1) (h : inS P q b c = true) (hb : InB b x y t) : InB c x y (t + q/4*per) := by
  simp only [inS, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩ := h
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have a1' : (c.x0:ℝ) ≤ b.x0 := by exact_mod_cast a1
  have a2' : (b.x1:ℝ) ≤ c.x1 := by exact_mod_cast a2
  have a3' : (c.y0:ℝ) ≤ b.y0 := by exact_mod_cast a3
  have a4' : (b.y1:ℝ) ≤ c.y1 := by exact_mod_cast a4
  have a5' : 4*(c.t0:ℝ) ≤ 4*b.t0 + q*P := by exact_mod_cast a5
  have a6' : 4*(c.t0:ℝ) ≤ 4*b.t0 + q*(P+1) := by exact_mod_cast a6
  have a7' : 4*(b.t1:ℝ) + q*P ≤ 4*c.t1 := by exact_mod_cast a7
  have a8' : 4*(b.t1:ℝ) + q*(P+1) ≤ 4*c.t1 := by exact_mod_cast a8
  obtain ⟨p1, p2⟩ := hP
  have e : (t + q/4*per)*2^40 = t*2^40 + q*(per*2^40)/4 := by ring
  have k : (q:ℝ)*P ≤ q*(per*2^40) ∧ q*(per*2^40) ≤ q*(P+1) ∨ (q:ℝ)*(P+1) ≤ q*(per*2^40) ∧ q*(per*2^40) ≤ q*P := by
    rcases le_total (0:ℝ) q with q0 | q0
    · exact .inl ⟨mul_le_mul_of_nonneg_left p1 q0, mul_le_mul_of_nonneg_left p2 q0⟩
    · exact .inr ⟨mul_le_mul_of_nonpos_left p2 q0, mul_le_mul_of_nonpos_left p1 q0⟩
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_, ?_⟩ <;> rw [e] <;> rcases k with ⟨k1, k2⟩ | ⟨k1, k2⟩ <;> linarith
/-- 칸 묶음 B 를(mi 면 거울, 그 뒤 90 도 r 번 돌려) 조각 차례 σ 와 주기 옮김으로 C 에 넣는다 -/
def symC (P : Int) (m n : Nat) (mi : Bool) (r : Nat) (σ : List (Nat × Int)) (B C : List Bx) : Bool :=
  decide (σ.length = n) && decide (B.length = n) && decide (C.length = n) && decide (σ.map Prod.fst).Nodup && σ.all (fun a => decide (a.1 < n)) &&
  (List.range n).all fun i => (σ[i]?).any fun a => (C[i]?).any fun c => (B[a.1]?).any fun b => inS P (m*r + 4*a.2) (rB r (bif mi then mB b else b)) c
theorem NoC.sym (g : Geo R m per) (hq : m*per = 2*π) {P : Int} (hP : (P:ℝ) ≤ per*2^40 ∧ per*2^40 ≤ P + 1) {n mi r σ B C}
    (hr : r = 0 ∨ QW R.W) (hm : mi = false ∨ MirW R.W) (hs : symC P m n mi r σ B C = true) (h : NoC R n C) : NoC R n B := fun x y t H hB => by
  simp only [symC, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Option.any_eq_true] at hs
  obtain ⟨⟨⟨⟨⟨s1, s2⟩, s3⟩, s4⟩, s5⟩, s6⟩ := hs
  have hR : RotW R.W (r*(π/2)) := by
    rcases hr with rfl | hr
    · rw [Nat.cast_zero, zero_mul]; exact RotW.zero _
    · exact hr.rot r
  -- 거울
  obtain ⟨x', y', t', H', hB'⟩ : ∃ x' y' t', Cfg R.N R.h [] R.W n x' y' t' ∧ ∀ i b, B[i]? = some b → InB (bif mi then mB b else b) (x' i) (y' i) (t' i) := by
    cases mi with
    | false => exact ⟨x, y, t, H, fun i b hb => (hB i b hb).2⟩
    | true => exact ⟨_, _, _, H.mir g.mir (hm.resolve_left (by simp)), fun i b hb => mB_ok (hB i b hb).2⟩
  have H2 := H'.rot hR
  let f : ℕ → ℕ := fun i => (σ.getD i (0, 0)).1
  let k : ℕ → ℤ := fun i => (σ.getD i (0, 0)).2
  have fg : ∀ i a, σ[i]? = some a → f i = a.1 ∧ k i = a.2 := fun i a h => by simp [f, k, List.getD, h]
  have f0 : ∀ i (hi : i < n), σ[i]? = some (σ[i]'(s1 ▸ hi)) := fun i hi => List.getElem?_eq_getElem _
  have f1 : ∀ i < n, f i < n := fun i hi => by rw [(fg i _ (f0 i hi)).1]; exact s5 _ (List.getElem_mem _)
  have f2 : ∀ i < n, ∀ j < n, i ≠ j → f i ≠ f j := fun i hi j hj ij e => by
    rw [(fg i _ (f0 i hi)).1, (fg j _ (f0 j hj)).1] at e
    have a : (σ.map Prod.fst)[i]'(by simpa [s1] using hi) = (σ.map Prod.fst)[j]'(by simpa [s1] using hj) := by simpa using e
    exact ij ((List.Nodup.getElem_inj_iff s4).1 a)
  have H3 := (H2.re f f1 f2).shift (φ := fun i => k i*per) (fun i => g.rotk (k i))
  refine h _ _ _ H3 fun i c hc => ?_
  have hi : i < n := s3 ▸ (List.getElem?_eq_some_iff.1 hc).1
  obtain ⟨a, a1, c', c1, b, b1, hin⟩ := s6 i hi
  obtain rfl : c = c' := by rw [hc] at c1; exact Option.some.inj c1
  obtain ⟨e1, e2⟩ := fg i a a1
  refine ⟨hi, ?_⟩
  have := inS_ok hP hin (rB_ok (hB' _ _ b1) r)
  simp only [e1, e2]
  convert this using 1
  push_cast
  linear_combination (-(r:ℝ)/4)*hq
#print axioms NoC.sym
end Packing.J
