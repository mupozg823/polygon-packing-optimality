import Pack2.J16
import Pack2.J17
/-! 덮개를 그릇의 대칭으로 줄인다. 무게 점이 대칭이면 자세의 한 몫만 덮어도 된다.
칸 목록이 둘이다: 덮개는 조금 좁은 칸(D')으로 확인하고, 옮긴 칸은 넓은 칸(D) 안에 든다(각을 옮길 때의 어림 오차 때문). -/
namespace Packing.J
open Real Set
open Packing.Cert (ile ile_iff)
variable {R : EnvR} {m : ℕ} {per : ℝ}

/-! ### 조각의 꼭짓점도 돌리기와 거울에 그대로다 -/
structure SymV (R : EnvR) (per : ℝ) : Prop where
  a : RotP R.V per
  b : RotP R.V (-per)
  c : Mir R.V
def symVC {F : Packing.K.Fd} (L : LD F) (c s : F.α) : Bool :=
  (L.V.all fun e => L.V.any fun e' => eqF F e.1 (F.add (F.mul c e'.1) (F.neg (F.mul s e'.2))) && eqF F e.2 (F.add (F.mul s e'.1) (F.mul c e'.2)))
  && (L.V.all fun e => L.V.any fun e' => eqF F e.1 (F.add (F.mul c e'.1) (F.mul s e'.2)) && eqF F e.2 (F.add (F.neg (F.mul s e'.1)) (F.mul c e'.2)))
  && (L.V.all fun e => L.V.any fun e' => eqF F e'.1 (F.neg e.1) && eqF F e'.2 e.2)
theorem symVC_ok {F : Packing.K.Fd} {L : LD F} {c s : F.α} (h : symVC L c s = true) {per : ℝ} (hc : cos per = F.v c) (hs : sin per = F.v s) : SymV L.R per := by
  simp only [symVC, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨⟨h7, h8⟩, h5⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro e he; obtain ⟨e, hf, rfl⟩ := List.mem_map.1 he
    obtain ⟨e', m', a, b⟩ := h7 e hf
    have a := eqF_ok a; have b := eqF_ok b; simp only [F.v_add, F.v_neg, F.v_mul] at a b
    refine ⟨v2 F e', List.mem_map.2 ⟨e', m', rfl⟩, ?_⟩
    simp only [v2, r1, r2, hc, hs]; rw [a, b, sub_eq_add_neg]
  · intro e he; obtain ⟨e, hf, rfl⟩ := List.mem_map.1 he
    obtain ⟨e', m', a, b⟩ := h8 e hf
    have a := eqF_ok a; have b := eqF_ok b; simp only [F.v_add, F.v_neg, F.v_mul] at a b
    refine ⟨v2 F e', List.mem_map.2 ⟨e', m', rfl⟩, ?_⟩
    simp only [v2, r1, r2, cos_neg, sin_neg, hc, hs]; rw [a, b]; exact Prod.ext (by ring) (by ring)
  · intro e he; obtain ⟨e, hf, rfl⟩ := List.mem_map.1 he
    obtain ⟨e', m', a, b⟩ := h5 e hf
    have a := eqF_ok a; have b := eqF_ok b; rw [F.v_neg] at a
    simp only [v2]; rw [← a, ← b]; exact List.mem_map.2 ⟨e', m', rfl⟩
theorem SymV.rotk (g : SymV R per) (k : ℤ) : RotP R.V (k*per) := by
  induction k using Int.induction_on with
  | zero => rw [Int.cast_zero, zero_mul]; exact RotP.zero _
  | succ k ih => have := ih.add g.a; convert this using 1; push_cast; ring
  | pred k ih => have := ih.add g.b; convert this using 1; push_cast; ring

/-! ### 그릇 안의 자세를 옮긴다 -/
theorem Val.sh (g : SymV R per) (k : ℤ) {x y t} (h : Val R x y t) : Val R x y (t + k*per) := fun w hw v hv => by
  obtain ⟨v', h1, e⟩ := g.rotk (-k) v hv
  have a := h w hw v' h1
  have b : v' = (r1 (k*per) v, r2 (k*per) v) := by
    have c1 := r1_comp (k*per) (((-k:ℤ):ℝ)*per) v'; have c2 := r2_comp (k*per) (((-k:ℤ):ℝ)*per) v'
    rw [← e, show (k:ℝ)*per + ((-k:ℤ):ℝ)*per = 0 by push_cast; ring] at c1 c2
    rw [← c1, ← c2]; simp [r1, r2]
  rw [r1_comp, r2_comp, ← b]; exact a
theorem Val.rt (h0 : QW R.W) {x y t} (h : Val R x y t) : Val R (-y) x (t + π/2) := fun w hw v hv => by
  have a := h _ (h0 w hw) v hv
  have c1 : r1 (t+π/2) v = -r2 t v := by rw [r1_add, cos_pi_div_two, sin_pi_div_two]; ring
  have c2 : r2 (t+π/2) v = r1 t v := by rw [r2_add, cos_pi_div_two, sin_pi_div_two]; ring
  rw [c1, c2]; simp only at a; linarith
theorem Val.mr (h0 : MirW R.W) (g : SymV R per) {x y t} (h : Val R x y t) : Val R (-x) y (-t) := fun w hw v hv => by
  have a := h _ (h0 w hw) _ (g.c v hv)
  simp only [r1, r2, cos_neg, sin_neg] at a ⊢; linarith

/-! ### 무게 -/
theorem wt_perm {A B : List At} (h : A.Perm B) (x y t : ℝ) : wt R x y t A = wt R x y t B := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [wt, ih]
  | swap a b l => simp only [wt]; omega
  | trans _ _ i1 i2 => exact i1.trans i2
theorem wt_map (f : At → At) (hw : ∀ a, (f a).w = a.w) {x y t x' y' t' : ℝ} (h : ∀ a, InsA R x' y' t' (f a) ↔ InsA R x y t a) :
    ∀ A : List At, wt R x' y' t' (A.map f) = wt R x y t A
  | [] => rfl
  | a::A => by
    simp only [List.map_cons, wt, hw a, wt_map f hw h A]
    by_cases g : InsA R x y t a
    · rw [if_pos g, if_pos ((h a).2 g)]
    · rw [if_neg g, if_neg fun e => g ((h a).1 e)]
def qA (a : At) : At := ⟨-a.y, a.x, a.w⟩
def mA (a : At) : At := ⟨-a.x, a.y, a.w⟩
def eqA (a b : At) : Bool := ile a.x b.x && ile b.x a.x && ile a.y b.y && ile b.y a.y && Nat.beq a.w b.w
theorem eqA_ok {a b : At} (h : eqA a b = true) : a = b := by
  simp only [eqA, Bool.and_eq_true, ile_iff] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  cases a; cases b; simp only [At.mk.injEq]; exact ⟨le_antisymm h1 h2, le_antisymm h3 h4, Nat.eq_of_beq_eq_true h5⟩
/-- 첫 a 하나를 뺀다 -/
def era (a : At) : List At → (List At → Bool) → Bool
  | [], _ => false
  | b::l, k => bif eqA a b then k l else era a l fun l => k (b::l)
def prm : List At → List At → Bool
  | [], [] => true
  | [], _::_ => false
  | a::A, B => era a B fun B => prm A B
theorem era_ok {a : At} : ∀ {l : List At} {k}, era a l k = true → ∃ l', k l' = true ∧ l.Perm (a::l')
  | [], _, h => by simp [era] at h
  | b::l, k, h => by
    simp only [era] at h
    cases e : eqA a b with
    | true => rw [e, cond_true] at h; exact ⟨l, h, by rw [eqA_ok e]⟩
    | false => rw [e, cond_false] at h; obtain ⟨l', h1, h2⟩ := era_ok h; exact ⟨b::l', h1, (h2.cons b).trans (List.Perm.swap ..)⟩
theorem prm_ok : ∀ {A B : List At}, prm A B = true → A.Perm B
  | [], [], _ => .nil
  | [], _::_, h => by simp [prm] at h
  | a::A, B, h => by obtain ⟨l, h1, h2⟩ := era_ok (by simpa only [prm] using h); exact ((prm_ok h1).cons a).trans h2.symm

theorem wt_sh (g : Geo R m per) (k : ℤ) (x y t : ℝ) (A : List At) : wt R x y (t + k*per) A = wt R x y t A := by
  have h1 : ∀ (k : ℤ) t a, InsA R x y t a → InsA R x y (t + k*per) a := fun k t a h e he => by
    obtain ⟨e', h1, b⟩ := g.rotk (-k) e he
    have c : e' = (r1 (k*per) e, r2 (k*per) e) := by
      have c1 := r1_comp (k*per) (((-k:ℤ):ℝ)*per) e'; have c2 := r2_comp (k*per) (((-k:ℤ):ℝ)*per) e'
      rw [← b, show (k:ℝ)*per + ((-k:ℤ):ℝ)*per = 0 by push_cast; ring] at c1 c2
      rw [← c1, ← c2]; simp [r1, r2]
    rw [r1_comp, r2_comp, ← c]; exact h e' h1
  have := wt_map (R := R) id (fun _ => rfl) (x := x) (y := y) (t := t) (x' := x) (y' := y) (t' := t + k*per)
    (fun a => ⟨fun h => by have := h1 (-k) _ _ h; rwa [show t + k*per + ((-k:ℤ):ℝ)*per = t by push_cast; ring] at this, h1 k t a⟩) A
  rwa [List.map_id] at this
theorem wt_rt {A : List At} (h : A.Perm (A.map qA)) (x y t : ℝ) : wt R (-y) x (t + π/2) A = wt R x y t A := by
  rw [wt_perm h]
  refine wt_map qA (fun _ => rfl) (fun a => forall₂_congr fun e _ => ?_) A
  have c1 : r1 (t+π/2) e = -r2 t e := by rw [r1_add, cos_pi_div_two, sin_pi_div_two]; ring
  have c2 : r2 (t+π/2) e = r1 t e := by rw [r2_add, cos_pi_div_two, sin_pi_div_two]; ring
  rw [c1, c2]; simp only [qA]; push_cast
  rw [show -r2 t e*(-(a.y:ℝ)/2^41 - -y) + r1 t e*((a.x:ℝ)/2^41 - x) = r1 t e*((a.x:ℝ)/2^41 - x) + r2 t e*((a.y:ℝ)/2^41 - y) by ring]
theorem wt_mr (hN : Mir R.N) {A : List At} (h : A.Perm (A.map mA)) (x y t : ℝ) : wt R (-x) y (-t) A = wt R x y t A := by
  rw [wt_perm h]
  refine wt_map mA (fun _ => rfl) (fun a => ⟨fun H e he => ?_, fun H e he => ?_⟩) A <;> have := H _ (hN e he) <;>
    simp only [mA, r1, r2, cos_neg, sin_neg] at this ⊢ <;> push_cast at this ⊢ <;> refine lt_of_eq_of_lt ?_ this <;> ring

/-! ### 옮긴 자세의 모임 -/
/-- 좋은 자세를 거울(mi)과 90 도 r 번 돌리기와 주기로 옮긴 것. n 은 쓸 수 있는 돌림 수(1 또는 4) -/
def Orb (R : EnvR) (D' : CV) (per : ℝ) (n : ℕ) (x y t : ℝ) : Prop :=
  ∃ (r : ℕ) (mi : Bool) (k : ℤ) (x' y' t' : ℝ), r < n ∧ Good R D' per x' y' t' ∧
    x = r1 (r*(π/2)) (bif mi then -x' else x', y') ∧ y = r2 (r*(π/2)) (bif mi then -x' else x', y') ∧ t = (bif mi then -t' else t') + r*(π/2) + k*per
theorem Good.orb {D' : CV} {n x y t} (hn : 0 < n) (h : Good R D' per x y t) : Orb R D' per n x y t :=
  ⟨0, false, 0, x, y, t, hn, h, by simp [r1], by simp [r2], by simp⟩
theorem Orb.sh {D' : CV} {n x y t} (h : Orb R D' per n x y t) (k : ℤ) : Orb R D' per n x y (t + k*per) := by
  obtain ⟨r, mi, k', x', y', t', a, b, c, d, e⟩ := h
  exact ⟨r, mi, k'+k, x', y', t', a, b, c, d, by rw [e]; push_cast; ring⟩
theorem q90 (r : ℕ) (p : ℝ × ℝ) : r1 (((r+1:ℕ):ℝ)*(π/2)) p = -r2 (r*(π/2)) p ∧ r2 (((r+1:ℕ):ℝ)*(π/2)) p = r1 (r*(π/2)) p := by
  have e1 : ((r+1:ℕ):ℝ)*(π/2) = r*(π/2) + π/2 := by push_cast; ring
  constructor
  · rw [e1, r1_add, cos_pi_div_two, sin_pi_div_two]; ring
  · rw [e1, r2_add, cos_pi_div_two, sin_pi_div_two]; ring
theorem Orb.rt {D' : CV} (hq : m*per = 2*π) {x y t} (h : Orb R D' per 4 x y t) : Orb R D' per 4 (-y) x (t + π/2) := by
  obtain ⟨r, mi, k, x', y', t', a, b, c, d, e⟩ := h
  by_cases h3 : r = 3
  · subst h3
    refine ⟨0, mi, k + m, x', y', t', by omega, b, ?_, ?_, ?_⟩
    · rw [d, ← (q90 3 _).1]; simp [r1, r2, show (4:ℝ)*(π/2) = 2*π by ring]
    · rw [c, ← (q90 3 _).2]; simp [r1, r2, show (4:ℝ)*(π/2) = 2*π by ring]
    · rw [e]; push_cast; linear_combination -hq
  · refine ⟨r+1, mi, k, x', y', t', by omega, b, ?_, ?_, ?_⟩
    · rw [(q90 r _).1, d]
    · rw [(q90 r _).2, c]
    · rw [e]; push_cast; ring
theorem Orb.mr {D' : CV} {n x y t} (hq : m*per = 2*π) (hn : n = 1 ∨ n = 4) (h : Orb R D' per n x y t) : Orb R D' per n (-x) y (-t) := by
  obtain ⟨r, mi, k, x', y', t', a, b, c, d, e⟩ := h
  by_cases h0 : r = 0
  · subst h0
    refine ⟨0, !mi, -k, x', y', t', a, b, ?_, ?_, ?_⟩
    · rw [c]; cases mi <;> simp [r1]
    · rw [d]; cases mi <;> simp [r2]
    · rw [e]; cases mi <;> push_cast <;> simp <;> ring
  · have hr : r = 1 ∨ r = 2 ∨ r = 3 := by omega
    have q0 : ∀ p, r1 (((0:ℕ):ℝ)*(π/2)) p = p.1 ∧ r2 (((0:ℕ):ℝ)*(π/2)) p = p.2 := fun p => by simp [r1, r2]
    have q1 : ∀ p, r1 (((1:ℕ):ℝ)*(π/2)) p = -p.2 ∧ r2 (((1:ℕ):ℝ)*(π/2)) p = p.1 := fun p => ⟨by rw [(q90 0 p).1, (q0 p).2], by rw [(q90 0 p).2, (q0 p).1]⟩
    have q2 : ∀ p, r1 (((2:ℕ):ℝ)*(π/2)) p = -p.1 ∧ r2 (((2:ℕ):ℝ)*(π/2)) p = -p.2 := fun p => ⟨by rw [(q90 1 p).1, (q1 p).2], by rw [(q90 1 p).2, (q1 p).1]⟩
    have q3 : ∀ p, r1 (((3:ℕ):ℝ)*(π/2)) p = p.2 ∧ r2 (((3:ℕ):ℝ)*(π/2)) p = -p.1 := fun p => ⟨by rw [(q90 2 p).1, (q2 p).2, neg_neg], by rw [(q90 2 p).2, (q2 p).1]⟩
    rcases hr with rfl | rfl | rfl
    · refine ⟨3, !mi, -k-m, x', y', t', by omega, b, ?_, ?_, ?_⟩
      · rw [c, (q1 _).1, (q3 _).1]; simp
      · rw [d, (q1 _).2, (q3 _).2]; cases mi <;> simp
      · rw [e]; cases mi <;> push_cast <;> simp only [cond_true, cond_false, Bool.not_true, Bool.not_false] <;> linear_combination hq
    · refine ⟨2, !mi, -k-m, x', y', t', by omega, b, ?_, ?_, ?_⟩
      · rw [c, (q2 _).1, (q2 _).1]; cases mi <;> simp
      · rw [d, (q2 _).2, (q2 _).2]
      · rw [e]; cases mi <;> push_cast <;> simp only [cond_true, cond_false, Bool.not_true, Bool.not_false] <;> linear_combination hq
    · refine ⟨1, !mi, -k-m, x', y', t', by omega, b, ?_, ?_, ?_⟩
      · rw [c, (q3 _).1, (q1 _).1]
      · rw [d, (q3 _).2, (q1 _).2]; cases mi <;> simp
      · rw [e]; cases mi <;> push_cast <;> simp only [cond_true, cond_false, Bool.not_true, Bool.not_false] <;> linear_combination hq
theorem Orb.rt' {D' : CV} (hq : m*per = 2*π) {x y t} (h : Orb R D' per 4 (-y) x (t + π/2)) : Orb R D' per 4 x y t := by
  have := (((h.rt hq).rt hq).rt hq).sh (-(m:ℤ))
  rwa [neg_neg, neg_neg, show t + π/2 + π/2 + π/2 + π/2 + ((-(m:ℤ):ℤ):ℝ)*per = t by push_cast; linear_combination -hq] at this
theorem Orb.mr' {D' : CV} {n x y t} (hq : m*per = 2*π) (hn : n = 1 ∨ n = 4) (h : Orb R D' per n (-x) y (-t)) : Orb R D' per n x y t := by
  have := h.mr hq hn; simpa only [neg_neg] using this
theorem Orb.sh' {D' : CV} {n x y t} (k : ℤ) (h : Orb R D' per n x y (t + k*per)) : Orb R D' per n x y t := by
  have := h.sh (-k); convert this using 1; push_cast; ring

/-! ### 옮긴 칸이 넓은 칸에 드는가 -/
/-- σ 는 (거울, 돌림 수, 칸마다 (넓은 칸 번호, 주기 옮김)) 의 목록 -/
def symR (P : Int) (m n : Nat) (B C : List Bx) (σ : List (Bool × Nat × List (Nat × Int))) : Bool :=
  ([false, true].all fun mi => (List.range n).all fun r => σ.any fun s => (s.1 == mi) && Nat.beq s.2.1 r) &&
  σ.all fun s => all2 (fun b a => (C[a.1]?).any fun c => inS P (m*s.2.1 + 4*a.2) (rB s.2.1 (bif s.1 then mB b else b)) c) B s.2.2
theorem all2_get {α β : Type} {f : α → β → Bool} : ∀ {l : List α} {q : List β}, all2 f l q = true → ∀ (i : ℕ) a, l[i]? = some a → ∃ b, f a b = true
  | [], _, _, i, a, h => by simp at h
  | a::l, [], h, _, _, _ => by simp [all2] at h
  | a::l, b::q, h, i, c, hc => by
    simp only [all2, Bool.and_eq_true] at h
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hc; subst hc; exact ⟨b, h.1⟩
    | succ i => rw [List.getElem?_cons_succ] at hc; exact all2_get h.2 i c hc
theorem Orb.good (g : Geo R m per) (hq : m*per = 2*π) {P : Int} (hP : (P:ℝ) ≤ per*2^40 ∧ per*2^40 ≤ P + 1) {D D' : CV} {n x y t} (hn : n = 1 ∨ n = 4)
    (hA : D'.A = D.A) (h1 : D'.need = D.need) (h2 : D'.low = D.low) (hm : prm D.A (D.A.map mA) = true) (hr : n = 1 ∨ prm D.A (D.A.map qA) = true)
    {σ} (hs : symR P m n D'.reps D.reps σ = true) (h : Orb R D' per n x y t) : Good R D per x y t := by
  obtain ⟨r, mi, k, x', y', t', a, b, rfl, rfl, rfl⟩ := h
  have w1 : wt R (bif mi then -x' else x') y' (bif mi then -t' else t') D.A = wt R x' y' t' D.A := by
    cases mi with
    | false => rfl
    | true => exact wt_mr g.mir (prm_ok hm) x' y' t'
  have w2 : ∀ r < n, wt R (r1 (r*(π/2)) (bif mi then -x' else x', y')) (r2 (r*(π/2)) (bif mi then -x' else x', y')) ((bif mi then -t' else t') + r*(π/2)) D.A = wt R x' y' t' D.A := by
    intro r hr'
    induction r with
    | zero => rw [← w1]; simp [r1, r2]
    | succ r ih =>
      have p := prm_ok (hr.resolve_left (by omega))
      rw [(q90 r _).1, (q90 r _).2, ← ih (by omega), show (bif mi then -t' else t') + ((r+1:ℕ):ℝ)*(π/2) = (bif mi then -t' else t') + r*(π/2) + π/2 by push_cast; ring]
      exact wt_rt p _ _ _
  rw [Good, wt_sh g, w2 r a]
  rcases b with b | ⟨b, i, c, hc, k', hb⟩
  · left; rwa [hA, h1] at b
  · right
    refine ⟨by rwa [hA, h2] at b, ?_⟩
    simp only [symR, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range, beq_iff_eq] at hs
    obtain ⟨s, s0, s1, s2⟩ := hs.1 mi (by cases mi <;> simp) r a
    obtain ⟨u, hu⟩ := all2_get (hs.2 s s0) i c hc
    obtain ⟨c', c1, c2⟩ := (Option.any_eq_true _ _).1 hu
    have s2 := Nat.eq_of_beq_eq_true s2
    rw [s1, s2] at c2
    have hb' : InB (bif mi then mB c else c) (bif mi then -x' else x') y' ((bif mi then -t' else t') + (bif mi then -k' else k' : ℤ)*per) := by
      cases mi with
      | false => exact hb
      | true => have := mB_ok hb; simp only [cond_true]; convert this using 1; push_cast; ring
    have := inS_ok hP c2 (rB_ok hb' r)
    refine ⟨u.1, c', c1, (bif mi then -k' else k' : ℤ) + u.2 - k, ?_⟩
    convert this using 1; push_cast; linear_combination (-(r:ℝ)/4)*hq
end Packing.J
