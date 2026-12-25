import Pack2.J12
/-! 수체의 원소를 q^k 로 나눈 수, 도형 자료의 확인, 그릇 옮기기. -/
namespace Packing.J
open Real Set
open Packing.K (Fd)

/-- F 의 원소를 q^k 로 나눈 수 -/
noncomputable abbrev Dn (F : Fd) (q : Nat) (hq : Nat.blt 0 q = true) : Fd :=
  have q0 : (0:ℝ) < q := by exact_mod_cast (Nat.blt_eq.mp hq)
  { α := F.α × Nat
    z := fun a => (F.z a, 0)
    add := fun x y => match Nat.beq x.2 y.2, Nat.ble x.2 y.2 with
      | true, _ => (F.add x.1 y.1, x.2)
      | false, true => (F.add (F.mul (F.z (Int.ofNat (Nat.pow q (Nat.sub y.2 x.2)))) x.1) y.1, y.2)
      | false, false => (F.add x.1 (F.mul (F.z (Int.ofNat (Nat.pow q (Nat.sub x.2 y.2)))) y.1), x.2)
    neg := fun x => (F.neg x.1, x.2)
    mul := fun x y => (F.mul x.1 y.1, Nat.add x.2 y.2)
    nn := fun x => F.nn x.1
    pos := fun x => F.pos x.1
    f := fun x k => F.f x.1 fun a => Cert.fN x.2 fun b => k (a, b)
    v := fun x => F.v x.1/(q:ℝ)^x.2
    v_z := fun a => by simp only [F.v_z, pow_zero, div_one]
    v_add := fun x y => by
      obtain ⟨x, j⟩ := x; obtain ⟨y, k⟩ := y
      have key : ∀ j k : ℕ, j ≤ k → (q:ℝ)^(k-j)*(q:ℝ)^j = (q:ℝ)^k := fun j k h => by rw [← pow_add, Nat.sub_add_cancel h]
      simp only
      cases h1 : Nat.beq j k <;> cases h2 : Nat.ble j k
      · have h2 : k ≤ j := by have := mt Nat.ble_eq.mpr (by rw [h2]; simp); omega
        have e : ((Int.ofNat (Nat.pow q (Nat.sub j k)) : Int):ℝ) = (q:ℝ)^(j-k) := by rw [ofN]; exact Nat.cast_pow q (j-k)
        simp only [F.v_add, F.v_mul, F.v_z, e]
        rw [div_add_div _ _ (by positivity) (by positivity), div_eq_div_iff (by positivity) (by positivity), ← key k j h2]; ring
      · have h2 : j ≤ k := Nat.le_of_ble_eq_true h2
        have e : ((Int.ofNat (Nat.pow q (Nat.sub k j)) : Int):ℝ) = (q:ℝ)^(k-j) := by rw [ofN]; exact Nat.cast_pow q (k-j)
        simp only [F.v_add, F.v_mul, F.v_z, e]
        rw [div_add_div _ _ (by positivity) (by positivity), div_eq_div_iff (by positivity) (by positivity), ← key j k h2]; ring
      · obtain rfl := Nat.eq_of_beq_eq_true h1; simp only [F.v_add, add_div]
      · obtain rfl := Nat.eq_of_beq_eq_true h1; simp only [F.v_add, add_div]
    v_neg := fun x => by simp only [F.v_neg, neg_div]
    v_mul := fun x y => by
      have : (q:ℝ)^(Nat.add x.2 y.2) = q^x.2*q^y.2 := pow_add _ _ _
      simp only [F.v_mul, this]; rw [div_mul_div_comm]
    nn_ok := fun h => div_nonneg (F.nn_ok h) (by positivity)
    pos_ok := fun h => div_pos (F.pos_ok h) (by positivity)
    f_eq := fun x k => by rw [F.f_eq, Cert.fN_eq] }
theorem v_Dn {F q hq} (x : F.α) (k : ℕ) : (Dn F q hq).v (x, k) = F.v x/(q:ℝ)^k := rfl

section
variable {F : Fd}
/-- 같은 수인가 -/
def eqF (F : Fd) (x y : F.α) : Bool := F.f (F.add x (F.neg y)) fun d => F.nn d && F.nn (F.neg d)
theorem eqF_ok {x y : F.α} (h : eqF F x y = true) : F.v x = F.v y := by
  simp only [eqF, F.f_eq, Bool.and_eq_true] at h
  have a := F.nn_ok h.1; have b := F.nn_ok h.2
  simp only [F.v_add, F.v_neg] at a b; linarith
def un (F : Fd) (a b : F.α) : F.α := F.add (F.mul a a) (F.mul b b)
/-- 도형 자료의 확인. (c, s) 는 회전 주기의 코사인과 사인 -/
def geoC (L : LD F) (c s : F.α) : Bool :=
  Nat.beq L.N.length L.m && F.pos L.h && (L.N.all fun e => eqF F (un F e.1 e.2) (F.z 1)) && (L.W.all fun w => eqF F (un F w.1 w.2.1) (F.z 1))
  && (L.N.all fun e => L.N.any fun e' => eqF F e'.1 (F.neg e.1) && eqF F e'.2 e.2)
  && (L.V.all fun v => L.N.all fun e => F.nn (F.add L.h (F.neg (F.add (F.mul e.1 v.1) (F.mul e.2 v.2)))))
  && (L.N.all fun e => L.N.any fun e' => eqF F e.1 (F.add (F.mul c e'.1) (F.neg (F.mul s e'.2))) && eqF F e.2 (F.add (F.mul s e'.1) (F.mul c e'.2)))
  && (L.N.all fun e => L.N.any fun e' => eqF F e.1 (F.add (F.mul c e'.1) (F.mul s e'.2)) && eqF F e.2 (F.add (F.neg (F.mul s e'.1)) (F.mul c e'.2)))
theorem geoC_ok {L : LD F} {c s : F.α} (h : geoC L c s = true) {per : ℝ} (p0 : 0 < per) (hc : cos per = F.v c) (hs : sin per = F.v s) : Geo L.R L.m per := by
  simp only [geoC, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  have mN : ∀ e ∈ L.R.N, ∃ e' ∈ L.N, e = v2 F e' := fun e he => by
    obtain ⟨e', a, b⟩ := List.mem_map.1 he; exact ⟨e', a, b.symm⟩
  refine ⟨by rw [LD.R, List.length_map]; exact Nat.eq_of_beq_eq_true h1, F.pos_ok h2, ?_, ?_, ?_, ?_, p0, ?_, ?_⟩
  · intro e he; obtain ⟨e, hf, rfl⟩ := mN e he
    have := eqF_ok (h3 e hf); simp only [un, F.v_add, F.v_mul, F.v_z] at this; simp only [v2]; push_cast at this; linarith
  · intro w hw; obtain ⟨w, hf, rfl⟩ := List.mem_map.1 hw
    have := eqF_ok (h4 w hf); simp only [un, F.v_add, F.v_mul, F.v_z] at this; simp only [v3]; push_cast at this; linarith
  · intro e he; obtain ⟨e, hf, rfl⟩ := mN e he
    obtain ⟨e', m', a, b⟩ := h5 e hf
    have a := eqF_ok a; have b := eqF_ok b; rw [F.v_neg] at a
    simp only [v2]; rw [← a, ← b]; exact List.mem_map.2 ⟨e', m', rfl⟩
  · intro v hv e he; obtain ⟨e, hf, rfl⟩ := mN e he; obtain ⟨v, hg, rfl⟩ := List.mem_map.1 hv
    have := F.nn_ok (h6 v hg e hf); simp only [F.v_add, F.v_neg, F.v_mul] at this; simp only [v2, LD.R]; linarith
  · intro e he; obtain ⟨e, hf, rfl⟩ := mN e he
    obtain ⟨e', m', a, b⟩ := h7 e hf
    have a := eqF_ok a; have b := eqF_ok b; simp only [F.v_add, F.v_neg, F.v_mul] at a b
    refine ⟨v2 F e', List.mem_map.2 ⟨e', m', rfl⟩, ?_⟩
    simp only [v2, r1, r2, hc, hs]; rw [a, b, sub_eq_add_neg]
  · intro e he; obtain ⟨e, hf, rfl⟩ := mN e he
    obtain ⟨e', m', a, b⟩ := h8 e hf
    have a := eqF_ok a; have b := eqF_ok b; simp only [F.v_add, F.v_neg, F.v_mul] at a b
    refine ⟨v2 F e', List.mem_map.2 ⟨e', m', rfl⟩, ?_⟩
    simp only [v2, r1, r2, cos_neg, sin_neg, hc, hs]; rw [a, b]; exact Prod.ext (by ring) (by ring)

/-- 어림한 상수의 확인 -/
def n1F (F : Fd) (x : F.α) (I : Int) : Bool := F.f (F.add (F.mul (F.z 72057594037927936) x) (F.neg (F.z I))) fun d => F.f (F.add (F.z 1) d) F.nn && F.f (F.add (F.z 1) (F.neg d)) F.nn
theorem n1F_ok {x I} (h : n1F F x I = true) : |F.v x*2^56 - (I:ℝ)| ≤ 1 := by
  simp only [n1F, F.f_eq, Bool.and_eq_true] at h
  have a := F.nn_ok h.1; have b := F.nn_ok h.2
  simp only [F.v_add, F.v_mul, F.v_neg, F.v_z] at a b; push_cast at a b
  rw [abs_le]; norm_num; constructor <;> linarith
def apF (F : Fd) (v : F.α × F.α) (V : Int × Int) : Bool := n1F F v.1 V.1 && n1F F v.2 V.2 && F.nn (F.add (F.z 4) (F.neg (un F v.1 v.2)))
theorem apF_ok {v V} (h : apF F v V = true) : Ap (v2 F v) V := by
  simp only [apF, Bool.and_eq_true] at h
  have := F.nn_ok h.2; simp only [un, F.v_add, F.v_mul, F.v_neg, F.v_z] at this; push_cast at this
  exact ⟨n1F_ok h.1.1, n1F_ok h.1.2, by simp only [v2]; linarith⟩
def all2 {α β : Type} (f : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a::l, b::m => f a b && all2 f l m
  | _, _ => false
theorem all2_ok {α β : Type} {f : α → β → Bool} {l : List α} {m : List β} (h : all2 f l m = true) : l.length = m.length ∧ ∀ (i : ℕ) b, m[i]? = some b → ∃ a, l[i]? = some a ∧ f a b = true := by
  induction l generalizing m with
  | nil => cases m with
    | nil => exact ⟨rfl, fun i b h => by simp at h⟩
    | cons b m => simp [all2] at h
  | cons a l ih => cases m with
    | nil => simp [all2] at h
    | cons b m =>
      simp only [all2, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := ih h.2
      refine ⟨by simp [h1], fun i c hc => ?_⟩
      cases i with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hc; subst hc; exact ⟨a, rfl, h.1⟩
      | succ i => simpa using h2 i c (by simpa using hc)
def envC (L : LD F) (E : Env) : Bool := all2 (apF F) L.N E.N && all2 (apF F) L.V E.V && all2 (fun w (W : Int × Int × Int) => apF F (w.1, w.2.1) (W.1, W.2.1) && n1F F w.2.2 W.2.2) L.W E.W
  && n1F F L.h E.H && F.nn (F.add (F.mul (F.z 19342813113834066795298816) (F.mul L.h L.h)) (F.neg (F.z E.H4)))
theorem envC_ok {L : LD F} {E : Env} (h : envC L E = true) : EnvOK E L.R ∧ E.N.length = L.R.N.length := by
  simp only [envC, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  obtain ⟨l1, h1⟩ := all2_ok h1; obtain ⟨_, h2⟩ := all2_ok h2; obtain ⟨_, h3⟩ := all2_ok h3
  refine ⟨⟨fun i a ha => ?_, fun i a ha => ?_, fun i a ha => ?_, n1F_ok h4, ?_⟩, by rw [LD.R, List.length_map, l1]⟩
  · obtain ⟨b, b1, b2⟩ := h1 i a ha; exact ⟨v2 F b, by simp only [LD.R, List.getElem?_map, b1, Option.map_some], apF_ok b2⟩
  · obtain ⟨b, b1, b2⟩ := h2 i a ha; exact ⟨v2 F b, mem_map2 (v2 F) b1, apF_ok b2⟩
  · obtain ⟨b, b1, b2⟩ := h3 i a ha; rw [Bool.and_eq_true] at b2; exact ⟨v3 F b, mem_map2 (v3 F) b1, apF_ok b2.1, n1F_ok b2.2⟩
  · have := F.nn_ok h5; simp only [F.v_add, F.v_mul, F.v_neg, F.v_z] at this; push_cast at this
    simp only [LD.R]; norm_num; linarith
end

/-- 그릇을 옮겨도 같다 -/
theorem fits_shift {n : ℕ} {K B B' : Set ℂ} (c : ℂ) (h : ∀ z ∈ B, z + c ∈ B') (H : Fits n K B) : Fits n K B' := by
  obtain ⟨f, f1, f2⟩ := H
  have im : ∀ i, ((f i).trans (IsometryEquiv.addRight c)) '' K = (IsometryEquiv.addRight c) '' (f i '' K) := fun i => by
    rw [← Set.image_comp]; rfl
  refine ⟨fun i => (f i).trans (IsometryEquiv.addRight c), fun i => ?_, fun i j ij => ?_⟩
  · rw [im]; rintro _ ⟨z, hz, rfl⟩; exact h z (f1 i hz)
  · have e : ∀ s : Set ℂ, interior ((IsometryEquiv.addRight c) '' s) = (IsometryEquiv.addRight c) '' interior s := fun s => ((IsometryEquiv.addRight c).toHomeomorph.image_interior s).symm
    rw [im, im, e, e]
    exact (Set.disjoint_image_iff (IsometryEquiv.addRight c).injective).2 (f2 i j ij)
end Packing.J
