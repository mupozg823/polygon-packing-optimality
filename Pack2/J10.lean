import Pack2.J9
/-! 마무리 틀의 검산기: 최적 배치 q* 를 품은 칸에서 정해진 변들이 가르면 모순. -/
namespace Packing.J
open Real
open Packing.K (Fd)
open Cert (ile ile_iff)

/-- 줄의 자료를 수체에서 -/
structure LD (F : Fd) where
  m : Nat
  N : List (F.α × F.α)
  V : List (F.α × F.α)
  W : List (A3 F)
  h : F.α
noncomputable def LD.R {F : Fd} (L : LD F) : EnvR := ⟨L.N.map (v2 F), L.V.map (v2 F), L.W.map (v3 F), F.v L.h⟩
inductive Rg
  | w (i v k : Nat)
  | p (a v : Nat)
structure FD (F : Fd) where
  D : Nat
  q : List (FQ F)
  B : List Bx
  es : List (Nat × List Nat)
  rs : List Rg
  ps : List (List Nat × List Nat × List Nat × List Nat × List Nat × List Nat)
  i0 : Nat
  v0 : Nat
  k0 : Nat
section
variable (F : Fd)
local infixl:65 " ⊞ " => F.add
local infixl:70 " ⊡ " => F.mul
local prefix:max "⊟" => F.neg
def nrF (x : F.α) (I : Int) : Bool := F.f (F.z 72057594037927936 ⊡ x ⊞ ⊟(F.z I)) fun d => F.f (F.z 131072 ⊞ d) F.nn && F.f (F.z 131072 ⊞ ⊟d) F.nn
theorem nrF_ok {x I} (h : nrF F x I = true) : |F.v x*2^56 - (I:ℝ)| ≤ 2^17 := by
  simp only [nrF, F.f_eq, Bool.and_eq_true] at h
  have a := F.nn_ok h.1; have b := F.nn_ok h.2
  simp only [F.v_add, F.v_mul, F.v_neg, F.v_z] at a b; push_cast at a b
  rw [abs_le]; norm_num; constructor <;> linarith
def bxF (D : Nat) (X : F.α) (a b : Int) : Bool :=
  F.f (F.z (Int.mul 1099511627776 (Int.ofNat D)) ⊡ X) fun Y => F.f (Y ⊞ F.z 1099511627776 ⊞ ⊟(F.z (Int.mul (Int.ofNat D) b))) F.nn && F.f (F.z (Int.mul (Int.ofNat D) a) ⊞ F.z 1099511627776 ⊞ ⊟Y) F.nn
theorem bxF_ok {D X a b} (D0 : 0 < D) (h : bxF F D X a b = true) {x : ℝ} (h1 : (a:ℝ) ≤ x*2^40) (h2 : x*2^40 ≤ b) : |x - F.v X| ≤ 1/D := by
  simp only [bxF, F.f_eq, Bool.and_eq_true] at h
  have p := F.nn_ok h.1; have q := F.nn_ok h.2
  simp only [F.v_add, F.v_mul, F.v_neg, F.v_z, mulE] at p q; push_cast [ofN] at p q
  have D0' : (0:ℝ) < D := by exact_mod_cast D0
  have g1 := mul_le_mul_of_nonneg_left h1 D0'.le; have g2 := mul_le_mul_of_nonneg_left h2 D0'.le
  norm_num at g1 g2 p q
  rw [abs_le, neg_le, le_div_iff₀ D0', le_div_iff₀ D0']; constructor <;> linarith
def posC (D : Nat) (q : FQ F) (b : Bx) : Bool :=
  (F.f (q.2.2.1 ⊡ q.2.2.1 ⊞ q.2.2.2.1 ⊡ q.2.2.2.1 ⊞ F.z (-1)) fun e => F.nn e && F.nn ⊟e) && ile (ab q.2.2.2.2) 3298534883328 && nrF F q.2.2.1 (cosI q.2.2.2.2) && nrF F q.2.2.2.1 (sinI q.2.2.2.2)
  && bxF F D q.1 b.x0 b.x1 && bxF F D q.2.1 b.y0 b.y1
  && ile (Int.mul (Int.ofNat (2*D)) b.t1) (Int.add (Int.mul (Int.ofNat D) (Int.add q.2.2.2.2 (-32))) 2199023255552)
  && ile (Int.add (Int.mul (Int.ofNat D) (Int.add q.2.2.2.2 32)) (-2199023255552)) (Int.mul (Int.ofNat (2*D)) b.t0)
theorem posC_ok {D q} {bb : Bx} (D0 : 0 < D) (h : posC F D q bb = true) : ∃ ts : ℝ, cos ts = F.v q.2.2.1 ∧ sin ts = F.v q.2.2.2.1 ∧ ∀ x y t, InB bb x y t → Sm D 1 (dz F q ts x y t) := by
  simp only [posC, F.f_eq, Bool.and_eq_true, ile_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  have a := F.nn_ok h1; have b := F.nn_ok h2
  simp only [F.v_add, F.v_mul, F.v_neg, F.v_z] at a b; push_cast at a b
  obtain ⟨ts, c1, c2, c3⟩ := tstar (by rw [ab_eq] at h3; exact h3) (c := F.v q.2.2.1) (s := F.v q.2.2.2.1) (by linarith) (nrF_ok F h4) (nrF_ok F h5)
  refine ⟨ts, c1, c2, fun x y t hb => ⟨bxF_ok F D0 h6 hb.x0 hb.x1, bxF_ok F D0 h7 hb.y0 hb.y1, ?_⟩⟩
  have D0' : (0:ℝ) < D := by exact_mod_cast D0
  have e8 : (2*(D:ℝ))*(bb.t1:ℝ) ≤ D*((q.2.2.2.2:ℝ) + -32) + 2199023255552 := by
    have := (Int.cast_le (R := ℝ)).2 h8; simp only [mulE, addE] at this; push_cast [ofN] at this; exact this
  have e9 : (D:ℝ)*((q.2.2.2.2:ℝ) + 32) + -2199023255552 ≤ (2*(D:ℝ))*(bb.t0:ℝ) := by
    have := (Int.cast_le (R := ℝ)).2 h9; simp only [mulE, addE] at this; push_cast [ofN] at this; exact this
  have g1 := mul_le_mul_of_nonneg_left hb.t0 D0'.le; have g2 := mul_le_mul_of_nonneg_left hb.t1 D0'.le
  have c3' := abs_le.1 c3
  have g3 := mul_le_mul_of_nonneg_left c3'.1 D0'.le; have g4 := mul_le_mul_of_nonneg_left c3'.2 D0'.le
  norm_num at g1 g2 g3 g4
  simp only [dz]
  rw [abs_le, neg_le, le_div_iff₀ D0', le_div_iff₀ D0']; constructor <;> linarith

variable {F} (L : LD F) (PL : List (Nat × Nat)) (d : FD F)
def rgF (r : Rg) (k : FRow F → Bool) : Bool := match r with
  | .w i v l => nth d.q i fun q => nth L.V v fun V => nth L.W l fun u => wallF F d.D i q V u k
  | .p a v => nth d.es a fun e => match e.2 with
    | [f] => nth PL e.1 fun ij => nth d.q ij.1 fun p => nth d.q ij.2 fun q => nth L.V v fun V => bif Nat.blt f L.m then nth L.N f fun N => pairF F d.D L.h ij.1 ij.2 p q N V k
        else nth L.N (f - L.m) fun N => pairF F d.D L.h ij.2 ij.1 q p N V k
    | _ => false
def rgs : List Rg → (List (FRow F) → Bool) → Bool
  | [], k => k []
  | r::rs, k => rgF L PL d r fun R => rgs rs fun Rs => k (R::Rs)
def posA (D : Nat) : List (FQ F) → List Bx → Bool
  | [], _ => true
  | _::_, [] => false
  | q::Q, b::B => posC F D q b && posA D Q B
def frC (n : Nat) : Bool := Nat.beq d.q.length n && Nat.blt 0 d.D && posA d.D d.q d.B
  && (nth d.q d.i0 fun q => nth L.V d.v0 fun V => nth L.W d.k0 fun u => wallF F d.D 0 q V u fun _ => true)
  && rgs L PL d d.rs fun Rs => allC F d.D Rs (List.replicate n (F.z 0, F.z 0, F.z 0)) 0 d.ps

theorem posA_ok {D Q B} (h : posA D Q B = true) : ∀ (i : ℕ) (q : FQ F), Q[i]? = some q → ∃ b, B[i]? = some b ∧ posC F D q b = true := by
  induction Q generalizing B with
  | nil => intro i q h; simp at h
  | cons a Q ih =>
    cases B with
    | nil => simp [posA] at h
    | cons b B =>
      simp only [posA, Bool.and_eq_true] at h
      intro i q hq
      cases i with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hq; subst hq; exact ⟨b, rfl, h.1⟩
      | succ i => simpa using ih h.2 i q (by simpa using hq)
theorem evS_zero (n : ℕ) (z s) : evS F (List.replicate n (F.z 0, F.z 0, F.z 0)) z s = 0 := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ]; simp only [evS, ih, dF, F.v_z]; simp
theorem mem_map2 {α β : Type} (f : α → β) {l : List α} {i : ℕ} {a : α} (h : l[i]? = some a) : f a ∈ l.map f := List.mem_map_of_mem (List.mem_of_getElem? h)

theorem frame_ok {n : ℕ} (h : frC L PL d n = true) {x y t} (hF : Fx L.R n x y t) : FrOK L.R L.m n x y t PL (d.B, d.es) := fun hB hS => by
  simp only [frC, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨h1, D0⟩, h2⟩, h3⟩, h4⟩ := h
  have h1 := Nat.eq_of_beq_eq_true h1
  have pos : ∀ i : ℕ, ∃ ts : ℝ, ∀ q, d.q[i]? = some q → cos ts = F.v q.2.2.1 ∧ sin ts = F.v q.2.2.2.1 ∧ Sm d.D 1 (dz F q ts (x i) (y i) (t i)) := fun i => by
    by_cases hq : ∃ q, d.q[i]? = some q
    · obtain ⟨q, hq⟩ := hq
      obtain ⟨b, b1, b2⟩ := posA_ok h2 i q hq
      obtain ⟨ts, c1, c2, c3⟩ := posC_ok F D0 b2
      exact ⟨ts, fun q' hq' => by rw [hq] at hq'; obtain rfl := Option.some.inj hq'; exact ⟨c1, c2, c3 _ _ _ (hB i b b1).2⟩⟩
    · exact ⟨0, fun q hq' => absurd ⟨q, hq'⟩ hq⟩
  choose ts hts using pos
  let z : ℕ → ℝ × ℝ × ℝ := fun i => match d.q[i]? with | some q => dz F q (ts i) (x i) (y i) (t i) | none => (0, 0, 0)
  have hz : ∀ i q, d.q[i]? = some q → z i = dz F q (ts i) (x i) (y i) (t i) := fun i q hq => by simp only [z, hq]
  have lt : ∀ (i : ℕ) q, d.q[i]? = some q → i < n := fun i q hq => by rw [← h1]; exact (List.getElem?_eq_some_iff.1 hq).1
  have ge : ∀ i < n, ∃ q, d.q[i]? = some q := fun i hi => ⟨d.q[i]'(by rw [h1]; exact hi), List.getElem?_eq_getElem _⟩
  have one : ∀ r k, rgF L PL d r k = true → ∃ R, k R = true ∧ ROK F n d.D z R := fun r k h => by
    cases r with
    | w i v l =>
      obtain ⟨q, q1, h⟩ := nth_ok h
      obtain ⟨V, v1, h⟩ := nth_ok h
      obtain ⟨u, u1, h⟩ := nth_ok h
      obtain ⟨c1, c2, _⟩ := hts i q q1
      exact wallF_ok F D0 (lt i q q1) (hz i q q1) c1 c2 (hF.wall i (lt i q q1) _ (mem_map2 (v3 F) u1) _ (mem_map2 (v2 F) v1)).le h
    | p a v =>
      obtain ⟨⟨qi, es⟩, e1, h⟩ := nth_ok h
      simp only at h
      match es, e1, h with
      | [f], e1, h =>
        obtain ⟨⟨i, j⟩, i1, h⟩ := nth_ok h
        obtain ⟨p, p1, h⟩ := nth_ok h
        obtain ⟨q, q1, h⟩ := nth_ok h
        obtain ⟨V, v1, h⟩ := nth_ok h
        simp only at p1 q1 h
        obtain ⟨ij, g1, e, g2, g3⟩ := hS qi [f] (List.mem_of_getElem? e1)
        rw [i1] at g1; obtain rfl := Option.some.inj g1
        obtain rfl := List.mem_singleton.1 g2
        obtain ⟨c1, c2, _⟩ := hts i p p1
        obtain ⟨c3, c4, _⟩ := hts j q q1
        rw [SepE] at g3
        by_cases em : e < L.m
        · rw [if_pos em] at g3
          rw [show Nat.blt e L.m = true from by rw [Nat.blt_eq]; exact em, cond_true] at h
          obtain ⟨N, n1, h⟩ := nth_ok h
          obtain ⟨N', n4, n5⟩ := g3
          have : N' = v2 F N := by simp only [LD.R, List.getElem?_map, n1, Option.map_some] at n4; exact (Option.some.inj n4).symm
          subst this
          exact pairF_ok F D0 (lt i p p1) (lt j q q1) (hz i p p1) (hz j q q1) c1 c2 c3 c4 (n5 _ (mem_map2 (v2 F) v1)) h
        · rw [if_neg em] at g3
          rw [show Nat.blt e L.m = false from by rw [← Bool.not_eq_true, Nat.blt_eq]; exact em, cond_false] at h
          obtain ⟨N, n1, h⟩ := nth_ok h
          obtain ⟨N', n4, n5⟩ := g3
          have : N' = v2 F N := by simp only [LD.R, List.getElem?_map, n1, Option.map_some] at n4; exact (Option.some.inj n4).symm
          subst this
          exact pairF_ok F D0 (lt j q q1) (lt i p p1) (hz j q q1) (hz i p p1) c3 c4 c1 c2 (n5 _ (mem_map2 (v2 F) v1)) h
  have all : ∀ rs k, rgs L PL d rs k = true → ∃ Rs, k Rs = true ∧ ∀ R ∈ Rs, ROK F n d.D z R := fun rs => by
    induction rs with
    | nil => exact fun k h => ⟨[], h, by simp⟩
    | cons r rs ih =>
      intro k h
      obtain ⟨R, h, r1⟩ := one _ _ h
      obtain ⟨Rs, h, r2⟩ := ih _ h
      exact ⟨_, h, fun M hM => by rcases List.mem_cons.1 hM with rfl | hM; exacts [r1, r2 _ hM]⟩
  obtain ⟨Rs, h4, hR⟩ := all _ _ h4
  have zero := allC_zero F D0 hR (List.length_replicate ..) (evS_zero n z) h4 (fun i hi => by obtain ⟨q, hq⟩ := ge i hi; rw [hz i q hq]; exact (hts i q hq).2.2)
  -- 남은 것은 q* 하나: 벽에 닿는다
  obtain ⟨q, q1, h⟩ := nth_ok h3
  obtain ⟨V, v1, h⟩ := nth_ok h
  obtain ⟨u, u1, h⟩ := nth_ok h
  obtain ⟨c1, c2, _⟩ := hts _ q q1
  have w := hF.wall _ (lt _ q q1) _ (mem_map2 (v3 F) u1) _ (mem_map2 (v2 F) v1)
  have zz := zero _ (lt _ q q1)
  rw [hz _ q q1] at zz
  simp only [dz, Prod.mk.injEq] at zz
  obtain ⟨z1, z2, z3⟩ := zz
  rw [sub_eq_zero.1 z1, sub_eq_zero.1 z2, sub_eq_zero.1 z3] at w
  simp only [wallF, F.f_eq, Bool.and_eq_true] at h
  have g := F.nn_ok h.1
  simp only [r1, r2, v2, v3, c1, c2] at w
  simp only [F.v_add, F.v_mul, F.v_neg] at g
  linarith
end
end Packing.J
