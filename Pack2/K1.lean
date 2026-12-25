import Pack2.Num
import PackAudit.Weights
import PackAudit.Quad
import PackAudit.Final
/-! 무게 증서 검산기와 그 건전성. 수는 모두 a+b√d (a, b 정수)이고 부동소수와 삼각함수를 쓰지 않는다.
회전은 반각 방향 (m,k) 로 적는다: cos = (m²-k²)/(m²+k²), sin = 2mk/(m²+k²).
호 하나에서는 (m,k) = P + u·Q (u ≥ 0) 이라 모든 조건이 u 의 다항식이고, 계수의 부호만 본다. -/
namespace Packing.K
open Packing.Cert (ile small_all quad)
variable {F : Fd}

def padd (F : Fd) : (List F.α) → (List F.α) → (List F.α)
  | [], q => q
  | a::p, [] => a::p
  | a::p, b::q => F.add a b :: padd F p q
def pneg (F : Fd) : (List F.α) → (List F.α)
  | [] => []
  | a::p => F.neg a :: pneg F p
def psm (F : Fd) (c : F.α) : (List F.α) → (List F.α)
  | [] => []
  | a::p => F.mul c a :: psm F c p
def pmul (F : Fd) : (List F.α) → (List F.α) → (List F.α)
  | [], _ => []
  | a::p, q => padd F (psm F a q) ((F.z 0) :: pmul F p q)
def psub (F : Fd) (p q : (List F.α)) : (List F.α) := padd F p (pneg F q)
def pnn (F : Fd) : (List F.α) → Bool
  | [] => true
  | a::p => F.nn a && pnn F p
/-- u = 0 에서 양수 -/
def pos0 (F : Fd) : (List F.α) → Bool
  | [] => false
  | a::_ => F.pos a
/-- u > 0 에서 양수(계수가 모두 0 이상일 때) -/
def posI (F : Fd) : (List F.α) → Bool
  | [] => false
  | a::p => F.pos a || posI F p

/-! 커널이 중간값을 되풀이해 셈하지 않도록 숫자로 굳히고 넘긴다. 뜻은 `k x` 그대로다. -/
def fP (F : Fd) : (List F.α) → ((List F.α) → Bool) → Bool
  | [], k => k []
  | a::p, k => F.f a fun a => fP F p fun p => k (a::p)
theorem fP_eq : ∀ (p : List F.α) k, fP F p k = k p
  | [], _ => rfl
  | a::p, k => by simp [fP, F.f_eq, fP_eq p]

structure Prob (F : Fd) where
  /-- 꼭짓점과 자리 좌표의 공통 분모 -/
  L : Nat
  /-- 조각 = 모든 (n₁,n₂,h) 에서 n·p ≤ h -/
  edges : List (F.α × F.α × F.α)
  verts : List (F.α × F.α)
  /-- 그릇의 벽 N·p ≤ H -/
  walls : List (F.α × F.α × F.α)
  /-- 참이면 그릇에서 열린 첫 사분면을 뺀다 -/
  ell : Bool
  /-- (좌표, 무게) -/
  sites : List ((F.α × F.α) × Nat)
  need : Nat

structure Arc (F : Fd) where
  C : (List F.α)
  S : (List F.α)
  R : (List F.α)
def mkArc (F : Fd) (P Q : F.α × F.α) : (Arc F) :=
  let m := [P.1, Q.1]; let k := [P.2, Q.2]
  let a := pmul F m m; let b := pmul F k k; let c := pmul F m k
  ⟨psub F a b, padd F c c, padd F a b⟩

inductive Ref
  | wall (a v : Nat)
  | inn (j e : Nat)
  | out (j e : Nat)
  | qx (v : Nat)
  | qy (v : Nat)
  | qe (e : Nat)
inductive Ins
  | w
  | f (a b c : Ref)
  | s (j : Nat)
  | q
  | n
structure Goal where
  ins : List Nat
  outs : List (Nat × Nat)
  /-- 0 없음, 1 모든 x ≤ 0, 2 모든 y ≤ 0, 3+e 변 e 가 구석을 가름 -/
  q : Nat
structure Con (F : Fd) where
  st : Bool
  a1 : (List F.α)
  a2 : (List F.α)
  b : (List F.α)

def rotP (F : Fd) (A : (Arc F)) (n1 n2 : F.α) : (List F.α) × (List F.α) :=
  (psub F (psm F n1 A.C) (psm F n2 A.S), padd F (psm F n1 A.S) (psm F n2 A.C))
def wallCon (p : (Prob F)) (A : (Arc F)) (N1 N2 H : F.α) (V : F.α × F.α) : (Con F) :=
  let r := rotP F A V.1 V.2
  ⟨true, [N1], [N2], psub F (psm F (F.mul (F.z p.L) H) A.R) (padd F (psm F N1 r.1) (psm F N2 r.2))⟩
/-- 자리 s 가 변 안쪽: -E·X ≤ R(hLR - E·s) -/
def edgeB (p : (Prob F)) (A : (Arc F)) (E : (List F.α) × (List F.α)) (h : F.α) (s : F.α × F.α) : (List F.α) :=
  pmul F A.R (psub F (psm F (F.mul (F.z p.L) h) A.R) (padd F (psm F s.1 E.1) (psm F s.2 E.2)))
def innCon (p : (Prob F)) (A : (Arc F)) (e : F.α × F.α × F.α) (s : F.α × F.α) : (Con F) :=
  let E := rotP F A e.1 e.2.1
  ⟨false, pneg F E.1, pneg F E.2, edgeB p A E e.2.2 s⟩
def outCon (st : Bool) (p : (Prob F)) (A : (Arc F)) (e : F.α × F.α × F.α) (s : F.α × F.α) : (Con F) :=
  let E := rotP F A e.1 e.2.1
  ⟨st, E.1, E.2, pneg F (edgeB p A E e.2.2 s)⟩
def memN (j : Nat) : List Nat → Bool
  | [] => false
  | a::l => Nat.beq j a || memN j l
def memO (j e : Nat) : List (Nat × Nat) → Bool
  | [] => false
  | a::l => (Nat.beq j a.1 && Nat.beq e a.2) || memO j e l
def con (p : (Prob F)) (A : (Arc F)) (g : Goal) : Ref → Option (Con F)
  | .wall a v => match p.walls[a]?, p.verts[v]? with
    | some N, some V => some (wallCon p A N.1 N.2.1 N.2.2 V)
    | _, _ => none
  | .inn j e => match memN j g.ins, p.edges[e]?, p.sites[j]? with
    | true, some E, some s => some (innCon p A E s.1)
    | _, _, _ => none
  | .out j e => match memO j e g.outs, p.edges[e]?, p.sites[j]? with
    | true, some E, some s => some (outCon true p A E s.1)
    | _, _, _ => none
  | .qx v => match Nat.beq g.q 1, p.verts[v]? with
    | true, some V => some (wallCon p A (F.z 1) (F.z 0) (F.z 0) V)
    | _, _ => none
  | .qy v => match Nat.beq g.q 2, p.verts[v]? with
    | true, some V => some (wallCon p A (F.z 0) (F.z 1) (F.z 0) V)
    | _, _ => none
  | .qe e => match Nat.beq g.q (3+e), p.edges[e]? with
    | true, some E => some (outCon true p A E ((F.z 0),(F.z 0)))
    | _, _ => none

def cross (F : Fd) (x y : (Con F)) : (List F.α) := psub F (pmul F x.a1 y.a2) (pmul F x.a2 y.a1)
def fC (x : (Con F)) (k : (Con F) → Bool) : Bool := fP F x.a1 fun a => fP F x.a2 fun b => fP F x.b fun c => k ⟨x.st, a, b, c⟩
theorem fC_eq (x : Con F) (k) : fC x k = k x := by simp [fC, fP_eq]
def contra0 (F : Fd) (x y z : (Con F)) (w1 w2 w3 D : (List F.α)) : Bool :=
  pnn F w1 && pnn F w2 && pnn F w3 && pnn F D &&
  (pos0 F D || (x.st && pos0 F w1) || (y.st && pos0 F w2) || (z.st && pos0 F w3)) &&
  (posI F D || (x.st && posI F w1) || (y.st && posI F w2) || (z.st && posI F w3))
def contra (F : Fd) (x y z : (Con F)) : Bool :=
  fC x fun x => fC y fun y => fC z fun z =>
  fP F (cross F y z) fun w1 => fP F (cross F z x) fun w2 => fP F (cross F x y) fun w3 =>
  fP F (pneg F (padd F (pmul F w1 x.b) (padd F (pmul F w2 y.b) (pmul F w3 z.b)))) fun D => contra0 F x y z w1 w2 w3 D
def wsum (p : (Prob F)) : List Nat → Nat
  | [] => 0
  | j::l => (match p.sites[j]? with | some s => s.2 | none => 0) + wsum p l
def outGoals (g : Goal) (j : Nat) : Nat → List Goal → List Goal
  | 0, r => r
  | e+1, r => outGoals g j e (⟨g.ins, (j,e)::g.outs, g.q⟩ :: r)
def qGoals (g : Goal) : Nat → List Goal → List Goal
  | 0, r => r
  | e+1, r => qGoals g e (⟨g.ins, g.outs, 3+e⟩ :: r)
def nullE (p : (Prob F)) (A : (Arc F)) (e : F.α × F.α × F.α) : Bool :=
  let E := rotP F A e.1 e.2.1
  pnn F (pneg F E.1) || pnn F (pneg F E.2)
def run (p : (Prob F)) (A : (Arc F)) : List Ins → List Goal → Bool
  | [], [] => true
  | [], _::_ => false
  | _::_, [] => false
  | i::l, g::r => match i with
    | .w => Nat.ble p.need (wsum p g.ins) && run p A l r
    | .f a b c => (match con p A g a, con p A g b, con p A g c with
        | some x, some y, some z => contra F x y z
        | _, _, _ => false) && run p A l r
    | .s j => Nat.ble (j+1) p.sites.length && !(memN j g.ins) &&
        run p A l (⟨j::g.ins, g.outs, g.q⟩ :: outGoals g j p.edges.length r)
    | .q => p.ell && Nat.beq g.q 0 &&
        run p A l (⟨g.ins, g.outs, 1⟩ :: ⟨g.ins, g.outs, 2⟩ :: qGoals g p.edges.length r)
    | .n => Nat.ble 3 g.q && (match p.edges[g.q-3]? with | some e => nullE p A e | none => false) && run p A l r

/-! ## 뜻 -/
open Real
noncomputable def ev (F : Fd) : (List F.α) → ℝ → ℝ
  | [], _ => 0
  | a::p, u => F.v a + u*ev F p u

theorem ev_add (F : Fd) (u) : ∀ p q, ev F (padd F p q) u = ev F p u + ev F q u
  | [], q => by simp [padd, ev]
  | a::p, [] => by simp [padd, ev]
  | a::p, b::q => by simp only [padd, ev, F.v_add, ev_add F u p q]; ring
theorem ev_neg (F : Fd) (u) : ∀ p, ev F (pneg F p) u = -ev F p u
  | [] => by simp [pneg, ev]
  | a::p => by simp only [pneg, ev, F.v_neg, ev_neg F u p]; ring
theorem ev_sm (F : Fd) (u c) : ∀ p, ev F (psm F c p) u = F.v c * ev F p u
  | [] => by simp [psm, ev]
  | a::p => by simp only [psm, ev, F.v_mul, ev_sm F u c p]; ring
theorem ev_mul (F : Fd) (u) : ∀ p q, ev F (pmul F p q) u = ev F p u * ev F q u
  | [], q => by simp [pmul, ev]
  | a::p, q => by simp only [pmul, ev, ev_add, ev_sm, ev_mul F u p q]; simp [F.v_z]; ring
theorem ev_sub (F : Fd) (u p q) : ev F (psub F p q) u = ev F p u - ev F q u := by rw [psub, ev_add, ev_neg]; ring
theorem pnn_ok {u} (hu : 0 ≤ u) : ∀ {p}, pnn F p = true → 0 ≤ ev F p u
  | [], _ => le_rfl
  | a::p, h => by
    simp only [pnn, Bool.and_eq_true] at h
    exact add_nonneg (F.nn_ok h.1) (mul_nonneg hu (pnn_ok hu h.2))
theorem pos0_ok : ∀ {p}, pos0 F p = true → 0 < ev F p 0
  | [], h => by cases h
  | a::p, h => by simpa [ev] using F.pos_ok h
theorem posI_ok {u} (hu : 0 < u) : ∀ {p}, pnn F p = true → posI F p = true → 0 < ev F p u
  | [], _, h => by cases h
  | a::p, hn, h => by
    simp only [pnn, Bool.and_eq_true] at hn
    simp only [posI, Bool.or_eq_true] at h
    rcases h with h | h
    · exact add_pos_of_pos_of_nonneg (F.pos_ok h) (mul_nonneg hu.le (pnn_ok hu.le hn.2))
    · exact add_pos_of_nonneg_of_pos (F.nn_ok hn.1) (mul_pos hu (posI_ok hu hn.2 h))

/-- 식 하나의 뜻 -/
def Con.holds (u x y : ℝ) (c : (Con F)) : Prop :=
  ev F c.a1 u*x + ev F c.a2 u*y ≤ ev F c.b u ∧ (c.st = true → ev F c.a1 u*x + ev F c.a2 u*y < ev F c.b u)

theorem contra_ok {u X Y} {x y z : Con F} (hu : 0 ≤ u) (h : contra F x y z = true)
    (hx : x.holds u X Y) (hy : y.holds u X Y) (hz : z.holds u X Y) : False := by
  simp only [contra, contra0, fC_eq, fP_eq, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨n1, n2⟩, n3⟩, nD⟩, s0⟩, sI⟩ := h
  have p1 := pnn_ok hu n1; have p2 := pnn_ok hu n2; have p3 := pnn_ok hu n3; have pD := pnn_ok hu nD
  set w1 := cross F y z with e1; set w2 := cross F z x with e2; set w3 := cross F x y with e3
  set D := pneg F (padd F (pmul F w1 x.b) (padd F (pmul F w2 y.b) (pmul F w3 z.b))) with eD
  have vD : ev F D u = -(ev F w1 u*ev F x.b u + (ev F w2 u*ev F y.b u + ev F w3 u*ev F z.b u)) := by
    rw [eD, ev_neg, ev_add, ev_add, ev_mul, ev_mul, ev_mul]
  have id0 : ev F w1 u*(ev F x.a1 u*X+ev F x.a2 u*Y) + (ev F w2 u*(ev F y.a1 u*X+ev F y.a2 u*Y) + ev F w3 u*(ev F z.a1 u*X+ev F z.a2 u*Y)) = 0 := by
    rw [e1, e2, e3]; simp only [cross, ev_sub, ev_mul]; ring
  have q1 := mul_le_mul_of_nonneg_left hx.1 p1
  have q2 := mul_le_mul_of_nonneg_left hy.1 p2
  have q3 := mul_le_mul_of_nonneg_left hz.1 p3
  have fin : (0 < ev F D u ∨ (x.st = true ∧ 0 < ev F w1 u) ∨ (y.st = true ∧ 0 < ev F w2 u) ∨ (z.st = true ∧ 0 < ev F w3 u)) → False := by
    rintro (h | ⟨s, h⟩ | ⟨s, h⟩ | ⟨s, h⟩)
    · linarith
    · have := mul_lt_mul_of_pos_left (hx.2 s) h; linarith
    · have := mul_lt_mul_of_pos_left (hy.2 s) h; linarith
    · have := mul_lt_mul_of_pos_left (hz.2 s) h; linarith
  apply fin
  rcases hu.eq_or_lt with h0 | h0
  · subst h0
    simp only [Bool.or_eq_true, Bool.and_eq_true] at s0
    rcases s0 with ((h | h) | h) | h
    · exact Or.inl (pos0_ok h)
    · exact Or.inr (Or.inl ⟨h.1, pos0_ok h.2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h.1, pos0_ok h.2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h.1, pos0_ok h.2⟩))
  · simp only [Bool.or_eq_true, Bool.and_eq_true] at sI
    rcases sI with ((h | h) | h) | h
    · exact Or.inl (posI_ok h0 nD h)
    · exact Or.inr (Or.inl ⟨h.1, posI_ok h0 n1 h.2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h.1, posI_ok h0 n2 h.2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h.1, posI_ok h0 n3 h.2⟩))
end Packing.K
