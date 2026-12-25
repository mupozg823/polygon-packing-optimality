import PackAudit.Final
/-! 무게 증서 검산기와 그 건전성. 수는 모두 a+b√d (a, b 정수)이고 부동소수와 삼각함수를 쓰지 않는다.
회전은 반각 방향 (m,k) 로 적는다: cos = (m²-k²)/(m²+k²), sin = 2mk/(m²+k²).
호 하나에서는 (m,k) = P + u·Q (u ≥ 0) 이라 모든 조건이 u 의 다항식이고, 계수의 부호만 본다. -/
namespace Packing.Cert

abbrev Z2 := Int × Int
abbrev Po := List Z2

/-! ## 계산하는 쪽 -/
def ile (a b : Int) : Bool := match Int.sub b a with | .ofNat _ => true | .negSucc _ => false
def zadd (x y : Z2) : Z2 := (Int.add x.1 y.1, Int.add x.2 y.2)
def zneg (x : Z2) : Z2 := (Int.neg x.1, Int.neg x.2)
def zmul (d : Nat) (x y : Z2) : Z2 :=
  (Int.add (Int.mul x.1 y.1) (Int.mul (Int.ofNat d) (Int.mul x.2 y.2)), Int.add (Int.mul x.1 y.2) (Int.mul x.2 y.1))
theorem zadd_eq (x y) : zadd x y = (x.1+y.1, x.2+y.2) := rfl
theorem zneg_eq (x) : zneg x = (-x.1, -x.2) := rfl
theorem zmul_eq (d : Nat) (x y) : zmul d x y = (x.1*y.1 + d*(x.2*y.2), x.1*y.2 + x.2*y.1) := rfl
/-- a+b√d ≥ 0 -/
def znn (d : Nat) (x : Z2) : Bool :=
  match ile 0 x.1, ile 0 x.2 with
  | true, true => true
  | true, false => ile (d*(x.2*x.2)) (x.1*x.1)
  | false, true => ile (x.1*x.1) (d*(x.2*x.2))
  | false, false => false
/-- a+b√d > 0 -/
def zpos (d : Nat) (x : Z2) : Bool :=
  match ile 0 x.1, ile 0 x.2 with
  | true, true => ile 1 x.1 || (ile 1 x.2 && ile 1 d)
  | true, false => ile (d*(x.2*x.2)+1) (x.1*x.1)
  | false, true => ile (x.1*x.1+1) (d*(x.2*x.2))
  | false, false => false
def padd : Po → Po → Po
  | [], q => q
  | a::p, [] => a::p
  | a::p, b::q => zadd a b :: padd p q
def pneg : Po → Po
  | [] => []
  | a::p => zneg a :: pneg p
def psm (d : Nat) (c : Z2) : Po → Po
  | [] => []
  | a::p => zmul d c a :: psm d c p
def pmul (d : Nat) : Po → Po → Po
  | [], _ => []
  | a::p, q => padd (psm d a q) ((0,0) :: pmul d p q)
def psub (p q : Po) : Po := padd p (pneg q)
def pnn (d : Nat) : Po → Bool
  | [] => true
  | a::p => znn d a && pnn d p
/-- u = 0 에서 양수 -/
def pos0 (d : Nat) : Po → Bool
  | [] => false
  | a::_ => zpos d a
/-- u > 0 에서 양수(계수가 모두 0 이상일 때) -/
def posI (d : Nat) : Po → Bool
  | [] => false
  | a::p => zpos d a || posI d p

/-! 커널이 중간값을 되풀이해 셈하지 않도록 숫자로 굳히고 넘긴다. 뜻은 `k x` 그대로다. -/
def fN (n : Nat) (k : Nat → Bool) : Bool := match n with | 0 => k 0 | m+1 => k (m+1)
def fI (x : Int) (k : Int → Bool) : Bool := match x with
  | .ofNat n => fN n fun n => k (.ofNat n) | .negSucc n => fN n fun n => k (.negSucc n)
def fZ (x : Z2) (k : Z2 → Bool) : Bool := fI x.1 fun a => fI x.2 fun b => k (a,b)
def fP : Po → (Po → Bool) → Bool
  | [], k => k []
  | a::p, k => fZ a fun a => fP p fun p => k (a::p)
theorem fN_eq (n k) : fN n k = k n := by cases n <;> rfl
theorem fI_eq (x k) : fI x k = k x := by cases x <;> simp [fI, fN_eq]
theorem fZ_eq (x k) : fZ x k = k x := by simp [fZ, fI_eq]
theorem fP_eq : ∀ p k, fP p k = k p
  | [], _ => rfl
  | a::p, k => by simp [fP, fZ_eq, fP_eq p]

structure Prob where
  d : Nat
  /-- 꼭짓점과 자리 좌표의 공통 분모 -/
  L : Nat
  /-- 조각 = 모든 (n₁,n₂,h) 에서 n·p ≤ h -/
  edges : List (Z2 × Z2 × Z2)
  verts : List (Z2 × Z2)
  /-- 그릇의 벽 N·p ≤ H -/
  walls : List (Z2 × Z2 × Z2)
  /-- 참이면 그릇에서 열린 첫 사분면을 뺀다 -/
  ell : Bool
  /-- (좌표, 무게) -/
  sites : List ((Z2 × Z2) × Nat)
  need : Nat

structure Arc where
  C : Po
  S : Po
  R : Po
def mkArc (d : Nat) (P Q : Z2 × Z2) : Arc :=
  let m := [P.1, Q.1]; let k := [P.2, Q.2]
  let a := pmul d m m; let b := pmul d k k; let c := pmul d m k
  ⟨psub a b, padd c c, padd a b⟩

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
structure Con where
  st : Bool
  a1 : Po
  a2 : Po
  b : Po

def rotP (d : Nat) (A : Arc) (n1 n2 : Z2) : Po × Po :=
  (psub (psm d n1 A.C) (psm d n2 A.S), padd (psm d n1 A.S) (psm d n2 A.C))
def wallCon (p : Prob) (A : Arc) (N1 N2 H : Z2) (V : Z2 × Z2) : Con :=
  let r := rotP p.d A V.1 V.2
  ⟨true, [N1], [N2], psub (psm p.d (zmul p.d (p.L,0) H) A.R) (padd (psm p.d N1 r.1) (psm p.d N2 r.2))⟩
/-- 자리 s 가 변 안쪽: -E·X ≤ R(hLR - E·s) -/
def edgeB (p : Prob) (A : Arc) (E : Po × Po) (h : Z2) (s : Z2 × Z2) : Po :=
  pmul p.d A.R (psub (psm p.d (zmul p.d (p.L,0) h) A.R) (padd (psm p.d s.1 E.1) (psm p.d s.2 E.2)))
def innCon (p : Prob) (A : Arc) (e : Z2 × Z2 × Z2) (s : Z2 × Z2) : Con :=
  let E := rotP p.d A e.1 e.2.1
  ⟨false, pneg E.1, pneg E.2, edgeB p A E e.2.2 s⟩
def outCon (st : Bool) (p : Prob) (A : Arc) (e : Z2 × Z2 × Z2) (s : Z2 × Z2) : Con :=
  let E := rotP p.d A e.1 e.2.1
  ⟨st, E.1, E.2, pneg (edgeB p A E e.2.2 s)⟩
def memN (j : Nat) : List Nat → Bool
  | [] => false
  | a::l => Nat.beq j a || memN j l
def memO (j e : Nat) : List (Nat × Nat) → Bool
  | [] => false
  | a::l => (Nat.beq j a.1 && Nat.beq e a.2) || memO j e l
def con (p : Prob) (A : Arc) (g : Goal) : Ref → Option Con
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
    | true, some V => some (wallCon p A (1,0) (0,0) (0,0) V)
    | _, _ => none
  | .qy v => match Nat.beq g.q 2, p.verts[v]? with
    | true, some V => some (wallCon p A (0,0) (1,0) (0,0) V)
    | _, _ => none
  | .qe e => match Nat.beq g.q (3+e), p.edges[e]? with
    | true, some E => some (outCon true p A E ((0,0),(0,0)))
    | _, _ => none

def cross (d : Nat) (x y : Con) : Po := psub (pmul d x.a1 y.a2) (pmul d x.a2 y.a1)
def fC (x : Con) (k : Con → Bool) : Bool := fP x.a1 fun a => fP x.a2 fun b => fP x.b fun c => k ⟨x.st, a, b, c⟩
theorem fC_eq (x k) : fC x k = k x := by simp [fC, fP_eq]
def contra0 (d : Nat) (x y z : Con) (w1 w2 w3 D : Po) : Bool :=
  pnn d w1 && pnn d w2 && pnn d w3 && pnn d D &&
  (pos0 d D || (x.st && pos0 d w1) || (y.st && pos0 d w2) || (z.st && pos0 d w3)) &&
  (posI d D || (x.st && posI d w1) || (y.st && posI d w2) || (z.st && posI d w3))
def contra (d : Nat) (x y z : Con) : Bool :=
  fC x fun x => fC y fun y => fC z fun z =>
  fP (cross d y z) fun w1 => fP (cross d z x) fun w2 => fP (cross d x y) fun w3 =>
  fP (pneg (padd (pmul d w1 x.b) (padd (pmul d w2 y.b) (pmul d w3 z.b)))) fun D => contra0 d x y z w1 w2 w3 D
def wsum (p : Prob) : List Nat → Nat
  | [] => 0
  | j::l => (match p.sites[j]? with | some s => s.2 | none => 0) + wsum p l
def outGoals (g : Goal) (j : Nat) : Nat → List Goal → List Goal
  | 0, r => r
  | e+1, r => outGoals g j e (⟨g.ins, (j,e)::g.outs, g.q⟩ :: r)
def qGoals (g : Goal) : Nat → List Goal → List Goal
  | 0, r => r
  | e+1, r => qGoals g e (⟨g.ins, g.outs, 3+e⟩ :: r)
def nullE (p : Prob) (A : Arc) (e : Z2 × Z2 × Z2) : Bool :=
  let E := rotP p.d A e.1 e.2.1
  pnn p.d (pneg E.1) || pnn p.d (pneg E.2)
def run (p : Prob) (A : Arc) : List Ins → List Goal → Bool
  | [], [] => true
  | [], _::_ => false
  | _::_, [] => false
  | i::l, g::r => match i with
    | .w => Nat.ble p.need (wsum p g.ins) && run p A l r
    | .f a b c => (match con p A g a, con p A g b, con p A g c with
        | some x, some y, some z => contra p.d x y z
        | _, _, _ => false) && run p A l r
    | .s j => Nat.ble (j+1) p.sites.length && !(memN j g.ins) &&
        run p A l (⟨j::g.ins, g.outs, g.q⟩ :: outGoals g j p.edges.length r)
    | .q => p.ell && Nat.beq g.q 0 &&
        run p A l (⟨g.ins, g.outs, 1⟩ :: ⟨g.ins, g.outs, 2⟩ :: qGoals g p.edges.length r)
    | .n => Nat.ble 3 g.q && (match p.edges[g.q-3]? with | some e => nullE p A e | none => false) && run p A l r

/-! ## 뜻 -/
open Real
noncomputable def val (d : Nat) (x : Z2) : ℝ := x.1 + x.2*√d
noncomputable def ev (d : Nat) : Po → ℝ → ℝ
  | [], _ => 0
  | a::p, u => val d a + u*ev d p u

theorem ile_iff {a b : Int} : ile a b = true ↔ a ≤ b := by
  unfold ile; rw [show Int.sub b a = b - a from rfl]
  constructor
  · intro h; split at h
    · rename_i n e; have : (Int.ofNat n) = (n:Int) := rfl; omega
    · cases h
  · intro h; split
    · rfl
    · rename_i n e; have := Int.negSucc_lt_zero n; omega
theorem sqd (d : Nat) : √(d:ℝ)*√d = d := mul_self_sqrt (Nat.cast_nonneg d)
theorem val_add (d x y) : val d (zadd x y) = val d x + val d y := by simp [val, zadd_eq]; ring
theorem val_neg (d x) : val d (zneg x) = -val d x := by simp [val, zneg_eq]; ring
theorem val_mul (d x y) : val d (zmul d x y) = val d x * val d y := by
  simp only [val, zmul_eq]; push_cast; linear_combination (-(x.2:ℝ)*y.2)*sqd d
theorem val_int (d : Nat) (a : Int) : val d (a,0) = a := by simp [val]
theorem znn_ok {d x} (h : znn d x = true) : 0 ≤ val d x := by
  have hs := sqd d; have h0 : 0 ≤ √(d:ℝ) := sqrt_nonneg _
  unfold znn at h; unfold val
  split at h <;> rename_i h1 h2
  · have a := ile_iff.1 h1; have b := ile_iff.1 h2
    have a' : (0:ℝ) ≤ x.1 := by exact_mod_cast a
    have b' : (0:ℝ) ≤ x.2 := by exact_mod_cast b
    positivity
  · have a := ile_iff.1 h1; have c := ile_iff.1 h
    have a' : (0:ℝ) ≤ x.1 := by exact_mod_cast a
    have c' : (d:ℝ)*(x.2*x.2) ≤ x.1*x.1 := by exact_mod_cast c
    have : (x.2*√d)^2 ≤ (x.1:ℝ)^2 := by nlinarith
    linarith [(abs_le_of_sq_le_sq' this a').1]
  · have b := ile_iff.1 h2; have c := ile_iff.1 h
    have b' : (0:ℝ) ≤ x.2 := by exact_mod_cast b
    have c' : (x.1:ℝ)*x.1 ≤ d*(x.2*x.2) := by exact_mod_cast c
    have : (x.1:ℝ)^2 ≤ (x.2*√d)^2 := by nlinarith
    linarith [(abs_le_of_sq_le_sq' this (by positivity)).1]
  · cases h
theorem zpos_ok {d x} (h : zpos d x = true) : 0 < val d x := by
  have hs := sqd d; have h0 : 0 ≤ √(d:ℝ) := sqrt_nonneg _
  unfold zpos at h; unfold val
  split at h <;> rename_i h1 h2
  · have a := ile_iff.1 h1; have b := ile_iff.1 h2
    have a' : (0:ℝ) ≤ x.1 := by exact_mod_cast a
    have b' : (0:ℝ) ≤ x.2 := by exact_mod_cast b
    simp only [Bool.or_eq_true, Bool.and_eq_true, ile_iff] at h
    rcases h with h | ⟨h, k⟩
    · have : (1:ℝ) ≤ x.1 := by exact_mod_cast h
      have := mul_nonneg b' h0; linarith
    · have e : (1:ℝ) ≤ x.2 := by exact_mod_cast h
      have k' : (1:ℝ) ≤ d := by exact_mod_cast k
      have := mul_pos (by linarith : (0:ℝ) < x.2) (sqrt_pos.2 (by linarith : (0:ℝ) < d)); linarith
  · have a := ile_iff.1 h1; have c := ile_iff.1 h
    have a' : (0:ℝ) ≤ x.1 := by exact_mod_cast a
    have c' : (d:ℝ)*(x.2*x.2)+1 ≤ x.1*x.1 := by exact_mod_cast c
    have : (x.2*√d)^2 < (x.1:ℝ)^2 := by nlinarith
    linarith [(abs_lt_of_sq_lt_sq' this a').1]
  · have b := ile_iff.1 h2; have c := ile_iff.1 h
    have b' : (0:ℝ) ≤ x.2 := by exact_mod_cast b
    have c' : (x.1:ℝ)*x.1+1 ≤ d*(x.2*x.2) := by exact_mod_cast c
    have : (x.1:ℝ)^2 < (x.2*√d)^2 := by nlinarith
    linarith [(abs_lt_of_sq_lt_sq' this (by positivity)).1]
  · cases h

theorem ev_add (d u) : ∀ p q, ev d (padd p q) u = ev d p u + ev d q u
  | [], q => by simp [padd, ev]
  | a::p, [] => by simp [padd, ev]
  | a::p, b::q => by simp only [padd, ev, val_add, ev_add d u p q]; ring
theorem ev_neg (d u) : ∀ p, ev d (pneg p) u = -ev d p u
  | [] => by simp [pneg, ev]
  | a::p => by simp only [pneg, ev, val_neg, ev_neg d u p]; ring
theorem ev_sm (d u c) : ∀ p, ev d (psm d c p) u = val d c * ev d p u
  | [] => by simp [psm, ev]
  | a::p => by simp only [psm, ev, val_mul, ev_sm d u c p]; ring
theorem ev_mul (d u) : ∀ p q, ev d (pmul d p q) u = ev d p u * ev d q u
  | [], q => by simp [pmul, ev]
  | a::p, q => by simp only [pmul, ev, ev_add, ev_sm, ev_mul d u p q]; simp [val]; ring
theorem ev_sub (d u p q) : ev d (psub p q) u = ev d p u - ev d q u := by rw [psub, ev_add, ev_neg]; ring
theorem pnn_ok {d u} (hu : 0 ≤ u) : ∀ {p}, pnn d p = true → 0 ≤ ev d p u
  | [], _ => le_rfl
  | a::p, h => by
    simp only [pnn, Bool.and_eq_true] at h
    exact add_nonneg (znn_ok h.1) (mul_nonneg hu (pnn_ok hu h.2))
theorem pos0_ok {d} : ∀ {p}, pos0 d p = true → 0 < ev d p 0
  | [], h => by cases h
  | a::p, h => by simpa [ev] using zpos_ok h
theorem posI_ok {d u} (hu : 0 < u) : ∀ {p}, pnn d p = true → posI d p = true → 0 < ev d p u
  | [], _, h => by cases h
  | a::p, hn, h => by
    simp only [pnn, Bool.and_eq_true] at hn
    simp only [posI, Bool.or_eq_true] at h
    rcases h with h | h
    · exact add_pos_of_pos_of_nonneg (zpos_ok h) (mul_nonneg hu.le (pnn_ok hu.le hn.2))
    · exact add_pos_of_nonneg_of_pos (znn_ok hn.1) (mul_pos hu (posI_ok hu hn.2 h))

/-- 식 하나의 뜻 -/
def Con.holds (d : Nat) (u x y : ℝ) (c : Con) : Prop :=
  ev d c.a1 u*x + ev d c.a2 u*y ≤ ev d c.b u ∧ (c.st = true → ev d c.a1 u*x + ev d c.a2 u*y < ev d c.b u)

theorem contra_ok {d u X Y x y z} (hu : 0 ≤ u) (h : contra d x y z = true)
    (hx : x.holds d u X Y) (hy : y.holds d u X Y) (hz : z.holds d u X Y) : False := by
  simp only [contra, contra0, fC_eq, fP_eq, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨n1, n2⟩, n3⟩, nD⟩, s0⟩, sI⟩ := h
  have p1 := pnn_ok hu n1; have p2 := pnn_ok hu n2; have p3 := pnn_ok hu n3; have pD := pnn_ok hu nD
  set w1 := cross d y z with e1; set w2 := cross d z x with e2; set w3 := cross d x y with e3
  set D := pneg (padd (pmul d w1 x.b) (padd (pmul d w2 y.b) (pmul d w3 z.b))) with eD
  have vD : ev d D u = -(ev d w1 u*ev d x.b u + (ev d w2 u*ev d y.b u + ev d w3 u*ev d z.b u)) := by
    rw [eD, ev_neg, ev_add, ev_add, ev_mul, ev_mul, ev_mul]
  have id0 : ev d w1 u*(ev d x.a1 u*X+ev d x.a2 u*Y) + (ev d w2 u*(ev d y.a1 u*X+ev d y.a2 u*Y) + ev d w3 u*(ev d z.a1 u*X+ev d z.a2 u*Y)) = 0 := by
    rw [e1, e2, e3]; simp only [cross, ev_sub, ev_mul]; ring
  have q1 := mul_le_mul_of_nonneg_left hx.1 p1
  have q2 := mul_le_mul_of_nonneg_left hy.1 p2
  have q3 := mul_le_mul_of_nonneg_left hz.1 p3
  have fin : (0 < ev d D u ∨ (x.st = true ∧ 0 < ev d w1 u) ∨ (y.st = true ∧ 0 < ev d w2 u) ∨ (z.st = true ∧ 0 < ev d w3 u)) → False := by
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
end Packing.Cert
