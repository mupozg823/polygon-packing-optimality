import Pack2.J6
/-! 가둠 나무의 검산기(이어서): 줄 부르기, 좁히기, 나무. -/
namespace Packing.J
open Real
open Cert (fI fI_eq ile ile_iff)

local infixl:65 " ∔ " => Int.add
local infixl:70 " ⋆ " => Int.mul
local prefix:max "∸" => Int.neg

/-- 어림한 상수: 변 수, 변의 법선, 꼭짓점, 벽, 안쪽 반지름, 4h² -/
structure Env where
  m : Nat
  N : List (Int × Int)
  V : List (Int × Int)
  W : List (Int × Int × Int)
  H : Int
  H4 : Int
structure EnvR where
  N : List (ℝ × ℝ)
  V : List (ℝ × ℝ)
  W : List (ℝ × ℝ × ℝ)
  h : ℝ
structure EnvOK (E : Env) (R : EnvR) : Prop where
  hN : ∀ (i : ℕ) (a : Int × Int), E.N[i]? = some a → ∃ b, R.N[i]? = some b ∧ Ap b a
  hV : ∀ (i : ℕ) (a : Int × Int), E.V[i]? = some a → ∃ b ∈ R.V, Ap b a
  hW : ∀ (i : ℕ) (a : Int × Int × Int), E.W[i]? = some a → ∃ b ∈ R.W, Ap (b.1, b.2.1) (a.1, a.2.1) ∧ |b.2.2*2^56 - (a.2.2:ℝ)| ≤ 1
  hH : |R.h*2^56 - (E.H:ℝ)| ≤ 1
  hH4 : (E.H4:ℝ) ≤ 4*R.h^2*2^82

/-- 자세의 모음이 지키는 것 -/
structure Fx (R : EnvR) (n : ℕ) (x y t : ℕ → ℝ) : Prop where
  wall : ∀ i < n, ∀ w ∈ R.W, ∀ v ∈ R.V, w.1*(x i + r1 (t i) v) + w.2.1*(y i + r2 (t i) v) < w.2.2
  cw : ∀ i < n, ∀ w ∈ R.W, w.1*x i + w.2.1*y i ≤ w.2.2 - R.h
  circ : ∀ i < n, ∀ j < n, i ≠ j → 4*R.h^2 ≤ (x j - x i)^2 + (y j - y i)^2
/-- 조각 i 의 변 e 가 조각 j 의 꼭짓점을 모두 바깥에 둔다 -/
def BeyV (R : EnvR) (x y t : ℕ → ℝ) (e i j : ℕ) : Prop :=
  ∃ N, R.N[e]? = some N ∧ ∀ v ∈ R.V, R.h ≤ r1 (t i) N*(x j - x i + r1 (t j) v) + r2 (t i) N*(y j - y i + r2 (t j) v)
def SepE (R : EnvR) (m : ℕ) (x y t : ℕ → ℝ) (e i j : ℕ) : Prop := if e < m then BeyV R x y t e i j else BeyV R x y t (e-m) j i

inductive Rf
  | w (i v k : Nat)
  | cw (i k : Nat)
  | c (i j : Nat)
  | p (q v : Nat)

abbrev Sd := List (Nat × Nat × List Nat)
/-- 목록의 뼈대를 굳힌다(커널이 같은 셈을 되풀이하지 않게) -/
def fT : List T3 → (List T3 → Bool) → Bool
  | [], k => k []
  | a::l, k => fT l fun l => k (a::l)
theorem fT_eq (l k) : fT l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => simp only [fT, ih]
def f3 (a b c : Int) (k : T3 → Bool) : Bool := fI a fun a => fI b fun b => fI c fun c => k (a, b, c)
theorem f3_eq (a b c k) : f3 a b c k = k (a, b, c) := by simp only [f3, fI_eq]

def rowOf (E : Env) (P : List PC) (S : Sd) (r : Rf) (k : Rw → Bool) : Bool := match r with
  | .w i v l => nth P i fun p => nth E.V v fun V => nth E.W l fun u => fP (ro1 p V) (ro2 p V) fun w1 w2 => wallR p u w1 w2 fun a b c C =>
      f3 a b c fun A => fI C fun C => fT (put1 i A) fun L => k (L, C)
  | .cw i l => nth P i fun p => nth E.W l fun u => cwR p u E.H fun a b C => f3 a b 0 fun A => fI C fun C => fT (put1 i A) fun L => k (L, C)
  | .c i j => nth P i fun p => nth P j fun q => Nat.blt i j && circR p q E.H4 fun a b C => f3 (∸a) (∸b) 0 fun A => f3 a b 0 fun B => fI C fun C => fT (put2 i j A B) fun L => k (L, C)
  | .p q v => nth S q fun s => match s.2.2 with
    | [e] => Nat.blt s.1 s.2.1 && nth P s.1 fun p => nth P s.2.1 fun q => nth E.V v fun V => bif Nat.blt e E.m then
          nth E.N e fun N => fP (ro1 p N) (ro2 p N) fun n1 n2 => fP (ro1 q V) (ro2 q V) fun w1 w2 => pairR p q E.H n1 n2 w1 w2 fun a b c d C =>
            f3 (∸a) (∸b) c fun A => f3 a b d fun B => fI C fun C => fT (put2 s.1 s.2.1 A B) fun L => k (L, C)
        else nth E.N (e - E.m) fun N => fP (ro1 q N) (ro2 q N) fun n1 n2 => fP (ro1 p V) (ro2 p V) fun w1 w2 => pairR q p E.H n1 n2 w1 w2 fun a b c d C =>
            f3 (∸a) (∸b) c fun A => f3 a b d fun B => fI C fun C => fT (put2 s.1 s.2.1 B A) fun L => k (L, C)
    | _ => false

/-- PC 목록이 맞다 -/
def Pcs (n : ℕ) (P : List PC) (x y t : ℕ → ℝ) (Z : ℕ → ℝ × ℝ × ℝ) : Prop := ∀ i p, P[i]? = some p → i < n ∧ PCok p ∧ In p (x i) (y i) (t i) ∧ Z i = dv p (x i) (y i) (t i)
def SOK (R : EnvR) (m : ℕ) (x y t : ℕ → ℝ) (S : Sd) : Prop := ∀ (q : ℕ) (s : Nat × Nat × List Nat), S[q]? = some s → ∃ e ∈ s.2.2, SepE R m x y t e s.1 s.2.1

theorem rowOf_ok {E R} (hE : EnvOK E R) {n x y t} (hF : Fx R n x y t) {P Z} (hP : Pcs n P x y t Z) {S} (hS : SOK R E.m x y t S) {r k} (h : rowOf E P S r k = true) :
    ∃ L, k L = true ∧ 0 ≤ ev L.1 Z 0 + (L.2:ℝ) := by
  cases r with
  | w i v l =>
    obtain ⟨p, p1, h⟩ := nth_ok h
    obtain ⟨V, v1, h⟩ := nth_ok h
    obtain ⟨u, u1, h⟩ := nth_ok h
    obtain ⟨p2, p3, p4, p5⟩ := hP _ _ p1
    obtain ⟨V', v2, v3⟩ := hE.hV _ _ v1
    obtain ⟨u', u2, u3, u4⟩ := hE.hW _ _ u1
    simp only [fP, fI_eq] at h
    obtain ⟨a, b, c, d, h, g⟩ := wallR_ok p3 p4 u3 u4 v3 (hF.wall i p2 _ u2 _ v2).le h
    rw [f3_eq, fT_eq] at h
    refine ⟨_, h, ?_⟩
    rw [ev_put1, zero_add, p5]; simp only [d3, dv]; linarith
  | cw i l =>
    obtain ⟨p, p1, h⟩ := nth_ok h
    obtain ⟨u, u1, h⟩ := nth_ok h
    obtain ⟨p2, p3, p4, p5⟩ := hP _ _ p1
    obtain ⟨u', u2, u3, u4⟩ := hE.hW _ _ u1
    obtain ⟨a, b, d, h, g⟩ := cwR_ok p3 p4 u3 u4 hE.hH (hF.cw i p2 _ u2) h
    rw [f3_eq, fI_eq, fT_eq] at h
    refine ⟨_, h, ?_⟩
    rw [ev_put1, zero_add, p5]; simp only [d3, dv, Int.cast_zero]; linarith
  | c i j =>
    obtain ⟨p, p1, h⟩ := nth_ok h
    obtain ⟨q, q1, h⟩ := nth_ok h
    obtain ⟨p2, p3, p4, p5⟩ := hP _ _ p1
    obtain ⟨q2, q3, q4, q5⟩ := hP _ _ q1
    rw [Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨ij, h⟩ := h
    obtain ⟨a, b, d, h, g⟩ := circR_ok p4 q4 hE.hH4 (hF.circ i p2 j q2 ij.ne) h
    rw [f3_eq, f3_eq, fI_eq, fT_eq] at h
    refine ⟨_, h, ?_⟩
    rw [ev_put2 ij, zero_add, zero_add, p5, q5]; simp only [d3, dv, negE, Int.cast_zero, Int.cast_neg]; linarith
  | p q v =>
    obtain ⟨⟨i, j, es⟩, s1, h⟩ := nth_ok h
    obtain ⟨e, e1, e2⟩ := hS _ _ s1
    simp only at h e1 e2
    match es, h, e1 with
    | [f], h, e1 =>
      obtain rfl := List.mem_singleton.1 e1
      simp only [Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨ij, h⟩ := h
      obtain ⟨p, p1, h⟩ := nth_ok h
      obtain ⟨q, q1, h⟩ := nth_ok h
      obtain ⟨V, v1, h⟩ := nth_ok h
      obtain ⟨p2, p3, p4, p5⟩ := hP _ _ p1
      obtain ⟨q2, q3, q4, q5⟩ := hP _ _ q1
      obtain ⟨V', v2, v3⟩ := hE.hV _ _ v1
      rw [SepE] at e2
      by_cases em : e < E.m
      · rw [if_pos em] at e2
        rw [show Nat.blt e E.m = true from by rw [Nat.blt_eq]; exact em, cond_true] at h
        obtain ⟨N, n1, h⟩ := nth_ok h
        obtain ⟨N', n2, n3⟩ := hE.hN _ _ n1
        obtain ⟨N'', n4, n5⟩ := e2
        obtain rfl : N' = N'' := by rw [n2] at n4; exact Option.some.inj n4
        simp only [fP, fI_eq] at h
        obtain ⟨a, b, c, d, C, h, g⟩ := pairR_ok p3 q3 p4 q4 n3 v3 hE.hH (n5 _ v2) h
        rw [f3_eq, f3_eq, fT_eq] at h
        refine ⟨_, h, ?_⟩
        rw [ev_put2 ij, zero_add, zero_add, p5, q5]; simp only [d3, dv, negE, Int.cast_neg]; linarith
      · rw [if_neg em] at e2
        rw [show Nat.blt e E.m = false from by rw [← Bool.not_eq_true, Nat.blt_eq]; exact em, cond_false] at h
        obtain ⟨N, n1, h⟩ := nth_ok h
        obtain ⟨N', n2, n3⟩ := hE.hN _ _ n1
        obtain ⟨N'', n4, n5⟩ := e2
        obtain rfl : N' = N'' := by rw [n2] at n4; exact Option.some.inj n4
        simp only [fP, fI_eq] at h
        obtain ⟨a, b, c, d, C, h, g⟩ := pairR_ok q3 p3 q4 p4 n3 v3 hE.hH (n5 _ v2) h
        rw [f3_eq, f3_eq, fT_eq] at h
        refine ⟨_, h, ?_⟩
        rw [ev_put2 ij, zero_add, zero_add, p5, q5]; simp only [d3, dv, negE, Int.cast_neg]; linarith

/-! ### 좁히기 -/
def rowsOf (E : Env) (P : List PC) (S : Sd) : List Rf → (List Rw → Bool) → Bool
  | [], k => k []
  | r::rs, k => rowOf E P S r fun L => rowsOf E P S rs fun Ls => k (L::Ls)
theorem rowsOf_ok {E R} (hE : EnvOK E R) {n x y t} (hF : Fx R n x y t) {P Z} (hP : Pcs n P x y t Z) {S} (hS : SOK R E.m x y t S) {rs k} (h : rowsOf E P S rs k = true) :
    ∃ Ls, k Ls = true ∧ ∀ L ∈ Ls, 0 ≤ ev L.1 Z 0 + (L.2:ℝ) := by
  induction rs generalizing k with
  | nil => exact ⟨[], h, by simp⟩
  | cons r rs ih =>
    obtain ⟨L, h1, h2⟩ := rowOf_ok hE hF hP hS h
    obtain ⟨Ls, h3, h4⟩ := ih h1
    exact ⟨_, h3, fun M hM => by rcases List.mem_cons.1 hM with rfl | hM; exacts [h2, h4 _ hM]⟩

/-- 좌표 고르기: 0 x 아래, 1 x 위, 2 y 아래, 3 y 위, 4 t 아래, 5 t 위 -/
def sel (c : Nat) (A : T3) (p : PC) (k : Int → Int → Int → Bool) : Bool := match c with
  | 0 => k A.1 (∸p.x) p.rx
  | 1 => k (∸A.1) p.x p.rx
  | 2 => k A.2.1 (∸p.y) p.ry
  | 3 => k (∸A.2.1) p.y p.ry
  | 4 => k A.2.2 (∸p.t) p.rt
  | 5 => k (∸A.2.2) p.t p.rt
  | _ => false
def setB (b : Bx) (c : Nat) (v : Int) : Bx := match c with
  | 0 => { b with x0 := ∸v }
  | 1 => { b with x1 := v }
  | 2 => { b with y0 := ∸v }
  | 3 => { b with y1 := v }
  | 4 => { b with t0 := ∸v }
  | _ => { b with t1 := v }
def updB : List Bx → Nat → Nat → Int → List Bx
  | [], _, _, _ => []
  | b::B, 0, c, v => setB b c v::B
  | b::B, i+1, c, v => b::updB B i c v
def cutV (c : Nat) (A : T3) (p : PC) (G : Int) (k : Int → Bool) : Bool :=
  sel c A p fun s o r => fI s fun s => ng (∸s) && fI (Int.ediv (o ∔ Int.ediv (G ∔ ∸(s ⋆ r)) s) 2 ∔ 1) k

theorem cutv {s G o r : Int} {u : ℝ} (hs : 0 < s) (h : (s:ℝ)*u ≤ G - s*r) : (o:ℝ) + u ≤ 2*((Int.ediv (o ∔ Int.ediv (G ∔ ∸(s ⋆ r)) s) 2 ∔ 1 : Int):ℝ) := by
  simp only [addE, mulE, negE]
  have h1 : G + -(s*r) < (Int.ediv (G + -(s*r)) s + 1)*s := Int.lt_ediv_add_one_mul_self _ hs
  have h2 : o + Int.ediv (G + -(s*r)) s < (Int.ediv (o + Int.ediv (G + -(s*r)) s) 2 + 1)*2 := Int.lt_ediv_add_one_mul_self _ two_pos
  generalize Int.ediv (G + -(s*r)) s = q at *
  generalize Int.ediv (o + q) 2 = v at *
  have h1' : (G:ℝ) + -(s*r) < (q+1)*s := by exact_mod_cast h1
  have h2' : (o:ℝ) + q + 1 ≤ (v+1)*2 := by exact_mod_cast h2
  have s0 : (0:ℝ) < s := by exact_mod_cast hs
  have : u < q + 1 := by
    by_contra hc; push Not at hc
    have := mul_le_mul_of_nonneg_left hc s0.le; linarith
  push_cast; linarith

theorem cutV_ok {c A p} {G : Int} {k} {b : Bx} {x y t : ℝ} (hi : In p x y t) (hb : InB b x y t)
    (hG : 0 ≤ (G:ℝ) - (|(A.1:ℝ)| *p.rx + |(A.2.1:ℝ)| *p.ry + |(A.2.2:ℝ)| *p.rt) + d3 A (dv p x y t)) (h : cutV c A p G k = true) :
    ∃ v, k v = true ∧ InB (setB b c v) x y t := by
  have e1 := mul_abs_le (a := (A.1:ℝ)) hi.hx; have e2 := mul_abs_le (a := (A.2.1:ℝ)) hi.hy; have e3 := mul_abs_le (a := (A.2.2:ℝ)) hi.ht
  simp only [d3, dv] at hG
  have ps : ∀ {s : Int}, ng (∸s) = true → 0 < s := fun h => by have := ng_ok h; rw [negE] at this; omega
  have ab1 : ∀ {s : Int}, ng (∸s) = true → |(s:ℝ)| = s := fun h => abs_of_pos (by exact_mod_cast ps h)
  have ab2 : ∀ {s : Int}, ng (∸∸s) = true → |(s:ℝ)| = -s := fun h => abs_of_neg (by have := ps h; rw [negE] at this; exact_mod_cast (by omega : _ < (0:Int)))
  match c, h with
  | 0, h =>
    simp only [cutV, sel, fI_eq, Bool.and_eq_true] at h
    refine ⟨_, h.2, { hb with x0 := ?_ }⟩
    have := cutv (o := ∸p.x) (r := p.rx) (G := G) (u := -(x*2^41 - p.x)) (ps h.1) (by rw [ab1 h.1] at hG; linarith)
    simp only [setB]; simp only [negE, Int.cast_neg] at *; linarith
  | 1, h =>
    simp only [cutV, sel, fI_eq, Bool.and_eq_true] at h
    refine ⟨_, h.2, { hb with x1 := ?_ }⟩
    have := cutv (o := p.x) (r := p.rx) (G := G) (u := (x*2^41 - p.x)) (ps h.1) (by rw [ab2 h.1] at hG; rw [negE]; push_cast; linarith)
    simp only [setB]; linarith
  | 2, h =>
    simp only [cutV, sel, fI_eq, Bool.and_eq_true] at h
    refine ⟨_, h.2, { hb with y0 := ?_ }⟩
    have := cutv (o := ∸p.y) (r := p.ry) (G := G) (u := -(y*2^41 - p.y)) (ps h.1) (by rw [ab1 h.1] at hG; linarith)
    simp only [setB]; simp only [negE, Int.cast_neg] at *; linarith
  | 3, h =>
    simp only [cutV, sel, fI_eq, Bool.and_eq_true] at h
    refine ⟨_, h.2, { hb with y1 := ?_ }⟩
    have := cutv (o := p.y) (r := p.ry) (G := G) (u := (y*2^41 - p.y)) (ps h.1) (by rw [ab2 h.1] at hG; rw [negE]; push_cast; linarith)
    simp only [setB]; linarith
  | 4, h =>
    simp only [cutV, sel, fI_eq, Bool.and_eq_true] at h
    refine ⟨_, h.2, { hb with t0 := ?_ }⟩
    have := cutv (o := ∸p.t) (r := p.rt) (G := G) (u := -(t*2^41 - p.t)) (ps h.1) (by rw [ab1 h.1] at hG; linarith)
    simp only [setB]; simp only [negE, Int.cast_neg] at *; linarith
  | 5, h =>
    simp only [cutV, sel, fI_eq, Bool.and_eq_true] at h
    refine ⟨_, h.2, { hb with t1 := ?_ }⟩
    have := cutv (o := p.t) (r := p.rt) (G := G) (u := (t*2^41 - p.t)) (ps h.1) (by rw [ab2 h.1] at hG; rw [negE]; push_cast; linarith)
    simp only [setB]; linarith
  | _+6, h => simp [cutV, sel] at h

def InA (n : ℕ) (B : List Bx) (x y t : ℕ → ℝ) : Prop := ∀ (i : ℕ) (b : Bx), B[i]? = some b → i < n ∧ InB b (x i) (y i) (t i)
theorem updB_ok {n B x y t i c v} (h : InA n B x y t) (hv : ∀ b, B[i]? = some b → InB (setB b c v) (x i) (y i) (t i)) : InA n (updB B i c v) x y t := by
  have key : ∀ (B : List Bx) (i j : ℕ) (b : Bx), (updB B i c v)[j]? = some b → (j ≠ i ∧ B[j]? = some b) ∨ (j = i ∧ ∃ b', B[j]? = some b' ∧ b = setB b' c v) := by
    intro B
    induction B with
    | nil => intro i j b h; simp [updB] at h
    | cons a B ih =>
      intro i j b h
      cases i with
      | zero =>
        cases j with
        | zero => simp only [updB, List.getElem?_cons_zero, Option.some.injEq] at h; exact Or.inr ⟨rfl, a, rfl, h.symm⟩
        | succ j => simp only [updB, List.getElem?_cons_succ] at h; exact Or.inl ⟨by omega, by simpa using h⟩
      | succ i =>
        cases j with
        | zero => simp only [updB, List.getElem?_cons_zero] at h; exact Or.inl ⟨by omega, by simpa using h⟩
        | succ j =>
          simp only [updB, List.getElem?_cons_succ] at h
          rcases ih i j b h with ⟨h1, h2⟩ | ⟨h1, b', h2, h3⟩
          · exact Or.inl ⟨by omega, by simpa using h2⟩
          · exact Or.inr ⟨by omega, b', by simpa using h2, h3⟩
  intro j b hb
  rcases key B i j b hb with ⟨_, h2⟩ | ⟨rfl, b', h2, rfl⟩
  · exact h j b h2
  · exact ⟨(h j b' h2).1, hv b' h2⟩

def cuts (Rs : List Rw) (P : List PC) : List (Nat × Nat × List Nat) → List Bx → (List Bx → Bool) → Bool
  | [], B, k => k B
  | (i, c, ps)::cs, B, k => comb ps Rs [] 0 fun A C => absS A P C fun G => nth A i fun a => nth P i fun p => cutV c a p G fun v => cuts Rs P cs (updB B i c v) k
theorem cuts_ok {n Rs P x y t Z cs B k} (hR : ∀ L ∈ Rs, 0 ≤ ev L.1 Z 0 + (L.2:ℝ)) (hP : Pcs n P x y t Z) (hB : InA n B x y t) (h : cuts Rs P cs B k = true) :
    ∃ B', k B' = true ∧ InA n B' x y t := by
  induction cs generalizing B with
  | nil => exact ⟨B, h, hB⟩
  | cons c cs ih =>
    obtain ⟨i, c, ps⟩ := c
    obtain ⟨A, C, h, h0⟩ := comb_ok h hR (by simp [ev])
    obtain ⟨G, h, _, h1⟩ := absS_ok (x := x) (y := y) (t := t) (Z := Z) (s := 0) (fun i p hp => by rw [zero_add]; exact (hP i p hp).2) h
    obtain ⟨a, a1, h⟩ := nth_ok h
    obtain ⟨p, p1, h⟩ := nth_ok h
    have h2 := h1 i a p a1 p1
    obtain ⟨p2, p3, p4, p5⟩ := hP i p p1
    rw [zero_add, p5] at h2
    by_cases hb : ∃ b, B[i]? = some b
    · obtain ⟨b, b1⟩ := hb
      obtain ⟨v, h, h3⟩ := cutV_ok p4 (hB i b b1).2 (by linarith) h
      exact ih (updB_ok hB fun b' hb' => by rw [b1] at hb'; obtain rfl := Option.some.inj hb'; exact h3) h
    · obtain ⟨v, h, _⟩ := cutV_ok (b := ⟨⌊x i*2^40⌋, ⌈x i*2^40⌉, ⌊y i*2^40⌋, ⌈y i*2^40⌉, ⌊t i*2^40⌋, ⌈t i*2^40⌉⟩) p4
        ⟨Int.floor_le _, Int.le_ceil _, Int.floor_le _, Int.le_ceil _, Int.floor_le _, Int.le_ceil _⟩ (by linarith) h
      exact ih (updB_ok hB fun b' hb' => absurd ⟨b', hb'⟩ hb) h

/-! ### 나무 -/
def mkAll : List Bx → (List PC → Bool) → Bool
  | [], k => k []
  | b::B, k => mkPC b fun p => mkAll B fun P => k (p::P)
theorem mkAll_ok {n B x y t k} (hB : InA n B x y t) (h : mkAll B k = true) : ∃ P Z, k P = true ∧ Pcs n P x y t Z := by
  have : ∀ (B : List Bx) (s : ℕ) (k : List PC → Bool), (∀ i b, B[i]? = some b → s+i < n ∧ InB b (x (s+i)) (y (s+i)) (t (s+i))) → mkAll B k = true →
      ∃ P, k P = true ∧ ∀ i p, P[i]? = some p → s+i < n ∧ PCok p ∧ In p (x (s+i)) (y (s+i)) (t (s+i)) := by
    intro B
    induction B with
    | nil => intro s k _ h; exact ⟨[], h, by simp⟩
    | cons b B ih =>
      intro s k hB h
      obtain ⟨p, h, p1, p2⟩ := mkPC_ok (hB 0 b rfl).2 h
      obtain ⟨P, h, hP⟩ := ih (s+1) _ (fun i c hc => by have := hB (i+1) c (by simpa using hc); rw [show s+1+i = s+(i+1) by omega]; exact this) h
      refine ⟨_, h, fun i q hq => ?_⟩
      cases i with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hq; subst hq; exact ⟨(hB 0 b rfl).1, p1, p2⟩
      | succ i => have := hP i q (by simpa using hq); rw [show s+1+i = s+(i+1) by omega] at this; exact this
  obtain ⟨P, h1, h2⟩ := this B 0 k (fun i b hb => by rw [zero_add]; exact hB i b hb) h
  refine ⟨P, fun i => if hi : i < P.length then dv P[i] (x i) (y i) (t i) else (0, 0, 0), h1, fun i p hp => ?_⟩
  have := h2 i p hp; rw [zero_add] at this
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hp
  exact ⟨this.1, this.2.1, this.2.2, by simp only [hi, dite_true]⟩

/-- 이미 닫은 상태(마무리 틀이거나 따로 확인한 가지): 칸들과, 짝마다 남은 변 -/
abbrev Fr := List Bx × List (Nat × List Nat)
def mem (e : Nat) : List Nat → Bool
  | [] => false
  | a::l => Nat.beq a e || mem e l
theorem mem_ok {e l} (h : mem e l = true) : e ∈ l := by
  induction l with
  | nil => simp [mem] at h
  | cons a l ih =>
    simp only [mem, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [Nat.eq_of_beq_eq_true h]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h)
def allm : List Nat → List Nat → Bool
  | [], _ => true
  | a::l, m => mem a m && allm l m
theorem allm_ok {l m} (h : allm l m = true) : ∀ e ∈ l, e ∈ m := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [allm, Bool.and_eq_true] at h
    intro e he; rcases List.mem_cons.1 he with rfl | he
    exacts [mem_ok h.1, ih h.2 e he]
def subB : List Bx → List Bx → Bool
  | [], [] => true
  | b::B, c::C => ile c.x0 b.x0 && ile b.x1 c.x1 && ile c.y0 b.y0 && ile b.y1 c.y1 && ile c.t0 b.t0 && ile b.t1 c.t1 && subB B C
  | _, _ => false
def subS (S : Sd) : List (Nat × List Nat) → Bool
  | [] => true
  | (q, m)::l => (nth S q fun s => allm s.2.2 m) && subS S l
def setS : Sd → Nat → List Nat → Sd
  | [], _, _ => []
  | s::S, 0, l => (s.1, s.2.1, l)::S
  | s::S, q+1, l => s::setS S q l
def er (e : Nat) : List Nat → List Nat
  | [] => []
  | a::l => bif Nat.beq a e then er e l else a::er e l

def fB : List Bx → (List Bx → Bool) → Bool
  | [], k => k []
  | b::B, k => fI b.x0 fun x0 => fI b.x1 fun x1 => fI b.y0 fun y0 => fI b.y1 fun y1 => fI b.t0 fun t0 => fI b.t1 fun t1 => fB B fun B => k (⟨x0, x1, y0, y1, t0, t1⟩::B)
theorem fB_eq (l k) : fB l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => simp only [fB, fI_eq, ih]
def fL : List Nat → (List Nat → Bool) → Bool
  | [], k => k []
  | a::l, k => Cert.fN a fun a => fL l fun l => k (a::l)
theorem fL_eq (l k) : fL l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => simp only [fL, Cert.fN_eq, ih]
def fS : Sd → Nat → List Nat → (Sd → Bool) → Bool
  | [], _, _, k => k []
  | s::S, 0, l, k => fL l fun l => k ((s.1, s.2.1, l)::S)
  | s::S, q+1, l, k => fS S q l fun S => k (s::S)
theorem fS_eq (S q l k) : fS S q l k = k (setS S q l) := by
  induction S generalizing q k with
  | nil => rfl
  | cons s S ih => cases q <;> simp only [fS, setS, fL_eq, ih]

inductive Tr
  | dead (rs : List Rf) (ps : List Nat)
  | nar (rs : List Rf) (cs : List (Nat × Nat × List Nat)) (T : Tr)
  | bis (i c : Nat) (A B : Tr)
  | cut (q e : Nat) (A B : Tr)
  | done (q : Nat)
  | fin (f : Nat)

/-- 가운데에서 자른 두 칸 가운데 하나: up 이면 위 끝을 v 로 -/
def halfB (b : Bx) (c : Nat) (k : Int → Bool) : Bool := match c with
  | 0 => fI (Int.ediv (b.x0 ∔ b.x1) 2) k
  | 1 => fI (Int.ediv (b.y0 ∔ b.y1) 2) k
  | 2 => fI (Int.ediv (b.t0 ∔ b.t1) 2) k
  | _ => false
def chk (E : Env) (F : List Fr) : Tr → List Bx → List PC → Sd → Bool
  | .dead rs ps, _, P, S => rowsOf E P S rs fun Rs => comb ps Rs [] 0 fun A C => absS A P C ng
  | .nar rs cs T, B, P, S => rowsOf E P S rs fun Rs => cuts Rs P cs B fun B => fB B fun B => mkAll B fun P => chk E F T B P S
  | .bis i c T T', B, _, S => nth B i fun b => halfB b c fun v =>
      (fB (updB B i (2*c+1) v) fun B => mkAll B fun P => chk E F T B P S) && fI (∸v) fun w => fB (updB B i (2*c) w) fun B => mkAll B fun P => chk E F T' B P S
  | .cut q e T T', B, P, S => nth S q fun s => (fS S q [e] fun S => chk E F T B P S) && fS S q (er e s.2.2) fun S => chk E F T' B P S
  | .done q, _, _, S => nth S q fun s => match s.2.2 with | [] => true | _ => false
  | .fin f, B, _, S => nth F f fun f => subB B f.1 && subS S f.2

theorem subB_ok {n B C x y t} (hB : InA n B x y t) (h : subB B C = true) : InA n C x y t := by
  have : ∀ (B C : List Bx), subB B C = true → ∀ (i : ℕ) (c : Bx), C[i]? = some c → ∃ b, B[i]? = some b ∧ c.x0 ≤ b.x0 ∧ b.x1 ≤ c.x1 ∧ c.y0 ≤ b.y0 ∧ b.y1 ≤ c.y1 ∧ c.t0 ≤ b.t0 ∧ b.t1 ≤ c.t1 := by
    intro B
    induction B with
    | nil => intro C h i c hc; cases C with
      | nil => simp at hc
      | cons c C => simp [subB] at h
    | cons b B ih =>
      intro C h i c hc
      cases C with
      | nil => simp at hc
      | cons c' C =>
        simp only [subB, Bool.and_eq_true, ile_iff] at h
        cases i with
        | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hc; subst hc; exact ⟨b, rfl, h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2⟩
        | succ i => simpa using ih C h.2 i c (by simpa using hc)
  intro i c hc
  obtain ⟨b, b1, h1, h2, h3, h4, h5, h6⟩ := this B C h i c hc
  obtain ⟨g0, g⟩ := hB i b b1
  exact ⟨g0, (Int.cast_le.2 h1).trans g.x0, g.x1.trans (Int.cast_le.2 h2), (Int.cast_le.2 h3).trans g.y0, g.y1.trans (Int.cast_le.2 h4), (Int.cast_le.2 h5).trans g.t0, g.t1.trans (Int.cast_le.2 h6)⟩

theorem setS_ok {R m x y t S q l} (hS : SOK R m x y t S) (h : ∀ s : Nat × Nat × List Nat, S[q]? = some s → ∃ e ∈ l, SepE R m x y t e s.1 s.2.1) : SOK R m x y t (setS S q l) := by
  have key : ∀ (S : Sd) (q j : ℕ) (s : Nat × Nat × List Nat), (setS S q l)[j]? = some s → S[j]? = some s ∨ (j = q ∧ ∃ s', S[j]? = some s' ∧ s = (s'.1, s'.2.1, l)) := by
    intro S
    induction S with
    | nil => intro q j s h; simp [setS] at h
    | cons a S ih =>
      intro q j s h
      cases q with
      | zero => cases j with
        | zero => simp only [setS, List.getElem?_cons_zero, Option.some.injEq] at h; exact Or.inr ⟨rfl, a, rfl, h.symm⟩
        | succ j => exact Or.inl (by simpa [setS] using h)
      | succ q => cases j with
        | zero => exact Or.inl (by simpa [setS] using h)
        | succ j =>
          simp only [setS, List.getElem?_cons_succ] at h
          rcases ih q j s h with h | ⟨rfl, s', h1, h2⟩
          · exact Or.inl (by simpa using h)
          · exact Or.inr ⟨rfl, s', by simpa using h1, h2⟩
  intro j s hs
  rcases key S q j s hs with h1 | ⟨rfl, s', h1, rfl⟩
  · exact hS j s h1
  · exact h s' h1

theorem er_mem {e a : ℕ} {l} (h : a ∈ l) (ha : a ≠ e) : a ∈ er e l := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    simp only [er]
    rcases List.mem_cons.1 h with rfl | h
    · rw [show Nat.beq a e = false from by rw [← Bool.not_eq_true, Nat.beq_eq]; exact ha, cond_false]; exact List.mem_cons_self ..
    · cases Nat.beq b e
      · exact List.mem_cons_of_mem _ (ih h)
      · exact ih h

/-- 틀이 맞다: 그 칸들과 그 변들이면 모순 -/
def FrOK (R : EnvR) (m n : ℕ) (x y t : ℕ → ℝ) (P : List (Nat × Nat)) (f : Fr) : Prop :=
  InA n f.1 x y t → (∀ q l, (q, l) ∈ f.2 → ∃ ij, P[q]? = some ij ∧ ∃ e ∈ l, SepE R m x y t e ij.1 ij.2) → False
def Prs (P : List (Nat × Nat)) (S : Sd) : Prop := ∀ (q : ℕ) (s : Nat × Nat × List Nat), S[q]? = some s → P[q]? = some (s.1, s.2.1)

theorem Prs.set {P S q l} (h : Prs P S) : Prs P (setS S q l) := by
  have key : ∀ (S : Sd) (q j : ℕ) (s : Nat × Nat × List Nat), (setS S q l)[j]? = some s → ∃ s', S[j]? = some s' ∧ s.1 = s'.1 ∧ s.2.1 = s'.2.1 := by
    intro S
    induction S with
    | nil => intro q j s h; simp [setS] at h
    | cons a S ih =>
      intro q j s h
      cases q with
      | zero => cases j with
        | zero => simp only [setS, List.getElem?_cons_zero, Option.some.injEq] at h; subst h; exact ⟨a, rfl, rfl, rfl⟩
        | succ j => exact ⟨s, by simpa [setS] using h, rfl, rfl⟩
      | succ q => cases j with
        | zero => exact ⟨s, by simpa [setS] using h, rfl, rfl⟩
        | succ j =>
          simp only [setS, List.getElem?_cons_succ] at h
          obtain ⟨s', h1, h2⟩ := ih q j s h
          exact ⟨s', by simpa using h1, h2⟩
  intro j s hs
  obtain ⟨s', h1, h2, h3⟩ := key S q j s hs
  rw [h2, h3]; exact h j s' h1

theorem subS_ok {R m x y t P S} (hP : Prs P S) (hS : SOK R m x y t S) {l} (h : subS S l = true) : ∀ q m', (q, m') ∈ l → ∃ ij, P[q]? = some ij ∧ ∃ e ∈ m', SepE R m x y t e ij.1 ij.2 := by
  induction l with
  | nil => intro q e h; simp at h
  | cons a l ih =>
    obtain ⟨q', e'⟩ := a
    simp only [subS, Bool.and_eq_true] at h
    intro q e hm
    rcases List.mem_cons.1 hm with h' | h'
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
      obtain ⟨s, s1, h2⟩ := nth_ok h.1
      obtain ⟨e1, e2, e3⟩ := hS q _ s1
      exact ⟨_, hP q _ s1, e1, allm_ok h2 _ e2, e3⟩
    · exact ih h.2 q e h'

theorem chk_ok {E R} (hE : EnvOK E R) {n x y t} (hF : Fx R n x y t) {PL F} (hFr : ∀ f ∈ F, FrOK R E.m n x y t PL f) {T B P S} (h : chk E F T B P S = true)
    (hB : InA n B x y t) (hP : ∃ Z, Pcs n P x y t Z) (hS : SOK R E.m x y t S) (hPL : Prs PL S) : False := by
  induction T generalizing B P S with
  | dead rs ps =>
    obtain ⟨Z, hP⟩ := hP
    obtain ⟨Ls, h, h1⟩ := rowsOf_ok hE hF hP hS h
    obtain ⟨A, C, h, h0⟩ := comb_ok h h1 (by simp [ev])
    obtain ⟨G, h, h2, _⟩ := absS_ok (x := x) (y := y) (t := t) (Z := Z) (s := 0) (fun i p hp => by rw [zero_add]; exact (hP i p hp).2) h
    have : (G:ℝ) < 0 := by exact_mod_cast ng_ok h
    linarith
  | nar rs cs T ih =>
    obtain ⟨Z, hP⟩ := hP
    obtain ⟨Ls, h, h1⟩ := rowsOf_ok hE hF hP hS h
    obtain ⟨B', h, hB'⟩ := cuts_ok h1 hP hB h
    rw [fB_eq] at h
    obtain ⟨P', Z', h, hP'⟩ := mkAll_ok hB' h
    exact ih h hB' ⟨Z', hP'⟩ hS hPL
  | bis i c T T' ih ih' =>
    obtain ⟨b, b1, h⟩ := nth_ok h
    have b2 := (hB i b b1).2
    have hv : ∃ v, ((fB (updB B i (2*c+1) v) fun B => mkAll B fun P => chk E F T B P S) && fI (∸v) fun w => fB (updB B i (2*c) w) fun B => mkAll B fun P => chk E F T' B P S) = true := by
      unfold halfB at h; split at h
      · rw [fI_eq] at h; exact ⟨_, h⟩
      · rw [fI_eq] at h; exact ⟨_, h⟩
      · rw [fI_eq] at h; exact ⟨_, h⟩
      · exact absurd h (by simp)
    have hc : ¬ 3 ≤ c := fun hc => by
      obtain ⟨c, rfl⟩ : ∃ c', c = c'+3 := ⟨c-3, by omega⟩
      simp [halfB] at h
    obtain ⟨v, h⟩ := hv
    rw [Bool.and_eq_true, fI_eq, fB_eq, fB_eq] at h
    have g1 : InA n (updB B i (2*c+1) v) x y t → False := fun hB' => by
      obtain ⟨P', Z', h, hP'⟩ := mkAll_ok hB' h.1
      exact ih h hB' ⟨Z', hP'⟩ hS hPL
    have g2 : InA n (updB B i (2*c) (∸v)) x y t → False := fun hB' => by
      obtain ⟨P', Z', h, hP'⟩ := mkAll_ok hB' h.2
      exact ih' h hB' ⟨Z', hP'⟩ hS hPL
    have u : ∀ {c v}, InB (setB b c v) (x i) (y i) (t i) → InA n (updB B i c v) x y t := fun h => updB_ok hB fun b' hb' => by
      rw [b1] at hb'; obtain rfl := Option.some.inj hb'; exact h
    have nn : (∸∸v) = v := by rw [negE, negE]; exact neg_neg v
    match c with
    | 0 =>
      rcases le_total (x i*2^40) (v:ℝ) with q | q
      · exact g1 (u (c := 1) { b2 with x1 := q })
      · exact g2 (u (c := 0) { b2 with x0 := by simp only [setB]; rw [nn]; exact q })
    | 1 =>
      rcases le_total (y i*2^40) (v:ℝ) with q | q
      · exact g1 (u (c := 3) { b2 with y1 := q })
      · exact g2 (u (c := 2) { b2 with y0 := by simp only [setB]; rw [nn]; exact q })
    | 2 =>
      rcases le_total (t i*2^40) (v:ℝ) with q | q
      · exact g1 (u (c := 5) { b2 with t1 := q })
      · exact g2 (u (c := 4) { b2 with t0 := by simp only [setB]; rw [nn]; exact q })
    | c+3 => exact hc (by omega)
  | cut q e T T' ih ih' =>
    obtain ⟨s, s1, h⟩ := nth_ok h
    rw [Bool.and_eq_true, fS_eq, fS_eq] at h
    obtain ⟨e', e1, e2⟩ := hS q s s1
    have u : ∀ {l}, e' ∈ l → SOK R E.m x y t (setS S q l) := fun hl => setS_ok hS fun s' hs' => by
      rw [s1] at hs'; obtain rfl := Option.some.inj hs'; exact ⟨e', hl, e2⟩
    by_cases he : e' = e
    · exact ih h.1 hB hP (u (by rw [he]; exact List.mem_singleton_self _)) hPL.set
    · exact ih' h.2 hB hP (u (er_mem e1 he)) hPL.set
  | done q =>
    obtain ⟨⟨i, j, es⟩, s1, h⟩ := nth_ok h
    obtain ⟨e, e1, _⟩ := hS q _ s1
    simp only at h e1
    match es, h, e1 with
    | [], _, e1 => simp at e1
  | fin f =>
    obtain ⟨f, f1, h⟩ := nth_ok h
    rw [Bool.and_eq_true] at h
    exact hFr f (List.mem_of_getElem? f1) (subB_ok hB h.1) (subS_ok hPL hS h.2)

def toF : Sd → Nat → List (Nat × List Nat)
  | [], _ => []
  | s::S, q => (q, s.2.2)::toF S (q+1)
theorem toF_mem {S : Sd} {q0 q : ℕ} {s} (h : S[q]? = some s) : (q0+q, s.2.2) ∈ toF S q0 := by
  induction S generalizing q0 q with
  | nil => simp at h
  | cons a S ih =>
    cases q with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; exact List.mem_cons_self ..
    | succ q => have := ih (q0 := q0+1) (q := q) (by simpa using h); rw [show q0+1+q = q0+(q+1) by omega] at this; exact List.mem_cons_of_mem _ this
/-- 짝 목록과 남은 변의 목록으로 상태를 만든다 -/
def mkS : List (Nat × Nat) → List (List Nat) → Sd
  | (i, j)::P, l::L => (i, j, l)::mkS P L
  | _, _ => []
theorem mkS_prs : ∀ P L, Prs P (mkS P L)
  | [], _ => fun q s h => by simp [mkS] at h
  | _::_, [] => fun q s h => by simp [mkS] at h
  | (i, j)::P, l::L => fun q s h => by
    cases q with
    | zero => simp only [mkS, List.getElem?_cons_zero, Option.some.injEq] at h; subst h; rfl
    | succ q => simp only [mkS, List.getElem?_cons_succ] at h ⊢; exact mkS_prs P L q s h
/-- 한 상태의 확인 -/
def chkC (E : Env) (F : List Fr) (B : List Bx) (S : Sd) (T : Tr) : Bool := mkAll B fun P => chk E F T B P S
theorem chkC_ok {E R} (hE : EnvOK E R) {n x y t} (hF : Fx R n x y t) {PL F} (hFr : ∀ f ∈ F, FrOK R E.m n x y t PL f) {T B L}
    (h : chkC E F B (mkS PL L) T = true) : FrOK R E.m n x y t PL (B, toF (mkS PL L) 0) := fun hB hS => by
  obtain ⟨P, Z, h, hP⟩ := mkAll_ok hB h
  refine chk_ok hE hF hFr h hB ⟨Z, hP⟩ (fun q s hs => ?_) (mkS_prs PL L)
  obtain ⟨ij, h1, e, h2, h3⟩ := hS q s.2.2 (by have := toF_mem (q0 := 0) hs; rwa [zero_add] at this)
  have := mkS_prs PL L q s hs
  rw [this] at h1; obtain rfl := Option.some.inj h1
  exact ⟨e, h2, h3⟩
end Packing.J
