import Pack2.J10
/-! 덮개: 그릇 안의 모든 자세는 무게가 need 이상이거나, 정해 둔 칸(reps) 안에 있고 무게가 low 이상이다. 자세 공간 (x, y, θ) 을 칸으로 나눠 확인한다. -/
namespace Packing.J
open Real
open Cert (fI fI_eq ile ile_iff)

local infixl:65 " ∔ " => Int.add
local infixl:70 " ⋆ " => Int.mul
local prefix:max "∸" => Int.neg

/-- 점이 칸 전체에서 순하게 안쪽(실수, 어림값으로) -/
theorem ins_near {n1 n2 N1 N2 h h' X0 Y0 ex ey a e : ℝ} (a1 : |n1 - N1| ≤ e) (a2 : |n2 - N2| ≤ e) (a3 : |h - h'| ≤ e) (hX : |X0| ≤ 128) (hY : |Y0| ≤ 128)
    (x0 : 0 ≤ ex) (y0 : 0 ≤ ey) (hx : ex ≤ 64) (hy : ey ≤ 64) (a0 : 0 ≤ a) (ha : a ≤ 1/4)
    (H : (N1*X0 + N2*Y0) + (|N1| *ex + |N2| *ey) + a^2/2*max (|N1| *ex + |N2| *ey - (N1*X0 + N2*Y0)) 0 + a*(65/64)*(|N1*Y0 - N2*X0| + (|N2| *ex + |N1| *ey)) + 1000*e < h') :
    (n1*X0 + n2*Y0) + (|n1| *ex + |n2| *ey) + a^2/2*max (|n1| *ex + |n2| *ey - (n1*X0 + n2*Y0)) 0 + (a + a^3/6)*(|n1*Y0 - n2*X0| + (|n2| *ex + |n1| *ey)) < h := by
  have e0 : 0 ≤ e := (abs_nonneg _).trans a1
  have g1 := abs_err a1 x0 hx; have g2 := abs_err a2 y0 hy; have g3 := abs_err a2 x0 hx; have g4 := abs_err a1 y0 hy
  have a1' : |N1 - n1| ≤ e := (abs_sub_comm _ _).le.trans a1
  have a2' : |N2 - n2| ≤ e := (abs_sub_comm _ _).le.trans a2
  have D1 := lin_err a1 hX; have D2 := lin_err a2 hY; have D3 := lin_err a1' hX; have D4 := lin_err a2' hY
  have c1 : |n1*Y0 - n2*X0| ≤ |N1*Y0 - N2*X0| + 256*e := by
    have r1 := lin_err a1 hY; have r2 := lin_err a2 hX; have r3 := lin_err a1' hY; have r4 := lin_err a2' hX
    have : |(n1*Y0 - n2*X0) - (N1*Y0 - N2*X0)| ≤ 256*e := by rw [abs_le]; constructor <;> linarith only [r1, r2, r3, r4]
    have := abs_sub_abs_le_abs_sub (n1*Y0 - n2*X0) (N1*Y0 - N2*X0); linarith
  have m1 : max (|n1| *ex + |n2| *ey - (n1*X0 + n2*Y0)) 0 ≤ max (|N1| *ex + |N2| *ey - (N1*X0 + N2*Y0)) 0 + 384*e := by
    refine max_le ?_ (by have := le_max_right (|N1| *ex + |N2| *ey - (N1*X0 + N2*Y0)) 0; linarith)
    have := le_max_left (|N1| *ex + |N2| *ey - (N1*X0 + N2*Y0)) 0; linarith only [this, g1, g2, D3, D4]
  have s2 : a^2 ≤ 1/16 := by nlinarith
  have s3 : a + a^3/6 ≤ a*(65/64) := by have : a*a^2 ≤ a*(1/16) := mul_le_mul_of_nonneg_left s2 a0; nlinarith
  have t1 := mul_le_mul_of_nonneg_left m1 (show 0 ≤ a^2/2 by positivity)
  have t2 := mul_le_mul_of_nonneg_right s2 (show 0 ≤ 192*e by linarith)
  have z0 : 0 ≤ |n1*Y0 - n2*X0| + (|n2| *ex + |n1| *ey) := by positivity
  have t3 := mul_le_mul_of_nonneg_right s3 z0
  have t4 := mul_le_mul_of_nonneg_left (show |n1*Y0 - n2*X0| + (|n2| *ex + |n1| *ey) ≤ |N1*Y0 - N2*X0| + (|N2| *ex + |N1| *ey) + 384*e by linarith only [c1, g3, g4]) (show 0 ≤ a*(65/64) by positivity)
  have t5 := mul_le_mul_of_nonneg_right ha (show 0 ≤ (65/64)*(384*e) by linarith)
  have t6 := (abs_le.1 a3).1
  linarith only [H, D1, D2, g1, g2, t1, t2, t3, t4, t5, t6, e0]

/-- 변 하나의 확인. (A1, A2) 는 점(1/2^41) -/
def insE (p : PC) (H A1 A2 n1 n2 : Int) : Bool :=
  fI (A1 ∔ ∸p.x) fun X => fI (A2 ∔ ∸p.y) fun Y => fI (ab n1) fun a1 => fI (ab n2) fun a2 =>
  fI (n1 ⋆ X ∔ n2 ⋆ Y) fun q => fI (a1 ⋆ p.rx ∔ a2 ⋆ p.ry) fun b0 => fI (ab (n1 ⋆ Y ∔ ∸(n2 ⋆ X)) ∔ (a2 ⋆ p.rx ∔ a1 ⋆ p.ry)) fun s =>
  ng (q ∔ b0 ∔ (sh (p.rt ⋆ p.rt ⋆ po (b0 ∔ ∸q)) 83 ∔ 1) ∔ (sh (p.rt ⋆ 65 ⋆ s) 47 ∔ 1) ∔ 35184372088832000 ∔ ∸(H ⋆ 2199023255552))

theorem sh_up' (z : Int) (k : Nat) : (z:ℝ)/2^k ≤ (sh z k:ℝ) + 1 := by
  rw [div_le_iff₀ (by positivity)]
  have := (sh_hi z k).le
  exact_mod_cast this
set_option maxRecDepth 8000 in
theorem insE_ok {p : PC} (hp : PCok p) (rt : (p.rt:ℝ) ≤ 2^39) {x y t : ℝ} (hi : In p x y t) {N : ℝ × ℝ} {N' : Int × Int} (hN : Ap N N') {h : ℝ} {H : Int} (hH : |h*2^56 - (H:ℝ)| ≤ 1)
    {A1 A2 : Int} (h1 : |(A1:ℝ)| ≤ 2^46) (h2 : |(A2:ℝ)| ≤ 2^46) (hk : insE p H A1 A2 (ro1 p N') (ro2 p N') = true) :
    r1 t N*((A1:ℝ)/2^41 - x) + r2 t N*((A2:ℝ)/2^41 - y) < h := by
  simp only [insE, fI_eq] at hk
  obtain ⟨n1, n2, n3, n4⟩ := ro_near hp hN
  have h41 : (0:ℝ) < 2^41 := by positivity
  have H' : |h - (H:ℝ)/2^56| ≤ 12/2^56 := by
    have e : h - (H:ℝ)/2^56 = (h*2^56 - H)/2^56 := by field_simp
    rw [e, abs_div, abs_of_pos (show (0:ℝ) < 2^56 by positivity)]; gcongr; exact hH.trans (by norm_num)
  have a0 : (0:ℝ) ≤ (p.rt:ℝ)/2^41 := div_nonneg hp.rt0 (by positivity)
  have bX : |((A1:ℝ) - p.x)/2^41| ≤ 128 := by
    rw [abs_div, abs_of_pos h41]; refine div41 ((abs_sub _ _).trans ?_); have := hp.hx; norm_num at *; linarith
  have bY : |((A2:ℝ) - p.y)/2^41| ≤ 128 := by
    rw [abs_div, abs_of_pos h41]; refine div41 ((abs_sub _ _).trans ?_); have := hp.hy; norm_num at *; linarith
  have e1 : r1 t N*((A1:ℝ)/2^41 - x) + r2 t N*((A2:ℝ)/2^41 - y)
      = r1 ((p.t:ℝ)/2^41 + (t - (p.t:ℝ)/2^41)) N*(((A1:ℝ) - p.x)/2^41 - (x - (p.x:ℝ)/2^41)) + r2 ((p.t:ℝ)/2^41 + (t - (p.t:ℝ)/2^41)) N*(((A2:ℝ) - p.y)/2^41 - (y - (p.y:ℝ)/2^41)) := by
    rw [add_sub_cancel]; ring
  rw [e1]
  have x0 : (0:ℝ) ≤ (p.rx:ℝ)/2^41 := div_nonneg hp.rx0 (by positivity)
  have y0 : (0:ℝ) ≤ (p.ry:ℝ)/2^41 := div_nonneg hp.ry0 (by positivity)
  refine ins_lin hi.dt a0 hi.dx hi.dy x0 y0 (le_max_left _ 0) (le_max_right _ 0) ?_
  refine ins_near n1 n2 H' bX bY x0 y0 (div41 (by have := hp.rx1; norm_num at *; linarith)) (div41 (by have := hp.ry1; norm_num at *; linarith)) a0 (div41 (by norm_num at *; linarith)) ?_
  clear n1 n2 n3 n4 H' bX bY e1 hN hi x0 y0 a0
  have rt0 := hp.rt0
  clear hp
  generalize ro1 p N' = n1 at *; generalize ro2 p N' = n2 at *
  have u1 := sh_up' (p.rt ⋆ p.rt ⋆ po ((ab n1 ⋆ p.rx ∔ ab n2 ⋆ p.ry) ∔ ∸(n1 ⋆ (A1 ∔ ∸p.x) ∔ n2 ⋆ (A2 ∔ ∸p.y)))) 83
  have u2 := sh_up' (p.rt ⋆ 65 ⋆ (ab (n1 ⋆ (A2 ∔ ∸p.y) ∔ ∸(n2 ⋆ (A1 ∔ ∸p.x))) ∔ (ab n2 ⋆ p.rx ∔ ab n1 ⋆ p.ry))) 47
  have hk := (Int.cast_lt (R := ℝ)).2 (ng_ok hk)
  generalize sh _ 83 = Q1 at *; generalize sh _ 47 = Q2 at *
  simp only [mulE, addE, negE, po_eq, ab_eq] at hk u1 u2
  push_cast at hk u1 u2
  have E97 : (0:ℝ) < 2^97 := by positivity
  have g3 := max_div (|(n1:ℝ)/2^56| *((p.rx:ℝ)/2^41) + |(n2:ℝ)/2^56| *((p.ry:ℝ)/2^41) - ((n1:ℝ)/2^56*(((A1:ℝ) - p.x)/2^41) + (n2:ℝ)/2^56*(((A2:ℝ) - p.y)/2^41)))
    (|(n1:ℝ)| *p.rx + |(n2:ℝ)| *p.ry + -(n1*(A1 + -p.x) + n2*(A2 + -p.y))) E97 (by
      rw [abs_div, abs_div, abs_of_pos (show (0:ℝ) < 2^56 by positivity)]; ring)
  have g4 := abs_dv ((n1:ℝ)/2^56*(((A2:ℝ) - p.y)/2^41) - (n2:ℝ)/2^56*(((A1:ℝ) - p.x)/2^41)) ((n1:ℝ)*(A2 + -p.y) + -(n2*(A1 + -p.x))) E97 (by ring)
  rw [g3, g4, abs_div, abs_div, abs_of_pos (show (0:ℝ) < 2^56 by positivity)]
  generalize max (|(n1:ℝ)| *p.rx + |(n2:ℝ)| *p.ry + -(n1*(A1 + -p.x) + n2*(A2 + -p.y))) 0 = M at *
  generalize |(n1:ℝ)*(A2 + -p.y) + -(n2*(A1 + -p.x))| = R at *
  generalize |(n1:ℝ)| = m1 at *; generalize |(n2:ℝ)| = m2 at *
  have k1 : ((p.rt:ℝ)/2^41)^2/2*(M/2^97) = (p.rt*p.rt*M/2^83)/2^97 := by ring
  have k2 : (p.rt:ℝ)/2^41*(65/64)*(R/2^97 + (m2/2^56*(p.rx/2^41) + m1/2^56*(p.ry/2^41))) = (p.rt*65*(R + (m2*p.rx + m1*p.ry))/2^47)/2^97 := by ring
  rw [k1, k2]
  have k3 : (n1:ℝ)/2^56*((A1 - p.x)/2^41) + n2/2^56*((A2 - p.y)/2^41) + (m1/2^56*(p.rx/2^41) + m2/2^56*(p.ry/2^41)) + (p.rt*p.rt*M/2^83)/2^97 + (p.rt*65*(R + (m2*p.rx + m1*p.ry))/2^47)/2^97 + 1000*(12/2^56)
      = (n1*(A1 + -p.x) + n2*(A2 + -p.y) + (m1*p.rx + m2*p.ry) + p.rt*p.rt*M/2^83 + p.rt*65*(R + (m2*p.rx + m1*p.ry))/2^47 + 12000*2^41)/2^97 := by ring
  rw [k3, div_lt_iff₀ E97]
  have k4 : (H:ℝ)/2^56*2^97 = H*2199023255552 := by ring
  rw [k4]
  generalize (p.rt:ℝ)*p.rt*M/2^83 = z1 at *; generalize (p.rt:ℝ)*65*(R + (m2*p.rx + m1*p.ry))/2^47 = z2 at *
  norm_num at *; linarith

/-! ### 무게와 덮개 나무 -/
/-- 점: 자리(1/2^41)와 무게 -/
structure At where
  x : Int
  y : Int
  w : Nat
def InsA (R : EnvR) (x y t : ℝ) (a : At) : Prop := ∀ e ∈ R.N, r1 t e*((a.x:ℝ)/2^41 - x) + r2 t e*((a.y:ℝ)/2^41 - y) < R.h
open Classical in
/-- 자세가 순하게 안쪽에 품은 점들의 무게 -/
noncomputable def wt (R : EnvR) (x y t : ℝ) : List At → Nat
  | [] => 0
  | a::l => (if InsA R x y t a then a.w else 0) + wt R x y t l
def allE (p : PC) (H A1 A2 : Int) : List (Int × Int) → Bool
  | [] => true
  | n::N => insE p H A1 A2 n.1 n.2 && allE p H A1 A2 N
def dropN {α : Type} : Nat → List α → List α
  | 0, l => l
  | _+1, [] => []
  | n+1, _::l => dropN n l
/-- 건너뛰는 수의 목록으로 점을 골라 무게를 더한다 -/
def wsum (p : PC) (H : Int) (N : List (Int × Int)) : List Nat → List At → Nat → (Nat → Bool) → Bool
  | [], _, W, k => k W
  | s::l, A, W, k => match dropN s A with
    | [] => false
    | a::A => allE p H a.x a.y N && Cert.fN (Nat.add W a.w) fun W => wsum p H N l A W k
theorem wt_drop (R x y t) (n : Nat) (A : List At) : wt R x y t (dropN n A) ≤ wt R x y t A := by
  induction n generalizing A with
  | zero => exact le_rfl
  | succ n ih => cases A with
    | nil => exact le_rfl
    | cons a A => exact (ih A).trans (by simp only [wt]; omega)
theorem mem_drop {α : Type} {a : α} (n : Nat) {A : List α} (h : a ∈ dropN n A) : a ∈ A := by
  induction n generalizing A with
  | zero => exact h
  | succ n ih => cases A with
    | nil => exact h
    | cons b A => exact List.mem_cons_of_mem _ (ih h)
def AtOK (A : List At) : Prop := ∀ a ∈ A, |(a.x:ℝ)| ≤ 2^46 ∧ |(a.y:ℝ)| ≤ 2^46
def atOK : List At → Bool
  | [] => true
  | a::A => ile (ab a.x) 70368744177664 && ile (ab a.y) 70368744177664 && atOK A
theorem atOK_ok {A} (h : atOK A = true) : AtOK A := by
  induction A with
  | nil => intro a h; simp at h
  | cons b A ih =>
    simp only [atOK, Bool.and_eq_true] at h
    intro a ha; rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨(ab_le h.1.1).trans (by norm_num), (ab_le h.1.2).trans (by norm_num)⟩
    · exact ih h.2 a ha
/-- 돌린 벡터의 목록 -/
def rotL (p : PC) : List (Int × Int) → (List (Int × Int) → Bool) → Bool
  | [], k => k []
  | v::l, k => fP (ro1 p v) (ro2 p v) fun a b => rotL p l fun l => k ((a, b)::l)
def rotP (p : PC) (l : List (Int × Int)) : List (Int × Int) := l.map fun v => (ro1 p v, ro2 p v)
theorem rotL_eq (p l k) : rotL p l k = k (rotP p l) := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => simp only [rotL, fP, fI_eq, ih, rotP, List.map_cons]
theorem ro_cs {p q : PC} (h1 : p.c = q.c) (h2 : p.s = q.s) (v) : ro1 p v = ro1 q v ∧ ro2 p v = ro2 q v := by simp only [ro1, ro2, h1, h2, and_self]
theorem rotP_cs {p q : PC} (h1 : p.c = q.c) (h2 : p.s = q.s) (l) : rotP p l = rotP q l := by simp only [rotP, (ro_cs h1 h2 _).1, (ro_cs h1 h2 _).2]

theorem allE_ok {E R} (hE : EnvOK E R) (hl : E.N.length = R.N.length) {p : PC} (hp : PCok p) (rt : (p.rt:ℝ) ≤ 2^39) {x y t : ℝ} (hi : In p x y t) {a : At}
    (h1 : |(a.x:ℝ)| ≤ 2^46 ∧ |(a.y:ℝ)| ≤ 2^46) (h : allE p E.H a.x a.y (rotP p E.N) = true) : InsA R x y t a := by
  have key : ∀ l : List (Int × Int), allE p E.H a.x a.y (rotP p l) = true → ∀ n ∈ l, insE p E.H a.x a.y (ro1 p n) (ro2 p n) = true := by
    intro l
    induction l with
    | nil => intro _ n h; simp at h
    | cons b l ih =>
      intro h n hn
      simp only [rotP, List.map_cons, allE, Bool.and_eq_true] at h
      rcases List.mem_cons.1 hn with rfl | hn
      exacts [h.1, ih h.2 n hn]
  intro e he
  obtain ⟨i, hi', rfl⟩ := List.mem_iff_getElem.1 he
  have q : E.N[i]? = some (E.N[i]'(by rw [hl]; exact hi')) := List.getElem?_eq_getElem _
  obtain ⟨b, b1, b2⟩ := hE.hN i _ q
  rw [List.getElem?_eq_getElem hi'] at b1
  obtain rfl := Option.some.inj b1
  exact insE_ok hp rt hi b2 hE.hH h1.1 h1.2 (key _ h _ (List.mem_of_getElem? q))
theorem wsum_ok {E R} (hE : EnvOK E R) (hl : E.N.length = R.N.length) {p : PC} (hp : PCok p) (rt : (p.rt:ℝ) ≤ 2^39) {x y t : ℝ} (hi : In p x y t) {l A W k}
    (hA : AtOK A) (h : wsum p E.H (rotP p E.N) l A W k = true) : ∃ W', k W' = true ∧ W' ≤ W + wt R x y t A := by
  induction l generalizing A W with
  | nil => exact ⟨W, h, Nat.le_add_right _ _⟩
  | cons s l ih =>
    have d := wt_drop R x y t s A
    have m := fun a => mem_drop (a := a) s (A := A)
    unfold wsum at h
    generalize dropN s A = B at *
    cases B with
    | nil => simp at h
    | cons a B =>
      simp only [Bool.and_eq_true, Cert.fN_eq] at h
      have i := allE_ok hE hl hp rt hi (hA a (m a (List.mem_cons_self ..))) h.1
      obtain ⟨W', h1, h2⟩ := ih (fun b hb => hA b (m b (List.mem_cons_of_mem _ hb))) h.2
      refine ⟨W', h1, h2.trans ?_⟩
      simp only [wt, if_pos i] at d
      have : Nat.add W a.w = W + a.w := rfl
      omega

inductive XT
  | bx (v : Int) (A B : XT)
  | cy (v : Int) (A B : XT)
  | out (v k : Nat)
  | at (l : List Nat)
  | rp (r s : Nat) (l : List Nat)
/-- 덮개의 자료: 점, 칸, need, low, 회전 주기의 아래 어림(1/2^40) -/
structure CV where
  A : List At
  reps : List Bx
  need : Nat
  low : Nat
  per : Int
def mkQ (b : Bx) (t rt c s : Int) (k : PC → Bool) : Bool :=
  fP (b.x0 ∔ b.x1) (b.x1 ∔ ∸b.x0) fun x rx => fP (b.y0 ∔ b.y1) (b.y1 ∔ ∸b.y0) fun y ry =>
  ng rx || ng ry || (ile (ab x) 70368744177664 && ile (ab y) 70368744177664 && ile rx 70368744177664 && ile ry 70368744177664 && k ⟨x, y, t, rx, ry, rt, c, s⟩)
def rpOK (b c : Bx) (P : Int) (s : Nat) : Bool := ile c.x0 b.x0 && ile b.x1 c.x1 && ile c.y0 b.y0 && ile b.y1 c.y1 && match s with
  | 0 => ile c.t0 b.t0 && ile b.t1 c.t1
  | 1 => ile c.t0 (b.t0 ∔ ∸P ∔ -1) && ile (b.t1 ∔ ∸P) c.t1
  | _ => ile c.t0 (b.t0 ∔ P) && ile (b.t1 ∔ P ∔ 1) c.t1
def chkX (E : Env) (D : CV) (N V : List (Int × Int)) (t rt c s : Int) : XT → Bx → Bool
  | .bx v A B, b => chkX E D N V t rt c s A ⟨b.x0, v, b.y0, b.y1, b.t0, b.t1⟩ && chkX E D N V t rt c s B ⟨v, b.x1, b.y0, b.y1, b.t0, b.t1⟩
  | .cy v A B, b => chkX E D N V t rt c s A ⟨b.x0, b.x1, b.y0, v, b.t0, b.t1⟩ && chkX E D N V t rt c s B ⟨b.x0, b.x1, v, b.y1, b.t0, b.t1⟩
  | .out v k, b => mkQ b t rt c s fun p => nth V v fun w => nth E.W k fun u => wallR p u w.1 w.2 fun a b c d => ng (d ∔ ab a ⋆ p.rx ∔ ab b ⋆ p.ry ∔ ab c ⋆ p.rt)
  | .at l, b => mkQ b t rt c s fun p => wsum p E.H N l D.A 0 fun W => Nat.ble D.need W
  | .rp r s' l, b => (nth D.reps r fun q => rpOK b q D.per s') && mkQ b t rt c s fun p => wsum p E.H N l D.A 0 fun W => Nat.ble D.low W
def chkT (E : Env) (D : CV) (X : XT) (b : Bx) : Bool :=
  fP (b.t0 ∔ b.t1) (b.t1 ∔ ∸b.t0) fun t rt => ng rt || (ile rt 549755813888 && ile (ab t) 3298534883328 && atOK D.A && fP (cosI t) (sinI t) fun c s =>
    rotL ⟨0, 0, 0, 0, 0, 0, c, s⟩ E.N fun N => rotL ⟨0, 0, 0, 0, 0, 0, c, s⟩ E.V fun V => chkX E D N V t rt c s X b)

/-- 자세가 그릇 안 -/
def Val (R : EnvR) (x y t : ℝ) : Prop := ∀ w ∈ R.W, ∀ v ∈ R.V, w.1*(x + r1 t v) + w.2.1*(y + r2 t v) ≤ w.2.2
def Good (R : EnvR) (D : CV) (per : ℝ) (x y t : ℝ) : Prop :=
  D.need ≤ wt R x y t D.A ∨ (D.low ≤ wt R x y t D.A ∧ ∃ (r : ℕ) (c : Bx), D.reps[r]? = some c ∧ ∃ k : ℤ, InB c x y (t + k*per))

theorem mkQ_ok {b t rt c s k} {x y θ : ℝ} (h : InB b x y θ) (H : mkQ b t rt c s k = true) (g : PCok ⟨0, 0, t, 0, 0, rt, c, s⟩) (g' : In ⟨0, 0, t, 0, 0, rt, c, s⟩ 0 0 θ) :
    ∃ p, k p = true ∧ PCok p ∧ In p x y θ ∧ p.c = c ∧ p.s = s ∧ p.rt = rt := by
  simp only [mkQ, fP, fI_eq, addE, negE, Bool.or_eq_true, Bool.and_eq_true] at H
  have h1 := h.x0; have h2 := h.x1; have h3 := h.y0; have h4 := h.y1
  rcases H with (H | H) | ⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, H⟩
  · have : ((b.x1 + -b.x0 : Int):ℝ) < 0 := by exact_mod_cast ng_ok H
    push_cast at this; linarith
  · have : ((b.y1 + -b.y0 : Int):ℝ) < 0 := by exact_mod_cast ng_ok H
    push_cast at this; linarith
  · refine ⟨_, H, ⟨?_, ?_, ?_, ?_, g.rt0, ?_, ?_, g.rt1, g.hc, g.hs⟩, ⟨?_, ?_, g'.ht⟩, rfl, rfl, rfl⟩
    · exact (ab_le g1).trans (by norm_num)
    · exact (ab_le g2).trans (by norm_num)
    · push_cast; linarith
    · push_cast; linarith
    · rw [ile_iff] at g3; exact (Int.cast_le.2 g3).trans (by norm_num)
    · rw [ile_iff] at g4; exact (Int.cast_le.2 g4).trans (by norm_num)
    · push_cast; rw [abs_le]; constructor <;> linarith
    · push_cast; rw [abs_le]; constructor <;> linarith
theorem rpOK_ok {b c : Bx} {P : Int} {s} {per : ℝ} (hP : (P:ℝ) ≤ per*2^40 ∧ per*2^40 ≤ P + 1) (h : rpOK b c P s = true) {x y t : ℝ} (hb : InB b x y t) : ∃ k : ℤ, InB c x y (t + k*per) := by
  simp only [rpOK, Bool.and_eq_true, ile_iff] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have a1 := (Int.cast_le (R := ℝ)).2 h1; have a2 := (Int.cast_le (R := ℝ)).2 h2; have a3 := (Int.cast_le (R := ℝ)).2 h3; have a4 := (Int.cast_le (R := ℝ)).2 h4
  have b1 := hb.x0; have b2 := hb.x1; have b3 := hb.y0; have b4 := hb.y1; have b5 := hb.t0; have b6 := hb.t1
  split at h5 <;> simp only [Bool.and_eq_true, ile_iff, addE, negE] at h5 <;>
    (have a5 := (Int.cast_le (R := ℝ)).2 h5.1; have a6 := (Int.cast_le (R := ℝ)).2 h5.2; push_cast at a5 a6)
  · exact ⟨0, by linarith, by linarith, by linarith, by linarith, by push_cast; linarith, by push_cast; linarith⟩
  · exact ⟨-1, by linarith, by linarith, by linarith, by linarith, by push_cast; linarith [hP.1, hP.2], by push_cast; linarith [hP.1, hP.2]⟩
  · exact ⟨1, by linarith, by linarith, by linarith, by linarith, by push_cast; linarith [hP.1, hP.2], by push_cast; linarith [hP.1, hP.2]⟩

theorem chkX_ok {E R} (hE : EnvOK E R) (hl : E.N.length = R.N.length) {D : CV} {per : ℝ} (hP : (D.per:ℝ) ≤ per*2^40 ∧ per*2^40 ≤ D.per + 1) (hA : AtOK D.A) {t rt c s : Int} {q : PC} (qc : q.c = c) (qs : q.s = s)
    (rt9 : (rt:ℝ) ≤ 2^39) {x y θ : ℝ} (hv : Val R x y θ) (g : PCok ⟨0, 0, t, 0, 0, rt, c, s⟩) (g' : In ⟨0, 0, t, 0, 0, rt, c, s⟩ 0 0 θ) {X b} (hb : InB b x y θ)
    (h : chkX E D (rotP q E.N) (rotP q E.V) t rt c s X b = true) : Good R D per x y θ := by
  induction X generalizing b with
  | bx v A B ih ih' =>
    simp only [chkX, Bool.and_eq_true] at h
    rcases le_total (x*2^40) (v:ℝ) with p | p
    · exact ih (b := ⟨b.x0, v, b.y0, b.y1, b.t0, b.t1⟩) ⟨hb.x0, p, hb.y0, hb.y1, hb.t0, hb.t1⟩ h.1
    · exact ih' (b := ⟨v, b.x1, b.y0, b.y1, b.t0, b.t1⟩) ⟨p, hb.x1, hb.y0, hb.y1, hb.t0, hb.t1⟩ h.2
  | cy v A B ih ih' =>
    simp only [chkX, Bool.and_eq_true] at h
    rcases le_total (y*2^40) (v:ℝ) with p | p
    · exact ih (b := ⟨b.x0, b.x1, b.y0, v, b.t0, b.t1⟩) ⟨hb.x0, hb.x1, hb.y0, p, hb.t0, hb.t1⟩ h.1
    · exact ih' (b := ⟨b.x0, b.x1, v, b.y1, b.t0, b.t1⟩) ⟨hb.x0, hb.x1, p, hb.y1, hb.t0, hb.t1⟩ h.2
  | out v k =>
    obtain ⟨p, h, p1, p2, p3, p4, p5⟩ := mkQ_ok hb h g g'
    rw [rotP_cs (q := p) (by rw [qc, p3]) (by rw [qs, p4])] at h
    obtain ⟨w, w1, h⟩ := nth_ok h
    obtain ⟨u, u1, h⟩ := nth_ok h
    simp only [rotP, List.getElem?_map] at w1
    obtain ⟨V, v1, rfl⟩ := Option.map_eq_some_iff.1 w1
    obtain ⟨V', v2, v3⟩ := hE.hV _ _ v1
    obtain ⟨u', u2, u3, u4⟩ := hE.hW _ _ u1
    obtain ⟨a, b, c, d, h, k0⟩ := wallR_ok p1 p2 u3 u4 v3 (hv _ u2 _ v2) h
    have h := (Int.cast_lt (R := ℝ)).2 (ng_ok h)
    simp only [addE, mulE, ab_eq] at h; push_cast at h
    have := mul_abs_le (a := (a:ℝ)) p2.hx; have := mul_abs_le (a := (b:ℝ)) p2.hy; have := mul_abs_le (a := (c:ℝ)) p2.ht
    linarith
  | «at» l =>
    obtain ⟨p, h, p1, p2, p3, p4, p5⟩ := mkQ_ok hb h g g'
    rw [rotP_cs (q := p) (by rw [qc, p3]) (by rw [qs, p4])] at h
    obtain ⟨W, h1, h2⟩ := wsum_ok hE hl p1 (by rw [p5]; exact rt9) p2 hA h
    exact Or.inl ((Nat.le_of_ble_eq_true h1).trans (by simpa using h2))
  | rp r s' l =>
    simp only [chkX, Bool.and_eq_true] at h
    obtain ⟨c', c1, c2⟩ := nth_ok h.1
    obtain ⟨p, h, p1, p2, p3, p4, p5⟩ := mkQ_ok hb h.2 g g'
    rw [rotP_cs (q := p) (by rw [qc, p3]) (by rw [qs, p4])] at h
    obtain ⟨W, h1, h2⟩ := wsum_ok hE hl p1 (by rw [p5]; exact rt9) p2 hA h
    exact Or.inr ⟨(Nat.le_of_ble_eq_true h1).trans (by simpa using h2), r, c', c1, rpOK_ok hP c2 hb⟩
theorem chkT_ok {E R} (hE : EnvOK E R) (hl : E.N.length = R.N.length) {D : CV} {per : ℝ} (hP : (D.per:ℝ) ≤ per*2^40 ∧ per*2^40 ≤ D.per + 1) {X b} (h : chkT E D X b = true)
    {x y θ : ℝ} (hv : Val R x y θ) (hb : InB b x y θ) : Good R D per x y θ := by
  simp only [chkT, fP, fI_eq, rotL_eq, Bool.or_eq_true, Bool.and_eq_true] at h
  have h1 := hb.t0; have h2 := hb.t1
  rcases h with h | ⟨⟨⟨g1, g2⟩, g3⟩, h⟩
  · have := (Int.cast_lt (R := ℝ)).2 (ng_ok h)
    simp only [addE, negE] at this; push_cast at this; linarith
  · have T := trig_ok (x := b.t0 ∔ b.t1) (by rw [ile_iff, ab_eq] at g2; exact g2)
    have r9 : ((b.t1 ∔ ∸b.t0 : Int):ℝ) ≤ 2^39 := by rw [ile_iff] at g1; exact (Int.cast_le.2 g1).trans (by norm_num)
    have r0 : (0:ℝ) ≤ ((b.t1 ∔ ∸b.t0 : Int):ℝ) := by simp only [addE, negE]; push_cast; linarith
    have it : |θ*2^41 - ((b.t0 ∔ b.t1 : Int):ℝ)| ≤ ((b.t1 ∔ ∸b.t0 : Int):ℝ) := by simp only [addE, negE]; push_cast; rw [abs_le]; constructor <;> linarith
    generalize cosI (b.t0 ∔ b.t1) = c at *
    generalize sinI (b.t0 ∔ b.t1) = s at *
    generalize (b.t0 ∔ b.t1) = tt at *
    generalize (b.t1 ∔ ∸b.t0) = rr at *
    have z1 : |(((0:Int)):ℝ)| ≤ 2^46 := by rw [Int.cast_zero, abs_zero]; positivity
    have z2 : (0:ℝ) ≤ ((0:Int):ℝ) := by rw [Int.cast_zero]
    have z3 : ((0:Int):ℝ) ≤ 2^46 := by rw [Int.cast_zero]; positivity
    have z4 : |(0:ℝ)*2^41 - ((0:Int):ℝ)| ≤ ((0:Int):ℝ) := by rw [Int.cast_zero, zero_mul, sub_zero, abs_zero]
    exact chkX_ok hE hl hP (atOK_ok g3) (q := ⟨0, 0, 0, 0, 0, 0, c, s⟩) rfl rfl r9 hv ⟨z1, z1, z2, z2, r0, z3, z3, r9.trans (by norm_num), T.1, T.2⟩ ⟨z4, z4, it⟩ hb h
end Packing.J
