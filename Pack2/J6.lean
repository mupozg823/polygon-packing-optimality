import Pack2.J5
/-! 가둠 나무의 검산기. 상태는 조각마다의 칸(1/2^40 단위의 양 끝)과 짝마다 남은 변의 목록이다. -/
namespace Packing.J
open Real
open Cert (fI fI_eq)

local infixl:65 " ∔ " => Int.add
local infixl:70 " ⋆ " => Int.mul
local prefix:max "∸" => Int.neg

abbrev T3 := Int × Int × Int
/-- 조각의 칸: x0 x1 y0 y1 t0 t1 -/
structure Bx where
  x0 : Int
  x1 : Int
  y0 : Int
  y1 : Int
  t0 : Int
  t1 : Int
def fP (c r : Int) (k : Int → Int → Bool) : Bool := fI c fun c => fI r fun r => k c r
/-- 칸에서 PC 를 만든다. 비었으면 참(모순), 너무 크면 거짓 -/
def mkPC (b : Bx) (k : PC → Bool) : Bool :=
  fP (b.x0 ∔ b.x1) (b.x1 ∔ ∸b.x0) fun x rx => fP (b.y0 ∔ b.y1) (b.y1 ∔ ∸b.y0) fun y ry => fP (b.t0 ∔ b.t1) (b.t1 ∔ ∸b.t0) fun t rt =>
  ng rx || ng ry || ng rt || (Cert.ile (ab x) 70368744177664 && Cert.ile (ab y) 70368744177664 && Cert.ile rx 70368744177664 && Cert.ile ry 70368744177664
    && Cert.ile rt 2199023255552 && Cert.ile (ab t) 3298534883328 && fP (cosI t) (sinI t) fun c s => k ⟨x, y, t, rx, ry, rt, c, s⟩)

/-- 자세의 모음(조각 번호의 함수)이 칸 안 -/
structure InB (b : Bx) (x y t : ℝ) : Prop where
  x0 : (b.x0:ℝ) ≤ x*2^40
  x1 : x*2^40 ≤ b.x1
  y0 : (b.y0:ℝ) ≤ y*2^40
  y1 : y*2^40 ≤ b.y1
  t0 : (b.t0:ℝ) ≤ t*2^40
  t1 : t*2^40 ≤ b.t1

theorem ab_le {x : Int} {n : Int} (h : Cert.ile (ab x) n = true) : |(x:ℝ)| ≤ n := by
  rw [Cert.ile_iff, ab_eq] at h; exact_mod_cast h
theorem mkPC_ok {b : Bx} {x y t : ℝ} (h : InB b x y t) {k} (H : mkPC b k = true) : ∃ p, k p = true ∧ PCok p ∧ In p x y t := by
  simp only [mkPC, fP, fI_eq, addE, negE, Bool.or_eq_true, Bool.and_eq_true] at H
  have h1 := h.x0; have h2 := h.x1; have h3 := h.y0; have h4 := h.y1; have h5 := h.t0; have h6 := h.t1
  rcases H with ((H | H) | H) | ⟨⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, H⟩
  · have : ((b.x1 + -b.x0 : Int):ℝ) < 0 := by exact_mod_cast ng_ok H
    push_cast at this; linarith
  · have : ((b.y1 + -b.y0 : Int):ℝ) < 0 := by exact_mod_cast ng_ok H
    push_cast at this; linarith
  · have : ((b.t1 + -b.t0 : Int):ℝ) < 0 := by exact_mod_cast ng_ok H
    push_cast at this; linarith
  · have T := trig_ok (x := b.t0 + b.t1) (by rw [Cert.ile_iff, ab_eq] at g6; exact g6)
    refine ⟨_, H, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, T.1, T.2⟩, ⟨?_, ?_, ?_⟩⟩
    · exact (ab_le g1).trans (by norm_num)
    · exact (ab_le g2).trans (by norm_num)
    · push_cast; linarith
    · push_cast; linarith
    · push_cast; linarith
    · rw [Cert.ile_iff] at g3; exact (Int.cast_le.2 g3).trans (by norm_num)
    · rw [Cert.ile_iff] at g4; exact (Int.cast_le.2 g4).trans (by norm_num)
    · rw [Cert.ile_iff] at g5; exact (Int.cast_le.2 g5).trans (by norm_num)
    · push_cast; rw [abs_le]; constructor <;> linarith
    · push_cast; rw [abs_le]; constructor <;> linarith
    · push_cast; rw [abs_le]; constructor <;> linarith

/-! ### 목록에서 꺼내기, 일차식 -/
def nth {α : Type} : List α → Nat → (α → Bool) → Bool
  | [], _, _ => false
  | a::_, 0, k => k a
  | _::l, i+1, k => nth l i k
theorem nth_ok {α : Type} {l : List α} {i k} (h : nth l i k = true) : ∃ a, l[i]? = some a ∧ k a = true := by
  induction l generalizing i with
  | nil => simp [nth] at h
  | cons b l ih => cases i with
    | zero => exact ⟨b, rfl, h⟩
    | succ i => obtain ⟨a, h1, h2⟩ := ih h; exact ⟨a, by simpa using h1, h2⟩

def d3 (A : T3) (z : ℝ × ℝ × ℝ) : ℝ := A.1*z.1 + A.2.1*z.2.1 + A.2.2*z.2.2
noncomputable def ev : List T3 → (ℕ → ℝ × ℝ × ℝ) → ℕ → ℝ
  | [], _, _ => 0
  | A::L, Z, i => d3 A (Z i) + ev L Z (i+1)
def put1 : Nat → T3 → List T3
  | 0, A => [A]
  | i+1, A => (0, 0, 0)::put1 i A
def put2 : Nat → Nat → T3 → T3 → List T3
  | 0, 0, _, _ => []
  | 0, j+1, A, B => A::put1 j B
  | _+1, 0, _, _ => []
  | i+1, j+1, A, B => (0, 0, 0)::put2 i j A B
theorem d30 (z) : d3 (0, 0, 0) z = 0 := by simp [d3]
theorem ev_put1 (i A Z s) : ev (put1 i A) Z s = d3 A (Z (s+i)) := by
  induction i generalizing s with
  | zero => simp [put1, ev]
  | succ i ih => simp only [put1, ev, ih, d30, zero_add]; congr 2; omega
theorem ev_put2 {i j : ℕ} (h : i < j) (A B Z s) : ev (put2 i j A B) Z s = d3 A (Z (s+i)) + d3 B (Z (s+j)) := by
  induction i generalizing s j with
  | zero => obtain ⟨j, rfl⟩ : ∃ j', j = j'+1 := ⟨j-1, by omega⟩
            simp only [put2, ev, ev_put1]; congr 3; omega
  | succ i ih => obtain ⟨j, rfl⟩ : ∃ j', j = j'+1 := ⟨j-1, by omega⟩
                 simp only [put2, ev, ih (show i < j by omega), d30, zero_add]; congr 3 <;> omega

/-- 줄에 곱수를 곱해 더한다 -/
def addT (p : Int) : List T3 → List T3 → (List T3 → Bool) → Bool
  | [], A, k => k A
  | (a, b, c)::R, [], k => fI (p ⋆ a) fun a => fI (p ⋆ b) fun b => fI (p ⋆ c) fun c => addT p R [] fun T => k ((a, b, c)::T)
  | (a, b, c)::R, (a', b', c')::A, k => fI (p ⋆ a ∔ a') fun a => fI (p ⋆ b ∔ b') fun b => fI (p ⋆ c ∔ c') fun c => addT p R A fun T => k ((a, b, c)::T)
theorem addT_ok {p R A k} (h : addT p R A k = true) : ∃ T, k T = true ∧ ∀ Z s, ev T Z s = p*ev R Z s + ev A Z s := by
  induction R generalizing A k with
  | nil => exact ⟨A, h, fun Z s => by simp [ev]⟩
  | cons r R ih =>
    obtain ⟨a, b, c⟩ := r
    cases A with
    | nil =>
      simp only [addT, fI_eq] at h
      obtain ⟨T, h1, h2⟩ := ih h
      refine ⟨_, h1, fun Z s => ?_⟩
      simp only [ev, h2, d3, mulE]; push_cast; ring
    | cons a' A =>
      obtain ⟨a', b', c'⟩ := a'
      simp only [addT, fI_eq] at h
      obtain ⟨T, h1, h2⟩ := ih h
      refine ⟨_, h1, fun Z s => ?_⟩
      simp only [ev, h2, d3, mulE, addE]; push_cast; ring

abbrev Rw := List T3 × Int
def comb : List Nat → List Rw → List T3 → Int → (List T3 → Int → Bool) → Bool
  | [], _, A, C, k => k A C
  | _::_, [], A, C, k => k A C
  | 0::ps, _::Rs, A, C, k => comb ps Rs A C k
  | (p+1)::ps, R::Rs, A, C, k => fI (.ofNat (p+1)) fun q => fI (q ⋆ R.2 ∔ C) fun C => addT q R.1 A fun A => comb ps Rs A C k
theorem comb_ok {ps Rs A C k} {Z : ℕ → ℝ × ℝ × ℝ} (h : comb ps Rs A C k = true) (hR : ∀ R ∈ Rs, 0 ≤ ev R.1 Z 0 + (R.2:ℝ)) (hA : 0 ≤ ev A Z 0 + (C:ℝ)) :
    ∃ A C, k A C = true ∧ 0 ≤ ev A Z 0 + (C:ℝ) := by
  induction ps generalizing Rs A C with
  | nil => exact ⟨A, C, h, hA⟩
  | cons p ps ih =>
    cases Rs with
    | nil => cases p <;> exact ⟨A, C, h, hA⟩
    | cons R Rs =>
      cases p with
      | zero => exact ih h (fun R h => hR R (List.mem_cons_of_mem _ h)) hA
      | succ p =>
        simp only [comb, fI_eq] at h
        obtain ⟨T, h1, h2⟩ := addT_ok h
        refine ih h1 (fun R h => hR R (List.mem_cons_of_mem _ h)) ?_
        rw [h2]; have := hR R (List.mem_cons_self ..)
        have h0 : (0:ℝ) ≤ ((Int.ofNat (p+1) : Int):ℝ) := Int.cast_nonneg (Int.natCast_nonneg _)
        have := mul_nonneg h0 this
        simp only [mulE, addE]; push_cast at *; linarith

/-- 일차식의 위 끝 -/
def absS : List T3 → List PC → Int → (Int → Bool) → Bool
  | [], _, C, k => k C
  | _::_, [], _, _ => false
  | (a, b, c)::S, p::P, C, k => fI (ab a ⋆ p.rx ∔ ab b ⋆ p.ry ∔ ab c ⋆ p.rt ∔ C) fun C => absS S P C k
theorem mul_abs_le {a z r : ℝ} (h : |z| ≤ r) : a*z ≤ |a| *r := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h (abs_nonneg _))
/-- 칸 가운데에서 벗어난 양 -/
def dv (p : PC) (x y t : ℝ) : ℝ × ℝ × ℝ := (x*2^41 - p.x, y*2^41 - p.y, t*2^41 - p.t)
theorem d3_le {A : T3} {p x y t} (h : In p x y t) {z} (hz : z = dv p x y t) : d3 A z ≤ |(A.1:ℝ)| *p.rx + |(A.2.1:ℝ)| *p.ry + |(A.2.2:ℝ)| *p.rt := by
  subst hz; have := mul_abs_le (a := (A.1:ℝ)) h.hx; have := mul_abs_le (a := (A.2.1:ℝ)) h.hy; have := mul_abs_le (a := (A.2.2:ℝ)) h.ht
  simp only [d3, dv]; linarith

theorem absS_ok {S P C k} {Z : ℕ → ℝ × ℝ × ℝ} {x y t : ℕ → ℝ} {s : ℕ} (hP : ∀ i p, P[i]? = some p → PCok p ∧ In p (x (s+i)) (y (s+i)) (t (s+i)) ∧ Z (s+i) = dv p (x (s+i)) (y (s+i)) (t (s+i)))
    (h : absS S P C k = true) : ∃ G, k G = true ∧ ev S Z s + (C:ℝ) ≤ (G:ℝ) ∧
      ∀ i A p, S[i]? = some A → P[i]? = some p → ev S Z s + (C:ℝ) ≤ (G:ℝ) - (|(A.1:ℝ)| *p.rx + |(A.2.1:ℝ)| *p.ry + |(A.2.2:ℝ)| *p.rt) + d3 A (Z (s+i)) := by
  induction S generalizing P C s with
  | nil => exact ⟨C, h, by simp [ev], fun i A p h => by simp at h⟩
  | cons A S ih =>
    obtain ⟨a, b, c⟩ := A
    cases P with
    | nil => simp [absS] at h
    | cons p P =>
      simp only [absS, fI_eq] at h
      obtain ⟨G, h1, h2, h3⟩ := ih (s := s+1) (fun i q hq => by have := hP (i+1) q (by simpa using hq); rw [show s+1+i = s+(i+1) by omega]; exact this) h
      have p0 := hP 0 p rfl
      have e := d3_le (A := (a, b, c)) p0.2.1 p0.2.2
      rw [add_zero] at e
      simp only [mulE, addE, ab_eq] at h2 h3; push_cast at h2 h3
      refine ⟨G, h1, by simp only [ev]; simp only at e; linarith, fun i A q hA hq => ?_⟩
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hA hq
        subst hA hq; simp only [ev, add_zero]; linarith
      | succ i =>
        have := h3 i A q (by simpa using hA) (by simpa using hq)
        rw [show s+1+i = s+(i+1) by omega] at this
        simp only [ev]; simp only at e; linarith
end Packing.J
