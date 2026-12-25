import Pack2.J3
/-! 가둠 검산기의 줄: 칸 하나에서 벽, 짝, 안쪽 원의 일차 부등식 0 ≤ L·Z + C 를 정수로 셈한다.
Z 는 가운데에서 벗어난 양(단위 1/2^41). 어림의 오차는 SL 로 한꺼번에 덮는다. -/
namespace Packing.J
open Real
open Cert (fI)

local infixl:65 " ∔ " => Int.add
local infixl:70 " ⋆ " => Int.mul
local prefix:max "∸" => Int.neg

/-- 조각 하나의 칸: 가운데, 반지름(1/2^41), 가운데 각의 코사인과 사인(1/2^56) -/
structure PC where
  x : Int
  y : Int
  t : Int
  rx : Int
  ry : Int
  rt : Int
  c : Int
  s : Int
structure PCok (p : PC) : Prop where
  hx : |(p.x:ℝ)| ≤ 2^46
  hy : |(p.y:ℝ)| ≤ 2^46
  rx0 : (0:ℝ) ≤ p.rx
  ry0 : (0:ℝ) ≤ p.ry
  rt0 : (0:ℝ) ≤ p.rt
  rx1 : (p.rx:ℝ) ≤ 2^46
  ry1 : (p.ry:ℝ) ≤ 2^46
  rt1 : (p.rt:ℝ) ≤ 2^41
  hc : |cos ((p.t:ℝ)/2^41) - (p.c:ℝ)/2^56| ≤ 2/2^56
  hs : |sin ((p.t:ℝ)/2^41) - (p.s:ℝ)/2^56| ≤ 2/2^56
/-- 자세가 칸 안에 있다 -/
structure In (p : PC) (x y t : ℝ) : Prop where
  hx : |x*2^41 - (p.x:ℝ)| ≤ (p.rx:ℝ)
  hy : |y*2^41 - (p.y:ℝ)| ≤ (p.ry:ℝ)
  ht : |t*2^41 - (p.t:ℝ)| ≤ (p.rt:ℝ)

/-- 실수 벡터 v 를 정수 V/2^56 이 1 안으로 어림하고 크기는 2 를 넘지 않는다 -/
structure Ap (v : ℝ × ℝ) (V : Int × Int) : Prop where
  h1 : |v.1*2^56 - V.1| ≤ 1
  h2 : |v.2*2^56 - V.2| ≤ 1
  hn : v.1^2 + v.2^2 ≤ 4

def ro1 (p : PC) (v : Int × Int) : Int := sh (p.c ⋆ v.1 ∔ ∸(p.s ⋆ v.2)) 56
def ro2 (p : PC) (v : Int × Int) : Int := sh (p.s ⋆ v.1 ∔ p.c ⋆ v.2) 56
def SL : Int := 2596148429267413814265248164610048
/-- 벽 (u, H) 과 꼭짓점 v -/
def wallR (p : PC) (u : Int × Int × Int) (w1 w2 : Int) (k : Int → Int → Int → Int → Bool) : Bool :=
  fI (u.1 ⋆ w1 ∔ u.2.1 ⋆ w2) fun mu => fI (u.2.1 ⋆ w1 ∔ ∸(u.1 ⋆ w2)) fun mp =>
  k (∸(u.1 ⋆ 72057594037927936)) (∸(u.2.1 ⋆ 72057594037927936)) (∸mp)
    (u.2.2 ⋆ 158456325028528675187087900672 ∔ ∸((u.1 ⋆ p.x ∔ u.2.1 ⋆ p.y) ⋆ 72057594037927936) ∔ ∸(mu ⋆ 2199023255552)
      ∔ sh (p.rt ⋆ p.rt ⋆ (281474976710656 ⋆ po mu ∔ 43 ⋆ p.rt ⋆ ab mp)) 90 ∔ 1 ∔ SL)

theorem abs_mul_near {a a' b b' e : ℝ} (h1 : |a - a'| ≤ e) (h2 : |b - b'| ≤ e) (ha : |a| ≤ 2) (hb : |b'| ≤ 3) : |a*b - a'*b'| ≤ 5*e := by
  have : a*b - a'*b' = a*(b-b') + (a-a')*b' := by ring
  rw [this]; refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
  have e0 : 0 ≤ e := (abs_nonneg _).trans h1
  have := mul_le_mul ha h2 (abs_nonneg _) (by norm_num); have := mul_le_mul h1 hb (abs_nonneg _) e0; linarith

/-- 돌린 벡터의 어림 -/
theorem ro_near {p : PC} (hp : PCok p) {v : ℝ × ℝ} {V : Int × Int} (h : Ap v V) :
    |r1 ((p.t:ℝ)/2^41) v - (ro1 p V:ℝ)/2^56| ≤ 12/2^56 ∧ |r2 ((p.t:ℝ)/2^41) v - (ro2 p V:ℝ)/2^56| ≤ 12/2^56 ∧
    |r1 ((p.t:ℝ)/2^41) v| ≤ 2 ∧ |r2 ((p.t:ℝ)/2^41) v| ≤ 2 := by
  have v1 : |v.1| ≤ 2 := abs_le_of_sq_le_sq (by nlinarith [h.hn, sq_nonneg v.2]) (by norm_num)
  have v2 : |v.2| ≤ 2 := abs_le_of_sq_le_sq (by nlinarith [h.hn, sq_nonneg v.1]) (by norm_num)
  have n1 : |v.1 - (V.1:ℝ)/2^56| ≤ 1/2^56 := by
    have : v.1 - (V.1:ℝ)/2^56 = (v.1*2^56 - V.1)/2^56 := by field_simp
    rw [this, abs_div, abs_of_pos (show (0:ℝ) < 2^56 by positivity)]; gcongr; exact h.h1
  have n2 : |v.2 - (V.2:ℝ)/2^56| ≤ 1/2^56 := by
    have : v.2 - (V.2:ℝ)/2^56 = (v.2*2^56 - V.2)/2^56 := by field_simp
    rw [this, abs_div, abs_of_pos (show (0:ℝ) < 2^56 by positivity)]; gcongr; exact h.h2
  have hc := hp.hc; have hs := hp.hs
  set c := cos ((p.t:ℝ)/2^41) with ec; set s := sin ((p.t:ℝ)/2^41) with es
  have c1 : |c| ≤ 1 := abs_cos_le_one _
  have s1 : |s| ≤ 1 := abs_sin_le_one _
  -- 곱 하나의 오차: |a b - a' b'| ≤ |b| * 2e + |a'| * e
  have pr : ∀ {a a' b b' : ℝ}, |a| ≤ 1 → |b| ≤ 2 → |a - a'| ≤ 2/2^56 → |b - b'| ≤ 1/2^56 → |a*b - a'*b'| ≤ 11/2/2^56 := fun {a a' b b'} h1 h2 h3 h4 => by
    have e : a*b - a'*b' = a*(b-b') + b*(a-a') - (a-a')*(b-b') := by ring
    have q1 : |a*(b-b')| ≤ 1*(1/2^56) := by rw [abs_mul]; exact mul_le_mul h1 h4 (abs_nonneg _) zero_le_one
    have q2 : |b*(a-a')| ≤ 2*(2/2^56) := by rw [abs_mul]; exact mul_le_mul h2 h3 (abs_nonneg _) zero_le_two
    have q3 : |(a-a')*(b-b')| ≤ 2/2^56*(1/2^56) := by rw [abs_mul]; exact mul_le_mul h3 h4 (abs_nonneg _) (by positivity)
    rw [e]; refine (abs_sub _ _).trans ?_
    have := abs_add_le (a*(b-b')) (b*(a-a'))
    norm_num at *; linarith
  have fl : ∀ z : Int, |(z:ℝ)/2^56/2^56 - (sh z 56:ℝ)/2^56| ≤ 1/2^56 := fun z => by
    have a1 : ((sh z 56:ℝ))*2^56 ≤ z := by exact_mod_cast sh_lo z 56
    have a2 : (z:ℝ) ≤ ((sh z 56:ℝ)+1)*2^56 := by exact_mod_cast (sh_hi z 56).le
    have e : (z:ℝ)/2^56/2^56 - (sh z 56:ℝ)/2^56 = ((z:ℝ)/2^56 - (sh z 56:ℝ))/2^56 := by ring
    have b1 : (sh z 56:ℝ) ≤ z/2^56 := by rw [le_div_iff₀ (by positivity)]; exact a1
    have b2 : (z:ℝ)/2^56 ≤ (sh z 56:ℝ)+1 := by rw [div_le_iff₀ (by positivity)]; exact a2
    rw [e, abs_div, abs_of_pos (show (0:ℝ) < 2^56 by positivity)]; gcongr
    rw [abs_le]; constructor <;> linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have a := pr c1 v1 hc n1; have b := pr s1 v2 hs n2
    have d := fl (p.c*V.1 - p.s*V.2)
    have e : ro1 p V = sh (p.c*V.1 - p.s*V.2) 56 := rfl
    rw [e]; simp only [r1, ← ec, ← es]
    have x1 : (((p.c*V.1 - p.s*V.2 : Int)):ℝ)/2^56/2^56 = (p.c:ℝ)/2^56*((V.1:ℝ)/2^56) - (p.s:ℝ)/2^56*((V.2:ℝ)/2^56) := by push_cast; ring
    rw [x1] at d
    have := abs_le.1 a; have := abs_le.1 b; have := abs_le.1 d
    rw [abs_le]; norm_num at *; constructor <;> linarith
  · have a := pr s1 v1 hs n1; have b := pr c1 v2 hc n2
    have d := fl (p.s*V.1 + p.c*V.2)
    have e : ro2 p V = sh (p.s*V.1 + p.c*V.2) 56 := rfl
    rw [e]; simp only [r2, ← ec, ← es]
    have x1 : (((p.s*V.1 + p.c*V.2 : Int)):ℝ)/2^56/2^56 = (p.s:ℝ)/2^56*((V.1:ℝ)/2^56) + (p.c:ℝ)/2^56*((V.2:ℝ)/2^56) := by push_cast; ring
    rw [x1] at d
    have := abs_le.1 a; have := abs_le.1 b; have := abs_le.1 d
    rw [abs_le]; norm_num at *; constructor <;> linarith
  · have := rot_dot ((p.t:ℝ)/2^41) v v
    exact abs_le_of_sq_le_sq (by nlinarith [h.hn, sq_nonneg (r2 ((p.t:ℝ)/2^41) v)]) (by norm_num)
  · have := rot_dot ((p.t:ℝ)/2^41) v v
    exact abs_le_of_sq_le_sq (by nlinarith [h.hn, sq_nonneg (r1 ((p.t:ℝ)/2^41) v)]) (by norm_num)

/-- 벽의 어림(실수). 정확한 값의 부등식에서 어림값의 부등식으로 -/
theorem wall_near {u1 u2 H w1 w2 U1 U2 H' W1 W2 mx my dx dy α a e : ℝ} (e0 : 0 ≤ e)
    (a1 : |u1 - U1| ≤ e) (a2 : |u2 - U2| ≤ e) (a3 : |H - H'| ≤ e) (b1 : |w1 - W1| ≤ e) (b2 : |w2 - W2| ≤ e)
    (n1 : |u1| ≤ 2) (n2 : |u2| ≤ 2) (m1 : |W1| ≤ 3) (m2 : |W2| ≤ 3) (hα : |α| ≤ a) (a0 : 0 ≤ a) (ha : a ≤ 1) (hX : |mx+dx| ≤ 64) (hY : |my+dy| ≤ 64)
    (H0 : ∀ M, u1*w1 + u2*w2 ≤ M → 0 ≤ M → 0 ≤ -u1*dx - u2*dy - α*(u2*w1 - u1*w2) + (H - u1*mx - u2*my - (u1*w1 + u2*w2)) + 1^2*(a^2/2*M + a^3/6*|u2*w1 - u1*w2|)) :
    0 ≤ -U1*dx - U2*dy - α*(U2*W1 - U1*W2) + (H' - U1*mx - U2*my - (U1*W1 + U2*W2)) + (a^2/2*max (U1*W1 + U2*W2) 0 + a^3/6*|U2*W1 - U1*W2|) + 200*e := by
  have p1 := abs_mul_near a1 b1 n1 m1; have p2 := abs_mul_near a2 b2 n2 m2
  have p3 := abs_mul_near a2 b1 n2 m1; have p4 := abs_mul_near a1 b2 n1 m2
  have q1 := abs_le.1 p1; have q2 := abs_le.1 p2; have q3 := abs_le.1 p3; have q4 := abs_le.1 p4
  have mm : u1*w1 + u2*w2 ≤ max (U1*W1 + U2*W2) 0 + 10*e := by have := le_max_left (U1*W1 + U2*W2) 0; linarith
  have h := H0 _ mm (by have := le_max_right (U1*W1 + U2*W2) 0; linarith)
  set μ' := max (U1*W1 + U2*W2) 0
  have t1 : (U1 - u1)*(mx+dx) ≤ e*64 := by
    refine (le_abs_self _).trans ?_; rw [abs_mul, abs_sub_comm]; exact mul_le_mul a1 hX (abs_nonneg _) e0
  have t2 : (U2 - u2)*(my+dy) ≤ e*64 := by
    refine (le_abs_self _).trans ?_; rw [abs_mul, abs_sub_comm]; exact mul_le_mul a2 hY (abs_nonneg _) e0
  have t3 : α*((U2*W1 - U1*W2) - (u2*w1 - u1*w2)) ≤ 1*(10*e) := by
    refine (le_abs_self _).trans ?_; rw [abs_mul]
    exact mul_le_mul (hα.trans ha) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) zero_le_one
  have t4 : |u2*w1 - u1*w2| ≤ |U2*W1 - U1*W2| + 10*e := by
    have : u2*w1 - u1*w2 = (U2*W1 - U1*W2) + ((u2*w1 - U2*W1) - (u1*w2 - U1*W2)) := by ring
    rw [this]; refine (abs_add_le _ _).trans ?_; gcongr
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have s2 : a^2/2 ≤ 1 := by nlinarith
  have s3 : a^3/6 ≤ 1 := by have : a^3 ≤ 1 := pow_le_one₀ a0 ha; linarith
  have t5 := mul_le_mul_of_nonneg_left t4 (show 0 ≤ a^3/6 by positivity)
  have t6 : a^2/2*(10*e) ≤ 1*(10*e) := mul_le_mul_of_nonneg_right s2 (by positivity)
  have t7 : a^3/6*(10*e) ≤ 1*(10*e) := mul_le_mul_of_nonneg_right s3 (by positivity)
  have t8 := abs_le.1 a3
  linarith

theorem sh_up (z : Int) : (z:ℝ)/2^90 ≤ ((sh z 90 ∔ 1 : Int):ℝ) := by
  rw [div_le_iff₀ (by positivity)]
  have := (sh_hi z 90).le
  have e : (sh z 90 ∔ 1 : Int) = sh z 90 + 1 := rfl
  rw [e]; exact_mod_cast this

theorem In.dx {p : PC} {x y t : ℝ} (h : In p x y t) : |x - (p.x:ℝ)/2^41| ≤ (p.rx:ℝ)/2^41 := by
  have e : x - (p.x:ℝ)/2^41 = (x*2^41 - p.x)/2^41 := by field_simp
  rw [e, abs_div, abs_of_pos (show (0:ℝ) < 2^41 by positivity)]; gcongr; exact h.hx
theorem In.dy {p : PC} {x y t : ℝ} (h : In p x y t) : |y - (p.y:ℝ)/2^41| ≤ (p.ry:ℝ)/2^41 := by
  have e : y - (p.y:ℝ)/2^41 = (y*2^41 - p.y)/2^41 := by field_simp
  rw [e, abs_div, abs_of_pos (show (0:ℝ) < 2^41 by positivity)]; gcongr; exact h.hy
theorem In.dt {p : PC} {x y t : ℝ} (h : In p x y t) : |t - (p.t:ℝ)/2^41| ≤ (p.rt:ℝ)/2^41 := by
  have e : t - (p.t:ℝ)/2^41 = (t*2^41 - p.t)/2^41 := by field_simp
  rw [e, abs_div, abs_of_pos (show (0:ℝ) < 2^41 by positivity)]; gcongr; exact h.ht
theorem div41 {r b : ℝ} (h : r ≤ b*2^41) : r/2^41 ≤ b := by rw [div_le_iff₀ (by positivity)]; exact h
theorem PCok.ax {p : PC} (h : PCok p) {x y t : ℝ} (hi : In p x y t) : |x| ≤ 64 := by
  have a := hi.dx; have b : (p.rx:ℝ)/2^41 ≤ 32 := div41 (by have := h.rx1; norm_num at *; linarith)
  have c : |(p.x:ℝ)/2^41| ≤ 32 := by rw [abs_div, abs_of_pos (show (0:ℝ) < 2^41 by positivity)]; exact div41 (by have := h.hx; norm_num at *; linarith)
  have := abs_le.1 a; have := abs_le.1 c; rw [abs_le]; constructor <;> linarith
theorem PCok.ay {p : PC} (h : PCok p) {x y t : ℝ} (hi : In p x y t) : |y| ≤ 64 := by
  have a := hi.dy; have b : (p.ry:ℝ)/2^41 ≤ 32 := div41 (by have := h.ry1; norm_num at *; linarith)
  have c : |(p.y:ℝ)/2^41| ≤ 32 := by rw [abs_div, abs_of_pos (show (0:ℝ) < 2^41 by positivity)]; exact div41 (by have := h.hy; norm_num at *; linarith)
  have := abs_le.1 a; have := abs_le.1 c; rw [abs_le]; constructor <;> linarith

theorem near3 {a A e : ℝ} (h : |a - A| ≤ e) (ha : |a| ≤ 2) (he : e ≤ 1) : |A| ≤ 3 := by
  have := abs_le.1 h; have := abs_le.1 ha; rw [abs_le]; constructor <;> linarith
theorem Ap.near {v V} (h : Ap v V) : |v.1 - (V.1:ℝ)/2^56| ≤ 12/2^56 ∧ |v.2 - (V.2:ℝ)/2^56| ≤ 12/2^56 ∧ |v.1| ≤ 2 ∧ |v.2| ≤ 2 := by
  refine ⟨?_, ?_, abs_le_of_sq_le_sq (by nlinarith [h.hn, sq_nonneg v.2]) (by norm_num), abs_le_of_sq_le_sq (by nlinarith [h.hn, sq_nonneg v.1]) (by norm_num)⟩
  · have e : v.1 - (V.1:ℝ)/2^56 = (v.1*2^56 - V.1)/2^56 := by field_simp
    rw [e, abs_div, abs_of_pos (show (0:ℝ) < 2^56 by positivity)]; gcongr; exact h.h1.trans (by norm_num)
  · have e : v.2 - (V.2:ℝ)/2^56 = (v.2*2^56 - V.2)/2^56 := by field_simp
    rw [e, abs_div, abs_of_pos (show (0:ℝ) < 2^56 by positivity)]; gcongr; exact h.h2.trans (by norm_num)

set_option maxRecDepth 8000 in
theorem wallR_ok {p : PC} (hp : PCok p) {x y t : ℝ} (hi : In p x y t) {u : ℝ × ℝ × ℝ} {U : Int × Int × Int} (hu : Ap (u.1, u.2.1) (U.1, U.2.1)) (hH : |u.2.2*2^56 - U.2.2| ≤ 1)
    {v : ℝ × ℝ} {V : Int × Int} (hv : Ap v V) (H : u.1*(x + r1 t v) + u.2.1*(y + r2 t v) ≤ u.2.2) {k} (hk : wallR p U (ro1 p V) (ro2 p V) k = true) :
    ∃ a b c d, k a b c d = true ∧ (0:ℝ) ≤ a*(x*2^41 - p.x) + b*(y*2^41 - p.y) + c*(t*2^41 - p.t) + d := by
  simp only [wallR, Cert.fI_eq] at hk
  refine ⟨_, _, _, _, hk, ?_⟩
  obtain ⟨w1, w2, w3, w4⟩ := ro_near hp hv
  obtain ⟨u1, u2, u3, u4⟩ := hu.near
  have e1 : (12:ℝ)/2^56 ≤ 1 := by norm_num
  have H' : |u.2.2 - (U.2.2:ℝ)/2^56| ≤ 12/2^56 := by
    have e : u.2.2 - (U.2.2:ℝ)/2^56 = (u.2.2*2^56 - U.2.2)/2^56 := by field_simp
    rw [e, abs_div, abs_of_pos (show (0:ℝ) < 2^56 by positivity)]; gcongr; exact hH.trans (by norm_num)
  have a0 : (0:ℝ) ≤ (p.rt:ℝ)/2^41 := div_nonneg hp.rt0 (by positivity)
  have key := wall_near (mx := (p.x:ℝ)/2^41) (my := (p.y:ℝ)/2^41) (dx := x - (p.x:ℝ)/2^41) (dy := y - (p.y:ℝ)/2^41) (α := t - (p.t:ℝ)/2^41) (a := (p.rt:ℝ)/2^41)
    (by positivity) u1 u2 H' w1 w2 u3 u4 (near3 w1 w3 e1) (near3 w2 w4 e1) hi.dt a0 (div41 (by have := hp.rt1; linarith)) (by rw [add_sub_cancel]; exact hp.ax hi) (by rw [add_sub_cancel]; exact hp.ay hi)
    (fun M h1 h2 => wall_lin (l := 1) (by rw [one_mul]; exact hi.dt) zero_le_one le_rfl a0 (by rw [add_sub_cancel, add_sub_cancel, add_sub_cancel]; exact H) h1 h2)
  have up := sh_up (p.rt ⋆ p.rt ⋆ (281474976710656 ⋆ po (U.1 ⋆ ro1 p V ∔ U.2.1 ⋆ ro2 p V) ∔ 43 ⋆ p.rt ⋆ ab (U.2.1 ⋆ ro1 p V ∔ ∸(U.1 ⋆ ro2 p V))))
  generalize sh (p.rt ⋆ p.rt ⋆ (281474976710656 ⋆ po (U.1 ⋆ ro1 p V ∔ U.2.1 ⋆ ro2 p V) ∔ 43 ⋆ p.rt ⋆ ab (U.2.1 ⋆ ro1 p V ∔ ∸(U.1 ⋆ ro2 p V)))) 90 = Q at *
  generalize ro1 p V = W1 at *; generalize ro2 p V = W2 at *
  simp only [mulE, addE, negE, po_eq, ab_eq, SL] at *
  push_cast at *
  have m1 : max ((U.1:ℝ)/2^56*((W1:ℝ)/2^56) + (U.2.1:ℝ)/2^56*((W2:ℝ)/2^56)) 0 = max ((U.1:ℝ)*W1 + U.2.1*W2) 0/2^112 := by
    rw [← max_div_div_right (by positivity), zero_div]; congr 1; ring
  have m2 : |(U.2.1:ℝ)/2^56*((W1:ℝ)/2^56) - (U.1:ℝ)/2^56*((W2:ℝ)/2^56)| = |(U.2.1:ℝ)*W1 + -(U.1*W2)|/2^112 := by
    have e : (U.2.1:ℝ)/2^56*((W1:ℝ)/2^56) - (U.1:ℝ)/2^56*((W2:ℝ)/2^56) = ((U.2.1:ℝ)*W1 + -(U.1*W2))/2^112 := by ring
    rw [e, abs_div]; congr 1; exact abs_of_nonneg (pow_nonneg (by norm_num) _)
  rw [m1, m2] at key
  set M1 := max ((U.1:ℝ)*W1 + U.2.1*W2) 0
  set M2 := |(U.2.1:ℝ)*W1 + -(U.1*W2)|
  have M20 : 0 ≤ M2 := abs_nonneg _
  have r3 : 0 ≤ (p.rt:ℝ)^3*M2 := mul_nonneg (pow_nonneg hp.rt0 3) M20
  have := mul_nonneg key (show (0:ℝ) ≤ 2^153 by positivity)
  norm_num at *
  nlinarith
end Packing.J
