import Pack2.J4
/-! 가둠 검산기의 줄(이어서): 짝, 안쪽 원 둘, 안쪽 원과 벽. -/
namespace Packing.J
open Real
open Cert (fI)

local infixl:65 " ∔ " => Int.add
local infixl:70 " ⋆ " => Int.mul
local prefix:max "∸" => Int.neg

theorem lin_err {a A z e K : ℝ} (h : |a - A| ≤ e) (hz : |z| ≤ K) : a*z ≤ A*z + e*K := by
  have e0 : 0 ≤ e := (abs_nonneg _).trans h
  have : (a - A)*z ≤ e*K := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul h hz (abs_nonneg _) e0)
  linarith
theorem abs_err {a A z e K : ℝ} (h : |a - A| ≤ e) (z0 : 0 ≤ z) (hz : z ≤ K) : |a| *z ≤ |A| *z + e*K := by
  have e0 : 0 ≤ e := (abs_nonneg _).trans h
  have h1 : |a| ≤ |A| + e := by have := abs_sub_abs_le_abs_sub a A; linarith
  have := mul_le_mul_of_nonneg_right h1 z0; have := mul_le_mul_of_nonneg_left hz e0; linarith

/-- 짝의 어림(실수) -/
theorem pair_near {n1 n2 w1 w2 h N1 N2 W1 W2 h' Dx Dy dx dy ex ey αi αj a b e : ℝ}
    (a1 : |n1 - N1| ≤ e) (a2 : |n2 - N2| ≤ e) (a3 : |h - h'| ≤ e) (b1 : |w1 - W1| ≤ e) (b2 : |w2 - W2| ≤ e)
    (m1 : |n1| ≤ 2) (m2 : |n2| ≤ 2) (k1 : |W1| ≤ 3) (k2 : |W2| ≤ 3) (hi : |αi| ≤ a) (hj : |αj| ≤ b) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (ha : a ≤ 1) (hb : b ≤ 1)
    (hx : |dx| ≤ ex) (hy : |dy| ≤ ey) (hex : ex ≤ 64) (hey : ey ≤ 64) (hDx : |Dx| ≤ 64) (hDy : |Dy| ≤ 64)
    (H0 : ∀ M M', -(n1*w1 + n2*w2) ≤ M → 0 ≤ M → |n1| *ex + |n2| *ey - (n1*Dx + n2*Dy) ≤ M' → 0 ≤ M' →
      0 ≤ n1*dx + n2*dy + αi*((n1*Dy - n2*Dx) - (n2*w1 - n1*w2)) + αj*(n2*w1 - n1*w2) + ((n1*Dx + n2*Dy) + (n1*w1 + n2*w2) - h)
        + 1^2*((a+b)^2/2*M + (a+b)^3/6*|n2*w1 - n1*w2| + a*(|n2| *ex + |n1| *ey) + a^2/2*M' + a^3/6*(|n1*Dy - n2*Dx| + (|n2| *ex + |n1| *ey)))) :
    0 ≤ N1*dx + N2*dy + αi*((N1*Dy - N2*Dx) - (N2*W1 - N1*W2)) + αj*(N2*W1 - N1*W2) + ((N1*Dx + N2*Dy) + (N1*W1 + N2*W2) - h')
        + ((a+b)^2/2*max (-(N1*W1 + N2*W2)) 0 + (a+b)^3/6*|N2*W1 - N1*W2| + a*(|N2| *ex + |N1| *ey) + a^2/2*max (|N1| *ex + |N2| *ey - (N1*Dx + N2*Dy)) 0
          + a^3/6*(|N1*Dy - N2*Dx| + (|N2| *ex + |N1| *ey))) + 1300*e := by
  have e0 : 0 ≤ e := (abs_nonneg _).trans a1
  have x0 : 0 ≤ ex := (abs_nonneg _).trans hx
  have y0 : 0 ≤ ey := (abs_nonneg _).trans hy
  have q1 := abs_le.1 (abs_mul_near a1 b1 m1 k1); have q2 := abs_le.1 (abs_mul_near a2 b2 m2 k2)
  have q3 := abs_le.1 (abs_mul_near a2 b1 m2 k1); have q4 := abs_le.1 (abs_mul_near a1 b2 m1 k2)
  have g1 := abs_err a1 x0 hex; have g2 := abs_err a2 y0 hey; have g3 := abs_err a2 x0 hex; have g4 := abs_err a1 y0 hey
  have D1 := lin_err a1 hDx; have D2 := lin_err a2 hDy
  have a1' : |N1 - n1| ≤ e := by rw [abs_sub_comm]; exact a1
  have a2' : |N2 - n2| ≤ e := by rw [abs_sub_comm]; exact a2
  have D3 := lin_err a1' hDx; have D4 := lin_err a2' hDy
  have mM : -(n1*w1 + n2*w2) ≤ max (-(N1*W1 + N2*W2)) 0 + 10*e := by have := le_max_left (-(N1*W1 + N2*W2)) 0; linarith
  have mM' : |n1| *ex + |n2| *ey - (n1*Dx + n2*Dy) ≤ max (|N1| *ex + |N2| *ey - (N1*Dx + N2*Dy)) 0 + 256*e := by
    have := le_max_left (|N1| *ex + |N2| *ey - (N1*Dx + N2*Dy)) 0; linarith
  have key := H0 _ _ mM (by have := le_max_right (-(N1*W1 + N2*W2)) 0; linarith) mM' (by have := le_max_right (|N1| *ex + |N2| *ey - (N1*Dx + N2*Dy)) 0; linarith)
  set M := max (-(N1*W1 + N2*W2)) 0
  set M' := max (|N1| *ex + |N2| *ey - (N1*Dx + N2*Dy)) 0
  have t1 := lin_err a1 (hx.trans hex); have t2 := lin_err a2 (hy.trans hey)
  -- αi (n × D)
  have c1 : |(n1*Dy - n2*Dx) - (N1*Dy - N2*Dx)| ≤ 128*e := by
    have r1 := lin_err a1 hDy; have r2 := lin_err a2 hDx; have r3 := lin_err a1' hDy; have r4 := lin_err a2' hDx
    rw [abs_le]; constructor <;> linarith
  have c2 : |(n2*w1 - n1*w2) - (N2*W1 - N1*W2)| ≤ 10*e := by rw [abs_le]; constructor <;> linarith
  have t3 := lin_err c1 (hi.trans ha); have t4 := lin_err c2 (hj.trans hb)
  have t5 : -(αi*(n2*w1 - n1*w2)) ≤ -(αi*(N2*W1 - N1*W2)) + 10*e := by
    have := lin_err (z := αi) ((abs_sub_comm _ _).le.trans c2) (hi.trans ha); linarith only [this]
  have u1 : |n2*w1 - n1*w2| ≤ |N2*W1 - N1*W2| + 10*e := by have := abs_sub_abs_le_abs_sub (n2*w1 - n1*w2) (N2*W1 - N1*W2); linarith only [this, c2]
  have u2 : |n1*Dy - n2*Dx| ≤ |N1*Dy - N2*Dx| + 128*e := by have := abs_sub_abs_le_abs_sub (n1*Dy - n2*Dx) (N1*Dy - N2*Dx); linarith only [this, c1]
  have ab0 : 0 ≤ a + b := add_nonneg a0 b0
  have ab1 : a + b ≤ 2 := by linarith only [ha, hb]
  have s1 : (a+b)^2/2 ≤ 2 := by have : (a+b)^2 ≤ 2^2 := pow_le_pow_left₀ ab0 ab1 2; linarith only [this]
  have s2 : (a+b)^3/6 ≤ 2 := by have : (a+b)^3 ≤ 2^3 := pow_le_pow_left₀ ab0 ab1 3; linarith only [this]
  have s3 : a^2/2 ≤ 1 := by have : a^2 ≤ 1 := pow_le_one₀ a0 ha; linarith only [this]
  have s4 : a^3/6 ≤ 1 := by have : a^3 ≤ 1 := pow_le_one₀ a0 ha; linarith only [this]
  have e10 : 0 ≤ 10*e := by linarith only [e0]
  have v1 := mul_le_mul_of_nonneg_right s1 e10
  have v2 := mul_le_mul_of_nonneg_left u1 (show 0 ≤ (a+b)^3/6 by positivity)
  have v3 := mul_le_mul_of_nonneg_right s2 e10
  have v4 := mul_le_mul_of_nonneg_left (show |n2| *ex + |n1| *ey ≤ |N2| *ex + |N1| *ey + 128*e by linarith only [g3, g4]) a0
  have v5 := mul_le_mul_of_nonneg_right ha (show 0 ≤ 128*e by linarith only [e0])
  have v6 := mul_le_mul_of_nonneg_right s3 (show 0 ≤ 256*e by linarith only [e0])
  have v7 := mul_le_mul_of_nonneg_left (show |n1*Dy - n2*Dx| + (|n2| *ex + |n1| *ey) ≤ |N1*Dy - N2*Dx| + (|N2| *ex + |N1| *ey) + 256*e by linarith only [g3, g4, u2]) (show 0 ≤ a^3/6 by positivity)
  have v8 := mul_le_mul_of_nonneg_right s4 (show 0 ≤ 256*e by linarith only [e0])
  have t8 := (abs_le.1 a3).1
  have q1' := q1.2; have q2' := q2.2
  linarith only [key, t1, t2, t3, t4, t5, t8, D1, D2, q1', q2', v1, v2, v3, v4, v5, v6, v7, v8, e0]

/-- 짝의 줄: 0 ≤ a (δxj - δxi) + b (δyj - δyi) + c αi + d αj + C -/
def pairR (p q : PC) (H n1 n2 w1 w2 : Int) (k : Int → Int → Int → Int → Int → Bool) : Bool :=
  fI (q.x ∔ ∸p.x) fun X => fI (q.y ∔ ∸p.y) fun Y => fI (p.rx ∔ q.rx) fun ex => fI (p.ry ∔ q.ry) fun ey => fI (p.rt ∔ q.rt) fun y =>
  fI (n1 ⋆ w1 ∔ n2 ⋆ w2) fun mu => fI (n2 ⋆ w1 ∔ ∸(n1 ⋆ w2)) fun mp => fI (n1 ⋆ X ∔ n2 ⋆ Y) fun q0 => fI (n1 ⋆ Y ∔ ∸(n2 ⋆ X)) fun q1 =>
  fI (ab n1 ⋆ ex ∔ ab n2 ⋆ ey) fun b0 => fI (ab n2 ⋆ ex ∔ ab n1 ⋆ ey) fun b1 =>
  k (n1 ⋆ 72057594037927936) (n2 ⋆ 72057594037927936) (q1 ⋆ 32768 ∔ ∸mp) mp
    (q0 ⋆ 72057594037927936 ∔ mu ⋆ 2199023255552 ∔ ∸(H ⋆ 158456325028528675187087900672) ∔ p.rt ⋆ b1 ⋆ 32768
      ∔ sh (y ⋆ y ⋆ (281474976710656 ⋆ po (∸mu) ∔ 43 ⋆ y ⋆ ab mp) ∔ p.rt ⋆ p.rt ⋆ (9223372036854775808 ⋆ po (b0 ∔ ∸q0) ∔ 1409024 ⋆ p.rt ⋆ (ab q1 ∔ b1))) 90 ∔ 1 ∔ SL)

theorem max_div (a b : ℝ) {c : ℝ} (c0 : 0 < c) (h : a = b/c) : max a 0 = max b 0/c := by
  rw [h, ← max_div_div_right c0.le, zero_div]
theorem abs_dv (a b : ℝ) {c : ℝ} (c0 : 0 < c) (h : a = b/c) : |a| = |b|/c := by rw [h, abs_div, abs_of_pos c0]

/-- 정수 식과 실수 식을 잇는 순전한 셈. 이름을 뽑아 큰 수의 셈을 한 번만 한다 -/
theorem pair_int {A1 A2 A3 A4 A5 ra y Q mu q0 b1 H M M' P' R' : ℝ}
    (key : 0 ≤ A1/2^97 + A2/2^97 + (A3/2^138 - A4/2^153) + A5/2^153 + (q0/2^97 + mu/2^112 - H/2^56)
      + ((y/2^41)^2/2*(M/2^112) + (y/2^41)^3/6*(P'/2^112) + ra/2^41*(b1/2^97) + (ra/2^41)^2/2*(M'/2^97) + (ra/2^41)^3/6*(R'/2^97 + b1/2^97)) + 1300*(12/2^56))
    (up : (y*y*(281474976710656*M + 43*y*P') + ra*ra*(9223372036854775808*M' + 1409024*ra*(R' + b1)))/2^90 ≤ Q)
    (h1 : 0 ≤ y^3*P') (h2 : 0 ≤ ra^3*(R' + b1)) :
    0 ≤ A1*2^56 + A2*2^56 + (A3*32768 - A4) + A5 + (q0*72057594037927936 + mu*2199023255552 + -(H*158456325028528675187087900672) + ra*b1*32768 + Q + 2596148429267413814265248164610048) := by
  have := mul_nonneg key (show (0:ℝ) ≤ 2^153 by positivity)
  norm_num at *
  nlinarith

theorem PCok.dxy {p q : PC} (hp : PCok p) (hq : PCok q) :
    |((q.x:ℝ) - p.x)/2^41| ≤ 64 ∧ |((q.y:ℝ) - p.y)/2^41| ≤ 64 ∧ ((p.rx:ℝ) + q.rx)/2^41 ≤ 64 ∧ ((p.ry:ℝ) + q.ry)/2^41 ≤ 64 := by
  have h41 : (0:ℝ) < 2^41 := by positivity
  have a1 := abs_le.1 hp.hx; have a2 := abs_le.1 hq.hx; have a3 := abs_le.1 hp.hy; have a4 := abs_le.1 hq.hy
  have b1 := hp.rx1; have b2 := hq.rx1; have b3 := hp.ry1; have b4 := hq.ry1
  refine ⟨?_, ?_, div41 ?_, div41 ?_⟩
  · rw [abs_div, abs_of_pos h41]; refine div41 (abs_le.2 ⟨?_, ?_⟩) <;> norm_num at * <;> linarith
  · rw [abs_div, abs_of_pos h41]; refine div41 (abs_le.2 ⟨?_, ?_⟩) <;> norm_num at * <;> linarith
  · norm_num at *; linarith
  · norm_num at *; linarith

set_option maxRecDepth 8000 in
theorem pairR_ok {p q : PC} (hp : PCok p) (hq : PCok q) {xi yi ti xj yj tj : ℝ} (hi : In p xi yi ti) (hj : In q xj yj tj)
    {N V : ℝ × ℝ} {N' V' : Int × Int} (hN : Ap N N') (hV : Ap V V') {h : ℝ} {H : Int} (hH : |h*2^56 - (H:ℝ)| ≤ 1)
    (B : h ≤ r1 ti N*(xj - xi + r1 tj V) + r2 ti N*(yj - yi + r2 tj V)) {k}
    (hk : pairR p q H (ro1 p N') (ro2 p N') (ro1 q V') (ro2 q V') k = true) :
    ∃ a b c d e, k a b c d e = true ∧ (0:ℝ) ≤ a*((xj*2^41 - q.x) - (xi*2^41 - p.x)) + b*((yj*2^41 - q.y) - (yi*2^41 - p.y)) + c*(ti*2^41 - p.t) + d*(tj*2^41 - q.t) + e := by
  simp only [pairR, Cert.fI_eq] at hk
  refine ⟨_, _, _, _, _, hk, ?_⟩
  obtain ⟨n1, n2, n3, n4⟩ := ro_near hp hN
  obtain ⟨w1, w2, w3, w4⟩ := ro_near hq hV
  obtain ⟨d1, d2, d3, d4⟩ := hp.dxy hq
  have e1 : (12:ℝ)/2^56 ≤ 1 := by norm_num
  have H' : |h - (H:ℝ)/2^56| ≤ 12/2^56 := by
    have e : h - (H:ℝ)/2^56 = (h*2^56 - H)/2^56 := by field_simp
    rw [e, abs_div, abs_of_pos (show (0:ℝ) < 2^56 by positivity)]; gcongr; exact hH.trans (by norm_num)
  have a0 : (0:ℝ) ≤ (p.rt:ℝ)/2^41 := div_nonneg hp.rt0 (by positivity)
  have b0 : (0:ℝ) ≤ (q.rt:ℝ)/2^41 := div_nonneg hq.rt0 (by positivity)
  have dX : |(xj - (q.x:ℝ)/2^41) - (xi - (p.x:ℝ)/2^41)| ≤ ((p.rx:ℝ) + q.rx)/2^41 := by
    have := abs_sub (xj - (q.x:ℝ)/2^41) (xi - (p.x:ℝ)/2^41); have := hi.dx; have := hj.dx; rw [add_div]; linarith
  have dY : |(yj - (q.y:ℝ)/2^41) - (yi - (p.y:ℝ)/2^41)| ≤ ((p.ry:ℝ) + q.ry)/2^41 := by
    have := abs_sub (yj - (q.y:ℝ)/2^41) (yi - (p.y:ℝ)/2^41); have := hi.dy; have := hj.dy; rw [add_div]; linarith
  have key := pair_near n1 n2 H' w1 w2 n3 n4 (near3 w1 w3 e1) (near3 w2 w4 e1) hi.dt hj.dt a0 b0
    (div41 (by have := hp.rt1; linarith)) (div41 (by have := hq.rt1; linarith)) dX dY d3 d4 d1 d2
    (fun M M' h1 h2 h3 h4 => pair_lin (l := 1) (by rw [one_mul]; exact hi.dt) (by rw [one_mul]; exact hj.dt) zero_le_one le_rfl a0 b0
      (by rw [one_mul]; exact dX) (by rw [one_mul]; exact dY) ((abs_nonneg _).trans dX) ((abs_nonneg _).trans dY)
      (by
        have e2 : ((q.x:ℝ) - p.x)/2^41 + ((xj - (q.x:ℝ)/2^41) - (xi - (p.x:ℝ)/2^41)) = xj - xi := by ring
        have e3 : ((q.y:ℝ) - p.y)/2^41 + ((yj - (q.y:ℝ)/2^41) - (yi - (p.y:ℝ)/2^41)) = yj - yi := by ring
        rw [e2, e3, add_sub_cancel, add_sub_cancel]; exact B) h1 h2 h3 h4)
  clear B n1 n2 n3 n4 w1 w2 w3 w4 d1 d2 d3 d4 H' dX dY hN hV
  have ra0 := hp.rt0; have rb0 := hq.rt0; have rx0 := hp.rx0; have rx0' := hq.rx0; have ry0 := hp.ry0; have ry0' := hq.ry0
  clear hp hq hi hj a0 b0 e1 hH
  generalize ro1 p N' = n1 at *; generalize ro2 p N' = n2 at *; generalize ro1 q V' = w1 at *; generalize ro2 q V' = w2 at *
  have up := sh_up ((p.rt ∔ q.rt) ⋆ (p.rt ∔ q.rt) ⋆ (281474976710656 ⋆ po (∸(n1 ⋆ w1 ∔ n2 ⋆ w2)) ∔ 43 ⋆ (p.rt ∔ q.rt) ⋆ ab (n2 ⋆ w1 ∔ ∸(n1 ⋆ w2)))
    ∔ p.rt ⋆ p.rt ⋆ (9223372036854775808 ⋆ po ((ab n1 ⋆ (p.rx ∔ q.rx) ∔ ab n2 ⋆ (p.ry ∔ q.ry)) ∔ ∸(n1 ⋆ (q.x ∔ ∸p.x) ∔ n2 ⋆ (q.y ∔ ∸p.y)))
      ∔ 1409024 ⋆ p.rt ⋆ (ab (n1 ⋆ (q.y ∔ ∸p.y) ∔ ∸(n2 ⋆ (q.x ∔ ∸p.x))) ∔ (ab n2 ⋆ (p.rx ∔ q.rx) ∔ ab n1 ⋆ (p.ry ∔ q.ry)))))
  generalize sh _ 90 = Q at *
  simp only [mulE, addE, negE, po_eq, ab_eq, SL] at *
  push_cast at *
  have E56 : (0:ℝ) < 2^112 := by positivity
  have E97 : (0:ℝ) < 2^97 := by positivity
  have g1 := max_div (-((n1:ℝ)/2^56*((w1:ℝ)/2^56) + (n2:ℝ)/2^56*((w2:ℝ)/2^56))) (-((n1:ℝ)*w1 + n2*w2)) E56 (by ring)
  have g2 := abs_dv ((n2:ℝ)/2^56*((w1:ℝ)/2^56) - (n1:ℝ)/2^56*((w2:ℝ)/2^56)) ((n2:ℝ)*w1 + -(n1*w2)) E56 (by ring)
  have g3 := max_div (|(n1:ℝ)/2^56| *(((p.rx:ℝ) + q.rx)/2^41) + |(n2:ℝ)/2^56| *(((p.ry:ℝ) + q.ry)/2^41) - ((n1:ℝ)/2^56*(((q.x:ℝ) - p.x)/2^41) + (n2:ℝ)/2^56*(((q.y:ℝ) - p.y)/2^41)))
    (|(n1:ℝ)| *(p.rx+q.rx) + |(n2:ℝ)| *(p.ry+q.ry) + -(n1*(q.x + -p.x) + n2*(q.y + -p.y))) E97 (by
      rw [abs_div, abs_div, abs_of_pos (show (0:ℝ) < 2^56 by positivity)]; ring)
  have g4 := abs_dv ((n1:ℝ)/2^56*(((q.y:ℝ) - p.y)/2^41) - (n2:ℝ)/2^56*(((q.x:ℝ) - p.x)/2^41)) ((n1:ℝ)*(q.y + -p.y) + -(n2*(q.x + -p.x))) E97 (by ring)
  rw [g1, g2, g3, g4] at key
  have b10 : (0:ℝ) ≤ |(n2:ℝ)| *(p.rx+q.rx) + |(n1:ℝ)| *(p.ry+q.ry) := by positivity
  refine (pair_int (A1 := (n1:ℝ)*((xj*2^41 - q.x) - (xi*2^41 - p.x))) (A2 := (n2:ℝ)*((yj*2^41 - q.y) - (yi*2^41 - p.y)))
    (A3 := (ti*2^41 - p.t)*((n1:ℝ)*(q.y + -p.y) + -(n2*(q.x + -p.x)))) (A4 := (ti*2^41 - p.t)*((n2:ℝ)*w1 + -(n1*w2))) (A5 := (tj*2^41 - q.t)*((n2:ℝ)*w1 + -(n1*w2)))
    (ra := p.rt) (y := (p.rt:ℝ) + q.rt) (Q := (Q:ℝ) + 1) (mu := (n1:ℝ)*w1 + n2*w2) (q0 := (n1:ℝ)*(q.x + -p.x) + n2*(q.y + -p.y)) (b1 := |(n2:ℝ)| *(p.rx+q.rx) + |(n1:ℝ)| *(p.ry+q.ry)) (H := H)
    (M := max (-((n1:ℝ)*w1 + n2*w2)) 0) (M' := max (|(n1:ℝ)| *(p.rx+q.rx) + |(n2:ℝ)| *(p.ry+q.ry) + -(n1*(q.x + -p.x) + n2*(q.y + -p.y))) 0)
    (P' := |(n2:ℝ)*w1 + -(n1*w2)|) (R' := |(n1:ℝ)*(q.y + -p.y) + -(n2*(q.x + -p.x))|) ?_ up (by positivity) (by positivity)).trans (le_of_eq ?_)
  · refine key.trans (le_of_eq ?_)
    rw [abs_div, abs_div, abs_of_pos (show (0:ℝ) < 2^56 by positivity)]; ring
  · ring

/-- 안쪽 원 둘. H4 는 4h² 의 아래 어림(1/2^82) -/
def circR (p q : PC) (H4 : Int) (k : Int → Int → Int → Bool) : Bool :=
  fI (q.x ∔ ∸p.x) fun X => fI (q.y ∔ ∸p.y) fun Y => fI (p.rx ∔ q.rx) fun ex => fI (p.ry ∔ q.ry) fun ey =>
  k (2 ⋆ X) (2 ⋆ Y) (X ⋆ X ∔ Y ⋆ Y ∔ ex ⋆ ex ∔ ey ⋆ ey ∔ ∸H4)
theorem circR_ok {p q : PC} {xi yi ti xj yj tj : ℝ} (hi : In p xi yi ti) (hj : In q xj yj tj) {h : ℝ} {H4 : Int} (hH : (H4:ℝ) ≤ 4*h^2*2^82)
    (B : 4*h^2 ≤ (xj - xi)^2 + (yj - yi)^2) {k} (hk : circR p q H4 k = true) :
    ∃ a b e, k a b e = true ∧ (0:ℝ) ≤ a*((xj*2^41 - q.x) - (xi*2^41 - p.x)) + b*((yj*2^41 - q.y) - (yi*2^41 - p.y)) + e := by
  simp only [circR, Cert.fI_eq] at hk
  refine ⟨_, _, _, hk, ?_⟩
  have dX : |(xj*2^41 - q.x) - (xi*2^41 - p.x)| ≤ (p.rx:ℝ) + q.rx := by have := abs_sub (xj*2^41 - (q.x:ℝ)) (xi*2^41 - p.x); have := hi.hx; have := hj.hx; linarith
  have dY : |(yj*2^41 - q.y) - (yi*2^41 - p.y)| ≤ (p.ry:ℝ) + q.ry := by have := abs_sub (yj*2^41 - (q.y:ℝ)) (yi*2^41 - p.y); have := hi.hy; have := hj.hy; linarith
  have := circ_lin (h := h*2^41) (Dx := (q.x:ℝ) - p.x) (Dy := (q.y:ℝ) - p.y) dX dY (by
    have := mul_le_mul_of_nonneg_right B (show (0:ℝ) ≤ (2^41)^2 by positivity); linarith)
  simp only [mulE, addE, negE]; push_cast; linarith
/-- 안쪽 원과 벽 -/
def cwR (p : PC) (u : Int × Int × Int) (H : Int) (k : Int → Int → Int → Bool) : Bool :=
  k (∸u.1) (∸u.2.1) ((u.2.2 ∔ ∸H) ⋆ 2199023255552 ∔ ∸(u.1 ⋆ p.x ∔ u.2.1 ⋆ p.y) ∔ 562949953421312)
theorem cwR_ok {p : PC} (hp : PCok p) {x y t : ℝ} (hi : In p x y t) {u : ℝ × ℝ × ℝ} {U : Int × Int × Int} (hu : Ap (u.1, u.2.1) (U.1, U.2.1)) (hH : |u.2.2*2^56 - U.2.2| ≤ 1)
    {h : ℝ} {H : Int} (hh : |h*2^56 - (H:ℝ)| ≤ 1) (B : u.1*x + u.2.1*y ≤ u.2.2 - h) {k} (hk : cwR p U H k = true) :
    ∃ a b e, k a b e = true ∧ (0:ℝ) ≤ a*(x*2^41 - p.x) + b*(y*2^41 - p.y) + e := by
  refine ⟨_, _, _, hk, ?_⟩
  have a1 := lin_err (a := (U.1:ℝ)) (A := u.1*2^56) ((abs_sub_comm _ _).le.trans hu.h1) (hp.ax hi)
  have a2 := lin_err (a := (U.2.1:ℝ)) (A := u.2.1*2^56) ((abs_sub_comm _ _).le.trans hu.h2) (hp.ay hi)
  have a3 := (abs_le.1 hH).2; have a4 := (abs_le.1 hh).1
  simp only [mulE, addE, negE]; push_cast; norm_num at *; nlinarith
end Packing.J
