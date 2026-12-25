import Pack2.K6
import Mathlib.Analysis.Convex.Radon
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
/-! 가둠 줄의 실수 쪽: 칸 안에서 쓰는 일차 상한과, 속이 서로소인 볼록 다각형 둘을 한쪽의 변이 가른다는 것.
칸의 가운데에서 회전이 α, 자리가 δ 만큼 벗어난 자세에서 벽과 짝의 여유를 일차식 + 이차 상수로 위에서 누른다.
l 은 칸을 가운데로 줄이는 비율이다(나무에서는 1, 마무리에서는 0 으로 보낸다). -/
namespace Packing.J
open Real Set

theorem rot_le {α a l X Y M : ℝ} (hα : |α| ≤ l*a) (_l0 : 0 ≤ l) (l1 : l ≤ 1) (a0 : 0 ≤ a) (hM : -X ≤ M) (M0 : 0 ≤ M) :
    cos α*X + sin α*Y ≤ X + α*Y + l^2*(a^2/2*M + a^3/6*|Y|) := by
  have h2 : α^2 ≤ l^2*a^2 := by rw [← sq_abs α, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hα 2
  have h3 : |α|^3 ≤ l^2*a^3 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hα 3
    have e : (l*a)^3 = l*(l^2*a^3) := by ring
    have p : 0 ≤ l^2*a^3 := by positivity
    rw [e] at this; nlinarith
  have c1 := cos_le_one α
  have c2 := one_sub_sq_div_two_le_cos (x := α)
  have p1 : cos α*X ≤ X + l^2*(a^2/2*M) := by
    have : (1 - cos α)*(-X) ≤ (1 - cos α)*M := mul_le_mul_of_nonneg_left hM (by linarith)
    have : (1 - cos α)*M ≤ (l^2*a^2/2)*M := mul_le_mul_of_nonneg_right (by linarith) M0
    linarith
  have p2 : sin α*Y ≤ α*Y + l^2*(a^3/6*|Y|) := by
    have h := abs_sub_sin_le α
    have : (sin α - α)*Y ≤ |α|^3/6*|Y| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_sub_comm]; exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
    have : |α|^3/6*|Y| ≤ (l^2*a^3/6)*|Y| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    linarith
  linarith

/-- 각 θ 로 돌린 벡터 -/
noncomputable def r1 (θ : ℝ) (p : ℝ × ℝ) : ℝ := cos θ*p.1 - sin θ*p.2
noncomputable def r2 (θ : ℝ) (p : ℝ × ℝ) : ℝ := sin θ*p.1 + cos θ*p.2
theorem r1_add (t α p) : r1 (t+α) p = cos α*r1 t p - sin α*r2 t p := by simp only [r1, r2, cos_add, sin_add]; ring
theorem r2_add (t α p) : r2 (t+α) p = cos α*r2 t p + sin α*r1 t p := by simp only [r1, r2, cos_add, sin_add]; ring

/-- 벽: 꼭짓점이 벽 안쪽이면 -/
theorem wall_lin {u1 u2 H mx my dx dy t α a l M : ℝ} {V : ℝ × ℝ} (hα : |α| ≤ l*a) (l0 : 0 ≤ l) (l1 : l ≤ 1) (a0 : 0 ≤ a)
    (h : u1*(mx+dx + r1 (t+α) V) + u2*(my+dy + r2 (t+α) V) ≤ H) (hM : u1*r1 t V + u2*r2 t V ≤ M) (M0 : 0 ≤ M) :
    0 ≤ -u1*dx - u2*dy - α*(u2*r1 t V - u1*r2 t V) + (H - u1*mx - u2*my - (u1*r1 t V + u2*r2 t V))
      + l^2*(a^2/2*M + a^3/6*|u2*r1 t V - u1*r2 t V|) := by
  have := rot_le (X := -(u1*r1 t V + u2*r2 t V)) (Y := -(u2*r1 t V - u1*r2 t V)) hα l0 l1 a0 (by linarith) M0
  rw [abs_neg] at this; rw [r1_add, r2_add] at h; linarith

/-- 짝: 조각 i 의 변(법선 N, 받침 h)이 조각 j 의 꼭짓점 V 를 바깥에 두면. ν = R(ti)N, w = R(tj)V, D = mj - mi, δ = dj - di -/
theorem pair_lin {h Dx Dy dx dy ex ey ti tj αi αj a b l M M' : ℝ} {N V : ℝ × ℝ} (hi : |αi| ≤ l*a) (hj : |αj| ≤ l*b) (l0 : 0 ≤ l) (l1 : l ≤ 1)
    (a0 : 0 ≤ a) (b0 : 0 ≤ b) (hx : |dx| ≤ l*ex) (hy : |dy| ≤ l*ey) (x0 : 0 ≤ ex) (y0 : 0 ≤ ey)
    (H : h ≤ r1 (ti+αi) N*(Dx+dx + r1 (tj+αj) V) + r2 (ti+αi) N*(Dy+dy + r2 (tj+αj) V))
    (hM : -(r1 ti N*r1 tj V + r2 ti N*r2 tj V) ≤ M) (M0 : 0 ≤ M)
    (hM' : |r1 ti N| *ex + |r2 ti N| *ey - (r1 ti N*Dx + r2 ti N*Dy) ≤ M') (M0' : 0 ≤ M') :
    0 ≤ r1 ti N*dx + r2 ti N*dy + αi*((r1 ti N*Dy - r2 ti N*Dx) - (r2 ti N*r1 tj V - r1 ti N*r2 tj V)) + αj*(r2 ti N*r1 tj V - r1 ti N*r2 tj V)
      + ((r1 ti N*Dx + r2 ti N*Dy) + (r1 ti N*r1 tj V + r2 ti N*r2 tj V) - h)
      + l^2*((a+b)^2/2*M + (a+b)^3/6*|r2 ti N*r1 tj V - r1 ti N*r2 tj V| + a*(|r2 ti N| *ex + |r1 ti N| *ey) + a^2/2*M'
        + a^3/6*(|r1 ti N*Dy - r2 ti N*Dx| + (|r2 ti N| *ex + |r1 ti N| *ey))) := by
  have hγ : |αj - αi| ≤ l*(a+b) := by have := abs_sub αj αi; linarith
  have A := rot_le (X := r1 ti N*r1 tj V + r2 ti N*r2 tj V) (Y := r2 ti N*r1 tj V - r1 ti N*r2 tj V) hγ l0 l1 (by linarith) hM M0
  have abx : |r1 ti N*dx| ≤ l*(|r1 ti N| *ex) := by rw [abs_mul]; have := mul_le_mul_of_nonneg_left hx (abs_nonneg (r1 ti N)); linarith
  have aby : |r2 ti N*dy| ≤ l*(|r2 ti N| *ey) := by rw [abs_mul]; have := mul_le_mul_of_nonneg_left hy (abs_nonneg (r2 ti N)); linarith
  have abx' : |r2 ti N*dx| ≤ l*(|r2 ti N| *ex) := by rw [abs_mul]; have := mul_le_mul_of_nonneg_left hx (abs_nonneg (r2 ti N)); linarith
  have aby' : |r1 ti N*dy| ≤ l*(|r1 ti N| *ey) := by rw [abs_mul]; have := mul_le_mul_of_nonneg_left hy (abs_nonneg (r1 ti N)); linarith
  have px : 0 ≤ |r1 ti N| *ex := by positivity
  have py : 0 ≤ |r2 ti N| *ey := by positivity
  have px' : 0 ≤ |r2 ti N| *ex := by positivity
  have py' : 0 ≤ |r1 ti N| *ey := by positivity
  have sh : ∀ z, 0 ≤ z → l*z ≤ z := fun z hz => by nlinarith
  have B := rot_le (X := r1 ti N*(Dx+dx) + r2 ti N*(Dy+dy)) (Y := r1 ti N*(Dy+dy) - r2 ti N*(Dx+dx)) hi l0 l1 a0 (M := M') (by
    have h1 := neg_abs_le (r1 ti N*dx); have h2 := neg_abs_le (r2 ti N*dy)
    have := sh _ px; have := sh _ py; linarith) M0'
  set E := r1 ti N*dy - r2 ti N*dx with hE
  have hE1 : |E| ≤ l*(|r2 ti N| *ex + |r1 ti N| *ey) := by have := abs_sub (r1 ti N*dy) (r2 ti N*dx); rw [hE]; linarith
  have C1 : αi*E ≤ l^2*(a*(|r2 ti N| *ex + |r1 ti N| *ey)) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    have := mul_le_mul hi hE1 (abs_nonneg _) (by positivity); linarith
  have C2 : |r1 ti N*(Dy+dy) - r2 ti N*(Dx+dx)| ≤ |r1 ti N*Dy - r2 ti N*Dx| + (|r2 ti N| *ex + |r1 ti N| *ey) := by
    have e : r1 ti N*(Dy+dy) - r2 ti N*(Dx+dx) = (r1 ti N*Dy - r2 ti N*Dx) + E := by rw [hE]; ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    have := sh _ (add_nonneg px' py'); linarith
  have C3 : l^2*(a^3/6*|r1 ti N*(Dy+dy) - r2 ti N*(Dx+dx)|) ≤ l^2*(a^3/6*(|r1 ti N*Dy - r2 ti N*Dx| + (|r2 ti N| *ex + |r1 ti N| *ey))) := by
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left C2 (by positivity)) (by positivity)
  have e1 : r1 (ti+αi) N*(Dx+dx) + r2 (ti+αi) N*(Dy+dy) = cos αi*(r1 ti N*(Dx+dx) + r2 ti N*(Dy+dy)) + sin αi*(r1 ti N*(Dy+dy) - r2 ti N*(Dx+dx)) := by
    rw [r1_add, r2_add]; ring
  have e2 : r1 (ti+αi) N*r1 (tj+αj) V + r2 (ti+αi) N*r2 (tj+αj) V
      = cos (αj-αi)*(r1 ti N*r1 tj V + r2 ti N*r2 tj V) + sin (αj-αi)*(r2 ti N*r1 tj V - r1 ti N*r2 tj V) := by
    rw [r1_add, r2_add, r1_add, r2_add, cos_sub, sin_sub]; ring
  have e3 : αi*(r1 ti N*(Dy+dy) - r2 ti N*(Dx+dx)) = αi*(r1 ti N*Dy - r2 ti N*Dx) + αi*E := by rw [hE]; ring
  have H' : h ≤ (cos αi*(r1 ti N*(Dx+dx) + r2 ti N*(Dy+dy)) + sin αi*(r1 ti N*(Dy+dy) - r2 ti N*(Dx+dx)))
      + (cos (αj-αi)*(r1 ti N*r1 tj V + r2 ti N*r2 tj V) + sin (αj-αi)*(r2 ti N*r1 tj V - r1 ti N*r2 tj V)) := by
    rw [← e1, ← e2]; refine H.trans (le_of_eq ?_); ring
  clear H e1 e2 abx aby abx' aby' hE1 C2 hM hM' hx hy hi hj hγ sh
  generalize cos αi*(r1 ti N*(Dx+dx) + r2 ti N*(Dy+dy)) + sin αi*(r1 ti N*(Dy+dy) - r2 ti N*(Dx+dx)) = Q1 at *
  generalize cos (αj-αi)*(r1 ti N*r1 tj V + r2 ti N*r2 tj V) + sin (αj-αi)*(r2 ti N*r1 tj V - r1 ti N*r2 tj V) = Q2 at *
  generalize |r1 ti N*(Dy+dy) - r2 ti N*(Dx+dx)| = Q3 at *
  generalize |r1 ti N*Dy - r2 ti N*Dx| = Q4 at *
  generalize |r2 ti N*r1 tj V - r1 ti N*r2 tj V| = Q5 at *
  generalize |r2 ti N| *ex + |r1 ti N| *ey = Q6 at *
  linarith

/-- 안쪽 원 둘이 안 겹치면 -/
theorem circ_lin {h Dx Dy dx dy ex ey : ℝ} (hx : |dx| ≤ ex) (hy : |dy| ≤ ey) (H : 4*h^2 ≤ (Dx+dx)^2 + (Dy+dy)^2) :
    0 ≤ 2*Dx*dx + 2*Dy*dy + (Dx^2 + Dy^2 + ex^2 + ey^2 - 4*h^2) := by
  have h1 : dx^2 ≤ ex^2 := sq_le_sq' (by linarith [(abs_le.1 hx).1]) (abs_le.1 hx).2
  have h2 : dy^2 ≤ ey^2 := sq_le_sq' (by linarith [(abs_le.1 hy).1]) (abs_le.1 hy).2
  nlinarith

/-- 조각 i 의 어느 자리에서도 원점 둘레의 반지름 ρ 안이면, 칸 전체에서 점 (A) 이 조각의 순하게 안쪽 -/
theorem ins_lin {h X0 Y0 dx dy t α a ex ey M : ℝ} {N : ℝ × ℝ} (hα : |α| ≤ a) (a0 : 0 ≤ a) (hx : |dx| ≤ ex) (hy : |dy| ≤ ey) (x0 : 0 ≤ ex) (y0 : 0 ≤ ey)
    (hM : |r1 t N| *ex + |r2 t N| *ey - (r1 t N*X0 + r2 t N*Y0) ≤ M) (M0 : 0 ≤ M)
    (H : (r1 t N*X0 + r2 t N*Y0) + (|r1 t N| *ex + |r2 t N| *ey) + a^2/2*M + (a + a^3/6)*(|r1 t N*Y0 - r2 t N*X0| + (|r2 t N| *ex + |r1 t N| *ey)) < h) :
    r1 (t+α) N*(X0-dx) + r2 (t+α) N*(Y0-dy) < h := by
  have abx : |r1 t N*dx| ≤ |r1 t N| *ex := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  have aby : |r2 t N*dy| ≤ |r2 t N| *ey := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)
  have abx' : |r2 t N*dx| ≤ |r2 t N| *ex := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  have aby' : |r1 t N*dy| ≤ |r1 t N| *ey := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)
  have q1 := abs_le.1 abx; have q2 := abs_le.1 aby
  have B := rot_le (α := α) (a := a) (l := 1) (X := r1 t N*(X0-dx) + r2 t N*(Y0-dy)) (Y := r1 t N*(Y0-dy) - r2 t N*(X0-dx)) (by linarith) zero_le_one le_rfl a0 (M := M) (by linarith) M0
  have C2 : |r1 t N*(Y0-dy) - r2 t N*(X0-dx)| ≤ |r1 t N*Y0 - r2 t N*X0| + (|r2 t N| *ex + |r1 t N| *ey) := by
    have e : r1 t N*(Y0-dy) - r2 t N*(X0-dx) = (r1 t N*Y0 - r2 t N*X0) + (r2 t N*dx - r1 t N*dy) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    have := abs_sub (r2 t N*dx) (r1 t N*dy); linarith
  have C1 : α*(r1 t N*(Y0-dy) - r2 t N*(X0-dx)) ≤ a*(|r1 t N*Y0 - r2 t N*X0| + (|r2 t N| *ex + |r1 t N| *ey)) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]; exact mul_le_mul hα C2 (abs_nonneg _) a0
  have C3 := mul_le_mul_of_nonneg_left C2 (show 0 ≤ a^3/6 by positivity)
  have e1 : r1 (t+α) N*(X0-dx) + r2 (t+α) N*(Y0-dy) = cos α*(r1 t N*(X0-dx) + r2 t N*(Y0-dy)) + sin α*(r1 t N*(Y0-dy) - r2 t N*(X0-dx)) := by
    rw [r1_add, r2_add]; ring
  rw [e1]; linarith
end Packing.J
