import Mathlib.Tactic
/-! 생성된 파일(exact/py/gen.py). 회전각 하나만 남은 부등식 32개. r = √2, (C,S) = (cos θ, sin θ), 0 ≤ S ≤ C.
u = tan(θ/2) = (r-1)v 로 바꾸면 분모를 없앤 식이 v ∈ [0,1] 의 Bernstein 꼴이 되고 계수가 모두 0 이상이다. -/
namespace Oct4
set_option linter.unusedVariables false

theorem param (r C S : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) :
    ∃ v w : ℝ, 0 ≤ v ∧ v ≤ 1 ∧ 0 < w ∧ w = 1+(3-2*r)*v^2 ∧ C*w = 1-(3-2*r)*v^2 ∧ S*w = 2*(r-1)*v := by
  have hC : 0 < 1 + C := by linarith
  have hrS : r*S ≤ 1 := by nlinarith [mul_nonneg hS (sub_nonneg.2 hCS), sq_nonneg (r*S-1)]
  have key : (3-2*r)*((1+r)*S/(1+C))^2 = (1-C)/(1+C) := by
    field_simp
    linear_combination hu + (S^2*(-2*r-1))*hr
  refine ⟨(1+r)*S/(1+C), 2/(1+C), by positivity, ?_, by positivity, ?_, ?_, ?_⟩
  · rw [div_le_one hC]; linarith
  · rw [key]; field_simp; ring
  · rw [key]; field_simp; ring
  · field_simp; linear_combination (-S)*hr

theorem f_a1_0 (r C S : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) :
    0 ≤ C^2*r/2 + C^2/2 + C*S*r/2 + C*S - C*r/2 - C + S^2/2 - S*r - S + r/2 + 1/2 := by
  obtain ⟨v, w, v0, v1, w0, hw, hC, hSw⟩ := param r C S hr r1 r2 hu hS hCS
  have v2 : 0 ≤ 1 - v := by linarith
  have e : (C^2*r/2 + C^2/2 + C*S*r/2 + C*S - C*r/2 - C + S^2/2 - S*r - S + r/2 + 1/2)*w^2 = (r/2)*(v^0*(1-v)^4) + (3*r - 2)*(v^1*(1-v)^3) + (2*r)*(v^2*(1-v)^2) + (4 - 2*r)*(v^3*(1-v)^1) := by
    have : (C^2*r/2 + C^2/2 + C*S*r/2 + C*S - C*r/2 - C + S^2/2 - S*r - S + r/2 + 1/2)*w^2 = (r/2 + 1/2)*(C*w)^2*(S*w)^0*w^0+(r/2 + 1)*(C*w)^1*(S*w)^1*w^0+(-r/2 - 1)*(C*w)^1*(S*w)^0*w^1+(1/2)*(C*w)^0*(S*w)^2*w^0+(-r - 1)*(C*w)^0*(S*w)^1*w^1+(r/2 + 1/2)*(C*w)^0*(S*w)^0*w^2 := by ring
    rw [this, hC, hSw, hw]
    linear_combination (6*r*v^4 + 6*r*v^3 - 10*v^4 - 7*v^3 + 2*v^2 - v)*hr
  have b0 : (0:ℝ) ≤ r/2 := by first | (norm_num; done) | linarith
  have b1 : (0:ℝ) ≤ 3*r - 2 := by first | (norm_num; done) | linarith
  have b2 : (0:ℝ) ≤ 2*r := by first | (norm_num; done) | linarith
  have b3 : (0:ℝ) ≤ 4 - 2*r := by first | (norm_num; done) | linarith
  have g : 0 ≤ (C^2*r/2 + C^2/2 + C*S*r/2 + C*S - C*r/2 - C + S^2/2 - S*r - S + r/2 + 1/2)*w^2 := by
    rw [e]
    exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg b0 (mul_nonneg (pow_nonneg v0 0) (pow_nonneg v2 4))) (mul_nonneg b1 (mul_nonneg (pow_nonneg v0 1) (pow_nonneg v2 3)))) (mul_nonneg b2 (mul_nonneg (pow_nonneg v0 2) (pow_nonneg v2 2)))) (mul_nonneg b3 (mul_nonneg (pow_nonneg v0 3) (pow_nonneg v2 1)))
  exact (mul_nonneg_iff_of_pos_right (pow_pos w0 2)).1 g

theorem f_a1_1 (r C S : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) :
    0 ≤ C^2*r/2 + C^2 + C*S*r/2 - C*r - 3*C/2 - S/2 + r/2 + 1/2 := by
  obtain ⟨v, w, v0, v1, w0, hw, hC, hSw⟩ := param r C S hr r1 r2 hu hS hCS
  have v2 : 0 ≤ 1 - v := by linarith
  have e : (C^2*r/2 + C^2 + C*S*r/2 - C*r - 3*C/2 - S/2 + r/2 + 1/2)*w^2 = (3 - 2*r)*(v^1*(1-v)^3) + (6 - 4*r)*(v^2*(1-v)^2) := by
    have : (C^2*r/2 + C^2 + C*S*r/2 - C*r - 3*C/2 - S/2 + r/2 + 1/2)*w^2 = (r/2 + 1)*(C*w)^2*(S*w)^0*w^0+(r/2)*(C*w)^1*(S*w)^1*w^0+(-r - 3/2)*(C*w)^1*(S*w)^0*w^1+(-1/2)*(C*w)^0*(S*w)^1*w^1+(r/2 + 1/2)*(C*w)^0*(S*w)^0*w^2 := by ring
    rw [this, hC, hSw, hw]
    linear_combination (8*r*v^4 + 2*r*v^3 - 12*v^4 - 3*v^3 + v)*hr
  have b1 : (0:ℝ) ≤ 3 - 2*r := by first | (norm_num; done) | linarith
  have b2 : (0:ℝ) ≤ 6 - 4*r := by first | (norm_num; done) | linarith
  have g : 0 ≤ (C^2*r/2 + C^2 + C*S*r/2 - C*r - 3*C/2 - S/2 + r/2 + 1/2)*w^2 := by
    rw [e]
    exact add_nonneg (mul_nonneg b1 (mul_nonneg (pow_nonneg v0 1) (pow_nonneg v2 3))) (mul_nonneg b2 (mul_nonneg (pow_nonneg v0 2) (pow_nonneg v2 2)))
  exact (mul_nonneg_iff_of_pos_right (pow_pos w0 2)).1 g

theorem f_a1_2 (r C S : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) :
    0 ≤ C^2*r/2 + C^2/2 + C*S*r/2 + C*S - C*r - C + S^2/2 - 3*S*r/4 - S/2 + r/2 + 1/2 := by
  obtain ⟨v, w, v0, v1, w0, hw, hC, hSw⟩ := param r C S hr r1 r2 hu hS hCS
  have v2 : 0 ≤ 1 - v := by linarith
  have e : (C^2*r/2 + C^2/2 + C*S*r/2 + C*S - C*r - C + S^2/2 - 3*S*r/4 - S/2 + r/2 + 1/2)*w^2 = (3*r/2 - 2)*(v^1*(1-v)^3) + (r/2)*(v^2*(1-v)^2) + (2 - r)*(v^3*(1-v)^1) + (10*r - 14)*(v^4*(1-v)^0) := by
    have : (C^2*r/2 + C^2/2 + C*S*r/2 + C*S - C*r - C + S^2/2 - 3*S*r/4 - S/2 + r/2 + 1/2)*w^2 = (r/2 + 1/2)*(C*w)^2*(S*w)^0*w^0+(r/2 + 1)*(C*w)^1*(S*w)^1*w^0+(-r - 1)*(C*w)^1*(S*w)^0*w^1+(1/2)*(C*w)^0*(S*w)^2*w^0+(-3*r/4 - 1/2)*(C*w)^0*(S*w)^1*w^1+(r/2 + 1/2)*(C*w)^0*(S*w)^0*w^2 := by ring
    rw [this, hC, hSw, hw]
    linear_combination (8*r*v^4 + 5*r*v^3 - 16*v^4 - 13*v^3/2 + 2*v^2 - v/2)*hr
  have b1 : (0:ℝ) ≤ 3*r/2 - 2 := by first | (norm_num; done) | linarith
  have b2 : (0:ℝ) ≤ r/2 := by first | (norm_num; done) | linarith
  have b3 : (0:ℝ) ≤ 2 - r := by first | (norm_num; done) | linarith
  have b4 : (0:ℝ) ≤ 10*r - 14 := by first | (norm_num; done) | linarith
  have g : 0 ≤ (C^2*r/2 + C^2/2 + C*S*r/2 + C*S - C*r - C + S^2/2 - 3*S*r/4 - S/2 + r/2 + 1/2)*w^2 := by
    rw [e]
    exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg b1 (mul_nonneg (pow_nonneg v0 1) (pow_nonneg v2 3))) (mul_nonneg b2 (mul_nonneg (pow_nonneg v0 2) (pow_nonneg v2 2)))) (mul_nonneg b3 (mul_nonneg (pow_nonneg v0 3) (pow_nonneg v2 1)))) (mul_nonneg b4 (mul_nonneg (pow_nonneg v0 4) (pow_nonneg v2 0)))
  exact (mul_nonneg_iff_of_pos_right (pow_pos w0 2)).1 g

theorem f_a1_3 (r C S : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) :
    0 ≤ C^2*r/2 + C^2 + C*S*r/2 - 3*C*r/4 - 7*C/4 + S*r/4 + S/4 + r/2 + 1/2 := by
  obtain ⟨v, w, v0, v1, w0, hw, hC, hSw⟩ := param r C S hr r1 r2 hu hS hCS
  have v2 : 0 ≤ 1 - v := by linarith
  have e : (C^2*r/2 + C^2 + C*S*r/2 - 3*C*r/4 - 7*C/4 + S*r/4 + S/4 + r/2 + 1/2)*w^2 = (r/4 - 1/4)*(v^0*(1-v)^4) + (3/2)*(v^1*(1-v)^3) + (r/2 + 3)*(v^2*(1-v)^2) + (8*r - 8)*(v^3*(1-v)^1) + (4 - 2*r)*(v^4*(1-v)^0) := by
    have : (C^2*r/2 + C^2 + C*S*r/2 - 3*C*r/4 - 7*C/4 + S*r/4 + S/4 + r/2 + 1/2)*w^2 = (r/2 + 1)*(C*w)^2*(S*w)^0*w^0+(r/2)*(C*w)^1*(S*w)^1*w^0+(-3*r/4 - 7/4)*(C*w)^1*(S*w)^0*w^1+(r/4 + 1/4)*(C*w)^0*(S*w)^1*w^1+(r/2 + 1/2)*(C*w)^0*(S*w)^0*w^2 := by ring
    rw [this, hC, hSw, hw]
    linear_combination (7*r*v^4 + r*v^3 - 8*v^4 - 7*v^3/2 + 3*v/2)*hr
  have b0 : (0:ℝ) ≤ r/4 - 1/4 := by first | (norm_num; done) | linarith
  have b1 : (0:ℝ) ≤ 3/2 := by first | (norm_num; done) | linarith
  have b2 : (0:ℝ) ≤ r/2 + 3 := by first | (norm_num; done) | linarith
  have b3 : (0:ℝ) ≤ 8*r - 8 := by first | (norm_num; done) | linarith
  have b4 : (0:ℝ) ≤ 4 - 2*r := by first | (norm_num; done) | linarith
  have g : 0 ≤ (C^2*r/2 + C^2 + C*S*r/2 - 3*C*r/4 - 7*C/4 + S*r/4 + S/4 + r/2 + 1/2)*w^2 := by
    rw [e]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg b0 (mul_nonneg (pow_nonneg v0 0) (pow_nonneg v2 4))) (mul_nonneg b1 (mul_nonneg (pow_nonneg v0 1) (pow_nonneg v2 3)))) (mul_nonneg b2 (mul_nonneg (pow_nonneg v0 2) (pow_nonneg v2 2)))) (mul_nonneg b3 (mul_nonneg (pow_nonneg v0 3) (pow_nonneg v2 1)))) (mul_nonneg b4 (mul_nonneg (pow_nonneg v0 4) (pow_nonneg v2 0)))
  exact (mul_nonneg_iff_of_pos_right (pow_pos w0 2)).1 g

theorem f_a1_4 (r C S : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) :
    0 ≤ C^2*r/2 + C^2/2 - C*S^2/4 + C*S*r/2 + C*S - 3*C*r/4 - C/2 - S^3*r/4 + S^3/4 + 3*S^2/4 - S*r - S + r/2 + 1/2 := by
  obtain ⟨v, w, v0, v1, w0, hw, hC, hSw⟩ := param r C S hr r1 r2 hu hS hCS
  have v2 : 0 ≤ 1 - v := by linarith
  have e : (C^2*r/2 + C^2/2 - C*S^2/4 + C*S*r/2 + C*S - 3*C*r/4 - C/2 - S^3*r/4 + S^3/4 + 3*S^2/4 - S*r - S + r/2 + 1/2)*w^3 = (r/4 + 1/2)*(v^0*(1-v)^6) + (5*r/2 + 1)*(v^1*(1-v)^5) + (9*r/2 + 4)*(v^2*(1-v)^4) + (30*r - 30)*(v^3*(1-v)^3) + (48*r - 60)*(v^4*(1-v)^2) + (20*r - 26)*(v^5*(1-v)^1) + (68*r - 96)*(v^6*(1-v)^0) := by
    have : (C^2*r/2 + C^2/2 - C*S^2/4 + C*S*r/2 + C*S - 3*C*r/4 - C/2 - S^3*r/4 + S^3/4 + 3*S^2/4 - S*r - S + r/2 + 1/2)*w^3 = (r/2 + 1/2)*(C*w)^2*(S*w)^0*w^1+(-1/4)*(C*w)^1*(S*w)^2*w^0+(r/2 + 1)*(C*w)^1*(S*w)^1*w^1+(-3*r/4 - 1/2)*(C*w)^1*(S*w)^0*w^2+(1/4 - r/4)*(C*w)^0*(S*w)^3*w^0+(3/4)*(C*w)^0*(S*w)^2*w^1+(-r - 1)*(C*w)^0*(S*w)^1*w^2+(r/2 + 1/2)*(C*w)^0*(S*w)^0*w^3 := by ring
    rw [this, hC, hSw, hw]
    linear_combination (-14*r^2*v^6 - 12*r^2*v^5 - 2*r^2*v^3 + 51*r*v^6 + 32*r*v^5 - r*v^4 + 16*r*v^3 - 137*v^6/2 - 23*v^5 + 13*v^4 - 28*v^3 + 3*v^2/2 - v)*hr
  have b0 : (0:ℝ) ≤ r/4 + 1/2 := by first | (norm_num; done) | linarith
  have b1 : (0:ℝ) ≤ 5*r/2 + 1 := by first | (norm_num; done) | linarith
  have b2 : (0:ℝ) ≤ 9*r/2 + 4 := by first | (norm_num; done) | linarith
  have b3 : (0:ℝ) ≤ 30*r - 30 := by first | (norm_num; done) | linarith
  have b4 : (0:ℝ) ≤ 48*r - 60 := by first | (norm_num; done) | linarith
  have b5 : (0:ℝ) ≤ 20*r - 26 := by first | (norm_num; done) | linarith
  have b6 : (0:ℝ) ≤ 68*r - 96 := by first | (norm_num; done) | linarith
  have g : 0 ≤ (C^2*r/2 + C^2/2 - C*S^2/4 + C*S*r/2 + C*S - 3*C*r/4 - C/2 - S^3*r/4 + S^3/4 + 3*S^2/4 - S*r - S + r/2 + 1/2)*w^3 := by
    rw [e]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg b0 (mul_nonneg (pow_nonneg v0 0) (pow_nonneg v2 6))) (mul_nonneg b1 (mul_nonneg (pow_nonneg v0 1) (pow_nonneg v2 5)))) (mul_nonneg b2 (mul_nonneg (pow_nonneg v0 2) (pow_nonneg v2 4)))) (mul_nonneg b3 (mul_nonneg (pow_nonneg v0 3) (pow_nonneg v2 3)))) (mul_nonneg b4 (mul_nonneg (pow_nonneg v0 4) (pow_nonneg v2 2)))) (mul_nonneg b5 (mul_nonneg (pow_nonneg v0 5) (pow_nonneg v2 1)))) (mul_nonneg b6 (mul_nonneg (pow_nonneg v0 6) (pow_nonneg v2 0)))
  exact (mul_nonneg_iff_of_pos_right (pow_pos w0 3)).1 g

theorem f_a1_5 (r C S : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) :
    0 ≤ -C^2*S*r/8 + C^2*r/2 + C^2 - C*S^2/4 + 5*C*S*r/8 - 3*C*r/4 - 7*C/4 + S^3*r/8 - S^3/4 + S^2*r/8 - S*r/4 - S/4 + r/2 + 1/2 := by
  obtain ⟨v, w, v0, v1, w0, hw, hC, hSw⟩ := param r C S hr r1 r2 hu hS hCS
  have v2 : 0 ≤ 1 - v := by linarith
  have e : (-C^2*S*r/8 + C^2*r/2 + C^2 - C*S^2/4 + 5*C*S*r/8 - 3*C*r/4 - 7*C/4 + S^3*r/8 - S^3/4 + S^2*r/8 - S*r/4 - S/4 + r/2 + 1/2)*w^3 = (r/4 - 1/4)*(v^0*(1-v)^6) + (r/2)*(v^1*(1-v)^5) + (11*r/2 - 6)*(v^2*(1-v)^4) + (7*r/2 - 3)*(v^3*(1-v)^3) + (32 - 22*r)*(v^4*(1-v)^2) + (34*r - 48)*(v^5*(1-v)^1) := by
    have : (-C^2*S*r/8 + C^2*r/2 + C^2 - C*S^2/4 + 5*C*S*r/8 - 3*C*r/4 - 7*C/4 + S^3*r/8 - S^3/4 + S^2*r/8 - S*r/4 - S/4 + r/2 + 1/2)*w^3 = (-r/8)*(C*w)^2*(S*w)^1*w^0+(r/2 + 1)*(C*w)^2*(S*w)^0*w^1+(-1/4)*(C*w)^1*(S*w)^2*w^0+(5*r/8)*(C*w)^1*(S*w)^1*w^1+(-3*r/4 - 7/4)*(C*w)^1*(S*w)^0*w^2+(r/8 - 1/4)*(C*w)^0*(S*w)^3*w^0+(r/8)*(C*w)^0*(S*w)^2*w^1+(-r/4 - 1/4)*(C*w)^0*(S*w)^1*w^2+(r/2 + 1/2)*(C*w)^0*(S*w)^0*w^3 := by ring
    rw [this, hC, hSw, hw]
    linear_combination (-14*r^2*v^6 - 8*r^2*v^5 - r^2*v^4 + r^2*v^3 + 37*r*v^6 + 30*r*v^5 + 17*r*v^4/2 - 4*r*v^3 + r*v^2/2 - 11*v^6/2 - 50*v^5 - 11*v^4 + 21*v^3/2 - 5*v^2/2 + v/2)*hr
  have b0 : (0:ℝ) ≤ r/4 - 1/4 := by first | (norm_num; done) | linarith
  have b1 : (0:ℝ) ≤ r/2 := by first | (norm_num; done) | linarith
  have b2 : (0:ℝ) ≤ 11*r/2 - 6 := by first | (norm_num; done) | linarith
  have b3 : (0:ℝ) ≤ 7*r/2 - 3 := by first | (norm_num; done) | linarith
  have b4 : (0:ℝ) ≤ 32 - 22*r := by first | (norm_num; done) | linarith
  have b5 : (0:ℝ) ≤ 34*r - 48 := by first | (norm_num; done) | linarith
  have g : 0 ≤ (-C^2*S*r/8 + C^2*r/2 + C^2 - C*S^2/4 + 5*C*S*r/8 - 3*C*r/4 - 7*C/4 + S^3*r/8 - S^3/4 + S^2*r/8 - S*r/4 - S/4 + r/2 + 1/2)*w^3 := by
    rw [e]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg b0 (mul_nonneg (pow_nonneg v0 0) (pow_nonneg v2 6))) (mul_nonneg b1 (mul_nonneg (pow_nonneg v0 1) (pow_nonneg v2 5)))) (mul_nonneg b2 (mul_nonneg (pow_nonneg v0 2) (pow_nonneg v2 4)))) (mul_nonneg b3 (mul_nonneg (pow_nonneg v0 3) (pow_nonneg v2 3)))) (mul_nonneg b4 (mul_nonneg (pow_nonneg v0 4) (pow_nonneg v2 2)))) (mul_nonneg b5 (mul_nonneg (pow_nonneg v0 5) (pow_nonneg v2 1)))
  exact (mul_nonneg_iff_of_pos_right (pow_pos w0 3)).1 g

theorem f_a1_6 (r C S : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) :
    0 ≤ -C^2*S/4 + C^2*r/2 + C^2/2 - C*S^2*r/4 + C*S^2/4 + C*S*r/2 + 5*C*S/4 - C*r - C + S^2/2 - S*r/2 - S + r/2 + 1/2 := by
  obtain ⟨v, w, v0, v1, w0, hw, hC, hSw⟩ := param r C S hr r1 r2 hu hS hCS
  have v2 : 0 ≤ 1 - v := by linarith
  have e : (-C^2*S/4 + C^2*r/2 + C^2/2 - C*S^2*r/4 + C*S^2/4 + C*S*r/2 + 5*C*S/4 - C*r - C + S^2/2 - S*r/2 - S + r/2 + 1/2)*w^3 = (13 - 9*r)*(v^2*(1-v)^4) + (53 - 37*r)*(v^3*(1-v)^3) + (60 - 42*r)*(v^4*(1-v)^2) + (102 - 72*r)*(v^5*(1-v)^1) := by
    have : (-C^2*S/4 + C^2*r/2 + C^2/2 - C*S^2*r/4 + C*S^2/4 + C*S*r/2 + 5*C*S/4 - C*r - C + S^2/2 - S*r/2 - S + r/2 + 1/2)*w^3 = (-1/4)*(C*w)^2*(S*w)^1*w^0+(r/2 + 1/2)*(C*w)^2*(S*w)^0*w^1+(1/4 - r/4)*(C*w)^1*(S*w)^2*w^0+(r/2 + 5/4)*(C*w)^1*(S*w)^1*w^1+(-r - 1)*(C*w)^1*(S*w)^0*w^2+(1/2)*(C*w)^0*(S*w)^2*w^1+(-r/2 - 1)*(C*w)^0*(S*w)^1*w^2+(r/2 + 1/2)*(C*w)^0*(S*w)^0*w^3 := by ring
    rw [this, hC, hSw, hw]
    linear_combination (-16*r^2*v^6 - 8*r^2*v^5 - 2*r^2*v^4 + 56*r*v^6 + 12*r*v^5 + 13*r*v^4 + 4*r*v^3 - r*v^2 - 68*v^6 + 22*v^5 - 21*v^4 - 4*v^3 + 5*v^2)*hr
  have b2 : (0:ℝ) ≤ 13 - 9*r := by first | (norm_num; done) | linarith
  have b3 : (0:ℝ) ≤ 53 - 37*r := by first | (norm_num; done) | linarith
  have b4 : (0:ℝ) ≤ 60 - 42*r := by first | (norm_num; done) | linarith
  have b5 : (0:ℝ) ≤ 102 - 72*r := by first | (norm_num; done) | linarith
  have g : 0 ≤ (-C^2*S/4 + C^2*r/2 + C^2/2 - C*S^2*r/4 + C*S^2/4 + C*S*r/2 + 5*C*S/4 - C*r - C + S^2/2 - S*r/2 - S + r/2 + 1/2)*w^3 := by
    rw [e]
    exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg b2 (mul_nonneg (pow_nonneg v0 2) (pow_nonneg v2 4))) (mul_nonneg b3 (mul_nonneg (pow_nonneg v0 3) (pow_nonneg v2 3)))) (mul_nonneg b4 (mul_nonneg (pow_nonneg v0 4) (pow_nonneg v2 2)))) (mul_nonneg b5 (mul_nonneg (pow_nonneg v0 5) (pow_nonneg v2 1)))
  exact (mul_nonneg_iff_of_pos_right (pow_pos w0 3)).1 g

theorem f_a1_7 (r C S : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) :
    0 ≤ -C^2*S*r/8 + C^2*r/2 + C^2 + C*S^2*r/4 - C*S^2/4 + 5*C*S*r/8 - C*r - 3*C/2 - S^3*r/8 + S^3/4 - S^2*r/8 + S/2 + r/2 + 1/2 := by
  obtain ⟨v, w, v0, v1, w0, hw, hC, hSw⟩ := param r C S hr r1 r2 hu hS hCS
  have v2 : 0 ≤ 1 - v := by linarith
  have e : (-C^2*S*r/8 + C^2*r/2 + C^2 + C*S^2*r/4 - C*S^2/4 + 5*C*S*r/8 - C*r - 3*C/2 - S^3*r/8 + S^3/4 - S^2*r/8 + S/2 + r/2 + 1/2)*w^3 = (1)*(v^1*(1-v)^5) + (11*r/2 - 3)*(v^2*(1-v)^4) + (91*r/2 - 55)*(v^3*(1-v)^3) + (76*r - 98)*(v^4*(1-v)^2) + (128*r - 176)*(v^5*(1-v)^1) + (80*r - 112)*(v^6*(1-v)^0) := by
    have : (-C^2*S*r/8 + C^2*r/2 + C^2 + C*S^2*r/4 - C*S^2/4 + 5*C*S*r/8 - C*r - 3*C/2 - S^3*r/8 + S^3/4 - S^2*r/8 + S/2 + r/2 + 1/2)*w^3 = (-r/8)*(C*w)^2*(S*w)^1*w^0+(r/2 + 1)*(C*w)^2*(S*w)^0*w^1+(r/4 - 1/4)*(C*w)^1*(S*w)^2*w^0+(5*r/8)*(C*w)^1*(S*w)^1*w^1+(-r - 3/2)*(C*w)^1*(S*w)^0*w^2+(1/4 - r/8)*(C*w)^0*(S*w)^3*w^0+(-r/8)*(C*w)^0*(S*w)^2*w^1+(1/2)*(C*w)^0*(S*w)^1*w^2+(r/2 + 1/2)*(C*w)^0*(S*w)^0*w^3 := by ring
    rw [this, hC, hSw, hw]
    linear_combination (-16*r^2*v^6 - 6*r^2*v^5 + 3*r^2*v^4 - r^2*v^3 + 48*r*v^6 + 28*r*v^5 - 9*r*v^4/2 + 4*r*v^3 + r*v^2/2 - 32*v^6 - 119*v^5/2 + 9*v^4 - 25*v^3/2 - 2*v^2 + v)*hr
  have b1 : (0:ℝ) ≤ 1 := by first | (norm_num; done) | linarith
  have b2 : (0:ℝ) ≤ 11*r/2 - 3 := by first | (norm_num; done) | linarith
  have b3 : (0:ℝ) ≤ 91*r/2 - 55 := by first | (norm_num; done) | linarith
  have b4 : (0:ℝ) ≤ 76*r - 98 := by first | (norm_num; done) | linarith
  have b5 : (0:ℝ) ≤ 128*r - 176 := by first | (norm_num; done) | linarith
  have b6 : (0:ℝ) ≤ 80*r - 112 := by first | (norm_num; done) | linarith
  have g : 0 ≤ (-C^2*S*r/8 + C^2*r/2 + C^2 + C*S^2*r/4 - C*S^2/4 + 5*C*S*r/8 - C*r - 3*C/2 - S^3*r/8 + S^3/4 - S^2*r/8 + S/2 + r/2 + 1/2)*w^3 := by
    rw [e]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg b1 (mul_nonneg (pow_nonneg v0 1) (pow_nonneg v2 5))) (mul_nonneg b2 (mul_nonneg (pow_nonneg v0 2) (pow_nonneg v2 4)))) (mul_nonneg b3 (mul_nonneg (pow_nonneg v0 3) (pow_nonneg v2 3)))) (mul_nonneg b4 (mul_nonneg (pow_nonneg v0 4) (pow_nonneg v2 2)))) (mul_nonneg b5 (mul_nonneg (pow_nonneg v0 5) (pow_nonneg v2 1)))) (mul_nonneg b6 (mul_nonneg (pow_nonneg v0 6) (pow_nonneg v2 0)))
  exact (mul_nonneg_iff_of_pos_right (pow_pos w0 3)).1 g

theorem f_a3_0 (r C S : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) :
    0 ≤ C^2*r/2 + C^2/2 + C*S^2/4 - C*S*r/2 - C*r/2 - C/2 + S^3*r/4 - S^3/4 - 3*S^2/4 + S*r/4 + r/2 + 1/2 := by
  obtain ⟨v, w, v0, v1, w0, hw, hC, hSw⟩ := param r C S hr r1 r2 hu hS hCS
  have v2 : 0 ≤ 1 - v := by linarith
  have e : (C^2*r/2 + C^2/2 + C*S^2/4 - C*S*r/2 - C*r/2 - C/2 + S^3*r/4 - S^3/4 - 3*S^2/4 + S*r/4 + r/2 + 1/2)*w^3 = (r/2 + 1/2)*(v^0*(1-v)^6) + (7*r/2 + 2)*(v^1*(1-v)^5) + (29*r/2 - 4)*(v^2*(1-v)^4) + (2*r + 18)*(v^3*(1-v)^3) + (2*r + 12)*(v^4*(1-v)^2) + (34 - 20*r)*(v^5*(1-v)^1) + (12*r - 16)*(v^6*(1-v)^0) := by
    have : (C^2*r/2 + C^2/2 + C*S^2/4 - C*S*r/2 - C*r/2 - C/2 + S^3*r/4 - S^3/4 - 3*S^2/4 + S*r/4 + r/2 + 1/2)*w^3 = (r/2 + 1/2)*(C*w)^2*(S*w)^0*w^1+(1/4)*(C*w)^1*(S*w)^2*w^0+(-r/2)*(C*w)^1*(S*w)^1*w^1+(-r/2 - 1/2)*(C*w)^1*(S*w)^0*w^2+(r/4 - 1/4)*(C*w)^0*(S*w)^3*w^0+(-3/4)*(C*w)^0*(S*w)^2*w^1+(r/4)*(C*w)^0*(S*w)^1*w^2+(r/2 + 1/2)*(C*w)^0*(S*w)^0*w^3 := by ring
    rw [this, hC, hSw, hw]
    linear_combination (-12*r^2*v^6 + 6*r^2*v^5 + 2*r^2*v^3 + 42*r*v^6 - 24*r*v^5 + 14*r*v^4 - 10*r*v^3 - 51*v^6 + 87*v^5/2 - 40*v^4 + 21*v^3 - 3*v^2 - v/2)*hr
  have b0 : (0:ℝ) ≤ r/2 + 1/2 := by first | (norm_num; done) | linarith
  have b1 : (0:ℝ) ≤ 7*r/2 + 2 := by first | (norm_num; done) | linarith
  have b2 : (0:ℝ) ≤ 29*r/2 - 4 := by first | (norm_num; done) | linarith
  have b3 : (0:ℝ) ≤ 2*r + 18 := by first | (norm_num; done) | linarith
  have b4 : (0:ℝ) ≤ 2*r + 12 := by first | (norm_num; done) | linarith
  have b5 : (0:ℝ) ≤ 34 - 20*r := by first | (norm_num; done) | linarith
  have b6 : (0:ℝ) ≤ 12*r - 16 := by first | (norm_num; done) | linarith
  have g : 0 ≤ (C^2*r/2 + C^2/2 + C*S^2/4 - C*S*r/2 - C*r/2 - C/2 + S^3*r/4 - S^3/4 - 3*S^2/4 + S*r/4 + r/2 + 1/2)*w^3 := by
    rw [e]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg b0 (mul_nonneg (pow_nonneg v0 0) (pow_nonneg v2 6))) (mul_nonneg b1 (mul_nonneg (pow_nonneg v0 1) (pow_nonneg v2 5)))) (mul_nonneg b2 (mul_nonneg (pow_nonneg v0 2) (pow_nonneg v2 4)))) (mul_nonneg b3 (mul_nonneg (pow_nonneg v0 3) (pow_nonneg v2 3)))) (mul_nonneg b4 (mul_nonneg (pow_nonneg v0 4) (pow_nonneg v2 2)))) (mul_nonneg b5 (mul_nonneg (pow_nonneg v0 5) (pow_nonneg v2 1)))) (mul_nonneg b6 (mul_nonneg (pow_nonneg v0 6) (pow_nonneg v2 0)))
  exact (mul_nonneg_iff_of_pos_right (pow_pos w0 3)).1 g

theorem f_a3_1 (r C S : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) :
    0 ≤ C^2*S*r/8 + C*S^2/4 - 5*C*S*r/8 - C*S - C*r/4 - C/4 - S^3*r/8 + S^3/4 - 5*S^2*r/8 + S*r/4 + 3*S/4 + r/2 + 1/2 := by
  obtain ⟨v, w, v0, v1, w0, hw, hC, hSw⟩ := param r C S hr r1 r2 hu hS hCS
  have v2 : 0 ≤ 1 - v := by linarith
  have e : (C^2*S*r/8 + C*S^2/4 - 5*C*S*r/8 - C*S - C*r/4 - C/4 - S^3*r/8 + S^3/4 - 5*S^2*r/8 + S*r/4 + 3*S/4 + r/2 + 1/2)*w^3 = (r/4 + 1/4)*(v^0*(1-v)^6) + (3*r/2 + 1)*(v^1*(1-v)^5) + (13 - 9*r/2)*(v^2*(1-v)^4) + (r/2 + 7)*(v^3*(1-v)^3) + (18*r - 20)*(v^4*(1-v)^2) + (30*r - 40)*(v^5*(1-v)^1) + (40*r - 56)*(v^6*(1-v)^0) := by
    have : (C^2*S*r/8 + C*S^2/4 - 5*C*S*r/8 - C*S - C*r/4 - C/4 - S^3*r/8 + S^3/4 - 5*S^2*r/8 + S*r/4 + 3*S/4 + r/2 + 1/2)*w^3 = (r/8)*(C*w)^2*(S*w)^1*w^0+(1/4)*(C*w)^1*(S*w)^2*w^0+(-5*r/8 - 1)*(C*w)^1*(S*w)^1*w^1+(-r/4 - 1/4)*(C*w)^1*(S*w)^0*w^2+(1/4 - r/8)*(C*w)^0*(S*w)^3*w^0+(-5*r/8)*(C*w)^0*(S*w)^2*w^1+(r/4 + 3/4)*(C*w)^0*(S*w)^1*w^2+(r/2 + 1/2)*(C*w)^0*(S*w)^0*w^3 := by ring
    rw [this, hC, hSw, hw]
    linear_combination (-6*r^2*v^6 + 8*r^2*v^5 + 5*r^2*v^4 - r^2*v^3 + 21*r*v^6 - 18*r*v^5 - 17*r*v^4/2 + 4*r*v^3 - 5*r*v^2/2 - 51*v^6/2 + 2*v^5 + 9*v^4 - 29*v^3/2 + 7*v^2/2 - v/2)*hr
  have b0 : (0:ℝ) ≤ r/4 + 1/4 := by first | (norm_num; done) | linarith
  have b1 : (0:ℝ) ≤ 3*r/2 + 1 := by first | (norm_num; done) | linarith
  have b2 : (0:ℝ) ≤ 13 - 9*r/2 := by first | (norm_num; done) | linarith
  have b3 : (0:ℝ) ≤ r/2 + 7 := by first | (norm_num; done) | linarith
  have b4 : (0:ℝ) ≤ 18*r - 20 := by first | (norm_num; done) | linarith
  have b5 : (0:ℝ) ≤ 30*r - 40 := by first | (norm_num; done) | linarith
  have b6 : (0:ℝ) ≤ 40*r - 56 := by first | (norm_num; done) | linarith
  have g : 0 ≤ (C^2*S*r/8 + C*S^2/4 - 5*C*S*r/8 - C*S - C*r/4 - C/4 - S^3*r/8 + S^3/4 - 5*S^2*r/8 + S*r/4 + 3*S/4 + r/2 + 1/2)*w^3 := by
    rw [e]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg b0 (mul_nonneg (pow_nonneg v0 0) (pow_nonneg v2 6))) (mul_nonneg b1 (mul_nonneg (pow_nonneg v0 1) (pow_nonneg v2 5)))) (mul_nonneg b2 (mul_nonneg (pow_nonneg v0 2) (pow_nonneg v2 4)))) (mul_nonneg b3 (mul_nonneg (pow_nonneg v0 3) (pow_nonneg v2 3)))) (mul_nonneg b4 (mul_nonneg (pow_nonneg v0 4) (pow_nonneg v2 2)))) (mul_nonneg b5 (mul_nonneg (pow_nonneg v0 5) (pow_nonneg v2 1)))) (mul_nonneg b6 (mul_nonneg (pow_nonneg v0 6) (pow_nonneg v2 0)))
  exact (mul_nonneg_iff_of_pos_right (pow_pos w0 3)).1 g

theorem f_a3_2 (r C S : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) :
    0 ≤ C^2*S/4 - C^2*r/2 - C^2/2 + C*S^2*r/4 - C*S^2/4 + C*S*r/2 - C*S/4 + C*r/4 + S^2/2 - 3*S*r/4 - S + r/2 + 1/2 := by
  obtain ⟨v, w, v0, v1, w0, hw, hC, hSw⟩ := param r C S hr r1 r2 hu hS hCS
  have v2 : 0 ≤ 1 - v := by linarith
  have e : (C^2*S/4 - C^2*r/2 - C^2/2 + C*S^2*r/4 - C*S^2/4 + C*S*r/2 - C*S/4 + C*r/4 + S^2/2 - 3*S*r/4 - S + r/2 + 1/2)*w^3 = (r/4)*(v^0*(1-v)^6) + (1)*(v^1*(1-v)^5) + (1)*(v^2*(1-v)^4) + (r - 1)*(v^3*(1-v)^3) + (68 - 48*r)*(v^4*(1-v)^2) + (34 - 24*r)*(v^5*(1-v)^1) := by
    have : (C^2*S/4 - C^2*r/2 - C^2/2 + C*S^2*r/4 - C*S^2/4 + C*S*r/2 - C*S/4 + C*r/4 + S^2/2 - 3*S*r/4 - S + r/2 + 1/2)*w^3 = (1/4)*(C*w)^2*(S*w)^1*w^0+(-r/2 - 1/2)*(C*w)^2*(S*w)^0*w^1+(r/4 - 1/4)*(C*w)^1*(S*w)^2*w^0+(r/2 - 1/4)*(C*w)^1*(S*w)^1*w^1+(r/4)*(C*w)^1*(S*w)^0*w^2+(1/2)*(C*w)^0*(S*w)^2*w^1+(-3*r/4 - 1)*(C*w)^0*(S*w)^1*w^2+(r/2 + 1/2)*(C*w)^0*(S*w)^0*w^3 := by ring
    rw [this, hC, hSw, hw]
    linear_combination (2*r^2*v^6 - 10*r^2*v^5 + 2*r^2*v^4 - 9*r*v^6 + 36*r*v^5 - 6*r*v^4 + 6*r*v^3 + r*v^2 + 35*v^6/2 - 113*v^5/2 + 20*v^4 - 5*v^3 - 11*v^2/2 - v/2)*hr
  have b0 : (0:ℝ) ≤ r/4 := by first | (norm_num; done) | linarith
  have b1 : (0:ℝ) ≤ 1 := by first | (norm_num; done) | linarith
  have b2 : (0:ℝ) ≤ 1 := by first | (norm_num; done) | linarith
  have b3 : (0:ℝ) ≤ r - 1 := by first | (norm_num; done) | linarith
  have b4 : (0:ℝ) ≤ 68 - 48*r := by first | (norm_num; done) | linarith
  have b5 : (0:ℝ) ≤ 34 - 24*r := by first | (norm_num; done) | linarith
  have g : 0 ≤ (C^2*S/4 - C^2*r/2 - C^2/2 + C*S^2*r/4 - C*S^2/4 + C*S*r/2 - C*S/4 + C*r/4 + S^2/2 - 3*S*r/4 - S + r/2 + 1/2)*w^3 := by
    rw [e]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg b0 (mul_nonneg (pow_nonneg v0 0) (pow_nonneg v2 6))) (mul_nonneg b1 (mul_nonneg (pow_nonneg v0 1) (pow_nonneg v2 5)))) (mul_nonneg b2 (mul_nonneg (pow_nonneg v0 2) (pow_nonneg v2 4)))) (mul_nonneg b3 (mul_nonneg (pow_nonneg v0 3) (pow_nonneg v2 3)))) (mul_nonneg b4 (mul_nonneg (pow_nonneg v0 4) (pow_nonneg v2 2)))) (mul_nonneg b5 (mul_nonneg (pow_nonneg v0 5) (pow_nonneg v2 1)))
  exact (mul_nonneg_iff_of_pos_right (pow_pos w0 3)).1 g

theorem f_a3_3 (r C S : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) :
    0 ≤ C^2*S*r/8 - C*S^2*r/4 + C*S^2/4 + 3*C*S*r/8 + C*S - C*r/2 - C/2 + S^3*r/8 - S^3/4 + 5*S^2*r/8 - S*r/2 - S + r/2 + 1/2 := by
  obtain ⟨v, w, v0, v1, w0, hw, hC, hSw⟩ := param r C S hr r1 r2 hu hS hCS
  have v2 : 0 ≤ 1 - v := by linarith
  have e : (C^2*S*r/8 - C*S^2*r/4 + C*S^2/4 + 3*C*S*r/8 + C*S - C*r/2 - C/2 + S^3*r/8 - S^3/4 + 5*S^2*r/8 - S*r/2 - S + r/2 + 1/2)*w^3 = (7*r/2 - 4)*(v^2*(1-v)^4) + (11 - 11*r/2)*(v^3*(1-v)^3) + (44*r - 58)*(v^4*(1-v)^2) + (64*r - 88)*(v^5*(1-v)^1) + (40*r - 56)*(v^6*(1-v)^0) := by
    have : (C^2*S*r/8 - C*S^2*r/4 + C*S^2/4 + 3*C*S*r/8 + C*S - C*r/2 - C/2 + S^3*r/8 - S^3/4 + 5*S^2*r/8 - S*r/2 - S + r/2 + 1/2)*w^3 = (r/8)*(C*w)^2*(S*w)^1*w^0+(1/4 - r/4)*(C*w)^1*(S*w)^2*w^0+(3*r/8 + 1)*(C*w)^1*(S*w)^1*w^1+(-r/2 - 1/2)*(C*w)^1*(S*w)^0*w^2+(r/8 - 1/4)*(C*w)^0*(S*w)^3*w^0+(5*r/8)*(C*w)^0*(S*w)^2*w^1+(-r/2 - 1)*(C*w)^0*(S*w)^1*w^2+(r/2 + 1/2)*(C*w)^0*(S*w)^0*w^3 := by ring
    rw [this, hC, hSw, hw]
    linear_combination (-8*r^2*v^6 - 6*r^2*v^5 - 7*r^2*v^4 + r^2*v^3 + 28*r*v^6 + 8*r*v^5 + 69*r*v^4/2 + 3*r*v^2/2 - 34*v^6 + 41*v^5/2 - 65*v^4 + 13*v^3/2 - 4*v^2)*hr
  have b2 : (0:ℝ) ≤ 7*r/2 - 4 := by first | (norm_num; done) | linarith
  have b3 : (0:ℝ) ≤ 11 - 11*r/2 := by first | (norm_num; done) | linarith
  have b4 : (0:ℝ) ≤ 44*r - 58 := by first | (norm_num; done) | linarith
  have b5 : (0:ℝ) ≤ 64*r - 88 := by first | (norm_num; done) | linarith
  have b6 : (0:ℝ) ≤ 40*r - 56 := by first | (norm_num; done) | linarith
  have g : 0 ≤ (C^2*S*r/8 - C*S^2*r/4 + C*S^2/4 + 3*C*S*r/8 + C*S - C*r/2 - C/2 + S^3*r/8 - S^3/4 + 5*S^2*r/8 - S*r/2 - S + r/2 + 1/2)*w^3 := by
    rw [e]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg b2 (mul_nonneg (pow_nonneg v0 2) (pow_nonneg v2 4))) (mul_nonneg b3 (mul_nonneg (pow_nonneg v0 3) (pow_nonneg v2 3)))) (mul_nonneg b4 (mul_nonneg (pow_nonneg v0 4) (pow_nonneg v2 2)))) (mul_nonneg b5 (mul_nonneg (pow_nonneg v0 5) (pow_nonneg v2 1)))) (mul_nonneg b6 (mul_nonneg (pow_nonneg v0 6) (pow_nonneg v2 0)))
  exact (mul_nonneg_iff_of_pos_right (pow_pos w0 3)).1 g

theorem f_a3_4 (r C S : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) :
    0 ≤ C^2*r/2 + C^2/2 + C*S*r/2 + C*S - 3*C*r/4 - C + S^2/2 - 3*S*r/4 - S + r/2 + 1/2 := by
  obtain ⟨v, w, v0, v1, w0, hw, hC, hSw⟩ := param r C S hr r1 r2 hu hS hCS
  have v2 : 0 ≤ 1 - v := by linarith
  have e : (C^2*r/2 + C^2/2 + C*S*r/2 + C*S - 3*C*r/4 - C + S^2/2 - 3*S*r/4 - S + r/2 + 1/2)*w^2 = (r/4)*(v^0*(1-v)^4) + (3*r/2 - 1)*(v^1*(1-v)^3) + (3 - r)*(v^2*(1-v)^2) + (12 - 8*r)*(v^3*(1-v)^1) := by
    have : (C^2*r/2 + C^2/2 + C*S*r/2 + C*S - 3*C*r/4 - C + S^2/2 - 3*S*r/4 - S + r/2 + 1/2)*w^2 = (r/2 + 1/2)*(C*w)^2*(S*w)^0*w^0+(r/2 + 1)*(C*w)^1*(S*w)^1*w^0+(-3*r/4 - 1)*(C*w)^1*(S*w)^0*w^1+(1/2)*(C*w)^0*(S*w)^2*w^0+(-3*r/4 - 1)*(C*w)^0*(S*w)^1*w^1+(r/2 + 1/2)*(C*w)^0*(S*w)^0*w^2 := by ring
    rw [this, hC, hSw, hw]
    linear_combination (7*r*v^4 + 5*r*v^3 - 13*v^4 - 9*v^3/2 + 2*v^2 - v/2)*hr
  have b0 : (0:ℝ) ≤ r/4 := by first | (norm_num; done) | linarith
  have b1 : (0:ℝ) ≤ 3*r/2 - 1 := by first | (norm_num; done) | linarith
  have b2 : (0:ℝ) ≤ 3 - r := by first | (norm_num; done) | linarith
  have b3 : (0:ℝ) ≤ 12 - 8*r := by first | (norm_num; done) | linarith
  have g : 0 ≤ (C^2*r/2 + C^2/2 + C*S*r/2 + C*S - 3*C*r/4 - C + S^2/2 - 3*S*r/4 - S + r/2 + 1/2)*w^2 := by
    rw [e]
    exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg b0 (mul_nonneg (pow_nonneg v0 0) (pow_nonneg v2 4))) (mul_nonneg b1 (mul_nonneg (pow_nonneg v0 1) (pow_nonneg v2 3)))) (mul_nonneg b2 (mul_nonneg (pow_nonneg v0 2) (pow_nonneg v2 2)))) (mul_nonneg b3 (mul_nonneg (pow_nonneg v0 3) (pow_nonneg v2 1)))
  exact (mul_nonneg_iff_of_pos_right (pow_pos w0 2)).1 g

theorem f_a3_5 (r C S : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) :
    0 ≤ C^2*r/2 + C^2 + C*S*r/2 - C*r - 3*C/2 + r/2 + 1/2 := by
  obtain ⟨v, w, v0, v1, w0, hw, hC, hSw⟩ := param r C S hr r1 r2 hu hS hCS
  have v2 : 0 ≤ 1 - v := by linarith
  have e : (C^2*r/2 + C^2 + C*S*r/2 - C*r - 3*C/2 + r/2 + 1/2)*w^2 = (2 - r)*(v^1*(1-v)^3) + (3 - r)*(v^2*(1-v)^2) + (8*r - 10)*(v^3*(1-v)^1) + (6*r - 8)*(v^4*(1-v)^0) := by
    have : (C^2*r/2 + C^2 + C*S*r/2 - C*r - 3*C/2 + r/2 + 1/2)*w^2 = (r/2 + 1)*(C*w)^2*(S*w)^0*w^0+(r/2)*(C*w)^1*(S*w)^1*w^0+(-r - 3/2)*(C*w)^1*(S*w)^0*w^1+(r/2 + 1/2)*(C*w)^0*(S*w)^0*w^2 := by ring
    rw [this, hC, hSw, hw]
    linear_combination (8*r*v^4 + 2*r*v^3 - 12*v^4 - 5*v^3 + v)*hr
  have b1 : (0:ℝ) ≤ 2 - r := by first | (norm_num; done) | linarith
  have b2 : (0:ℝ) ≤ 3 - r := by first | (norm_num; done) | linarith
  have b3 : (0:ℝ) ≤ 8*r - 10 := by first | (norm_num; done) | linarith
  have b4 : (0:ℝ) ≤ 6*r - 8 := by first | (norm_num; done) | linarith
  have g : 0 ≤ (C^2*r/2 + C^2 + C*S*r/2 - C*r - 3*C/2 + r/2 + 1/2)*w^2 := by
    rw [e]
    exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg b1 (mul_nonneg (pow_nonneg v0 1) (pow_nonneg v2 3))) (mul_nonneg b2 (mul_nonneg (pow_nonneg v0 2) (pow_nonneg v2 2)))) (mul_nonneg b3 (mul_nonneg (pow_nonneg v0 3) (pow_nonneg v2 1)))) (mul_nonneg b4 (mul_nonneg (pow_nonneg v0 4) (pow_nonneg v2 0)))
  exact (mul_nonneg_iff_of_pos_right (pow_pos w0 2)).1 g

theorem f_a3_6 (r C S : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) :
    0 ≤ C^2*r/2 + C^2/2 + C*S*r/2 + C*S - 3*C*r/4 - C + S^2/2 - S*r/2 - S/2 + r/2 + 1/2 := by
  obtain ⟨v, w, v0, v1, w0, hw, hC, hSw⟩ := param r C S hr r1 r2 hu hS hCS
  have v2 : 0 ≤ 1 - v := by linarith
  have e : (C^2*r/2 + C^2/2 + C*S*r/2 + C*S - 3*C*r/4 - C + S^2/2 - S*r/2 - S/2 + r/2 + 1/2)*w^2 = (r/4)*(v^0*(1-v)^4) + (2*r - 1)*(v^1*(1-v)^3) + (r/2 + 3)*(v^2*(1-v)^2) + (10 - 5*r)*(v^3*(1-v)^1) + (2*r - 2)*(v^4*(1-v)^0) := by
    have : (C^2*r/2 + C^2/2 + C*S*r/2 + C*S - 3*C*r/4 - C + S^2/2 - S*r/2 - S/2 + r/2 + 1/2)*w^2 = (r/2 + 1/2)*(C*w)^2*(S*w)^0*w^0+(r/2 + 1)*(C*w)^1*(S*w)^1*w^0+(-3*r/4 - 1)*(C*w)^1*(S*w)^0*w^1+(1/2)*(C*w)^0*(S*w)^2*w^0+(-r/2 - 1/2)*(C*w)^0*(S*w)^1*w^1+(r/2 + 1/2)*(C*w)^0*(S*w)^0*w^2 := by ring
    rw [this, hC, hSw, hw]
    linear_combination (7*r*v^4 + 4*r*v^3 - 13*v^4 - 4*v^3 + 2*v^2)*hr
  have b0 : (0:ℝ) ≤ r/4 := by first | (norm_num; done) | linarith
  have b1 : (0:ℝ) ≤ 2*r - 1 := by first | (norm_num; done) | linarith
  have b2 : (0:ℝ) ≤ r/2 + 3 := by first | (norm_num; done) | linarith
  have b3 : (0:ℝ) ≤ 10 - 5*r := by first | (norm_num; done) | linarith
  have b4 : (0:ℝ) ≤ 2*r - 2 := by first | (norm_num; done) | linarith
  have g : 0 ≤ (C^2*r/2 + C^2/2 + C*S*r/2 + C*S - 3*C*r/4 - C + S^2/2 - S*r/2 - S/2 + r/2 + 1/2)*w^2 := by
    rw [e]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg b0 (mul_nonneg (pow_nonneg v0 0) (pow_nonneg v2 4))) (mul_nonneg b1 (mul_nonneg (pow_nonneg v0 1) (pow_nonneg v2 3)))) (mul_nonneg b2 (mul_nonneg (pow_nonneg v0 2) (pow_nonneg v2 2)))) (mul_nonneg b3 (mul_nonneg (pow_nonneg v0 3) (pow_nonneg v2 1)))) (mul_nonneg b4 (mul_nonneg (pow_nonneg v0 4) (pow_nonneg v2 0)))
  exact (mul_nonneg_iff_of_pos_right (pow_pos w0 2)).1 g

theorem f_a3_7 (r C S : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) :
    0 ≤ C^2*r/2 + C^2 + C*S*r/2 - 3*C*r/4 - 5*C/4 + S*r/4 + S/4 + r/2 + 1/2 := by
  obtain ⟨v, w, v0, v1, w0, hw, hC, hSw⟩ := param r C S hr r1 r2 hu hS hCS
  have v2 : 0 ≤ 1 - v := by linarith
  have e : (C^2*r/2 + C^2 + C*S*r/2 - 3*C*r/4 - 5*C/4 + S*r/4 + S/4 + r/2 + 1/2)*w^2 = (r/4 + 1/4)*(v^0*(1-v)^4) + (7/2)*(v^1*(1-v)^3) + (r/2 + 6)*(v^2*(1-v)^2) + (8*r - 6)*(v^3*(1-v)^1) + (4*r - 4)*(v^4*(1-v)^0) := by
    have : (C^2*r/2 + C^2 + C*S*r/2 - 3*C*r/4 - 5*C/4 + S*r/4 + S/4 + r/2 + 1/2)*w^2 = (r/2 + 1)*(C*w)^2*(S*w)^0*w^0+(r/2)*(C*w)^1*(S*w)^1*w^0+(-3*r/4 - 5/4)*(C*w)^1*(S*w)^0*w^1+(r/4 + 1/4)*(C*w)^0*(S*w)^1*w^1+(r/2 + 1/2)*(C*w)^0*(S*w)^0*w^2 := by ring
    rw [this, hC, hSw, hw]
    linear_combination (7*r*v^4 + r*v^3 - 10*v^4 - 7*v^3/2 + 3*v/2)*hr
  have b0 : (0:ℝ) ≤ r/4 + 1/4 := by first | (norm_num; done) | linarith
  have b1 : (0:ℝ) ≤ 7/2 := by first | (norm_num; done) | linarith
  have b2 : (0:ℝ) ≤ r/2 + 6 := by first | (norm_num; done) | linarith
  have b3 : (0:ℝ) ≤ 8*r - 6 := by first | (norm_num; done) | linarith
  have b4 : (0:ℝ) ≤ 4*r - 4 := by first | (norm_num; done) | linarith
  have g : 0 ≤ (C^2*r/2 + C^2 + C*S*r/2 - 3*C*r/4 - 5*C/4 + S*r/4 + S/4 + r/2 + 1/2)*w^2 := by
    rw [e]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg b0 (mul_nonneg (pow_nonneg v0 0) (pow_nonneg v2 4))) (mul_nonneg b1 (mul_nonneg (pow_nonneg v0 1) (pow_nonneg v2 3)))) (mul_nonneg b2 (mul_nonneg (pow_nonneg v0 2) (pow_nonneg v2 2)))) (mul_nonneg b3 (mul_nonneg (pow_nonneg v0 3) (pow_nonneg v2 1)))) (mul_nonneg b4 (mul_nonneg (pow_nonneg v0 4) (pow_nonneg v2 0)))
  exact (mul_nonneg_iff_of_pos_right (pow_pos w0 2)).1 g

theorem f_c1_0 (r C S : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) :
    0 ≤ -C^2*r/2 - C^2 + C*S*r/4 + C*S/2 + C*r + C := by
  obtain ⟨v, w, v0, v1, w0, hw, hC, hSw⟩ := param r C S hr r1 r2 hu hS hCS
  have v2 : 0 ≤ 1 - v := by linarith
  have e : (-C^2*r/2 - C^2 + C*S*r/4 + C*S/2 + C*r + C)*w^2 = (r/2)*(v^0*(1-v)^4) + (5*r/2)*(v^1*(1-v)^3) + (7*r/2 + 2)*(v^2*(1-v)^2) + (6)*(v^3*(1-v)^1) + (6 - 3*r)*(v^4*(1-v)^0) := by
    have : (-C^2*r/2 - C^2 + C*S*r/4 + C*S/2 + C*r + C)*w^2 = (-r/2 - 1)*(C*w)^2*(S*w)^0*w^0+(r/4 + 1/2)*(C*w)^1*(S*w)^1*w^0+(r + 1)*(C*w)^1*(S*w)^0*w^1 := by ring
    rw [this, hC, hSw, hw]
    linear_combination (-6*r*v^4 + r*v^3 + 10*v^4 - v^3/2 - 2*v^2 + v/2)*hr
  have b0 : (0:ℝ) ≤ r/2 := by first | (norm_num; done) | linarith
  have b1 : (0:ℝ) ≤ 5*r/2 := by first | (norm_num; done) | linarith
  have b2 : (0:ℝ) ≤ 7*r/2 + 2 := by first | (norm_num; done) | linarith
  have b3 : (0:ℝ) ≤ 6 := by first | (norm_num; done) | linarith
  have b4 : (0:ℝ) ≤ 6 - 3*r := by first | (norm_num; done) | linarith
  have g : 0 ≤ (-C^2*r/2 - C^2 + C*S*r/4 + C*S/2 + C*r + C)*w^2 := by
    rw [e]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg b0 (mul_nonneg (pow_nonneg v0 0) (pow_nonneg v2 4))) (mul_nonneg b1 (mul_nonneg (pow_nonneg v0 1) (pow_nonneg v2 3)))) (mul_nonneg b2 (mul_nonneg (pow_nonneg v0 2) (pow_nonneg v2 2)))) (mul_nonneg b3 (mul_nonneg (pow_nonneg v0 3) (pow_nonneg v2 1)))) (mul_nonneg b4 (mul_nonneg (pow_nonneg v0 4) (pow_nonneg v2 0)))
  exact (mul_nonneg_iff_of_pos_right (pow_pos w0 2)).1 g

theorem f_c1_1 (r C S : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) :
    0 ≤ -C^3*r/4 - C^3/2 - C^2*S*r/4 - C*S^2*r/4 - C*S^2/2 - C*S*r/4 - C*S/4 + C*r/4 + C/2 - S^3*r/4 + 3*S^2*r/4 + 3*S^2/4 + 3*S*r/4 + S := by
  obtain ⟨v, w, v0, v1, w0, hw, hC, hSw⟩ := param r C S hr r1 r2 hu hS hCS
  have v2 : 0 ≤ 1 - v := by linarith
  have e : (-C^3*r/4 - C^3/2 - C^2*S*r/4 - C*S^2*r/4 - C*S^2/2 - C*S*r/4 - C*S/4 + C*r/4 + C/2 - S^3*r/4 + 3*S^2*r/4 + 3*S^2/4 + 3*S*r/4 + S)*w^3 = (r - 1/2)*(v^1*(1-v)^5) + (8*r - 11/2)*(v^2*(1-v)^4) + (28*r - 25)*(v^3*(1-v)^3) + (61*r - 68)*(v^4*(1-v)^2) + (76*r - 96)*(v^5*(1-v)^1) + (36*r - 48)*(v^6*(1-v)^0) := by
    have : (-C^3*r/4 - C^3/2 - C^2*S*r/4 - C*S^2*r/4 - C*S^2/2 - C*S*r/4 - C*S/4 + C*r/4 + C/2 - S^3*r/4 + 3*S^2*r/4 + 3*S^2/4 + 3*S*r/4 + S)*w^3 = (-r/4 - 1/2)*(C*w)^3*(S*w)^0*w^0+(-r/4)*(C*w)^2*(S*w)^1*w^0+(-r/4 - 1/2)*(C*w)^1*(S*w)^2*w^0+(-r/4 - 1/4)*(C*w)^1*(S*w)^1*w^1+(r/4 + 1/2)*(C*w)^1*(S*w)^0*w^2+(-r/4)*(C*w)^0*(S*w)^3*w^0+(3*r/4 + 3/4)*(C*w)^0*(S*w)^2*w^1+(3*r/4 + 1)*(C*w)^0*(S*w)^1*w^2 := by ring
    rw [this, hC, hSw, hw]
    linear_combination (6*r^2*v^5 - 8*r^2*v^4 - 2*r^2*v^3 - 14*r*v^5 + 14*r*v^4 - 2*r*v^3 + 2*r*v^2 + 7*v^5/2 - 9*v^4 + 2*v^3 - 5*v^2 + v/2)*hr
  have b1 : (0:ℝ) ≤ r - 1/2 := by first | (norm_num; done) | linarith
  have b2 : (0:ℝ) ≤ 8*r - 11/2 := by first | (norm_num; done) | linarith
  have b3 : (0:ℝ) ≤ 28*r - 25 := by first | (norm_num; done) | linarith
  have b4 : (0:ℝ) ≤ 61*r - 68 := by first | (norm_num; done) | linarith
  have b5 : (0:ℝ) ≤ 76*r - 96 := by first | (norm_num; done) | linarith
  have b6 : (0:ℝ) ≤ 36*r - 48 := by first | (norm_num; done) | linarith
  have g : 0 ≤ (-C^3*r/4 - C^3/2 - C^2*S*r/4 - C*S^2*r/4 - C*S^2/2 - C*S*r/4 - C*S/4 + C*r/4 + C/2 - S^3*r/4 + 3*S^2*r/4 + 3*S^2/4 + 3*S*r/4 + S)*w^3 := by
    rw [e]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg b1 (mul_nonneg (pow_nonneg v0 1) (pow_nonneg v2 5))) (mul_nonneg b2 (mul_nonneg (pow_nonneg v0 2) (pow_nonneg v2 4)))) (mul_nonneg b3 (mul_nonneg (pow_nonneg v0 3) (pow_nonneg v2 3)))) (mul_nonneg b4 (mul_nonneg (pow_nonneg v0 4) (pow_nonneg v2 2)))) (mul_nonneg b5 (mul_nonneg (pow_nonneg v0 5) (pow_nonneg v2 1)))) (mul_nonneg b6 (mul_nonneg (pow_nonneg v0 6) (pow_nonneg v2 0)))
  exact (mul_nonneg_iff_of_pos_right (pow_pos w0 3)).1 g

theorem f_c1_2 (r C S : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) :
    0 ≤ -C^3*r/2 - C^3/2 - C^2*S/2 - C*S^2*r/2 - C*S^2/2 + C*S*r/4 + C*S/2 + C*r/2 + C/2 - S^3/2 + S^2*r/2 + S^2 + S*r/2 + S/2 := by
  obtain ⟨v, w, v0, v1, w0, hw, hC, hSw⟩ := param r C S hr r1 r2 hu hS hCS
  have v2 : 0 ≤ 1 - v := by linarith
  have e : (-C^3*r/2 - C^3/2 - C^2*S/2 - C*S^2*r/2 - C*S^2/2 + C*S*r/4 + C*S/2 + C*r/2 + C/2 - S^3/2 + S^2*r/2 + S^2 + S*r/2 + S/2)*w^3 = (2 - r/2)*(v^1*(1-v)^5) + (14 - 9*r/2)*(v^2*(1-v)^4) + (56 - 27*r)*(v^3*(1-v)^3) + (124 - 73*r)*(v^4*(1-v)^2) + (196 - 130*r)*(v^5*(1-v)^1) + (116 - 80*r)*(v^6*(1-v)^0) := by
    have : (-C^3*r/2 - C^3/2 - C^2*S/2 - C*S^2*r/2 - C*S^2/2 + C*S*r/4 + C*S/2 + C*r/2 + C/2 - S^3/2 + S^2*r/2 + S^2 + S*r/2 + S/2)*w^3 = (-r/2 - 1/2)*(C*w)^3*(S*w)^0*w^0+(-1/2)*(C*w)^2*(S*w)^1*w^0+(-r/2 - 1/2)*(C*w)^1*(S*w)^2*w^0+(r/4 + 1/2)*(C*w)^1*(S*w)^1*w^1+(r/2 + 1/2)*(C*w)^1*(S*w)^0*w^2+(-1/2)*(C*w)^0*(S*w)^3*w^0+(r/2 + 1)*(C*w)^0*(S*w)^2*w^1+(r/2 + 1/2)*(C*w)^0*(S*w)^1*w^2 := by ring
    rw [this, hC, hSw, hw]
    linear_combination (2*r^2*v^5 - 8*r^2*v^4 - 12*r*v^5 + 8*r*v^4 - 8*r*v^3 + 61*v^5/2 + 10*v^4 + 14*v^3 - 2*v^2 + 3*v/2)*hr
  have b1 : (0:ℝ) ≤ 2 - r/2 := by first | (norm_num; done) | linarith
  have b2 : (0:ℝ) ≤ 14 - 9*r/2 := by first | (norm_num; done) | linarith
  have b3 : (0:ℝ) ≤ 56 - 27*r := by first | (norm_num; done) | linarith
  have b4 : (0:ℝ) ≤ 124 - 73*r := by first | (norm_num; done) | linarith
  have b5 : (0:ℝ) ≤ 196 - 130*r := by first | (norm_num; done) | linarith
  have b6 : (0:ℝ) ≤ 116 - 80*r := by first | (norm_num; done) | linarith
  have g : 0 ≤ (-C^3*r/2 - C^3/2 - C^2*S/2 - C*S^2*r/2 - C*S^2/2 + C*S*r/4 + C*S/2 + C*r/2 + C/2 - S^3/2 + S^2*r/2 + S^2 + S*r/2 + S/2)*w^3 := by
    rw [e]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg b1 (mul_nonneg (pow_nonneg v0 1) (pow_nonneg v2 5))) (mul_nonneg b2 (mul_nonneg (pow_nonneg v0 2) (pow_nonneg v2 4)))) (mul_nonneg b3 (mul_nonneg (pow_nonneg v0 3) (pow_nonneg v2 3)))) (mul_nonneg b4 (mul_nonneg (pow_nonneg v0 4) (pow_nonneg v2 2)))) (mul_nonneg b5 (mul_nonneg (pow_nonneg v0 5) (pow_nonneg v2 1)))) (mul_nonneg b6 (mul_nonneg (pow_nonneg v0 6) (pow_nonneg v2 0)))
  exact (mul_nonneg_iff_of_pos_right (pow_pos w0 3)).1 g

theorem f_c1_3 (r C S : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) :
    0 ≤ -C^3*r/4 - C^3/2 - C^2*S*r/4 - C*S^2*r/4 - C*S^2/2 + 3*C*S*r/4 + 3*C*S/4 + C*r/4 + C/2 - S^3*r/4 + S^2*r/4 + S^2/4 + S*r/4 := by
  obtain ⟨v, w, v0, v1, w0, hw, hC, hSw⟩ := param r C S hr r1 r2 hu hS hCS
  have v2 : 0 ≤ 1 - v := by linarith
  have e : (-C^3*r/4 - C^3/2 - C^2*S*r/4 - C*S^2*r/4 - C*S^2/2 + 3*C*S*r/4 + 3*C*S/4 + C*r/4 + C/2 - S^3*r/4 + S^2*r/4 + S^2/4 + S*r/4)*w^3 = (3/2)*(v^1*(1-v)^5) + (r + 13/2)*(v^2*(1-v)^4) + (4*r + 11)*(v^3*(1-v)^3) + (11*r + 2)*(v^4*(1-v)^2) + (32*r - 36)*(v^5*(1-v)^1) + (24*r - 32)*(v^6*(1-v)^0) := by
    have : (-C^3*r/4 - C^3/2 - C^2*S*r/4 - C*S^2*r/4 - C*S^2/2 + 3*C*S*r/4 + 3*C*S/4 + C*r/4 + C/2 - S^3*r/4 + S^2*r/4 + S^2/4 + S*r/4)*w^3 = (-r/4 - 1/2)*(C*w)^3*(S*w)^0*w^0+(-r/4)*(C*w)^2*(S*w)^1*w^0+(-r/4 - 1/2)*(C*w)^1*(S*w)^2*w^0+(3*r/4 + 3/4)*(C*w)^1*(S*w)^1*w^1+(r/4 + 1/2)*(C*w)^1*(S*w)^0*w^2+(-r/4)*(C*w)^0*(S*w)^3*w^0+(r/4 + 1/4)*(C*w)^0*(S*w)^2*w^1+(r/4)*(C*w)^0*(S*w)^1*w^2 := by ring
    rw [this, hC, hSw, hw]
    linear_combination (-6*r^2*v^5 - 4*r^2*v^4 - 2*r^2*v^3 + 18*r*v^5 + 4*r*v^4 + 2*r*v^3 - 39*v^5/2 + v^4 - 3*v^2 + 3*v/2)*hr
  have b1 : (0:ℝ) ≤ 3/2 := by first | (norm_num; done) | linarith
  have b2 : (0:ℝ) ≤ r + 13/2 := by first | (norm_num; done) | linarith
  have b3 : (0:ℝ) ≤ 4*r + 11 := by first | (norm_num; done) | linarith
  have b4 : (0:ℝ) ≤ 11*r + 2 := by first | (norm_num; done) | linarith
  have b5 : (0:ℝ) ≤ 32*r - 36 := by first | (norm_num; done) | linarith
  have b6 : (0:ℝ) ≤ 24*r - 32 := by first | (norm_num; done) | linarith
  have g : 0 ≤ (-C^3*r/4 - C^3/2 - C^2*S*r/4 - C*S^2*r/4 - C*S^2/2 + 3*C*S*r/4 + 3*C*S/4 + C*r/4 + C/2 - S^3*r/4 + S^2*r/4 + S^2/4 + S*r/4)*w^3 := by
    rw [e]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg b1 (mul_nonneg (pow_nonneg v0 1) (pow_nonneg v2 5))) (mul_nonneg b2 (mul_nonneg (pow_nonneg v0 2) (pow_nonneg v2 4)))) (mul_nonneg b3 (mul_nonneg (pow_nonneg v0 3) (pow_nonneg v2 3)))) (mul_nonneg b4 (mul_nonneg (pow_nonneg v0 4) (pow_nonneg v2 2)))) (mul_nonneg b5 (mul_nonneg (pow_nonneg v0 5) (pow_nonneg v2 1)))) (mul_nonneg b6 (mul_nonneg (pow_nonneg v0 6) (pow_nonneg v2 0)))
  exact (mul_nonneg_iff_of_pos_right (pow_pos w0 3)).1 g

theorem f_c1_4 (r C S : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) :
    0 ≤ -C^2*r/2 - C^2/2 - C*S/2 + C*r/2 + C - S*r/4 - 7*S/10 + r/2 + 1/2 := by
  obtain ⟨v, w, v0, v1, w0, hw, hC, hSw⟩ := param r C S hr r1 r2 hu hS hCS
  have v2 : 0 ≤ 1 - v := by linarith
  have e : (-C^2*r/2 - C^2/2 - C*S/2 + C*r/2 + C - S*r/4 - 7*S/10 + r/2 + 1/2)*w^2 = (r/2 + 1)*(v^0*(1-v)^4) + (r/10 + 27/5)*(v^1*(1-v)^3) + (41/5 - 7*r/10)*(v^2*(1-v)^2) + (9*r/5 + 2)*(v^3*(1-v)^1) + (28*r/5 - 34/5)*(v^4*(1-v)^0) := by
    have : (-C^2*r/2 - C^2/2 - C*S/2 + C*r/2 + C - S*r/4 - 7*S/10 + r/2 + 1/2)*w^2 = (-r/2 - 1/2)*(C*w)^2*(S*w)^0*w^0+(-1/2)*(C*w)^1*(S*w)^1*w^0+(r/2 + 1)*(C*w)^1*(S*w)^0*w^1+(-r/4 - 7/10)*(C*w)^0*(S*w)^1*w^1+(r/2 + 1/2)*(C*w)^0*(S*w)^0*w^2 := by ring
    rw [this, hC, hSw, hw]
    linear_combination (-2*r*v^4 + r*v^3 + 2*v^4 - 17*v^3/10 - 4*v^2 - v/2)*hr
  have b0 : (0:ℝ) ≤ r/2 + 1 := by first | (norm_num; done) | linarith
  have b1 : (0:ℝ) ≤ r/10 + 27/5 := by first | (norm_num; done) | linarith
  have b2 : (0:ℝ) ≤ 41/5 - 7*r/10 := by first | (norm_num; done) | linarith
  have b3 : (0:ℝ) ≤ 9*r/5 + 2 := by first | (norm_num; done) | linarith
  have b4 : (0:ℝ) ≤ 28*r/5 - 34/5 := by first | (norm_num; done) | linarith
  have g : 0 ≤ (-C^2*r/2 - C^2/2 - C*S/2 + C*r/2 + C - S*r/4 - 7*S/10 + r/2 + 1/2)*w^2 := by
    rw [e]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg b0 (mul_nonneg (pow_nonneg v0 0) (pow_nonneg v2 4))) (mul_nonneg b1 (mul_nonneg (pow_nonneg v0 1) (pow_nonneg v2 3)))) (mul_nonneg b2 (mul_nonneg (pow_nonneg v0 2) (pow_nonneg v2 2)))) (mul_nonneg b3 (mul_nonneg (pow_nonneg v0 3) (pow_nonneg v2 1)))) (mul_nonneg b4 (mul_nonneg (pow_nonneg v0 4) (pow_nonneg v2 0)))
  exact (mul_nonneg_iff_of_pos_right (pow_pos w0 2)).1 g

theorem f_c1_5 (r C S : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) :
    0 ≤ -C^2*r/4 - C^2/2 + C*S/2 + 3*C*r/20 + C/4 + S^2*r/4 - 17*S*r/20 - 3*S/4 + r/2 + 1/2 := by
  obtain ⟨v, w, v0, v1, w0, hw, hC, hSw⟩ := param r C S hr r1 r2 hu hS hCS
  have v2 : 0 ≤ 1 - v := by linarith
  have e : (-C^2*r/4 - C^2/2 + C*S/2 + 3*C*r/20 + C/4 + S^2*r/4 - 17*S*r/20 - 3*S/4 + r/2 + 1/2)*w^2 = (2*r/5 + 1/4)*(v^0*(1-v)^4) + (14*r/5 - 19/10)*(v^1*(1-v)^3) + (19*r/2 - 56/5)*(v^2*(1-v)^2) + (58*r/5 - 76/5)*(v^3*(1-v)^1) + (46*r/5 - 64/5)*(v^4*(1-v)^0) := by
    have : (-C^2*r/4 - C^2/2 + C*S/2 + 3*C*r/20 + C/4 + S^2*r/4 - 17*S*r/20 - 3*S/4 + r/2 + 1/2)*w^2 = (-r/4 - 1/2)*(C*w)^2*(S*w)^0*w^0+(1/2)*(C*w)^1*(S*w)^1*w^0+(3*r/20 + 1/4)*(C*w)^1*(S*w)^0*w^1+(r/4)*(C*w)^0*(S*w)^2*w^0+(-17*r/20 - 3/4)*(C*w)^0*(S*w)^1*w^1+(r/2 + 1/2)*(C*w)^0*(S*w)^0*w^2 := by ring
    rw [this, hC, hSw, hw]
    linear_combination (2*r*v^4/5 + 17*r*v^3/5 + r*v^2 - 11*v^4/5 - 7*v^3/2 - 5*v^2 - 17*v/10)*hr
  have b0 : (0:ℝ) ≤ 2*r/5 + 1/4 := by first | (norm_num; done) | linarith
  have b1 : (0:ℝ) ≤ 14*r/5 - 19/10 := by first | (norm_num; done) | linarith
  have b2 : (0:ℝ) ≤ 19*r/2 - 56/5 := by first | (norm_num; done) | linarith
  have b3 : (0:ℝ) ≤ 58*r/5 - 76/5 := by first | (norm_num; done) | linarith
  have b4 : (0:ℝ) ≤ 46*r/5 - 64/5 := by first | (norm_num; done) | linarith
  have g : 0 ≤ (-C^2*r/4 - C^2/2 + C*S/2 + 3*C*r/20 + C/4 + S^2*r/4 - 17*S*r/20 - 3*S/4 + r/2 + 1/2)*w^2 := by
    rw [e]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg b0 (mul_nonneg (pow_nonneg v0 0) (pow_nonneg v2 4))) (mul_nonneg b1 (mul_nonneg (pow_nonneg v0 1) (pow_nonneg v2 3)))) (mul_nonneg b2 (mul_nonneg (pow_nonneg v0 2) (pow_nonneg v2 2)))) (mul_nonneg b3 (mul_nonneg (pow_nonneg v0 3) (pow_nonneg v2 1)))) (mul_nonneg b4 (mul_nonneg (pow_nonneg v0 4) (pow_nonneg v2 0)))
  exact (mul_nonneg_iff_of_pos_right (pow_pos w0 2)).1 g

theorem f_c1_6 (r C S : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) :
    0 ≤ -C^2*r/4 - 7*C^2/10 - C*S*r/2 - C*S + C*r/2 + C/2 - S^2/5 + S*r/2 + S/2 := by
  obtain ⟨v, w, v0, v1, w0, hw, hC, hSw⟩ := param r C S hr r1 r2 hu hS hCS
  have v2 : 0 ≤ 1 - v := by linarith
  have e : (-C^2*r/4 - 7*C^2/10 - C*S*r/2 - C*S + C*r/2 + C/2 - S^2/5 + S*r/2 + S/2)*w^2 = (r/4 - 1/5)*(v^0*(1-v)^5) + (r/4)*(v^1*(1-v)^4) + (9/5 - 6*r/5)*(v^2*(1-v)^3) + (12/5 - 8*r/5)*(v^3*(1-v)^2) + (9*r/5 - 2)*(v^4*(1-v)^1) + (11*r/5 - 14/5)*(v^5*(1-v)^0) := by
    have : (-C^2*r/4 - 7*C^2/10 - C*S*r/2 - C*S + C*r/2 + C/2 - S^2/5 + S*r/2 + S/2)*w^2 = (-r/4 - 7/10)*(C*w)^2*(S*w)^0*w^0+(-r/2 - 1)*(C*w)^1*(S*w)^1*w^0+(r/2 + 1/2)*(C*w)^1*(S*w)^0*w^1+(-1/5)*(C*w)^0*(S*w)^2*w^0+(r/2 + 1/2)*(C*w)^0*(S*w)^1*w^1 := by ring
    rw [this, hC, hSw, hw]
    linear_combination (-3*r*v^4 - 4*r*v^3 + 21*v^4/5 + 4*v^3 - 9*v^2/5)*hr
  have b0 : (0:ℝ) ≤ r/4 - 1/5 := by first | (norm_num; done) | linarith
  have b1 : (0:ℝ) ≤ r/4 := by first | (norm_num; done) | linarith
  have b2 : (0:ℝ) ≤ 9/5 - 6*r/5 := by first | (norm_num; done) | linarith
  have b3 : (0:ℝ) ≤ 12/5 - 8*r/5 := by first | (norm_num; done) | linarith
  have b4 : (0:ℝ) ≤ 9*r/5 - 2 := by first | (norm_num; done) | linarith
  have b5 : (0:ℝ) ≤ 11*r/5 - 14/5 := by first | (norm_num; done) | linarith
  have g : 0 ≤ (-C^2*r/4 - 7*C^2/10 - C*S*r/2 - C*S + C*r/2 + C/2 - S^2/5 + S*r/2 + S/2)*w^2 := by
    rw [e]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg b0 (mul_nonneg (pow_nonneg v0 0) (pow_nonneg v2 5))) (mul_nonneg b1 (mul_nonneg (pow_nonneg v0 1) (pow_nonneg v2 4)))) (mul_nonneg b2 (mul_nonneg (pow_nonneg v0 2) (pow_nonneg v2 3)))) (mul_nonneg b3 (mul_nonneg (pow_nonneg v0 3) (pow_nonneg v2 2)))) (mul_nonneg b4 (mul_nonneg (pow_nonneg v0 4) (pow_nonneg v2 1)))) (mul_nonneg b5 (mul_nonneg (pow_nonneg v0 5) (pow_nonneg v2 0)))
  exact (mul_nonneg_iff_of_pos_right (pow_pos w0 2)).1 g

theorem f_c1_7 (r C S : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) :
    0 ≤ -17*C^2*r/20 - 3*C^2/4 - C*S*r/4 - C*S/4 + 3*C*r/4 + C - S^2*r/10 + S*r/4 + S/2 := by
  obtain ⟨v, w, v0, v1, w0, hw, hC, hSw⟩ := param r C S hr r1 r2 hu hS hCS
  have v2 : 0 ≤ 1 - v := by linarith
  have e : (-17*C^2*r/20 - 3*C^2/4 - C*S*r/4 - C*S/4 + 3*C*r/4 + C - S^2*r/10 + S*r/4 + S/2)*w^2 = (1/4 - r/10)*(v^0*(1-v)^4) + (r/10 + 1/2)*(v^1*(1-v)^3) + (9*r/5 - 7/10)*(v^2*(1-v)^2) + (17*r/5 - 12/5)*(v^3*(1-v)^1) + (36/5 - 22*r/5)*(v^4*(1-v)^0) := by
    have : (-17*C^2*r/20 - 3*C^2/4 - C*S*r/4 - C*S/4 + 3*C*r/4 + C - S^2*r/10 + S*r/4 + S/2)*w^2 = (-17*r/20 - 3/4)*(C*w)^2*(S*w)^0*w^0+(-r/4 - 1/4)*(C*w)^1*(S*w)^1*w^0+(3*r/4 + 1)*(C*w)^1*(S*w)^0*w^1+(-r/10)*(C*w)^0*(S*w)^2*w^0+(r/4 + 1/2)*(C*w)^0*(S*w)^1*w^1 := by ring
    rw [this, hC, hSw, hw]
    linear_combination (-32*r*v^4/5 - 2*r*v^3 - 2*r*v^2/5 + 61*v^4/5 + 2*v^3 - 13*v^2/5)*hr
  have b0 : (0:ℝ) ≤ 1/4 - r/10 := by first | (norm_num; done) | linarith
  have b1 : (0:ℝ) ≤ r/10 + 1/2 := by first | (norm_num; done) | linarith
  have b2 : (0:ℝ) ≤ 9*r/5 - 7/10 := by first | (norm_num; done) | linarith
  have b3 : (0:ℝ) ≤ 17*r/5 - 12/5 := by first | (norm_num; done) | linarith
  have b4 : (0:ℝ) ≤ 36/5 - 22*r/5 := by first | (norm_num; done) | linarith
  have g : 0 ≤ (-17*C^2*r/20 - 3*C^2/4 - C*S*r/4 - C*S/4 + 3*C*r/4 + C - S^2*r/10 + S*r/4 + S/2)*w^2 := by
    rw [e]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg b0 (mul_nonneg (pow_nonneg v0 0) (pow_nonneg v2 4))) (mul_nonneg b1 (mul_nonneg (pow_nonneg v0 1) (pow_nonneg v2 3)))) (mul_nonneg b2 (mul_nonneg (pow_nonneg v0 2) (pow_nonneg v2 2)))) (mul_nonneg b3 (mul_nonneg (pow_nonneg v0 3) (pow_nonneg v2 1)))) (mul_nonneg b4 (mul_nonneg (pow_nonneg v0 4) (pow_nonneg v2 0)))
  exact (mul_nonneg_iff_of_pos_right (pow_pos w0 2)).1 g

theorem f_c3_0 (r C S : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) :
    0 ≤ -C^2*r/2 - C^2/2 - C*S*r/2 - C*S/2 + C*r + C := by
  obtain ⟨v, w, v0, v1, w0, hw, hC, hSw⟩ := param r C S hr r1 r2 hu hS hCS
  have v2 : 0 ≤ 1 - v := by linarith
  have e : (-C^2*r/2 - C^2/2 - C*S*r/2 - C*S/2 + C*r + C)*w^2 = (r/2 + 1/2)*(v^0*(1-v)^4) + (2*r + 1)*(v^1*(1-v)^3) + (4*r - 1)*(v^2*(1-v)^2) + (2*r)*(v^3*(1-v)^1) + (12 - 8*r)*(v^4*(1-v)^0) := by
    have : (-C^2*r/2 - C^2/2 - C*S*r/2 - C*S/2 + C*r + C)*w^2 = (-r/2 - 1/2)*(C*w)^2*(S*w)^0*w^0+(-r/2 - 1/2)*(C*w)^1*(S*w)^1*w^0+(r + 1)*(C*w)^1*(S*w)^0*w^1 := by ring
    rw [this, hC, hSw, hw]
    linear_combination (-6*r*v^4 - 2*r*v^3 + 12*v^4 + 3*v^3 - 2*v^2 - v)*hr
  have b0 : (0:ℝ) ≤ r/2 + 1/2 := by first | (norm_num; done) | linarith
  have b1 : (0:ℝ) ≤ 2*r + 1 := by first | (norm_num; done) | linarith
  have b2 : (0:ℝ) ≤ 4*r - 1 := by first | (norm_num; done) | linarith
  have b3 : (0:ℝ) ≤ 2*r := by first | (norm_num; done) | linarith
  have b4 : (0:ℝ) ≤ 12 - 8*r := by first | (norm_num; done) | linarith
  have g : 0 ≤ (-C^2*r/2 - C^2/2 - C*S*r/2 - C*S/2 + C*r + C)*w^2 := by
    rw [e]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg b0 (mul_nonneg (pow_nonneg v0 0) (pow_nonneg v2 4))) (mul_nonneg b1 (mul_nonneg (pow_nonneg v0 1) (pow_nonneg v2 3)))) (mul_nonneg b2 (mul_nonneg (pow_nonneg v0 2) (pow_nonneg v2 2)))) (mul_nonneg b3 (mul_nonneg (pow_nonneg v0 3) (pow_nonneg v2 1)))) (mul_nonneg b4 (mul_nonneg (pow_nonneg v0 4) (pow_nonneg v2 0)))
  exact (mul_nonneg_iff_of_pos_right (pow_pos w0 2)).1 g

theorem f_c3_1 (r C S : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) :
    0 ≤ -2*C^2*r/5 - C^2 + 3*C*r/4 + C + S^2*r/10 - S*r/4 - S/2 := by
  obtain ⟨v, w, v0, v1, w0, hw, hC, hSw⟩ := param r C S hr r1 r2 hu hS hCS
  have v2 : 0 ≤ 1 - v := by linarith
  have e : (-2*C^2*r/5 - C^2 + 3*C*r/4 + C + S^2*r/10 - S*r/4 - S/2)*w^2 = (7*r/20)*(v^0*(1-v)^4) + (9*r/10)*(v^1*(1-v)^3) + (r/5 + 6/5)*(v^2*(1-v)^2) + (22/5 - 12*r/5)*(v^3*(1-v)^1) + (12*r/5 - 16/5)*(v^4*(1-v)^0) := by
    have : (-2*C^2*r/5 - C^2 + 3*C*r/4 + C + S^2*r/10 - S*r/4 - S/2)*w^2 = (-2*r/5 - 1)*(C*w)^2*(S*w)^0*w^0+(3*r/4 + 1)*(C*w)^1*(S*w)^0*w^1+(r/10)*(C*w)^0*(S*w)^2*w^0+(-r/4 - 1/2)*(C*w)^0*(S*w)^1*w^1 := by ring
    rw [this, hC, hSw, hw]
    linear_combination (-23*r*v^4/5 + r*v^3 + 2*r*v^2/5 + 29*v^4/5 - v^3/2 - 12*v^2/5 - v/2)*hr
  have b0 : (0:ℝ) ≤ 7*r/20 := by first | (norm_num; done) | linarith
  have b1 : (0:ℝ) ≤ 9*r/10 := by first | (norm_num; done) | linarith
  have b2 : (0:ℝ) ≤ r/5 + 6/5 := by first | (norm_num; done) | linarith
  have b3 : (0:ℝ) ≤ 22/5 - 12*r/5 := by first | (norm_num; done) | linarith
  have b4 : (0:ℝ) ≤ 12*r/5 - 16/5 := by first | (norm_num; done) | linarith
  have g : 0 ≤ (-2*C^2*r/5 - C^2 + 3*C*r/4 + C + S^2*r/10 - S*r/4 - S/2)*w^2 := by
    rw [e]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg b0 (mul_nonneg (pow_nonneg v0 0) (pow_nonneg v2 4))) (mul_nonneg b1 (mul_nonneg (pow_nonneg v0 1) (pow_nonneg v2 3)))) (mul_nonneg b2 (mul_nonneg (pow_nonneg v0 2) (pow_nonneg v2 2)))) (mul_nonneg b3 (mul_nonneg (pow_nonneg v0 3) (pow_nonneg v2 1)))) (mul_nonneg b4 (mul_nonneg (pow_nonneg v0 4) (pow_nonneg v2 0)))
  exact (mul_nonneg_iff_of_pos_right (pow_pos w0 2)).1 g

theorem f_c3_2 (r C S : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) :
    0 ≤ -C*S*r/2 - C*S/2 - C*r/2 - 3*C/10 - S^2/2 + S*r/2 + S/2 + r/2 + 1/2 := by
  obtain ⟨v, w, v0, v1, w0, hw, hC, hSw⟩ := param r C S hr r1 r2 hu hS hCS
  have v2 : 0 ≤ 1 - v := by linarith
  have e : (-C*S*r/2 - C*S/2 - C*r/2 - 3*C/10 - S^2/2 + S*r/2 + S/2 + r/2 + 1/2)*w^2 = (1/5)*(v^0*(1-v)^4) + (4/5)*(v^1*(1-v)^3) + (5*r - 29/5)*(v^2*(1-v)^2) + (6*r - 36/5)*(v^3*(1-v)^1) + (42*r/5 - 56/5)*(v^4*(1-v)^0) := by
    have : (-C*S*r/2 - C*S/2 - C*r/2 - 3*C/10 - S^2/2 + S*r/2 + S/2 + r/2 + 1/2)*w^2 = (-r/2 - 1/2)*(C*w)^1*(S*w)^1*w^0+(-r/2 - 3/10)*(C*w)^1*(S*w)^0*w^1+(-1/2)*(C*w)^0*(S*w)^2*w^0+(r/2 + 1/2)*(C*w)^0*(S*w)^1*w^1+(r/2 + 1/2)*(C*w)^0*(S*w)^0*w^2 := by ring
    rw [this, hC, hSw, hw]
    linear_combination (4*r*v^4 - 4*r*v^3 - 44*v^4/5 + 6*v^3 - 4*v^2)*hr
  have b0 : (0:ℝ) ≤ 1/5 := by first | (norm_num; done) | linarith
  have b1 : (0:ℝ) ≤ 4/5 := by first | (norm_num; done) | linarith
  have b2 : (0:ℝ) ≤ 5*r - 29/5 := by first | (norm_num; done) | linarith
  have b3 : (0:ℝ) ≤ 6*r - 36/5 := by first | (norm_num; done) | linarith
  have b4 : (0:ℝ) ≤ 42*r/5 - 56/5 := by first | (norm_num; done) | linarith
  have g : 0 ≤ (-C*S*r/2 - C*S/2 - C*r/2 - 3*C/10 - S^2/2 + S*r/2 + S/2 + r/2 + 1/2)*w^2 := by
    rw [e]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg b0 (mul_nonneg (pow_nonneg v0 0) (pow_nonneg v2 4))) (mul_nonneg b1 (mul_nonneg (pow_nonneg v0 1) (pow_nonneg v2 3)))) (mul_nonneg b2 (mul_nonneg (pow_nonneg v0 2) (pow_nonneg v2 2)))) (mul_nonneg b3 (mul_nonneg (pow_nonneg v0 3) (pow_nonneg v2 1)))) (mul_nonneg b4 (mul_nonneg (pow_nonneg v0 4) (pow_nonneg v2 0)))
  exact (mul_nonneg_iff_of_pos_right (pow_pos w0 2)).1 g

theorem f_c3_3 (r C S : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) :
    0 ≤ -C^2*r/4 - C^2/2 - C*S*r/2 - C*S/2 + C*r/10 - S^2*r/4 + 2*S*r/5 + S + r/2 + 1/2 := by
  obtain ⟨v, w, v0, v1, w0, hw, hC, hSw⟩ := param r C S hr r1 r2 hu hS hCS
  have v2 : 0 ≤ 1 - v := by linarith
  have e : (-C^2*r/4 - C^2/2 - C*S*r/2 - C*S/2 + C*r/10 - S^2*r/4 + 2*S*r/5 + S + r/2 + 1/2)*w^2 = (7*r/20)*(v^0*(1-v)^4) + (13*r/5 - 7/5)*(v^1*(1-v)^3) + (16*r/5 - 1/5)*(v^2*(1-v)^2) + (12*r/5 + 4/5)*(v^3*(1-v)^1) + (4*r - 4)*(v^4*(1-v)^0) := by
    have : (-C^2*r/4 - C^2/2 - C*S*r/2 - C*S/2 + C*r/10 - S^2*r/4 + 2*S*r/5 + S + r/2 + 1/2)*w^2 = (-r/4 - 1/2)*(C*w)^2*(S*w)^0*w^0+(-r/2 - 1/2)*(C*w)^1*(S*w)^1*w^0+(r/10)*(C*w)^1*(S*w)^0*w^1+(-r/4)*(C*w)^0*(S*w)^2*w^0+(2*r/5 + 1)*(C*w)^0*(S*w)^1*w^1+(r/2 + 1/2)*(C*w)^0*(S*w)^0*w^2 := by ring
    rw [this, hC, hSw, hw]
    linear_combination (3*r*v^4/5 - 18*r*v^3/5 - r*v^2 - 9*v^4/5 + 3*v^3 - v^2 - v/5)*hr
  have b0 : (0:ℝ) ≤ 7*r/20 := by first | (norm_num; done) | linarith
  have b1 : (0:ℝ) ≤ 13*r/5 - 7/5 := by first | (norm_num; done) | linarith
  have b2 : (0:ℝ) ≤ 16*r/5 - 1/5 := by first | (norm_num; done) | linarith
  have b3 : (0:ℝ) ≤ 12*r/5 + 4/5 := by first | (norm_num; done) | linarith
  have b4 : (0:ℝ) ≤ 4*r - 4 := by first | (norm_num; done) | linarith
  have g : 0 ≤ (-C^2*r/4 - C^2/2 - C*S*r/2 - C*S/2 + C*r/10 - S^2*r/4 + 2*S*r/5 + S + r/2 + 1/2)*w^2 := by
    rw [e]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg b0 (mul_nonneg (pow_nonneg v0 0) (pow_nonneg v2 4))) (mul_nonneg b1 (mul_nonneg (pow_nonneg v0 1) (pow_nonneg v2 3)))) (mul_nonneg b2 (mul_nonneg (pow_nonneg v0 2) (pow_nonneg v2 2)))) (mul_nonneg b3 (mul_nonneg (pow_nonneg v0 3) (pow_nonneg v2 1)))) (mul_nonneg b4 (mul_nonneg (pow_nonneg v0 4) (pow_nonneg v2 0)))
  exact (mul_nonneg_iff_of_pos_right (pow_pos w0 2)).1 g

theorem f_c3_4 (r C S : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) :
    0 ≤ -C^2*r/2 - C^2/2 - C*S*r/2 - C*S + C*r/2 + C/2 - S^2/2 + S*r/2 + S/2 + r/2 + 1/2 := by
  obtain ⟨v, w, v0, v1, w0, hw, hC, hSw⟩ := param r C S hr r1 r2 hu hS hCS
  have v2 : 0 ≤ 1 - v := by linarith
  have e : (-C^2*r/2 - C^2/2 - C*S*r/2 - C*S + C*r/2 + C/2 - S^2/2 + S*r/2 + S/2 + r/2 + 1/2)*w^2 = (r/2 + 1/2)*(v^0*(1-v)^4) + (r + 3)*(v^1*(1-v)^3) + (6*r - 2)*(v^2*(1-v)^2) + (12*r - 12)*(v^3*(1-v)^1) + (4*r - 4)*(v^4*(1-v)^0) := by
    have : (-C^2*r/2 - C^2/2 - C*S*r/2 - C*S + C*r/2 + C/2 - S^2/2 + S*r/2 + S/2 + r/2 + 1/2)*w^2 = (-r/2 - 1/2)*(C*w)^2*(S*w)^0*w^0+(-r/2 - 1)*(C*w)^1*(S*w)^1*w^0+(r/2 + 1/2)*(C*w)^1*(S*w)^0*w^1+(-1/2)*(C*w)^0*(S*w)^2*w^0+(r/2 + 1/2)*(C*w)^0*(S*w)^1*w^1+(r/2 + 1/2)*(C*w)^0*(S*w)^0*w^2 := by ring
    rw [this, hC, hSw, hw]
    linear_combination (-2*r*v^4 - 4*r*v^3 + 4*v^4 + 4*v^3 - 6*v^2)*hr
  have b0 : (0:ℝ) ≤ r/2 + 1/2 := by first | (norm_num; done) | linarith
  have b1 : (0:ℝ) ≤ r + 3 := by first | (norm_num; done) | linarith
  have b2 : (0:ℝ) ≤ 6*r - 2 := by first | (norm_num; done) | linarith
  have b3 : (0:ℝ) ≤ 12*r - 12 := by first | (norm_num; done) | linarith
  have b4 : (0:ℝ) ≤ 4*r - 4 := by first | (norm_num; done) | linarith
  have g : 0 ≤ (-C^2*r/2 - C^2/2 - C*S*r/2 - C*S + C*r/2 + C/2 - S^2/2 + S*r/2 + S/2 + r/2 + 1/2)*w^2 := by
    rw [e]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg b0 (mul_nonneg (pow_nonneg v0 0) (pow_nonneg v2 4))) (mul_nonneg b1 (mul_nonneg (pow_nonneg v0 1) (pow_nonneg v2 3)))) (mul_nonneg b2 (mul_nonneg (pow_nonneg v0 2) (pow_nonneg v2 2)))) (mul_nonneg b3 (mul_nonneg (pow_nonneg v0 3) (pow_nonneg v2 1)))) (mul_nonneg b4 (mul_nonneg (pow_nonneg v0 4) (pow_nonneg v2 0)))
  exact (mul_nonneg_iff_of_pos_right (pow_pos w0 2)).1 g

theorem f_c3_5 (r C S : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) :
    0 ≤ -C^2*r/2 - C^2 - C*S*r/2 + C*r/2 + C + r/2 + 1/2 := by
  obtain ⟨v, w, v0, v1, w0, hw, hC, hSw⟩ := param r C S hr r1 r2 hu hS hCS
  have v2 : 0 ≤ 1 - v := by linarith
  have e : (-C^2*r/2 - C^2 - C*S*r/2 + C*r/2 + C + r/2 + 1/2)*w^2 = (r/2 + 1/2)*(v^0*(1-v)^4) + (3*r)*(v^1*(1-v)^3) + (6*r - 2)*(v^2*(1-v)^2) + (8 - 2*r)*(v^3*(1-v)^1) + (4*r - 4)*(v^4*(1-v)^0) := by
    have : (-C^2*r/2 - C^2 - C*S*r/2 + C*r/2 + C + r/2 + 1/2)*w^2 = (-r/2 - 1)*(C*w)^2*(S*w)^0*w^0+(-r/2)*(C*w)^1*(S*w)^1*w^0+(r/2 + 1)*(C*w)^1*(S*w)^0*w^1+(r/2 + 1/2)*(C*w)^0*(S*w)^0*w^2 := by ring
    rw [this, hC, hSw, hw]
    linear_combination (-2*r*v^4 - 2*r*v^3 + 5*v^3 - 4*v^2 - v)*hr
  have b0 : (0:ℝ) ≤ r/2 + 1/2 := by first | (norm_num; done) | linarith
  have b1 : (0:ℝ) ≤ 3*r := by first | (norm_num; done) | linarith
  have b2 : (0:ℝ) ≤ 6*r - 2 := by first | (norm_num; done) | linarith
  have b3 : (0:ℝ) ≤ 8 - 2*r := by first | (norm_num; done) | linarith
  have b4 : (0:ℝ) ≤ 4*r - 4 := by first | (norm_num; done) | linarith
  have g : 0 ≤ (-C^2*r/2 - C^2 - C*S*r/2 + C*r/2 + C + r/2 + 1/2)*w^2 := by
    rw [e]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg b0 (mul_nonneg (pow_nonneg v0 0) (pow_nonneg v2 4))) (mul_nonneg b1 (mul_nonneg (pow_nonneg v0 1) (pow_nonneg v2 3)))) (mul_nonneg b2 (mul_nonneg (pow_nonneg v0 2) (pow_nonneg v2 2)))) (mul_nonneg b3 (mul_nonneg (pow_nonneg v0 3) (pow_nonneg v2 1)))) (mul_nonneg b4 (mul_nonneg (pow_nonneg v0 4) (pow_nonneg v2 0)))
  exact (mul_nonneg_iff_of_pos_right (pow_pos w0 2)).1 g

theorem f_c3_6 (r C S : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) :
    0 ≤ -C^3*r/2 - C^3/2 - C^2*S/2 + C^2*r/2 + C^2/2 - C*S^2*r/2 - C*S^2/2 - C*S*r/2 - C*S/2 + C*r/2 + C/2 - S^3/2 + S*r/2 + S/2 := by
  obtain ⟨v, w, v0, v1, w0, hw, hC, hSw⟩ := param r C S hr r1 r2 hu hS hCS
  have v2 : 0 ≤ 1 - v := by linarith
  have e : (-C^3*r/2 - C^3/2 - C^2*S/2 + C^2*r/2 + C^2/2 - C*S^2*r/2 - C*S^2/2 - C*S*r/2 - C*S/2 + C*r/2 + C/2 - S^3/2 + S*r/2 + S/2)*w^3 = (r/2 + 1/2)*(v^0*(1-v)^6) + (2*r + 4)*(v^1*(1-v)^5) + (2*r + 13)*(v^2*(1-v)^4) + (42 - 16*r)*(v^3*(1-v)^3) + (84 - 50*r)*(v^4*(1-v)^2) + (152 - 104*r)*(v^5*(1-v)^1) + (80 - 56*r)*(v^6*(1-v)^0) := by
    have : (-C^3*r/2 - C^3/2 - C^2*S/2 + C^2*r/2 + C^2/2 - C*S^2*r/2 - C*S^2/2 - C*S*r/2 - C*S/2 + C*r/2 + C/2 - S^3/2 + S*r/2 + S/2)*w^3 = (-r/2 - 1/2)*(C*w)^3*(S*w)^0*w^0+(-1/2)*(C*w)^2*(S*w)^1*w^0+(r/2 + 1/2)*(C*w)^2*(S*w)^0*w^1+(-r/2 - 1/2)*(C*w)^1*(S*w)^2*w^0+(-r/2 - 1/2)*(C*w)^1*(S*w)^1*w^1+(r/2 + 1/2)*(C*w)^1*(S*w)^0*w^2+(-1/2)*(C*w)^0*(S*w)^3*w^0+(r/2 + 1/2)*(C*w)^0*(S*w)^1*w^2 := by ring
    rw [this, hC, hSw, hw]
    linear_combination (-4*r^2*v^6 + 8*r^2*v^5 - 4*r^2*v^4 + 14*r*v^6 - 28*r*v^5 - 8*r*v^3 - 2*r*v^2 - 17*v^6 + 42*v^5 + 10*v^4 + 14*v^3 - v^2)*hr
  have b0 : (0:ℝ) ≤ r/2 + 1/2 := by first | (norm_num; done) | linarith
  have b1 : (0:ℝ) ≤ 2*r + 4 := by first | (norm_num; done) | linarith
  have b2 : (0:ℝ) ≤ 2*r + 13 := by first | (norm_num; done) | linarith
  have b3 : (0:ℝ) ≤ 42 - 16*r := by first | (norm_num; done) | linarith
  have b4 : (0:ℝ) ≤ 84 - 50*r := by first | (norm_num; done) | linarith
  have b5 : (0:ℝ) ≤ 152 - 104*r := by first | (norm_num; done) | linarith
  have b6 : (0:ℝ) ≤ 80 - 56*r := by first | (norm_num; done) | linarith
  have g : 0 ≤ (-C^3*r/2 - C^3/2 - C^2*S/2 + C^2*r/2 + C^2/2 - C*S^2*r/2 - C*S^2/2 - C*S*r/2 - C*S/2 + C*r/2 + C/2 - S^3/2 + S*r/2 + S/2)*w^3 := by
    rw [e]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg b0 (mul_nonneg (pow_nonneg v0 0) (pow_nonneg v2 6))) (mul_nonneg b1 (mul_nonneg (pow_nonneg v0 1) (pow_nonneg v2 5)))) (mul_nonneg b2 (mul_nonneg (pow_nonneg v0 2) (pow_nonneg v2 4)))) (mul_nonneg b3 (mul_nonneg (pow_nonneg v0 3) (pow_nonneg v2 3)))) (mul_nonneg b4 (mul_nonneg (pow_nonneg v0 4) (pow_nonneg v2 2)))) (mul_nonneg b5 (mul_nonneg (pow_nonneg v0 5) (pow_nonneg v2 1)))) (mul_nonneg b6 (mul_nonneg (pow_nonneg v0 6) (pow_nonneg v2 0)))
  exact (mul_nonneg_iff_of_pos_right (pow_pos w0 3)).1 g

theorem f_c3_7 (r C S : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) :
    0 ≤ -C^3*r/4 - C^3/2 - C^2*S*r/4 - C*S^2*r/4 - C*S^2/2 - C*S*r/2 - C*S + 3*C*r/4 + C - S^3*r/4 + S*r/4 + S/2 := by
  obtain ⟨v, w, v0, v1, w0, hw, hC, hSw⟩ := param r C S hr r1 r2 hu hS hCS
  have v2 : 0 ≤ 1 - v := by linarith
  have e : (-C^3*r/4 - C^3/2 - C^2*S*r/4 - C*S^2*r/4 - C*S^2/2 - C*S*r/2 - C*S + 3*C*r/4 + C - S^3*r/4 + S*r/4 + S/2)*w^3 = (r/2 + 1/2)*(v^0*(1-v)^6) + (3*r + 2)*(v^1*(1-v)^5) + (8*r + 2)*(v^2*(1-v)^4) + (22*r - 16)*(v^3*(1-v)^3) + (38*r - 44)*(v^4*(1-v)^2) + (76*r - 104)*(v^5*(1-v)^1) + (40*r - 56)*(v^6*(1-v)^0) := by
    have : (-C^3*r/4 - C^3/2 - C^2*S*r/4 - C*S^2*r/4 - C*S^2/2 - C*S*r/2 - C*S + 3*C*r/4 + C - S^3*r/4 + S*r/4 + S/2)*w^3 = (-r/4 - 1/2)*(C*w)^3*(S*w)^0*w^0+(-r/4)*(C*w)^2*(S*w)^1*w^0+(-r/4 - 1/2)*(C*w)^1*(S*w)^2*w^0+(-r/2 - 1)*(C*w)^1*(S*w)^1*w^1+(3*r/4 + 1)*(C*w)^1*(S*w)^0*w^2+(-r/4)*(C*w)^0*(S*w)^3*w^0+(r/4 + 1/2)*(C*w)^0*(S*w)^1*w^2 := by ring
    rw [this, hC, hSw, hw]
    linear_combination (4*r^2*v^6 + 4*r^2*v^5 - 2*r^2*v^4 - 2*r^2*v^3 - 14*r*v^6 - 4*r*v^5 - 3*r*v^4 + 2*r*v^3 - r*v^2 + 17*v^6 - 19*v^5 + 10*v^4 - 4*v^3 - 3*v^2 - v)*hr
  have b0 : (0:ℝ) ≤ r/2 + 1/2 := by first | (norm_num; done) | linarith
  have b1 : (0:ℝ) ≤ 3*r + 2 := by first | (norm_num; done) | linarith
  have b2 : (0:ℝ) ≤ 8*r + 2 := by first | (norm_num; done) | linarith
  have b3 : (0:ℝ) ≤ 22*r - 16 := by first | (norm_num; done) | linarith
  have b4 : (0:ℝ) ≤ 38*r - 44 := by first | (norm_num; done) | linarith
  have b5 : (0:ℝ) ≤ 76*r - 104 := by first | (norm_num; done) | linarith
  have b6 : (0:ℝ) ≤ 40*r - 56 := by first | (norm_num; done) | linarith
  have g : 0 ≤ (-C^3*r/4 - C^3/2 - C^2*S*r/4 - C*S^2*r/4 - C*S^2/2 - C*S*r/2 - C*S + 3*C*r/4 + C - S^3*r/4 + S*r/4 + S/2)*w^3 := by
    rw [e]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg b0 (mul_nonneg (pow_nonneg v0 0) (pow_nonneg v2 6))) (mul_nonneg b1 (mul_nonneg (pow_nonneg v0 1) (pow_nonneg v2 5)))) (mul_nonneg b2 (mul_nonneg (pow_nonneg v0 2) (pow_nonneg v2 4)))) (mul_nonneg b3 (mul_nonneg (pow_nonneg v0 3) (pow_nonneg v2 3)))) (mul_nonneg b4 (mul_nonneg (pow_nonneg v0 4) (pow_nonneg v2 2)))) (mul_nonneg b5 (mul_nonneg (pow_nonneg v0 5) (pow_nonneg v2 1)))) (mul_nonneg b6 (mul_nonneg (pow_nonneg v0 6) (pow_nonneg v2 0)))
  exact (mul_nonneg_iff_of_pos_right (pow_pos w0 3)).1 g

end Oct4