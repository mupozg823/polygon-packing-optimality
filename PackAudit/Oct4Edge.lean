import PackAudit.Oct4Ineq
/-! 생성된 파일(exact/py/gen.py). 변마다 n_k·(c-q) ≤ h. 곱수 둘과 Oct4Ineq 의 부등식 하나로 나온다. -/
namespace Oct4
set_option linter.unusedVariables false

theorem e_a1_0 (r C S x y : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) 
    (hxE : x ≤ -C*r/2 - C/2 - S/2) (hym : y ≤ -C*r/2 - C/2 - S/2 + 5*r/4 + 3/2) :
    0 ≤ -C*r/2 - C*x - C + S*r/4 - S*y + S/2 + r/2 + 1/2 := by
  have hC0 : 0 ≤ C := hS.trans hCS
  have hr0 : 0 ≤ r := by linarith
  have m1 := mul_nonneg (sub_nonneg.2 hCS) hr0
  have m2 := mul_nonneg hC0 hr0
  have m3 := mul_nonneg hS hr0
  have m4 := mul_nonneg (sq_nonneg C) hr0
  have m5 := mul_nonneg (sq_nonneg S) hr0
  have f := f_a1_0 r C S hr r1 r2 hu hS hCS
  have p1 := mul_nonneg (show (0:ℝ) ≤ C from by linarith [sq_nonneg C, sq_nonneg S]) (sub_nonneg.2 hxE)
  have p2 := mul_nonneg (show (0:ℝ) ≤ S from by linarith [sq_nonneg C, sq_nonneg S]) (sub_nonneg.2 hym)
  linear_combination p1 + p2 + f + (0)*hr

theorem e_a1_1 (r C S x y : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) 
    (hxE : x ≤ -C*r/2 - C/2 - S/2) (hym : y ≤ -C*r/2 - C/2 - S/2 + 5*r/4 + 3/2) :
    0 ≤ -C*r^2/8 - C*r*x/2 - C*r*y/2 - C*r/4 + 3*S*r^2/8 + S*r*x/2 - S*r*y/2 + 3*S*r/4 + r/2 + 1/2 := by
  have hC0 : 0 ≤ C := hS.trans hCS
  have hr0 : 0 ≤ r := by linarith
  have m1 := mul_nonneg (sub_nonneg.2 hCS) hr0
  have m2 := mul_nonneg hC0 hr0
  have m3 := mul_nonneg hS hr0
  have m4 := mul_nonneg (sq_nonneg C) hr0
  have m5 := mul_nonneg (sq_nonneg S) hr0
  have f := f_a1_1 r C S hr r1 r2 hu hS hCS
  have p1 := mul_nonneg (show (0:ℝ) ≤ C*r/2 - S*r/2 from by linarith [sq_nonneg C, sq_nonneg S]) (sub_nonneg.2 hxE)
  have p2 := mul_nonneg (show (0:ℝ) ≤ C*r/2 + S*r/2 from by linarith [sq_nonneg C, sq_nonneg S]) (sub_nonneg.2 hym)
  linear_combination p1 + p2 + f + (-C^2/2 + 3*C/4 + S/4)*hr

theorem e_a1_2 (r C S x y : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) 
    (hxm : -x ≤ -C*r/2 - C/2 - S/2 + 5*r/4 + 3/2) (hym : y ≤ -C*r/2 - C/2 - S/2 + 5*r/4 + 3/2) :
    0 ≤ C*r/4 - C*y + C/2 + S*r/2 + S*x + S + r/2 + 1/2 := by
  have hC0 : 0 ≤ C := hS.trans hCS
  have hr0 : 0 ≤ r := by linarith
  have m1 := mul_nonneg (sub_nonneg.2 hCS) hr0
  have m2 := mul_nonneg hC0 hr0
  have m3 := mul_nonneg hS hr0
  have m4 := mul_nonneg (sq_nonneg C) hr0
  have m5 := mul_nonneg (sq_nonneg S) hr0
  have f := f_a1_2 r C S hr r1 r2 hu hS hCS
  have p1 := mul_nonneg (show (0:ℝ) ≤ S from by linarith [sq_nonneg C, sq_nonneg S]) (sub_nonneg.2 hxm)
  have p2 := mul_nonneg (show (0:ℝ) ≤ C from by linarith [sq_nonneg C, sq_nonneg S]) (sub_nonneg.2 hym)
  linear_combination p1 + p2 + f + (0)*hr

theorem e_a1_3 (r C S x y : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) 
    (hxm : -x ≤ -C*r/2 - C/2 - S/2 + 5*r/4 + 3/2) (hym : y ≤ -C*r/2 - C/2 - S/2 + 5*r/4 + 3/2) :
    0 ≤ 3*C*r^2/8 + C*r*x/2 - C*r*y/2 + 3*C*r/4 + S*r^2/8 + S*r*x/2 + S*r*y/2 + S*r/4 + r/2 + 1/2 := by
  have hC0 : 0 ≤ C := hS.trans hCS
  have hr0 : 0 ≤ r := by linarith
  have m1 := mul_nonneg (sub_nonneg.2 hCS) hr0
  have m2 := mul_nonneg hC0 hr0
  have m3 := mul_nonneg hS hr0
  have m4 := mul_nonneg (sq_nonneg C) hr0
  have m5 := mul_nonneg (sq_nonneg S) hr0
  have f := f_a1_3 r C S hr r1 r2 hu hS hCS
  have p1 := mul_nonneg (show (0:ℝ) ≤ C*r/2 + S*r/2 from by linarith [sq_nonneg C, sq_nonneg S]) (sub_nonneg.2 hxm)
  have p2 := mul_nonneg (show (0:ℝ) ≤ C*r/2 - S*r/2 from by linarith [sq_nonneg C, sq_nonneg S]) (sub_nonneg.2 hym)
  linear_combination p1 + p2 + f + (-C^2/2 + 7*C/8 - S/8)*hr

theorem e_a1_4 (r C S x y : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) 
    (hxm : -x ≤ -C*r/2 - C/2 - S/2 + 5*r/4 + 3/2) (hyg : -y ≤ C*S/4 - C*r/2 - C/2 + S^2*r/4 - S^2/4 - S*r^2/2 + S/4 + 3*r/4 + 1/2) :
    0 ≤ C*r/2 + C*x + C - S*r/4 + S*y - S/2 + r/2 + 1/2 := by
  have hC0 : 0 ≤ C := hS.trans hCS
  have hr0 : 0 ≤ r := by linarith
  have m1 := mul_nonneg (sub_nonneg.2 hCS) hr0
  have m2 := mul_nonneg hC0 hr0
  have m3 := mul_nonneg hS hr0
  have m4 := mul_nonneg (sq_nonneg C) hr0
  have m5 := mul_nonneg (sq_nonneg S) hr0
  have f := f_a1_4 r C S hr r1 r2 hu hS hCS
  have p1 := mul_nonneg (show (0:ℝ) ≤ C from by linarith [sq_nonneg C, sq_nonneg S]) (sub_nonneg.2 hxm)
  have p2 := mul_nonneg (show (0:ℝ) ≤ S from by linarith [sq_nonneg C, sq_nonneg S]) (sub_nonneg.2 hyg)
  linear_combination p1 + p2 + f + (-S^2/2)*hr

theorem e_a1_5 (r C S x y : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) 
    (hxm : -x ≤ -C*r/2 - C/2 - S/2 + 5*r/4 + 3/2) (hyg : -y ≤ C*S/4 - C*r/2 - C/2 + S^2*r/4 - S^2/4 - S*r^2/2 + S/4 + 3*r/4 + 1/2) :
    0 ≤ C*r^2/8 + C*r*x/2 + C*r*y/2 + C*r/4 - 3*S*r^2/8 - S*r*x/2 + S*r*y/2 - 3*S*r/4 + r/2 + 1/2 := by
  have hC0 : 0 ≤ C := hS.trans hCS
  have hr0 : 0 ≤ r := by linarith
  have m1 := mul_nonneg (sub_nonneg.2 hCS) hr0
  have m2 := mul_nonneg hC0 hr0
  have m3 := mul_nonneg hS hr0
  have m4 := mul_nonneg (sq_nonneg C) hr0
  have m5 := mul_nonneg (sq_nonneg S) hr0
  have f := f_a1_5 r C S hr r1 r2 hu hS hCS
  have p1 := mul_nonneg (show (0:ℝ) ≤ C*r/2 - S*r/2 from by linarith [sq_nonneg C, sq_nonneg S]) (sub_nonneg.2 hxm)
  have p2 := mul_nonneg (show (0:ℝ) ≤ C*r/2 + S*r/2 from by linarith [sq_nonneg C, sq_nonneg S]) (sub_nonneg.2 hyg)
  linear_combination p1 + p2 + f + (-C^2/2 + C*S^2/8 - C*S*r/4 + 7*C/8 + S^3/8 - S^2*r/4 + S/8)*hr

theorem e_a1_6 (r C S x y : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) 
    (hxE : x ≤ -C*r/2 - C/2 - S/2) (hyg : -y ≤ C*S/4 - C*r/2 - C/2 + S^2*r/4 - S^2/4 - S*r^2/2 + S/4 + 3*r/4 + 1/2) :
    0 ≤ -C*r/4 + C*y - C/2 - S*r/2 - S*x - S + r/2 + 1/2 := by
  have hC0 : 0 ≤ C := hS.trans hCS
  have hr0 : 0 ≤ r := by linarith
  have m1 := mul_nonneg (sub_nonneg.2 hCS) hr0
  have m2 := mul_nonneg hC0 hr0
  have m3 := mul_nonneg hS hr0
  have m4 := mul_nonneg (sq_nonneg C) hr0
  have m5 := mul_nonneg (sq_nonneg S) hr0
  have f := f_a1_6 r C S hr r1 r2 hu hS hCS
  have p1 := mul_nonneg (show (0:ℝ) ≤ S from by linarith [sq_nonneg C, sq_nonneg S]) (sub_nonneg.2 hxE)
  have p2 := mul_nonneg (show (0:ℝ) ≤ C from by linarith [sq_nonneg C, sq_nonneg S]) (sub_nonneg.2 hyg)
  linear_combination p1 + p2 + f + (-C*S/2)*hr

theorem e_a1_7 (r C S x y : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) 
    (hxE : x ≤ -C*r/2 - C/2 - S/2) (hyg : -y ≤ C*S/4 - C*r/2 - C/2 + S^2*r/4 - S^2/4 - S*r^2/2 + S/4 + 3*r/4 + 1/2) :
    0 ≤ -3*C*r^2/8 - C*r*x/2 + C*r*y/2 - 3*C*r/4 - S*r^2/8 - S*r*x/2 - S*r*y/2 - S*r/4 + r/2 + 1/2 := by
  have hC0 : 0 ≤ C := hS.trans hCS
  have hr0 : 0 ≤ r := by linarith
  have m1 := mul_nonneg (sub_nonneg.2 hCS) hr0
  have m2 := mul_nonneg hC0 hr0
  have m3 := mul_nonneg hS hr0
  have m4 := mul_nonneg (sq_nonneg C) hr0
  have m5 := mul_nonneg (sq_nonneg S) hr0
  have f := f_a1_7 r C S hr r1 r2 hu hS hCS
  have p1 := mul_nonneg (show (0:ℝ) ≤ C*r/2 + S*r/2 from by linarith [sq_nonneg C, sq_nonneg S]) (sub_nonneg.2 hxE)
  have p2 := mul_nonneg (show (0:ℝ) ≤ C*r/2 - S*r/2 from by linarith [sq_nonneg C, sq_nonneg S]) (sub_nonneg.2 hyg)
  linear_combination p1 + p2 + f + (-C^2/2 + C*S^2/8 - C*S*r/4 + 3*C/4 - S^3/8 + S^2*r/4 - S/4)*hr

theorem a1 (r C S x y : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) 
    (hxE : x ≤ -C*r/2 - C/2 - S/2) (hxm : -x ≤ -C*r/2 - C/2 - S/2 + 5*r/4 + 3/2) (hym : y ≤ -C*r/2 - C/2 - S/2 + 5*r/4 + 3/2) (hyg : -y ≤ C*S/4 - C*r/2 - C/2 + S^2*r/4 - S^2/4 - S*r^2/2 + S/4 + 3*r/4 + 1/2) :
    0 ≤ -C*r/2 - C*x - C + S*r/4 - S*y + S/2 + r/2 + 1/2 ∧ 0 ≤ -C*r^2/8 - C*r*x/2 - C*r*y/2 - C*r/4 + 3*S*r^2/8 + S*r*x/2 - S*r*y/2 + 3*S*r/4 + r/2 + 1/2 ∧ 0 ≤ C*r/4 - C*y + C/2 + S*r/2 + S*x + S + r/2 + 1/2 ∧ 0 ≤ 3*C*r^2/8 + C*r*x/2 - C*r*y/2 + 3*C*r/4 + S*r^2/8 + S*r*x/2 + S*r*y/2 + S*r/4 + r/2 + 1/2 ∧ 0 ≤ C*r/2 + C*x + C - S*r/4 + S*y - S/2 + r/2 + 1/2 ∧ 0 ≤ C*r^2/8 + C*r*x/2 + C*r*y/2 + C*r/4 - 3*S*r^2/8 - S*r*x/2 + S*r*y/2 - 3*S*r/4 + r/2 + 1/2 ∧ 0 ≤ -C*r/4 + C*y - C/2 - S*r/2 - S*x - S + r/2 + 1/2 ∧ 0 ≤ -3*C*r^2/8 - C*r*x/2 + C*r*y/2 - 3*C*r/4 - S*r^2/8 - S*r*x/2 - S*r*y/2 - S*r/4 + r/2 + 1/2 :=
  ⟨e_a1_0 r C S x y hr r1 r2 hu hS hCS hxE hym,
   e_a1_1 r C S x y hr r1 r2 hu hS hCS hxE hym,
   e_a1_2 r C S x y hr r1 r2 hu hS hCS hxm hym,
   e_a1_3 r C S x y hr r1 r2 hu hS hCS hxm hym,
   e_a1_4 r C S x y hr r1 r2 hu hS hCS hxm hyg,
   e_a1_5 r C S x y hr r1 r2 hu hS hCS hxm hyg,
   e_a1_6 r C S x y hr r1 r2 hu hS hCS hxE hyg,
   e_a1_7 r C S x y hr r1 r2 hu hS hCS hxE hyg⟩

theorem e_a3_0 (r C S x y : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) 
    (hxE : x ≤ -C*r/2 - C/2 - S/2) (hyl : y ≤ -C*S/4 + C*r/2 + C/2 - S^2*r/4 + S^2/4 + S*r^2/2 - S/4 - 3*r/4 - 1/2) :
    0 ≤ -C*r/2 - C*x - C/2 - S*r/2 - S*y - S/2 + r/2 + 1/2 := by
  have hC0 : 0 ≤ C := hS.trans hCS
  have hr0 : 0 ≤ r := by linarith
  have m1 := mul_nonneg (sub_nonneg.2 hCS) hr0
  have m2 := mul_nonneg hC0 hr0
  have m3 := mul_nonneg hS hr0
  have m4 := mul_nonneg (sq_nonneg C) hr0
  have m5 := mul_nonneg (sq_nonneg S) hr0
  have f := f_a3_0 r C S hr r1 r2 hu hS hCS
  have p1 := mul_nonneg (show (0:ℝ) ≤ C from by linarith [sq_nonneg C, sq_nonneg S]) (sub_nonneg.2 hxE)
  have p2 := mul_nonneg (show (0:ℝ) ≤ S from by linarith [sq_nonneg C, sq_nonneg S]) (sub_nonneg.2 hyl)
  linear_combination p1 + p2 + f + (S^2/2)*hr

theorem e_a3_1 (r C S x y : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) 
    (hxE : x ≤ -C*r/2 - C/2 - S/2) (hyl : y ≤ -C*S/4 + C*r/2 + C/2 - S^2*r/4 + S^2/4 + S*r^2/2 - S/4 - 3*r/4 - 1/2) :
    0 ≤ -C*r^2/2 - C*r*x/2 - C*r*y/2 - C*r/2 + S*r*x/2 - S*r*y/2 + r/2 + 1/2 := by
  have hC0 : 0 ≤ C := hS.trans hCS
  have hr0 : 0 ≤ r := by linarith
  have m1 := mul_nonneg (sub_nonneg.2 hCS) hr0
  have m2 := mul_nonneg hC0 hr0
  have m3 := mul_nonneg hS hr0
  have m4 := mul_nonneg (sq_nonneg C) hr0
  have m5 := mul_nonneg (sq_nonneg S) hr0
  have f := f_a3_1 r C S hr r1 r2 hu hS hCS
  have p1 := mul_nonneg (show (0:ℝ) ≤ C*r/2 - S*r/2 from by linarith [sq_nonneg C, sq_nonneg S]) (sub_nonneg.2 hxE)
  have p2 := mul_nonneg (show (0:ℝ) ≤ C*r/2 + S*r/2 from by linarith [sq_nonneg C, sq_nonneg S]) (sub_nonneg.2 hyl)
  linear_combination p1 + p2 + f + (-C*S^2/8 + C*S*r/4 + C*S/2 + C/8 - S^3/8 + S^2*r/4 - 3*S/8)*hr

theorem e_a3_2 (r C S x y : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) 
    (hxm : -x ≤ -C*r/2 - C/2 - S/2 + 5*r/4 + 3/2) (hyl : y ≤ -C*S/4 + C*r/2 + C/2 - S^2*r/4 + S^2/4 + S*r^2/2 - S/4 - 3*r/4 - 1/2) :
    0 ≤ -C*r/2 - C*y - C/2 + S*r/2 + S*x + S/2 + r/2 + 1/2 := by
  have hC0 : 0 ≤ C := hS.trans hCS
  have hr0 : 0 ≤ r := by linarith
  have m1 := mul_nonneg (sub_nonneg.2 hCS) hr0
  have m2 := mul_nonneg hC0 hr0
  have m3 := mul_nonneg hS hr0
  have m4 := mul_nonneg (sq_nonneg C) hr0
  have m5 := mul_nonneg (sq_nonneg S) hr0
  have f := f_a3_2 r C S hr r1 r2 hu hS hCS
  have p1 := mul_nonneg (show (0:ℝ) ≤ S from by linarith [sq_nonneg C, sq_nonneg S]) (sub_nonneg.2 hxm)
  have p2 := mul_nonneg (show (0:ℝ) ≤ C from by linarith [sq_nonneg C, sq_nonneg S]) (sub_nonneg.2 hyl)
  linear_combination p1 + p2 + f + (C*S/2)*hr

theorem e_a3_3 (r C S x y : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) 
    (hxm : -x ≤ -C*r/2 - C/2 - S/2 + 5*r/4 + 3/2) (hyl : y ≤ -C*S/4 + C*r/2 + C/2 - S^2*r/4 + S^2/4 + S*r^2/2 - S/4 - 3*r/4 - 1/2) :
    0 ≤ C*r*x/2 - C*r*y/2 + S*r^2/2 + S*r*x/2 + S*r*y/2 + S*r/2 + r/2 + 1/2 := by
  have hC0 : 0 ≤ C := hS.trans hCS
  have hr0 : 0 ≤ r := by linarith
  have m1 := mul_nonneg (sub_nonneg.2 hCS) hr0
  have m2 := mul_nonneg hC0 hr0
  have m3 := mul_nonneg hS hr0
  have m4 := mul_nonneg (sq_nonneg C) hr0
  have m5 := mul_nonneg (sq_nonneg S) hr0
  have f := f_a3_3 r C S hr r1 r2 hu hS hCS
  have p1 := mul_nonneg (show (0:ℝ) ≤ C*r/2 + S*r/2 from by linarith [sq_nonneg C, sq_nonneg S]) (sub_nonneg.2 hxm)
  have p2 := mul_nonneg (show (0:ℝ) ≤ C*r/2 - S*r/2 from by linarith [sq_nonneg C, sq_nonneg S]) (sub_nonneg.2 hyl)
  linear_combination p1 + p2 + f + (-C*S^2/8 + C*S*r/4 - C*S/2 + C/4 + S^3/8 - S^2*r/4 + S/2)*hr

theorem e_a3_4 (r C S x y : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) 
    (hxm : -x ≤ -C*r/2 - C/2 - S/2 + 5*r/4 + 3/2) (hyn : -y ≤ -C*r/2 - C/2 - S/2 + 5*r/4 + 3/2) :
    0 ≤ C*r/2 + C*x + C/2 + S*r/2 + S*y + S/2 + r/2 + 1/2 := by
  have hC0 : 0 ≤ C := hS.trans hCS
  have hr0 : 0 ≤ r := by linarith
  have m1 := mul_nonneg (sub_nonneg.2 hCS) hr0
  have m2 := mul_nonneg hC0 hr0
  have m3 := mul_nonneg hS hr0
  have m4 := mul_nonneg (sq_nonneg C) hr0
  have m5 := mul_nonneg (sq_nonneg S) hr0
  have f := f_a3_4 r C S hr r1 r2 hu hS hCS
  have p1 := mul_nonneg (show (0:ℝ) ≤ C from by linarith [sq_nonneg C, sq_nonneg S]) (sub_nonneg.2 hxm)
  have p2 := mul_nonneg (show (0:ℝ) ≤ S from by linarith [sq_nonneg C, sq_nonneg S]) (sub_nonneg.2 hyn)
  linear_combination p1 + p2 + f + (0)*hr

theorem e_a3_5 (r C S x y : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) 
    (hxm : -x ≤ -C*r/2 - C/2 - S/2 + 5*r/4 + 3/2) (hyn : -y ≤ -C*r/2 - C/2 - S/2 + 5*r/4 + 3/2) :
    0 ≤ C*r^2/2 + C*r*x/2 + C*r*y/2 + C*r/2 - S*r*x/2 + S*r*y/2 + r/2 + 1/2 := by
  have hC0 : 0 ≤ C := hS.trans hCS
  have hr0 : 0 ≤ r := by linarith
  have m1 := mul_nonneg (sub_nonneg.2 hCS) hr0
  have m2 := mul_nonneg hC0 hr0
  have m3 := mul_nonneg hS hr0
  have m4 := mul_nonneg (sq_nonneg C) hr0
  have m5 := mul_nonneg (sq_nonneg S) hr0
  have f := f_a3_5 r C S hr r1 r2 hu hS hCS
  have p1 := mul_nonneg (show (0:ℝ) ≤ C*r/2 - S*r/2 from by linarith [sq_nonneg C, sq_nonneg S]) (sub_nonneg.2 hxm)
  have p2 := mul_nonneg (show (0:ℝ) ≤ C*r/2 + S*r/2 from by linarith [sq_nonneg C, sq_nonneg S]) (sub_nonneg.2 hyn)
  linear_combination p1 + p2 + f + (-C^2/2 + 3*C/4)*hr

theorem e_a3_6 (r C S x y : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) 
    (hxE : x ≤ -C*r/2 - C/2 - S/2) (hyn : -y ≤ -C*r/2 - C/2 - S/2 + 5*r/4 + 3/2) :
    0 ≤ C*r/2 + C*y + C/2 - S*r/2 - S*x - S/2 + r/2 + 1/2 := by
  have hC0 : 0 ≤ C := hS.trans hCS
  have hr0 : 0 ≤ r := by linarith
  have m1 := mul_nonneg (sub_nonneg.2 hCS) hr0
  have m2 := mul_nonneg hC0 hr0
  have m3 := mul_nonneg hS hr0
  have m4 := mul_nonneg (sq_nonneg C) hr0
  have m5 := mul_nonneg (sq_nonneg S) hr0
  have f := f_a3_6 r C S hr r1 r2 hu hS hCS
  have p1 := mul_nonneg (show (0:ℝ) ≤ S from by linarith [sq_nonneg C, sq_nonneg S]) (sub_nonneg.2 hxE)
  have p2 := mul_nonneg (show (0:ℝ) ≤ C from by linarith [sq_nonneg C, sq_nonneg S]) (sub_nonneg.2 hyn)
  linear_combination p1 + p2 + f + (0)*hr

theorem e_a3_7 (r C S x y : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) 
    (hxE : x ≤ -C*r/2 - C/2 - S/2) (hyn : -y ≤ -C*r/2 - C/2 - S/2 + 5*r/4 + 3/2) :
    0 ≤ -C*r*x/2 + C*r*y/2 - S*r^2/2 - S*r*x/2 - S*r*y/2 - S*r/2 + r/2 + 1/2 := by
  have hC0 : 0 ≤ C := hS.trans hCS
  have hr0 : 0 ≤ r := by linarith
  have m1 := mul_nonneg (sub_nonneg.2 hCS) hr0
  have m2 := mul_nonneg hC0 hr0
  have m3 := mul_nonneg hS hr0
  have m4 := mul_nonneg (sq_nonneg C) hr0
  have m5 := mul_nonneg (sq_nonneg S) hr0
  have f := f_a3_7 r C S hr r1 r2 hu hS hCS
  have p1 := mul_nonneg (show (0:ℝ) ≤ C*r/2 + S*r/2 from by linarith [sq_nonneg C, sq_nonneg S]) (sub_nonneg.2 hxE)
  have p2 := mul_nonneg (show (0:ℝ) ≤ C*r/2 - S*r/2 from by linarith [sq_nonneg C, sq_nonneg S]) (sub_nonneg.2 hyn)
  linear_combination p1 + p2 + f + (-C^2/2 + 5*C/8 - S/8)*hr

theorem a3 (r C S x y : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) 
    (hxE : x ≤ -C*r/2 - C/2 - S/2) (hxm : -x ≤ -C*r/2 - C/2 - S/2 + 5*r/4 + 3/2) (hyn : -y ≤ -C*r/2 - C/2 - S/2 + 5*r/4 + 3/2) (hyl : y ≤ -C*S/4 + C*r/2 + C/2 - S^2*r/4 + S^2/4 + S*r^2/2 - S/4 - 3*r/4 - 1/2) :
    0 ≤ -C*r/2 - C*x - C/2 - S*r/2 - S*y - S/2 + r/2 + 1/2 ∧ 0 ≤ -C*r^2/2 - C*r*x/2 - C*r*y/2 - C*r/2 + S*r*x/2 - S*r*y/2 + r/2 + 1/2 ∧ 0 ≤ -C*r/2 - C*y - C/2 + S*r/2 + S*x + S/2 + r/2 + 1/2 ∧ 0 ≤ C*r*x/2 - C*r*y/2 + S*r^2/2 + S*r*x/2 + S*r*y/2 + S*r/2 + r/2 + 1/2 ∧ 0 ≤ C*r/2 + C*x + C/2 + S*r/2 + S*y + S/2 + r/2 + 1/2 ∧ 0 ≤ C*r^2/2 + C*r*x/2 + C*r*y/2 + C*r/2 - S*r*x/2 + S*r*y/2 + r/2 + 1/2 ∧ 0 ≤ C*r/2 + C*y + C/2 - S*r/2 - S*x - S/2 + r/2 + 1/2 ∧ 0 ≤ -C*r*x/2 + C*r*y/2 - S*r^2/2 - S*r*x/2 - S*r*y/2 - S*r/2 + r/2 + 1/2 :=
  ⟨e_a3_0 r C S x y hr r1 r2 hu hS hCS hxE hyl,
   e_a3_1 r C S x y hr r1 r2 hu hS hCS hxE hyl,
   e_a3_2 r C S x y hr r1 r2 hu hS hCS hxm hyl,
   e_a3_3 r C S x y hr r1 r2 hu hS hCS hxm hyl,
   e_a3_4 r C S x y hr r1 r2 hu hS hCS hxm hyn,
   e_a3_5 r C S x y hr r1 r2 hu hS hCS hxm hyn,
   e_a3_6 r C S x y hr r1 r2 hu hS hCS hxE hyn,
   e_a3_7 r C S x y hr r1 r2 hu hS hCS hxE hyn⟩

theorem e_c1_0 (r C S x y : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) (hS0 : 0 < S)
    (hL : C*x + S*y ≤ -r/2 - 1/2) (hyg : -y ≤ 1/5) :
    0 ≤ -C*r/2 - C*x - C + S*r/4 - S*y + S/2 + r/2 + 1/2 := by
  have hC0 : 0 ≤ C := hS.trans hCS
  have hr0 : 0 ≤ r := by linarith
  have m1 := mul_nonneg (sub_nonneg.2 hCS) hr0
  have m2 := mul_nonneg hC0 hr0
  have m3 := mul_nonneg hS hr0
  have m4 := mul_nonneg (sq_nonneg C) hr0
  have m5 := mul_nonneg (sq_nonneg S) hr0
  have f := f_c1_0 r C S hr r1 r2 hu hS hCS
  have p1 := mul_nonneg (show (0:ℝ) ≤ C from by linarith [sq_nonneg C, sq_nonneg S]) (sub_nonneg.2 hL)
  have p2 := mul_nonneg (show (0:ℝ) ≤ 0 from by linarith [sq_nonneg C, sq_nonneg S]) (sub_nonneg.2 hyg)
  have t : 0 ≤ (C)*(-C*r/2 - C*x - C + S*r/4 - S*y + S/2 + r/2 + 1/2) := by linear_combination p1 + p2 + f + (0)*hr
  exact (mul_nonneg_iff_of_pos_left (show (0:ℝ) < C by nlinarith)).1 t

theorem e_c1_1 (r C S x y : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) (hS0 : 0 < S)
    (hL : C*x + S*y ≤ -r/2 - 1/2) (hx : -x ≤ C*r/2 + C/2 + S/2) :
    0 ≤ -C*r^2/8 - C*r*x/2 - C*r*y/2 - C*r/4 + 3*S*r^2/8 + S*r*x/2 - S*r*y/2 + 3*S*r/4 + r/2 + 1/2 := by
  have hC0 : 0 ≤ C := hS.trans hCS
  have hr0 : 0 ≤ r := by linarith
  have m1 := mul_nonneg (sub_nonneg.2 hCS) hr0
  have m2 := mul_nonneg hC0 hr0
  have m3 := mul_nonneg hS hr0
  have m4 := mul_nonneg (sq_nonneg C) hr0
  have m5 := mul_nonneg (sq_nonneg S) hr0
  have f := f_c1_1 r C S hr r1 r2 hu hS hCS
  have p1 := mul_nonneg (show (0:ℝ) ≤ C*r/2 + S*r/2 from by linarith [sq_nonneg C, sq_nonneg S]) (sub_nonneg.2 hL)
  have p2 := mul_nonneg (show (0:ℝ) ≤ C^2*r/2 + S^2*r/2 from by linarith [sq_nonneg C, sq_nonneg S]) (sub_nonneg.2 hx)
  have t : 0 ≤ (S)*(-C*r^2/8 - C*r*x/2 - C*r*y/2 - C*r/4 + 3*S*r^2/8 + S*r*x/2 - S*r*y/2 + 3*S*r/4 + r/2 + 1/2) := by linear_combination p1 + p2 + f + (C^3/4 + C*S^2/4 + C*S/8 - C/4 - 3*S^2/8 - S/4)*hr
  exact (mul_nonneg_iff_of_pos_left (show (0:ℝ) < S by nlinarith)).1 t

theorem e_c1_2 (r C S x y : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) (hS0 : 0 < S)
    (hL : C*x + S*y ≤ -r/2 - 1/2) (hx : -x ≤ C*r/2 + C/2 + S/2) :
    0 ≤ C*r/4 - C*y + C/2 + S*r/2 + S*x + S + r/2 + 1/2 := by
  have hC0 : 0 ≤ C := hS.trans hCS
  have hr0 : 0 ≤ r := by linarith
  have m1 := mul_nonneg (sub_nonneg.2 hCS) hr0
  have m2 := mul_nonneg hC0 hr0
  have m3 := mul_nonneg hS hr0
  have m4 := mul_nonneg (sq_nonneg C) hr0
  have m5 := mul_nonneg (sq_nonneg S) hr0
  have f := f_c1_2 r C S hr r1 r2 hu hS hCS
  have p1 := mul_nonneg (show (0:ℝ) ≤ C from by linarith [sq_nonneg C, sq_nonneg S]) (sub_nonneg.2 hL)
  have p2 := mul_nonneg (show (0:ℝ) ≤ C^2 + S^2 from by linarith [sq_nonneg C, sq_nonneg S]) (sub_nonneg.2 hx)
  have t : 0 ≤ (S)*(C*r/4 - C*y + C/2 + S*r/2 + S*x + S + r/2 + 1/2) := by linear_combination p1 + p2 + f + (0)*hr
  exact (mul_nonneg_iff_of_pos_left (show (0:ℝ) < S by nlinarith)).1 t

theorem e_c1_3 (r C S x y : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) (hS0 : 0 < S)
    (hL : C*x + S*y ≤ -r/2 - 1/2) (hx : -x ≤ C*r/2 + C/2 + S/2) :
    0 ≤ 3*C*r^2/8 + C*r*x/2 - C*r*y/2 + 3*C*r/4 + S*r^2/8 + S*r*x/2 + S*r*y/2 + S*r/4 + r/2 + 1/2 := by
  have hC0 : 0 ≤ C := hS.trans hCS
  have hr0 : 0 ≤ r := by linarith
  have m1 := mul_nonneg (sub_nonneg.2 hCS) hr0
  have m2 := mul_nonneg hC0 hr0
  have m3 := mul_nonneg hS hr0
  have m4 := mul_nonneg (sq_nonneg C) hr0
  have m5 := mul_nonneg (sq_nonneg S) hr0
  have f := f_c1_3 r C S hr r1 r2 hu hS hCS
  have p1 := mul_nonneg (show (0:ℝ) ≤ C*r/2 - S*r/2 from by linarith [sq_nonneg C, sq_nonneg S]) (sub_nonneg.2 hL)
  have p2 := mul_nonneg (show (0:ℝ) ≤ C^2*r/2 + S^2*r/2 from by linarith [sq_nonneg C, sq_nonneg S]) (sub_nonneg.2 hx)
  have t : 0 ≤ (S)*(3*C*r^2/8 + C*r*x/2 - C*r*y/2 + 3*C*r/4 + S*r^2/8 + S*r*x/2 + S*r*y/2 + S*r/4 + r/2 + 1/2) := by linear_combination p1 + p2 + f + (C^3/4 + C*S^2/4 - 3*C*S/8 - C/4 - S^2/8 + S/4)*hr
  exact (mul_nonneg_iff_of_pos_left (show (0:ℝ) < S by nlinarith)).1 t

theorem e_c1_4 (r C S x y : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) (hS0 : 0 < S)
    (hx : -x ≤ C*r/2 + C/2 + S/2) (hyg : -y ≤ 1/5) :
    0 ≤ C*r/2 + C*x + C - S*r/4 + S*y - S/2 + r/2 + 1/2 := by
  have hC0 : 0 ≤ C := hS.trans hCS
  have hr0 : 0 ≤ r := by linarith
  have m1 := mul_nonneg (sub_nonneg.2 hCS) hr0
  have m2 := mul_nonneg hC0 hr0
  have m3 := mul_nonneg hS hr0
  have m4 := mul_nonneg (sq_nonneg C) hr0
  have m5 := mul_nonneg (sq_nonneg S) hr0
  have f := f_c1_4 r C S hr r1 r2 hu hS hCS
  have p1 := mul_nonneg (show (0:ℝ) ≤ C from by linarith [sq_nonneg C, sq_nonneg S]) (sub_nonneg.2 hx)
  have p2 := mul_nonneg (show (0:ℝ) ≤ S from by linarith [sq_nonneg C, sq_nonneg S]) (sub_nonneg.2 hyg)
  linear_combination p1 + p2 + f + (0)*hr

theorem e_c1_5 (r C S x y : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) (hS0 : 0 < S)
    (hx : -x ≤ C*r/2 + C/2 + S/2) (hyg : -y ≤ 1/5) :
    0 ≤ C*r^2/8 + C*r*x/2 + C*r*y/2 + C*r/4 - 3*S*r^2/8 - S*r*x/2 + S*r*y/2 - 3*S*r/4 + r/2 + 1/2 := by
  have hC0 : 0 ≤ C := hS.trans hCS
  have hr0 : 0 ≤ r := by linarith
  have m1 := mul_nonneg (sub_nonneg.2 hCS) hr0
  have m2 := mul_nonneg hC0 hr0
  have m3 := mul_nonneg hS hr0
  have m4 := mul_nonneg (sq_nonneg C) hr0
  have m5 := mul_nonneg (sq_nonneg S) hr0
  have f := f_c1_5 r C S hr r1 r2 hu hS hCS
  have p1 := mul_nonneg (show (0:ℝ) ≤ C*r/2 - S*r/2 from by linarith [sq_nonneg C, sq_nonneg S]) (sub_nonneg.2 hx)
  have p2 := mul_nonneg (show (0:ℝ) ≤ C*r/2 + S*r/2 from by linarith [sq_nonneg C, sq_nonneg S]) (sub_nonneg.2 hyg)
  linear_combination p1 + p2 + f + (C^2/4 - C*S/4 - C/8 + 3*S/8)*hr

theorem e_c1_6 (r C S x y : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) (hS0 : 0 < S)
    (hL : C*x + S*y ≤ -r/2 - 1/2) (hyg : -y ≤ 1/5) :
    0 ≤ -C*r/4 + C*y - C/2 - S*r/2 - S*x - S + r/2 + 1/2 := by
  have hC0 : 0 ≤ C := hS.trans hCS
  have hr0 : 0 ≤ r := by linarith
  have m1 := mul_nonneg (sub_nonneg.2 hCS) hr0
  have m2 := mul_nonneg hC0 hr0
  have m3 := mul_nonneg hS hr0
  have m4 := mul_nonneg (sq_nonneg C) hr0
  have m5 := mul_nonneg (sq_nonneg S) hr0
  have f := f_c1_6 r C S hr r1 r2 hu hS hCS
  have p1 := mul_nonneg (show (0:ℝ) ≤ S from by linarith [sq_nonneg C, sq_nonneg S]) (sub_nonneg.2 hL)
  have p2 := mul_nonneg (show (0:ℝ) ≤ C^2 + S^2 from by linarith [sq_nonneg C, sq_nonneg S]) (sub_nonneg.2 hyg)
  have t : 0 ≤ (C)*(-C*r/4 + C*y - C/2 - S*r/2 - S*x - S + r/2 + 1/2) := by linear_combination p1 + p2 + f + (0)*hr
  exact (mul_nonneg_iff_of_pos_left (show (0:ℝ) < C by nlinarith)).1 t

theorem e_c1_7 (r C S x y : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) (hS0 : 0 < S)
    (hL : C*x + S*y ≤ -r/2 - 1/2) (hyg : -y ≤ 1/5) :
    0 ≤ -3*C*r^2/8 - C*r*x/2 + C*r*y/2 - 3*C*r/4 - S*r^2/8 - S*r*x/2 - S*r*y/2 - S*r/4 + r/2 + 1/2 := by
  have hC0 : 0 ≤ C := hS.trans hCS
  have hr0 : 0 ≤ r := by linarith
  have m1 := mul_nonneg (sub_nonneg.2 hCS) hr0
  have m2 := mul_nonneg hC0 hr0
  have m3 := mul_nonneg hS hr0
  have m4 := mul_nonneg (sq_nonneg C) hr0
  have m5 := mul_nonneg (sq_nonneg S) hr0
  have f := f_c1_7 r C S hr r1 r2 hu hS hCS
  have p1 := mul_nonneg (show (0:ℝ) ≤ C*r/2 + S*r/2 from by linarith [sq_nonneg C, sq_nonneg S]) (sub_nonneg.2 hL)
  have p2 := mul_nonneg (show (0:ℝ) ≤ C^2*r/2 + S^2*r/2 from by linarith [sq_nonneg C, sq_nonneg S]) (sub_nonneg.2 hyg)
  have t : 0 ≤ (C)*(-3*C*r^2/8 - C*r*x/2 + C*r*y/2 - 3*C*r/4 - S*r^2/8 - S*r*x/2 - S*r*y/2 - S*r/4 + r/2 + 1/2) := by linear_combination p1 + p2 + f + (3*C^2/8 + C*S/8 - C/4 - S/4)*hr
  exact (mul_nonneg_iff_of_pos_left (show (0:ℝ) < C by nlinarith)).1 t

theorem c1 (r C S x y : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) (hS0 : 0 < S)
    (hL : C*x + S*y ≤ -r/2 - 1/2) (hx : -x ≤ C*r/2 + C/2 + S/2) (hyg : -y ≤ 1/5) :
    0 ≤ -C*r/2 - C*x - C + S*r/4 - S*y + S/2 + r/2 + 1/2 ∧ 0 ≤ -C*r^2/8 - C*r*x/2 - C*r*y/2 - C*r/4 + 3*S*r^2/8 + S*r*x/2 - S*r*y/2 + 3*S*r/4 + r/2 + 1/2 ∧ 0 ≤ C*r/4 - C*y + C/2 + S*r/2 + S*x + S + r/2 + 1/2 ∧ 0 ≤ 3*C*r^2/8 + C*r*x/2 - C*r*y/2 + 3*C*r/4 + S*r^2/8 + S*r*x/2 + S*r*y/2 + S*r/4 + r/2 + 1/2 ∧ 0 ≤ C*r/2 + C*x + C - S*r/4 + S*y - S/2 + r/2 + 1/2 ∧ 0 ≤ C*r^2/8 + C*r*x/2 + C*r*y/2 + C*r/4 - 3*S*r^2/8 - S*r*x/2 + S*r*y/2 - 3*S*r/4 + r/2 + 1/2 ∧ 0 ≤ -C*r/4 + C*y - C/2 - S*r/2 - S*x - S + r/2 + 1/2 ∧ 0 ≤ -3*C*r^2/8 - C*r*x/2 + C*r*y/2 - 3*C*r/4 - S*r^2/8 - S*r*x/2 - S*r*y/2 - S*r/4 + r/2 + 1/2 :=
  ⟨e_c1_0 r C S x y hr r1 r2 hu hS hCS hS0 hL hyg,
   e_c1_1 r C S x y hr r1 r2 hu hS hCS hS0 hL hx,
   e_c1_2 r C S x y hr r1 r2 hu hS hCS hS0 hL hx,
   e_c1_3 r C S x y hr r1 r2 hu hS hCS hS0 hL hx,
   e_c1_4 r C S x y hr r1 r2 hu hS hCS hS0 hx hyg,
   e_c1_5 r C S x y hr r1 r2 hu hS hCS hS0 hx hyg,
   e_c1_6 r C S x y hr r1 r2 hu hS hCS hS0 hL hyg,
   e_c1_7 r C S x y hr r1 r2 hu hS hCS hS0 hL hyg⟩

theorem e_c3_0 (r C S x y : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) (hS0 : 0 < S)
    (hL : C*x + S*y ≤ -r/2 - 1/2) (hyE : -y ≤ C*r/2 + C/2 + S/2) :
    0 ≤ -C*r/2 - C*x - C/2 - S*r/2 - S*y - S/2 + r/2 + 1/2 := by
  have hC0 : 0 ≤ C := hS.trans hCS
  have hr0 : 0 ≤ r := by linarith
  have m1 := mul_nonneg (sub_nonneg.2 hCS) hr0
  have m2 := mul_nonneg hC0 hr0
  have m3 := mul_nonneg hS hr0
  have m4 := mul_nonneg (sq_nonneg C) hr0
  have m5 := mul_nonneg (sq_nonneg S) hr0
  have f := f_c3_0 r C S hr r1 r2 hu hS hCS
  have p1 := mul_nonneg (show (0:ℝ) ≤ C from by linarith [sq_nonneg C, sq_nonneg S]) (sub_nonneg.2 hL)
  have p2 := mul_nonneg (show (0:ℝ) ≤ 0 from by linarith [sq_nonneg C, sq_nonneg S]) (sub_nonneg.2 hyE)
  have t : 0 ≤ (C)*(-C*r/2 - C*x - C/2 - S*r/2 - S*y - S/2 + r/2 + 1/2) := by linear_combination p1 + p2 + f + (0)*hr
  exact (mul_nonneg_iff_of_pos_left (show (0:ℝ) < C by nlinarith)).1 t

theorem e_c3_1 (r C S x y : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) (hS0 : 0 < S)
    (hL : C*x + S*y ≤ -r/2 - 1/2) (hyl : y ≤ -1/5) :
    0 ≤ -C*r^2/2 - C*r*x/2 - C*r*y/2 - C*r/2 + S*r*x/2 - S*r*y/2 + r/2 + 1/2 := by
  have hC0 : 0 ≤ C := hS.trans hCS
  have hr0 : 0 ≤ r := by linarith
  have m1 := mul_nonneg (sub_nonneg.2 hCS) hr0
  have m2 := mul_nonneg hC0 hr0
  have m3 := mul_nonneg hS hr0
  have m4 := mul_nonneg (sq_nonneg C) hr0
  have m5 := mul_nonneg (sq_nonneg S) hr0
  have f := f_c3_1 r C S hr r1 r2 hu hS hCS
  have p1 := mul_nonneg (show (0:ℝ) ≤ C*r/2 - S*r/2 from by linarith [sq_nonneg C, sq_nonneg S]) (sub_nonneg.2 hL)
  have p2 := mul_nonneg (show (0:ℝ) ≤ C^2*r/2 + S^2*r/2 from by linarith [sq_nonneg C, sq_nonneg S]) (sub_nonneg.2 hyl)
  have t : 0 ≤ (C)*(-C*r^2/2 - C*r*x/2 - C*r*y/2 - C*r/2 + S*r*x/2 - S*r*y/2 + r/2 + 1/2) := by linear_combination p1 + p2 + f + (C^2/2 - C/4 + S/4)*hr
  exact (mul_nonneg_iff_of_pos_left (show (0:ℝ) < C by nlinarith)).1 t

theorem e_c3_2 (r C S x y : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) (hS0 : 0 < S)
    (hx : -x ≤ C*r/2 + C/2 + S/2) (hyl : y ≤ -1/5) :
    0 ≤ -C*r/2 - C*y - C/2 + S*r/2 + S*x + S/2 + r/2 + 1/2 := by
  have hC0 : 0 ≤ C := hS.trans hCS
  have hr0 : 0 ≤ r := by linarith
  have m1 := mul_nonneg (sub_nonneg.2 hCS) hr0
  have m2 := mul_nonneg hC0 hr0
  have m3 := mul_nonneg hS hr0
  have m4 := mul_nonneg (sq_nonneg C) hr0
  have m5 := mul_nonneg (sq_nonneg S) hr0
  have f := f_c3_2 r C S hr r1 r2 hu hS hCS
  have p1 := mul_nonneg (show (0:ℝ) ≤ S from by linarith [sq_nonneg C, sq_nonneg S]) (sub_nonneg.2 hx)
  have p2 := mul_nonneg (show (0:ℝ) ≤ C from by linarith [sq_nonneg C, sq_nonneg S]) (sub_nonneg.2 hyl)
  linear_combination p1 + p2 + f + (0)*hr

theorem e_c3_3 (r C S x y : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) (hS0 : 0 < S)
    (hx : -x ≤ C*r/2 + C/2 + S/2) (hyl : y ≤ -1/5) :
    0 ≤ C*r*x/2 - C*r*y/2 + S*r^2/2 + S*r*x/2 + S*r*y/2 + S*r/2 + r/2 + 1/2 := by
  have hC0 : 0 ≤ C := hS.trans hCS
  have hr0 : 0 ≤ r := by linarith
  have m1 := mul_nonneg (sub_nonneg.2 hCS) hr0
  have m2 := mul_nonneg hC0 hr0
  have m3 := mul_nonneg hS hr0
  have m4 := mul_nonneg (sq_nonneg C) hr0
  have m5 := mul_nonneg (sq_nonneg S) hr0
  have f := f_c3_3 r C S hr r1 r2 hu hS hCS
  have p1 := mul_nonneg (show (0:ℝ) ≤ C*r/2 + S*r/2 from by linarith [sq_nonneg C, sq_nonneg S]) (sub_nonneg.2 hx)
  have p2 := mul_nonneg (show (0:ℝ) ≤ C*r/2 - S*r/2 from by linarith [sq_nonneg C, sq_nonneg S]) (sub_nonneg.2 hyl)
  linear_combination p1 + p2 + f + (C^2/4 + C*S/4 - S/2)*hr

theorem e_c3_4 (r C S x y : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) (hS0 : 0 < S)
    (hx : -x ≤ C*r/2 + C/2 + S/2) (hyE : -y ≤ C*r/2 + C/2 + S/2) :
    0 ≤ C*r/2 + C*x + C/2 + S*r/2 + S*y + S/2 + r/2 + 1/2 := by
  have hC0 : 0 ≤ C := hS.trans hCS
  have hr0 : 0 ≤ r := by linarith
  have m1 := mul_nonneg (sub_nonneg.2 hCS) hr0
  have m2 := mul_nonneg hC0 hr0
  have m3 := mul_nonneg hS hr0
  have m4 := mul_nonneg (sq_nonneg C) hr0
  have m5 := mul_nonneg (sq_nonneg S) hr0
  have f := f_c3_4 r C S hr r1 r2 hu hS hCS
  have p1 := mul_nonneg (show (0:ℝ) ≤ C from by linarith [sq_nonneg C, sq_nonneg S]) (sub_nonneg.2 hx)
  have p2 := mul_nonneg (show (0:ℝ) ≤ S from by linarith [sq_nonneg C, sq_nonneg S]) (sub_nonneg.2 hyE)
  linear_combination p1 + p2 + f + (0)*hr

theorem e_c3_5 (r C S x y : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) (hS0 : 0 < S)
    (hx : -x ≤ C*r/2 + C/2 + S/2) (hyE : -y ≤ C*r/2 + C/2 + S/2) :
    0 ≤ C*r^2/2 + C*r*x/2 + C*r*y/2 + C*r/2 - S*r*x/2 + S*r*y/2 + r/2 + 1/2 := by
  have hC0 : 0 ≤ C := hS.trans hCS
  have hr0 : 0 ≤ r := by linarith
  have m1 := mul_nonneg (sub_nonneg.2 hCS) hr0
  have m2 := mul_nonneg hC0 hr0
  have m3 := mul_nonneg hS hr0
  have m4 := mul_nonneg (sq_nonneg C) hr0
  have m5 := mul_nonneg (sq_nonneg S) hr0
  have f := f_c3_5 r C S hr r1 r2 hu hS hCS
  have p1 := mul_nonneg (show (0:ℝ) ≤ C*r/2 - S*r/2 from by linarith [sq_nonneg C, sq_nonneg S]) (sub_nonneg.2 hx)
  have p2 := mul_nonneg (show (0:ℝ) ≤ C*r/2 + S*r/2 from by linarith [sq_nonneg C, sq_nonneg S]) (sub_nonneg.2 hyE)
  linear_combination p1 + p2 + f + (C^2/2 - C/2)*hr

theorem e_c3_6 (r C S x y : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) (hS0 : 0 < S)
    (hL : C*x + S*y ≤ -r/2 - 1/2) (hyE : -y ≤ C*r/2 + C/2 + S/2) :
    0 ≤ C*r/2 + C*y + C/2 - S*r/2 - S*x - S/2 + r/2 + 1/2 := by
  have hC0 : 0 ≤ C := hS.trans hCS
  have hr0 : 0 ≤ r := by linarith
  have m1 := mul_nonneg (sub_nonneg.2 hCS) hr0
  have m2 := mul_nonneg hC0 hr0
  have m3 := mul_nonneg hS hr0
  have m4 := mul_nonneg (sq_nonneg C) hr0
  have m5 := mul_nonneg (sq_nonneg S) hr0
  have f := f_c3_6 r C S hr r1 r2 hu hS hCS
  have p1 := mul_nonneg (show (0:ℝ) ≤ S from by linarith [sq_nonneg C, sq_nonneg S]) (sub_nonneg.2 hL)
  have p2 := mul_nonneg (show (0:ℝ) ≤ C^2 + S^2 from by linarith [sq_nonneg C, sq_nonneg S]) (sub_nonneg.2 hyE)
  have t : 0 ≤ (C)*(C*r/2 + C*y + C/2 - S*r/2 - S*x - S/2 + r/2 + 1/2) := by linear_combination p1 + p2 + f + (0)*hr
  exact (mul_nonneg_iff_of_pos_left (show (0:ℝ) < C by nlinarith)).1 t

theorem e_c3_7 (r C S x y : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) (hS0 : 0 < S)
    (hL : C*x + S*y ≤ -r/2 - 1/2) (hyE : -y ≤ C*r/2 + C/2 + S/2) :
    0 ≤ -C*r*x/2 + C*r*y/2 - S*r^2/2 - S*r*x/2 - S*r*y/2 - S*r/2 + r/2 + 1/2 := by
  have hC0 : 0 ≤ C := hS.trans hCS
  have hr0 : 0 ≤ r := by linarith
  have m1 := mul_nonneg (sub_nonneg.2 hCS) hr0
  have m2 := mul_nonneg hC0 hr0
  have m3 := mul_nonneg hS hr0
  have m4 := mul_nonneg (sq_nonneg C) hr0
  have m5 := mul_nonneg (sq_nonneg S) hr0
  have f := f_c3_7 r C S hr r1 r2 hu hS hCS
  have p1 := mul_nonneg (show (0:ℝ) ≤ C*r/2 + S*r/2 from by linarith [sq_nonneg C, sq_nonneg S]) (sub_nonneg.2 hL)
  have p2 := mul_nonneg (show (0:ℝ) ≤ C^2*r/2 + S^2*r/2 from by linarith [sq_nonneg C, sq_nonneg S]) (sub_nonneg.2 hyE)
  have t : 0 ≤ (C)*(-C*r*x/2 + C*r*y/2 - S*r^2/2 - S*r*x/2 - S*r*y/2 - S*r/2 + r/2 + 1/2) := by linear_combination p1 + p2 + f + (C^3/4 + C*S^2/4 + C*S/2 - C/4 - S/4)*hr
  exact (mul_nonneg_iff_of_pos_left (show (0:ℝ) < C by nlinarith)).1 t

theorem c3 (r C S x y : ℝ) (hr : r^2 = 2) (r1 : 1.4142135 < r) (r2 : r < 1.4142136) (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) (hS0 : 0 < S)
    (hL : C*x + S*y ≤ -r/2 - 1/2) (hx : -x ≤ C*r/2 + C/2 + S/2) (hyE : -y ≤ C*r/2 + C/2 + S/2) (hyl : y ≤ -1/5) :
    0 ≤ -C*r/2 - C*x - C/2 - S*r/2 - S*y - S/2 + r/2 + 1/2 ∧ 0 ≤ -C*r^2/2 - C*r*x/2 - C*r*y/2 - C*r/2 + S*r*x/2 - S*r*y/2 + r/2 + 1/2 ∧ 0 ≤ -C*r/2 - C*y - C/2 + S*r/2 + S*x + S/2 + r/2 + 1/2 ∧ 0 ≤ C*r*x/2 - C*r*y/2 + S*r^2/2 + S*r*x/2 + S*r*y/2 + S*r/2 + r/2 + 1/2 ∧ 0 ≤ C*r/2 + C*x + C/2 + S*r/2 + S*y + S/2 + r/2 + 1/2 ∧ 0 ≤ C*r^2/2 + C*r*x/2 + C*r*y/2 + C*r/2 - S*r*x/2 + S*r*y/2 + r/2 + 1/2 ∧ 0 ≤ C*r/2 + C*y + C/2 - S*r/2 - S*x - S/2 + r/2 + 1/2 ∧ 0 ≤ -C*r*x/2 + C*r*y/2 - S*r^2/2 - S*r*x/2 - S*r*y/2 - S*r/2 + r/2 + 1/2 :=
  ⟨e_c3_0 r C S x y hr r1 r2 hu hS hCS hS0 hL hyE,
   e_c3_1 r C S x y hr r1 r2 hu hS hCS hS0 hL hyl,
   e_c3_2 r C S x y hr r1 r2 hu hS hCS hS0 hx hyl,
   e_c3_3 r C S x y hr r1 r2 hu hS hCS hS0 hx hyl,
   e_c3_4 r C S x y hr r1 r2 hu hS hCS hS0 hx hyE,
   e_c3_5 r C S x y hr r1 r2 hu hS hCS hS0 hx hyE,
   e_c3_6 r C S x y hr r1 r2 hu hS hCS hS0 hL hyE,
   e_c3_7 r C S x y hr r1 r2 hu hS hCS hS0 hL hyE⟩

end Oct4