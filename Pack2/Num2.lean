import Pack2.K6
/-! 수 체계 하나 더: √2, √(2-√2), √3. 7.5° 의 배수의 값이 든다 -/
namespace Packing.K
noncomputable def Q2T3 : Fd := fast (ext Q2T (((3:Int),(0:Int)),((0:Int),(0:Int))) rfl) a8 n8 (m8 2 (2,-1) ((3,0),(0,0))) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
attribute [reducible] Q2T3
theorem v_Q2T3 (x y : Q2T.α) : Q2T3.v (x, y) = Q2T.v x + Q2T.v y*√3 := by
  have : Q2T.v (((3:Int),(0:Int)),((0:Int),(0:Int))) = 3 := by rw [v_Q2T]; norm_num
  change Q2T.v x + Q2T.v y*√(Q2T.v _) = _; rw [this]
end Packing.K
