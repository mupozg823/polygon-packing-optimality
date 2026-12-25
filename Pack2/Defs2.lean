import Pack2.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
/-! 정오각형 조각의 정의. 직각이등변삼각형과 정삼각형 조각은 그릇 정의에 1 을 넣은 `tan 1`, `tri 1` 을 그대로 쓴다. -/
namespace Packing
/-- 한 변이 1 인 정오각형, 중심이 원점이고 아래 변이 수평. 변 다섯의 바깥 법선은 방향이 72°k - 90° 이고
중심에서 변까지의 거리는 1/(2 tan 36°) 이다 -/
noncomputable def pentagon : Set ℂ :=
  {z | ∀ k : Fin 5, z.re*Real.cos (2*Real.pi*k/5 - Real.pi/2) + z.im*Real.sin (2*Real.pi*k/5 - Real.pi/2) ≤ 1/(2*Real.tan (Real.pi/5))}
/-- 한 변이 s 인 정오각형 그릇, 중심이 원점. `pen 1` 은 조각 `pentagon` 과 같다 -/
noncomputable def pen (s : ℝ) : Set ℂ :=
  {z | ∀ k : Fin 5, z.re*Real.cos (2*Real.pi*k/5 - Real.pi/2) + z.im*Real.sin (2*Real.pi*k/5 - Real.pi/2) ≤ s/(2*Real.tan (Real.pi/5))}
end Packing
