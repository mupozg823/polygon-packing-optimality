import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Affine.MazurUlam
/-! 주장에 쓰는 정의 전부. 사람이 읽고 확인할 곳은 이 파일뿐이다. Mathlib 말고는 아무것도 들여오지 않는다. -/
namespace Packing

/-- K 와 합동인 도형 n 개(돌리기, 뒤집기, 옮기기 모두 허용)가 속이 겹치지 않게 B 에 들어간다.
`E ≃ᵢ E` 는 거리를 지키는 일대일 대응 전부다. -/
def Fits {E : Type*} [PseudoEMetricSpace E] (n : ℕ) (K B : Set E) : Prop :=
  ∃ f : Fin n → (E ≃ᵢ E), (∀ i, f i '' K ⊆ B) ∧
    ∀ i j, i ≠ j → Disjoint (interior (f i '' K)) (interior (f j '' K))

/-- 한 변이 1 인 정팔각형: 여덟 꼭짓점 (±1/2, ±(1+√2)/2), (±(1+√2)/2, ±1/2) 의 볼록 껍질 -/
noncomputable def octagon : Set ℂ :=
  convexHull ℝ {z | (|z.re| = 1/2 ∧ |z.im| = (1+√2)/2) ∨ (|z.re| = (1+√2)/2 ∧ |z.im| = 1/2)}

/-- L 그릇: 한 변 s 인 정사각형 세 개. 네모 [-s,s]² 에서 열린 첫 사분면을 뺀 것 -/
def ell (s : ℝ) : Set ℂ := {z | |z.re| ≤ s ∧ |z.im| ≤ s ∧ ¬ (0 < z.re ∧ 0 < z.im)}

/-- 주장: 정팔각형 네 개가 들어가는 L 의 가장 작은 크기는 (6+5√2)/4 이다 -/
def Oct4Claim : Prop := IsLeast {s | Fits 4 octagon (ell s)} ((6+5*√2)/4)
end Packing
