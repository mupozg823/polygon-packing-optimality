import PackAudit.Statement2
/-! 새로 쓰는 도형의 정의 전부. `PackAudit.Statement`, `PackAudit.Statement2` 와 이 파일이 사람이 읽고 확인할 곳이다.
그릇의 크기 s 는 공개 목록과 같은 길이다: 도미노는 짧은 변, 정육각형과 정팔각형은 한 변. -/
namespace Packing
/-- 짧은 변이 s, 긴 변이 2s 인 도미노 그릇 -/
def dom (s : ℝ) : Set ℂ := {z | 0 ≤ z.re ∧ z.re ≤ 2*s ∧ 0 ≤ z.im ∧ z.im ≤ s}
/-- 한 변이 s 인 정육각형 그릇, 중심이 원점. `hex 1` 은 조각 `hexagon` 과 같다 -/
def hex (s : ℝ) : Set ℂ := {z | |z.im| ≤ √3/2*s ∧ |√3*z.re + z.im| ≤ √3*s ∧ |√3*z.re - z.im| ≤ √3*s}
/-- 한 변이 s 인 정팔각형 그릇, 중심이 원점. `oct 1` 은 조각 `octagon` 과 같다 -/
def oct (s : ℝ) : Set ℂ := {z | |z.re| ≤ (1+√2)/2*s ∧ |z.im| ≤ (1+√2)/2*s ∧ |z.re + z.im| ≤ (2+√2)/2*s ∧ |z.re - z.im| ≤ (2+√2)/2*s}
end Packing
