import Pack2.Defs
/-! 원의 정의. 사람이 읽고 확인할 곳은 `Statement.lean`, `Statement2.lean`, `Defs.lean`, `Defs2.lean` 과 이 파일이다. -/
namespace Packing
/-- 중심이 원점이고 반지름이 r 인 닫힌 원판. `cir 1` 은 조각(반지름 1), `cir r` 은 그릇 -/
noncomputable def cir (r : ℝ) : Set ℂ := Metric.closedBall 0 r
end Packing
