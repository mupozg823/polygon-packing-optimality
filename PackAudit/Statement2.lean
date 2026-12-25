import PackAudit.Statement
/-! 나머지 문제의 정의와 주장. 사람이 읽고 확인할 곳은 `Statement.lean` 과 이 파일이다.
좌표는 모두 복소평면이고 √3 과 √2 말고는 특별한 수가 없다. -/
namespace Packing

/-- 중심이 원점이고 크기가 a×b 인 직사각형. `box 1 1` 은 단위 정사각형, `box 2 1` 은 도미노 -/
def box (a b : ℝ) : Set ℂ := {z | |z.re| ≤ a/2 ∧ |z.im| ≤ b/2}
/-- 한 변이 1 인 정육각형: 폭 √3 인 띠 셋의 교집합 -/
def hexagon : Set ℂ := {z | |z.im| ≤ √3/2 ∧ |√3*z.re + z.im| ≤ √3 ∧ |√3*z.re - z.im| ≤ √3}
/-- 한 변이 s 인 정삼각형, 꼭짓점 0, s, s·e^{iπ/3} -/
def tri (s : ℝ) : Set ℂ := {z | 0 ≤ z.im ∧ z.im ≤ √3*z.re ∧ z.im ≤ √3*(s - z.re)}
/-- 짧은 변이 s 인 직각이등변삼각형 -/
def tan (s : ℝ) : Set ℂ := {z | 0 ≤ z.re ∧ 0 ≤ z.im ∧ z.re + z.im ≤ s}
/-- 한 변이 s 인 정사각형 -/
def squ (s : ℝ) : Set ℂ := {z | 0 ≤ z.re ∧ z.re ≤ s ∧ 0 ≤ z.im ∧ z.im ≤ s}

/-- 정삼각형 안의 단위 정사각형 셋 -/
def Squintri3 : Prop := IsLeast {s | Fits 3 (box 1 1) (tri s)} (3/2+√3)
/-- 직각이등변삼각형 안의 도미노 넷 -/
def Domintan4 : Prop := IsLeast {s | Fits 4 (box 2 1) (tan s)} (2+2*√2)
/-- 직각이등변삼각형 안의 단위 정사각형 넷, 다섯 -/
def Squintan4 : Prop := IsLeast {s | Fits 4 (box 1 1) (tan s)} (5*√2/2)
def Squintan5 : Prop := IsLeast {s | Fits 5 (box 1 1) (tan s)} 4
/-- L 안의 도미노 넷, 여덟 -/
def Dominl4 : Prop := IsLeast {s | Fits 4 (box 2 1) (ell s)} 2
def Dominl8 : Prop := IsLeast {s | Fits 8 (box 2 1) (ell s)} (5/2)
/-- L 안의 정육각형 다섯 -/
def Hexinl5 : Prop := IsLeast {s | Fits 5 hexagon (ell s)} (3*√3/2)
/-- L 안의 정팔각형 다섯, 여섯, 일곱 -/
def Octinl5 : Prop := IsLeast {s | Fits 5 octagon (ell s)} ((5+4*√2)/3)
def Octinl6 : Prop := IsLeast {s | Fits 6 octagon (ell s)} (2+4*√2/3)
def Octinl7 : Prop := IsLeast {s | Fits 7 octagon (ell s)} (2+3*√2/2)
/-- 정사각형 안의 정사각형 둘, 정팔각형 둘 -/
def Squinsqu2 : Prop := IsLeast {s | Fits 2 (box 1 1) (squ s)} 2
def Octinsqu2 : Prop := IsLeast {s | Fits 2 octagon (squ s)} (1+√2+(2+√2)/2)
end Packing
