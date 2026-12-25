import Pack2.J18
/-! 대칭의 한 몫에서 모든 자세로. 몫은 조각의 변 수와 그릇에 따라 다르다. -/
namespace Packing.J
open Real Set
variable {R : EnvR} {m : ℕ} {per : ℝ}
/-- 그릇 안의 자세이면 좋은 자세를 옮긴 것이다 -/
def VO (R : EnvR) (D' : CV) (per : ℝ) (n : ℕ) (x y t : ℝ) : Prop := Val R x y t → Orb R D' per n x y t
theorem VO.sh {D' : CV} {n x y t} (g : SymV R per) (k : ℤ) (h : VO R D' per n x y (t + k*per)) : VO R D' per n x y t := fun v => (h (v.sh g k)).sh' k
theorem VO.rt {D' : CV} {x y t} (hq : m*per = 2*π) (h0 : QW R.W) (h : VO R D' per 4 (-y) x (t + π/2)) : VO R D' per 4 x y t := fun v => (h (v.rt h0)).rt' hq
theorem VO.mr {D' : CV} {n x y t} (hq : m*per = 2*π) (h0 : MirW R.W) (g : SymV R per) (hn : n = 1 ∨ n = 4) (h : VO R D' per n (-x) y (-t)) : VO R D' per n x y t := fun v => (h (v.mr h0 g)).mr' hq hn
/-- 거울만: 각의 절반 -/
theorem dom1 {D' : CV} {n} (hq : m*per = 2*π) (h0 : MirW R.W) (g : SymV R per) (hn : n = 1 ∨ n = 4) (h : ∀ x y t, 0 ≤ t → t ≤ per/2 → VO R D' per n x y t) :
    ∀ x y t, 0 ≤ t → t ≤ per → VO R D' per n x y t := fun x y t t0 t1 => by
  rcases le_total t (per/2) with a | a
  · exact h x y t t0 a
  · exact VO.mr hq h0 g hn (VO.sh g 1 (h _ _ _ (by push_cast; linarith) (by push_cast; linarith)))
/-- 변 여섯, 네 방향 그릇: 각의 넷째 몫과 x ≥ 0 -/
theorem dom6 {D' : CV} (hq : ((6:ℕ):ℝ)*per = 2*π) (h1 : QW R.W) (h0 : MirW R.W) (g : SymV R per) (h : ∀ x y t, 0 ≤ x → 0 ≤ t → t ≤ per/4 → VO R D' per 4 x y t) :
    ∀ x y t, 0 ≤ t → t ≤ per → VO R D' per 4 x y t := by
  have q : π/2 = 3/2*per := by push_cast at hq; linarith
  have a : ∀ x y t, 0 ≤ t → t ≤ per/4 → VO R D' per 4 x y t := fun x y t t0 t1 => by
    rcases le_total 0 x with a | a
    · exact h x y t a t0 t1
    · exact VO.rt hq h1 (VO.rt hq h1 (VO.sh g (-3) (h _ _ _ (by linarith) (by push_cast; linarith) (by push_cast; linarith))))
  refine dom1 hq h0 g (.inr rfl) fun x y t t0 t1 => ?_
  rcases le_total t (per/4) with b | b
  · exact a x y t t0 b
  · exact VO.mr hq h0 g (.inr rfl) (VO.rt hq h1 (VO.sh g (-1) (a _ _ _ (by push_cast; linarith) (by push_cast; linarith))))
/-- 변 다섯, 네 방향 그릇: 각의 여덟째 몫 -/
theorem dom5 {D' : CV} (hq : ((5:ℕ):ℝ)*per = 2*π) (h1 : QW R.W) (h0 : MirW R.W) (g : SymV R per) (h : ∀ x y t, 0 ≤ t → t ≤ per/8 → VO R D' per 4 x y t) :
    ∀ x y t, 0 ≤ t → t ≤ per → VO R D' per 4 x y t := by
  have q : π/2 = 5/4*per := by push_cast at hq; linarith
  have a : ∀ x y t, 0 ≤ t → t ≤ per/4 → VO R D' per 4 x y t := fun x y t t0 t1 => by
    rcases le_total t (per/8) with b | b
    · exact h x y t t0 b
    · exact VO.mr hq h0 g (.inr rfl) (VO.rt hq h1 (VO.sh g (-1) (h _ _ _ (by push_cast; linarith) (by push_cast; linarith))))
  have b : ∀ x y t, per/4*3 ≤ t → t ≤ per → VO R D' per 4 x y t := fun x y t t0 t1 => VO.rt hq h1 (VO.sh g (-2) (a _ _ _ (by push_cast; linarith) (by push_cast; linarith)))
  have c : ∀ x y t, per/4*2 ≤ t → t ≤ per/4*3 → VO R D' per 4 x y t := fun x y t t0 t1 => VO.rt hq h1 (VO.sh g (-1) (b _ _ _ (by push_cast; linarith) (by push_cast; linarith)))
  have d : ∀ x y t, per/4 ≤ t → t ≤ per/4*2 → VO R D' per 4 x y t := fun x y t t0 t1 => VO.rt hq h1 (VO.sh g (-1) (c _ _ _ (by push_cast; linarith) (by push_cast; linarith)))
  intro x y t t0 t1
  rcases le_total t (per/4) with e | e
  · exact a x y t t0 e
  rcases le_total t (per/4*2) with e2 | e2
  · exact d x y t e e2
  rcases le_total t (per/4*3) with e3 | e3
  · exact c x y t e2 e3
  · exact b x y t e3 t1
/-- 변 여덟, 네 방향 그릇: 각의 절반과 첫 사분면 -/
theorem dom8 {D' : CV} (hq : ((8:ℕ):ℝ)*per = 2*π) (h1 : QW R.W) (h0 : MirW R.W) (g : SymV R per) (h : ∀ x y t, 0 ≤ x → 0 ≤ y → 0 ≤ t → t ≤ per/2 → VO R D' per 4 x y t) :
    ∀ x y t, 0 ≤ t → t ≤ per → VO R D' per 4 x y t := by
  have q : π/2 = 2*per := by push_cast at hq; linarith
  have s : ∀ x y t, 0 ≤ y → 0 ≤ t → t ≤ per/2 → VO R D' per 4 x y t := fun x y t y0 t0 t1 => by
    rcases le_total 0 x with a | a
    · exact h x y t a y0 t0 t1
    · exact VO.rt hq h1 (VO.rt hq h1 (VO.rt hq h1 (VO.sh g (-6) (h _ _ _ (by linarith) (by linarith) (by push_cast; linarith) (by push_cast; linarith)))))
  refine dom1 hq h0 g (.inr rfl) fun x y t t0 t1 => ?_
  rcases le_total 0 y with a | a
  · exact s x y t a t0 t1
  · exact VO.rt hq h1 (VO.rt hq h1 (VO.sh g (-4) (s _ _ _ (by linarith) (by push_cast; linarith) (by push_cast; linarith))))
/-- 한 몫의 덮개 -/
theorem VO.of {D' : CV} {n X0 X1 Y0 Y1 a b x y t} (hn : 0 < n) (h : Sl R D' per X0 X1 Y0 Y1 a b) (h1 : (X0:ℝ) ≤ x*2^40) (h2 : x*2^40 ≤ X1) (h3 : (Y0:ℝ) ≤ y*2^40) (h4 : y*2^40 ≤ Y1)
    (h5 : (a:ℝ) ≤ t*2^40) (h6 : t*2^40 ≤ b) : VO R D' per n x y t := fun v => (h x y t v h1 h2 h3 h4 h5 h6).orb hn
/-- 한 주기에서 모든 각으로 -/
theorem VO.all {D' : CV} {n} (p0 : 0 < per) (g : SymV R per) (h : ∀ x y t, 0 ≤ t → t ≤ per → VO R D' per n x y t) (x y t : ℝ) : VO R D' per n x y t := by
  have e := Int.floor_le (t/per); have f := (Int.lt_floor_add_one (t/per)).le
  rw [le_div_iff₀ p0] at e; rw [div_le_iff₀ p0] at f
  exact VO.sh g (-⌊t/per⌋) (h _ _ _ (by push_cast; linarith) (by push_cast; linarith))
#print axioms VO.all
#print axioms Orb.good
#print axioms dom5
end Packing.J
