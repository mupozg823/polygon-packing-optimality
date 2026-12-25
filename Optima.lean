import PackAudit.C_octinl4
import PackAudit.C_octinl5
import PackAudit.C_octinl6
import PackAudit.C_octinl7
import PackAudit.C_hexinl5
import PackAudit.C_domintan4
import Pack2.D_octindom3
import Pack2.D_octindom4
import Pack2.D_octindom5
import Pack2.D_octindom6
import Pack2.D_octintan5
import Pack2.D_octinoct3
import Pack2.D_hexindom3
import Pack2.D_hexindom4
import Pack2.D_hexindom6
import Pack2.D_penindom4
import Pack2.D_penindom5
import Pack2.D_domintri5
import Pack2.D_linsqu3
import Pack2.D_hexinsqu3
import Pack2.D_hexinsqu4
import Pack2.D_hexinsqu5
import Pack2.D_hexinhex5
import Pack2.D_hexinoct4
import Pack2.D_octinhex4
import Pack2.D_octintri4
import Pack2.D_penintan4
import Pack2.Defs3
/-!
# What is claimed

This is the one file to read. Part 1 repeats every definition that the statements use, in full;
`rfl` makes Lean confirm that each copy is the definition the proofs use. Part 2 states the
twenty-seven theorems. Part 3 makes the build fail if a proof uses an axiom beyond Lean's standard three.

The plane is `ℂ`, with `z.re` across and `z.im` up. All pieces have side 1; the domino is 1 × 2 and the
L-tromino is three unit squares. `IsLeast A v` is Mathlib's: `v ∈ A`, and `v ≤ s` for every `s ∈ A`.
-/
open Real Packing
namespace Optima

/-! ## 1. Definitions -/

/-- `Fits n K B`: there are `n` copies of `K`, each moved by a distance-preserving map of the plane (so turning,
shifting and flipping are allowed), all inside `B`, whose interiors are pairwise disjoint. Touching is allowed. -/
theorem def_fits (n : ℕ) (K B : Set ℂ) : Fits n K B = ∃ f : Fin n → (ℂ ≃ᵢ ℂ), (∀ i, f i '' K ⊆ B) ∧
    ∀ i j, i ≠ j → Disjoint (interior (f i '' K)) (interior (f j '' K)) := rfl

/-- Regular octagon of side 1: the hull of the points (±1/2, ±(1+√2)/2) and (±(1+√2)/2, ±1/2). -/
theorem def_octagon : octagon = convexHull ℝ {z : ℂ | (|z.re| = 1/2 ∧ |z.im| = (1+√2)/2) ∨ (|z.re| = (1+√2)/2 ∧ |z.im| = 1/2)} := rfl
/-- Regular hexagon of side 1: three strips of width √3. -/
theorem def_hexagon : hexagon = {z : ℂ | |z.im| ≤ √3/2 ∧ |√3*z.re + z.im| ≤ √3 ∧ |√3*z.re - z.im| ≤ √3} := rfl
/-- Regular pentagon of side 1: five half-planes at distance 1/(2 tan 36°) from the centre. -/
theorem def_pentagon : pentagon = {z : ℂ | ∀ k : Fin 5, z.re*cos (2*π*k/5 - π/2) + z.im*sin (2*π*k/5 - π/2) ≤ 1/(2*Real.tan (π / 5))} := rfl
/-- An a × b rectangle; `box 2 1` is the domino. -/
theorem def_box (a b : ℝ) : box a b = {z : ℂ | |z.re| ≤ a/2 ∧ |z.im| ≤ b/2} := rfl
/-- The L made of three s × s squares: the square [-s,s]² without its open upper right quarter.
As a container its size `s` is the side of one of the three squares; as a piece, `ell 1` is the L-tromino. -/
theorem def_ell (s : ℝ) : ell s = {z : ℂ | |z.re| ≤ s ∧ |z.im| ≤ s ∧ ¬ (0 < z.re ∧ 0 < z.im)} := rfl
/-- The 2s × s rectangle. Its size is the short side `s`. -/
theorem def_dom (s : ℝ) : dom s = {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 2*s ∧ 0 ≤ z.im ∧ z.im ≤ s} := rfl
/-- The right isosceles triangle whose two equal sides have length `s`. -/
theorem def_tan (s : ℝ) : Packing.tan s = {z : ℂ | 0 ≤ z.re ∧ 0 ≤ z.im ∧ z.re + z.im ≤ s} := rfl
/-- The equilateral triangle of side `s`, with corners 0, s and s·e^{iπ/3}. -/
theorem def_tri (s : ℝ) : tri s = {z : ℂ | 0 ≤ z.im ∧ z.im ≤ √3*z.re ∧ z.im ≤ √3*(s - z.re)} := rfl
/-- The square of side `s`. -/
theorem def_squ (s : ℝ) : squ s = {z : ℂ | 0 ≤ z.re ∧ z.re ≤ s ∧ 0 ≤ z.im ∧ z.im ≤ s} := rfl
/-- The regular octagon of side `s`. -/
theorem def_oct (s : ℝ) : oct s = {z : ℂ | |z.re| ≤ (1+√2)/2*s ∧ |z.im| ≤ (1+√2)/2*s ∧ |z.re + z.im| ≤ (2+√2)/2*s ∧ |z.re - z.im| ≤ (2+√2)/2*s} := rfl
/-- The regular hexagon of side `s`; `hex 1` is `hexagon`. -/
theorem def_hex (s : ℝ) : hex s = {z : ℂ | |z.im| ≤ √3/2*s ∧ |√3*z.re + z.im| ≤ √3*s ∧ |√3*z.re - z.im| ≤ √3*s} := rfl
/-- The regular pentagon of side `s`; `pen 1` is `pentagon`. -/
theorem def_pen (s : ℝ) : pen s = {z : ℂ | ∀ k : Fin 5, z.re*cos (2*π*k/5 - π/2) + z.im*sin (2*π*k/5 - π/2) ≤ s/(2*Real.tan (π / 5))} := rfl
/-- The closed disc of radius `r`. -/
theorem def_cir (r : ℝ) : cir r = Metric.closedBall (0 : ℂ) r := rfl

/-! ## 2. The twenty-seven theorems -/
theorem octinl4 : IsLeast {s : ℝ | Fits 4 octagon (ell s)} ((6+5*√2)/4) := Packing.C_octinl4.main
theorem octinl5 : IsLeast {s : ℝ | Fits 5 octagon (ell s)} ((5+4*√2)/3) := Packing.C_octinl5.main
theorem octinl6 : IsLeast {s : ℝ | Fits 6 octagon (ell s)} (2+4*√2/3) := Packing.C_octinl6.main
theorem octinl7 : IsLeast {s : ℝ | Fits 7 octagon (ell s)} (2+3*√2/2) := Packing.C_octinl7.main
theorem octindom3 : IsLeast {s : ℝ | Fits 3 octagon (dom s)} ((3+√2+(2+√2)*√(2-√2))/2) := Packing.D_octindom3.main
theorem octindom4 : IsLeast {s : ℝ | Fits 4 octagon (dom s)} ((10+7*√2)/5) := Packing.D_octindom4.main
theorem octindom5 : IsLeast {s : ℝ | Fits 5 octagon (dom s)} ((13+9*√2)/6) := Packing.D_octindom5.main
theorem octindom6 : IsLeast {s : ℝ | Fits 6 octagon (dom s)} ((16+11*√2)/7) := Packing.D_octindom6.main
theorem octintan5 : IsLeast {s : ℝ | Fits 5 octagon (Packing.tan s)} ((9+6*√2)/2) := Packing.D_octintan5.main
theorem octinoct3 : IsLeast {s : ℝ | Fits 3 octagon (oct s)} (5-2*√2) := Packing.D_octinoct3.main
theorem hexindom3 : IsLeast {s : ℝ | Fits 3 hexagon (dom s)} (6-2*√3) := Packing.D_hexindom3.main
theorem hexindom4 : IsLeast {s : ℝ | Fits 4 hexagon (dom s)} (22-11*√3) := Packing.D_hexindom4.main
theorem hexindom6 : IsLeast {s : ℝ | Fits 6 hexagon (dom s)} ((315-42*√3)/71) := Packing.D_hexindom6.main
theorem hexinl5 : IsLeast {s : ℝ | Fits 5 hexagon (ell s)} (3*√3/2) := Packing.C_hexinl5.main
theorem penindom4 : IsLeast {s : ℝ | Fits 4 pentagon (dom s)} ((-1220-236*√5+(723+363*√5)*√(10-2*√5))/796) := Packing.D_penindom4.main
theorem penindom5 : IsLeast {s : ℝ | Fits 5 pentagon (dom s)} ((-105-√5+(54+32*√5)*√(10-2*√5))/76) := Packing.D_penindom5.main
theorem domintan4 : IsLeast {s : ℝ | Fits 4 (box 2 1) (Packing.tan s)} (2+2*√2) := Packing.C_domintan4.main
theorem domintri5 : IsLeast {s : ℝ | Fits 5 (box 2 1) (tri s)} (2+2*√3) := Packing.D_domintri5.main
theorem linsqu3 : IsLeast {s : ℝ | Fits 3 (ell 1) (squ s)} ((3+3*√2)/2) := Packing.D_linsqu3.main
theorem hexinsqu3 : IsLeast {s : ℝ | Fits 3 hexagon (squ s)} ((54-9*√3)/11) := Packing.D_hexinsqu3.main
theorem hexinsqu4 : IsLeast {s : ℝ | Fits 4 hexagon (squ s)} ((7*√2-√2*√3)/2) := Packing.D_hexinsqu4.main
theorem hexinsqu5 : IsLeast {s : ℝ | Fits 5 hexagon (squ s)} ((21-7*√3)/2) := Packing.D_hexinsqu5.main
theorem hexinhex5 : IsLeast {s : ℝ | Fits 5 hexagon (hex s)} (8/3) := Packing.D_hexinhex5.main
theorem hexinoct4 : IsLeast {s : ℝ | Fits 4 hexagon (oct s)} (((22-√2-8*√3+√2*√3)*√(2-√2))/4) := Packing.D_hexinoct4.main
theorem octinhex4 : IsLeast {s : ℝ | Fits 4 octagon (hex s)} ((33+24*√2-16*√3-12*√2*√3)/3) := Packing.D_octinhex4.main
theorem octintri4 : IsLeast {s : ℝ | Fits 4 octagon (tri s)} ((-6-3*√2+11*√3+7*√2*√3)/3) := Packing.D_octintri4.main
theorem penintan4 : IsLeast {s : ℝ | Fits 4 pentagon (Packing.tan s)} ((-11+3*√5+(3+3*√5)*√(10-2*√5))/4) := Packing.D_penintan4.main
end Optima

/-! ## 3. Axioms -/
/-- info: 'Optima.octinl4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Optima.octinl4
/-- info: 'Optima.octinl5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Optima.octinl5
/-- info: 'Optima.octinl6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Optima.octinl6
/-- info: 'Optima.octinl7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Optima.octinl7
/-- info: 'Optima.octindom3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Optima.octindom3
/-- info: 'Optima.octindom4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Optima.octindom4
/-- info: 'Optima.octindom5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Optima.octindom5
/-- info: 'Optima.octindom6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Optima.octindom6
/-- info: 'Optima.octintan5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Optima.octintan5
/-- info: 'Optima.octinoct3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Optima.octinoct3
/-- info: 'Optima.hexindom3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Optima.hexindom3
/-- info: 'Optima.hexindom4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Optima.hexindom4
/-- info: 'Optima.hexindom6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Optima.hexindom6
/-- info: 'Optima.hexinl5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Optima.hexinl5
/-- info: 'Optima.penindom4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Optima.penindom4
/-- info: 'Optima.penindom5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Optima.penindom5
/-- info: 'Optima.domintan4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Optima.domintan4
/-- info: 'Optima.domintri5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Optima.domintri5
/-- info: 'Optima.linsqu3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Optima.linsqu3
/-- info: 'Optima.hexinsqu3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Optima.hexinsqu3
/-- info: 'Optima.hexinsqu4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Optima.hexinsqu4
/-- info: 'Optima.hexinsqu5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Optima.hexinsqu5
/-- info: 'Optima.hexinhex5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Optima.hexinhex5
/-- info: 'Optima.hexinoct4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Optima.hexinoct4
/-- info: 'Optima.octinhex4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Optima.octinhex4
/-- info: 'Optima.octintri4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Optima.octintri4
/-- info: 'Optima.penintan4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Optima.penintan4
