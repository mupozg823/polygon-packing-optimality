import Pack2.K6
import Pack2.D_hexinoct4_33
import Pack2.D_hexinoct4_35
import Pack2.D_hexinoct4_42
import Pack2.D_hexinoct4_72
import Pack2.D_hexinoct4_74
import Pack2.D_hexinoct4_75
import Pack2.D_hexinoct4_76
import Pack2.D_hexinoct4_77
/-! 만든 파일(joint/jmain.py). hexinoct4: 가둠 증서의 조립과 상계. 손으로 고치지 않는다. -/
namespace Packing.D_hexinoct4
open Packing.J Packing.K
set_option maxRecDepth 100000
noncomputable def p2 : Prob Q2T3 where
  L := 2
  edges := [((((0,0),(0,0)),((0,0),(0,0))),(((2,0),(0,0)),((0,0),(0,0))),(((0,0),(0,0)),((1,0),(0,0)))), ((((0,0),(0,0)),((0,0),(0,0))),(((-2,0),(0,0)),((0,0),(0,0))),(((0,0),(0,0)),((1,0),(0,0)))), ((((0,0),(0,0)),((1,0),(0,0))),(((1,0),(0,0)),((0,0),(0,0))),(((0,0),(0,0)),((1,0),(0,0)))), ((((0,0),(0,0)),((1,0),(0,0))),(((-1,0),(0,0)),((0,0),(0,0))),(((0,0),(0,0)),((1,0),(0,0)))), ((((0,0),(0,0)),((-1,0),(0,0))),(((1,0),(0,0)),((0,0),(0,0))),(((0,0),(0,0)),((1,0),(0,0)))), ((((0,0),(0,0)),((-1,0),(0,0))),(((-1,0),(0,0)),((0,0),(0,0))),(((0,0),(0,0)),((1,0),(0,0))))]
  verts := [((((-1,0),(0,0)),((0,0),(0,0))),(((0,0),(0,0)),((-1,0),(0,0)))), ((((1,0),(0,0)),((0,0),(0,0))),(((0,0),(0,0)),((-1,0),(0,0)))), ((((2,0),(0,0)),((0,0),(0,0))),(((0,0),(0,0)),((0,0),(0,0)))), ((((1,0),(0,0)),((0,0),(0,0))),(((0,0),(0,0)),((1,0),(0,0)))), ((((-1,0),(0,0)),((0,0),(0,0))),(((0,0),(0,0)),((1,0),(0,0)))), ((((-2,0),(0,0)),((0,0),(0,0))),(((0,0),(0,0)),((0,0),(0,0))))]
  walls := [((((8,0),(0,0)),((0,0),(0,0))),(((0,0),(0,0)),((0,0),(0,0))),(((0,0),(20,21)),((0,0),(-6,-7)))), ((((-8,0),(0,0)),((0,0),(0,0))),(((0,0),(0,0)),((0,0),(0,0))),(((0,0),(20,21)),((0,0),(-6,-7)))), ((((0,0),(0,0)),((0,0),(0,0))),(((8,0),(0,0)),((0,0),(0,0))),(((0,0),(20,21)),((0,0),(-6,-7)))), ((((0,0),(0,0)),((0,0),(0,0))),(((-8,0),(0,0)),((0,0),(0,0))),(((0,0),(20,21)),((0,0),(-6,-7)))), ((((8,0),(0,0)),((0,0),(0,0))),(((8,0),(0,0)),((0,0),(0,0))),(((0,0),(42,20)),((0,0),(-14,-6)))), ((((-8,0),(0,0)),((0,0),(0,0))),(((-8,0),(0,0)),((0,0),(0,0))),(((0,0),(42,20)),((0,0),(-14,-6)))), ((((8,0),(0,0)),((0,0),(0,0))),(((-8,0),(0,0)),((0,0),(0,0))),(((0,0),(42,20)),((0,0),(-14,-6)))), ((((-8,0),(0,0)),((0,0),(0,0))),(((8,0),(0,0)),((0,0),(0,0))),(((0,0),(42,20)),((0,0),(-14,-6))))]
  ell := false
  sites := []
  need := 1
noncomputable def poses : List (Pose Q2T3) := [⟨(((0,0),(-1,0)),((0,0),(1,1))), (((0,0),(-1,-1)),((0,0),(-1,0))), (((4,0),(0,0)),((0,0),(0,0))), (((0,0),(-18,-21)),((0,0),(8,9))), (((0,0),(24,-3)),((0,0),(-10,1)))⟩, ⟨(((0,0),(-1,0)),((0,0),(0,0))), (((0,0),(-1,-1)),((0,0),(0,0))), (((2,0),(0,0)),((0,0),(0,0))), (((0,0),(18,-1)),((0,0),(-8,1))), (((0,0),(16,17)),((0,0),(-6,-7)))⟩, ⟨(((0,0),(-1,0)),((0,0),(1,1))), (((0,0),(-1,-1)),((0,0),(-1,0))), (((4,0),(0,0)),((0,0),(0,0))), (((0,0),(18,21)),((0,0),(-8,-9))), (((0,0),(-24,3)),((0,0),(10,-1)))⟩, ⟨(((0,0),(1,0)),((0,0),(-1,-1))), (((0,0),(1,1)),((0,0),(1,0))), (((4,0),(0,0)),((0,0),(0,0))), (((0,0),(-18,1)),((0,0),(8,-1))), (((0,0),(-16,-17)),((0,0),(6,7)))⟩]
theorem place : placeOK p2 8 poses = true := by decide +kernel
theorem size : (((22-√2-8*√3+√2*√3)*√(2-√2))/4 : ℝ) = Q2T3.v (((0,0),(22,-1)),((0,0),(-8,1)))/((4:Int):ℝ) := by
  rw [v_Q2T3, v_Q2T, v_Q2T]; push_cast; ring
theorem up : Fits 4 (hexagon) (oct (((22-√2-8*√3+√2*√3)*√(2-√2))/4)) := by
  have h := upper place
  rw [← K_hex (t := (((0,0),(0,0)),((1,0),(0,0)))) (by rw [v_Q2T3, v_Q2T, v_Q2T]; norm_num) rfl, ← C_oct (p := p2) (t := (((0,1),(0,0)),((0,0),(0,0)))) (by rw [v_Q2T3, v_Q2T, v_Q2T]; norm_num) (q := 4) (S := (((0,0),(22,-1)),((0,0),(-8,1)))) (by norm_num) rfl rfl, ← size] at h
  exact h
theorem NL : L.R.N = [((√3)/2, (-1)/2), ((√3)/2, (1)/2), (0, 1), ((-√3)/2, (1)/2), ((-√3)/2, (-1)/2), (0, -1)] := by
  simp only [LD.R, L, List.map_cons, List.map_nil, v2, List.cons.injEq, Prod.mk.injEq, and_true]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [v_Dn, v_Q2T3, v_Q2T, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, add_zero, zero_add, one_mul, neg_mul, pow_zero, pow_one, div_one, zero_div] <;> ring
theorem hL : L.R.h = (√3)/2 := by simp only [LD.R, L, v_Dn, v_Q2T3, v_Q2T, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, add_zero, zero_add, one_mul, neg_mul, pow_zero, pow_one, div_one, zero_div]; ring
theorem kp : KP L.R.N L.R.h = hexagon := by
  ext w
  simp only [KP, NL, hL, hexagon, Set.mem_ofPred_eq, List.forall_mem_cons, List.not_mem_nil, abs_le]
  constructor
  · rintro ⟨a, b, c, d, e, f, -⟩; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩, e, f⟩; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ h => h.elim⟩ <;> linarith
theorem geo : Geo L.R 6 (Real.pi/3) := geoC_ok geo0 (by positivity) (by rw [Real.cos_pi_div_three]; simp only [v_Dn, v_Q2T3, v_Q2T, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, add_zero, zero_add, one_mul, neg_mul, pow_zero, pow_one, div_one, zero_div]; norm_num) (by rw [Real.sin_pi_div_three]; simp only [v_Dn, v_Q2T3, v_Q2T, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, add_zero, zero_add, one_mul, neg_mul, pow_zero, pow_one, div_one, zero_div]; norm_num)
theorem eq_F {F : Fd} {x y t : F.α} (h : eqF F x (F.mul y t) = true) : F.v x = F.v y*F.v t := by rw [← F.v_mul]; exact eqF_ok h
theorem vK : Q2T3.v (((1,1),(0,0)),((0,0),(0,0))) = 2*((1+√2)/2) := by rw [v_Q2T3, v_Q2T, v_Q2T]; push_cast; ring
theorem vs : Fq.v sh = (((22-√2-8*√3+√2*√3)*√(2-√2))/4)*((1+√2)/2) := by
  have h := eq_F (F := Q2T3) (x := Q2T3.mul (Q2T3.z 8) (((0,0),(20,21)),((0,0),(-6,-7)))) (y := Q2T3.mul (Q2T3.z 8) (((0,0),(22,-1)),((0,0),(-8,1)))) (t := (((1,1),(0,0)),((0,0),(0,0)))) (by decide +kernel)
  rw [Q2T3.v_mul, Q2T3.v_mul, vK] at h; simp only [Q2T3.v_z] at h
  rw [size]; simp only [sh, v_Dn]; push_cast at h ⊢
  linear_combination h/(64)
theorem ctr : sumP L.R.V = (0, 0) := by
  simp only [sumP, L, LD.R, v2, v_Dn, v_Q2T3, v_Q2T, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, add_zero, zero_add, one_mul, neg_mul, pow_zero, pow_one, div_one, zero_div, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Prod.mk.injEq]
  constructor <;> ring
theorem le_F {F : Fd} {x : F.α} {N : Int} (h : F.nn (F.add (F.z N) (F.neg (F.mul (F.z 1099511627776) x))) = true) : F.v x*2^40 ≤ N := by
  have h := F.nn_ok h
  rw [F.v_add, F.v_neg, F.v_mul, F.v_z, F.v_z] at h; push_cast at h; linarith
theorem hb : ((((22-√2-8*√3+√2*√3)*√(2-√2))/4)*((1+√2)/2))*2^40 ≤ ((2534030704640:Int):ℝ) := by rw [← vs]; exact le_F (F := Fq) (by decide +kernel)
theorem S00 : 0 ≤ (((22-√2-8*√3+√2*√3)*√(2-√2))/4 : ℝ) := by rw [size]; exact div_nonneg (Q2T3.nn_ok (by decide +kernel)) (by norm_num)
theorem WL : L.R.W = [((√2)/2, (-√2)/2, (((22-√2-8*√3+√2*√3)*√(2-√2))/4)*((1+√2)/2)), (1, 0, (((22-√2-8*√3+√2*√3)*√(2-√2))/4)*((1+√2)/2)), ((√2)/2, (√2)/2, (((22-√2-8*√3+√2*√3)*√(2-√2))/4)*((1+√2)/2)), (0, 1, (((22-√2-8*√3+√2*√3)*√(2-√2))/4)*((1+√2)/2)), ((-√2)/2, (√2)/2, (((22-√2-8*√3+√2*√3)*√(2-√2))/4)*((1+√2)/2)), (-1, 0, (((22-√2-8*√3+√2*√3)*√(2-√2))/4)*((1+√2)/2)), ((-√2)/2, (-√2)/2, (((22-√2-8*√3+√2*√3)*√(2-√2))/4)*((1+√2)/2)), (0, -1, (((22-√2-8*√3+√2*√3)*√(2-√2))/4)*((1+√2)/2))] := by
  simp only [LD.R, L, List.map_cons, List.map_nil, v3, List.cons.injEq, Prod.mk.injEq, and_true]
  refine ⟨⟨?_, ?_, vs⟩, ⟨?_, ?_, vs⟩, ⟨?_, ?_, vs⟩, ⟨?_, ?_, vs⟩, ⟨?_, ?_, vs⟩, ⟨?_, ?_, vs⟩, ⟨?_, ?_, vs⟩, ⟨?_, ?_, vs⟩⟩ <;> simp only [v_Dn, v_Q2T3, v_Q2T, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, add_zero, zero_add, one_mul, neg_mul, pow_zero, pow_one, div_one, zero_div] <;> ring
theorem sl : Sl L.R cv' (Real.pi/3) (0) (2534030704640) (-2534030704640) (2534030704640) 0 287851471031 :=
  (((((((((((((((((((((((((((((s0).tr s1).tr s2).tr s3).tr s4).tr s5).tr s6).tr s7).tr s8).tr s9).tr s10).tr s11).tr s12).tr s13).tr s14).tr s15).tr s16).tr s17).tr s18).tr s19).tr s20).tr s21).tr s22).tr s23).tr s24).tr s25).tr s26).tr s27).tr s28).tr s29
theorem hq : ((6:ℕ):ℝ)*(Real.pi/3) = 2*Real.pi := by push_cast; ring
theorem qw : QW L.R.W := qw_ok (by decide +kernel)
theorem mw : MirW L.R.W := mw_ok (by decide +kernel)
theorem sv : SymV L.R (Real.pi/3) := symVC_ok sv0 (by rw [Real.cos_pi_div_three]; simp only [v_Dn, v_Q2T3, v_Q2T, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, add_zero, zero_add, one_mul, neg_mul, pow_zero, pow_one, div_one, zero_div]; norm_num) (by rw [Real.sin_pi_div_three]; simp only [v_Dn, v_Q2T3, v_Q2T, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, add_zero, zero_add, one_mul, neg_mul, pow_zero, pow_one, div_one, zero_div]; norm_num)
theorem bx : ∀ x y θ, Val L.R x y θ → ((-2534030704640:Int):ℝ) ≤ x*2^40 ∧ x*2^40 ≤ ((2534030704640:Int):ℝ) ∧ ((-2534030704640:Int):ℝ) ≤ y*2^40 ∧ y*2^40 ≤ ((2534030704640:Int):ℝ) := fun x y θ hv => by
  have lV : 0 < L.R.V.length := by simp [L, LD.R]
  have h := hb; have S00 := S00
  obtain ⟨S0, hS⟩ : ∃ S0 : ℝ, S0 = ((22-√2-8*√3+√2*√3)*√(2-√2))/4 := ⟨_, rfl⟩
  rw [← hS] at h S00
  have a := ctr_in hv ctr lV (w := (1, 0, S0*((1+√2)/2))) (by rw [WL, hS]; simp)
  have b := ctr_in hv ctr lV (w := (0, 1, S0*((1+√2)/2))) (by rw [WL, hS]; simp)
  have c := ctr_in hv ctr lV (w := (-1, 0, S0*((1+√2)/2))) (by rw [WL, hS]; simp)
  have d := ctr_in hv ctr lV (w := (0, -1, S0*((1+√2)/2))) (by rw [WL, hS]; simp)
  simp only at a b c d
  push_cast at h; generalize S0*((1+√2)/2) = u at *
  refine ⟨?_, ?_, ?_, ?_⟩ <;> push_cast <;> linarith
theorem cov : ∀ x y θ, Val L.R x y θ → ((0:Int):ℝ) ≤ θ*2^40 → θ*2^40 ≤ ((1151405884121:Int):ℝ) → Good L.R cv (Real.pi/3) x y θ := fun x y θ hv _ _ => by
  refine Orb.good (D' := cv') geo hq per_ok (n := 4) (.inr rfl) rfl rfl rfl aM (.inr aQ) sR (VO.all geo.per0 sv (dom6 hq qw mw sv fun x y t x0 t0 t1 v => ?_) x y θ hv)
  have b := bx x y t v
  have p := per_ok.2; simp only [cv] at p; push_cast at p
  exact VO.of (n := 4) (by norm_num) sl (by push_cast; positivity) b.2.1 b.2.2.1 b.2.2.2 (by push_cast; positivity) (by push_cast; linarith) v
theorem n0 : NoC L.R 4 ([0, 2, 10, 11].map (getB cv.reps)) := NoC.sym geo hq per_ok (mi := false) (r := 0) (σ := [(0,0), (1,0), (2,0), (3,0)]) (.inl rfl) (.inl rfl) (by decide +kernel) (geo.noc c0 (by decide))
theorem n1 : NoC L.R 4 ([0, 2, 10, 15].map (getB cv.reps)) := NoC.sym geo hq per_ok (mi := false) (r := 0) (σ := [(0,0), (1,0), (2,0), (3,0)]) (.inl rfl) (.inl rfl) (by decide +kernel) (geo.noc c1 (by decide))
theorem n2 : NoC L.R 4 ([0, 2, 11, 14].map (getB cv.reps)) := NoC.sym geo hq per_ok (mi := false) (r := 2) (σ := [(1,-3), (0,-3), (2,-3), (3,-3)]) (.inr qw) (.inl rfl) (by decide +kernel) (geo.noc c1 (by decide))
theorem n3 : NoC L.R 4 ([0, 2, 14, 15].map (getB cv.reps)) := NoC.sym geo hq per_ok (mi := false) (r := 0) (σ := [(0,0), (1,0), (2,0), (3,0)]) (.inl rfl) (.inl rfl) (by decide +kernel) (geo.noc c3 (by decide))
theorem n4 : NoC L.R 4 ([0, 6, 10, 11].map (getB cv.reps)) := NoC.sym geo hq per_ok (mi := false) (r := 3) (σ := [(3,-4), (2,-4), (0,-5), (1,-4)]) (.inr qw) (.inl rfl) (by decide +kernel) (geo.noc c1 (by decide))
theorem n5 : NoC L.R 4 ([0, 6, 10, 15].map (getB cv.reps)) := NoC.sym geo hq per_ok (mi := false) (r := 0) (σ := [(0,0), (1,0), (2,0), (3,0)]) (.inl rfl) (.inl rfl) (by decide +kernel) (geo.noc c5 (by decide))
theorem n6 : NoC L.R 4 ([0, 6, 11, 14].map (getB cv.reps)) := NoC.sym geo hq per_ok (mi := false) (r := 3) (σ := [(2,-4), (3,-5), (0,-5), (1,-4)]) (.inr qw) (.inl rfl) (by decide +kernel) (geo.noc c5 (by decide))
theorem n7 : NoC L.R 4 ([0, 6, 14, 15].map (getB cv.reps)) := NoC.sym geo hq per_ok (mi := false) (r := 0) (σ := [(0,0), (1,0), (2,0), (3,0)]) (.inl rfl) (.inl rfl) (by decide +kernel) (geo.noc c7 (by decide))
theorem n8 : NoC L.R 4 ([1, 3, 8, 9].map (getB cv.reps)) := NoC.sym geo hq per_ok (mi := true) (r := 0) (σ := [(0,1), (1,1), (2,1), (3,1)]) (.inl rfl) (.inr mw) (by decide +kernel) (geo.noc c0 (by decide))
theorem n9 : NoC L.R 4 ([1, 3, 8, 12].map (getB cv.reps)) := NoC.sym geo hq per_ok (mi := true) (r := 0) (σ := [(0,1), (1,1), (2,1), (3,1)]) (.inl rfl) (.inr mw) (by decide +kernel) (geo.noc c1 (by decide))
theorem n10 : NoC L.R 4 ([1, 3, 9, 13].map (getB cv.reps)) := NoC.sym geo hq per_ok (mi := true) (r := 2) (σ := [(1,-2), (0,-2), (2,-2), (3,-2)]) (.inr qw) (.inr mw) (by decide +kernel) (geo.noc c1 (by decide))
theorem n11 : NoC L.R 4 ([1, 3, 12, 13].map (getB cv.reps)) := NoC.sym geo hq per_ok (mi := true) (r := 0) (σ := [(0,1), (1,1), (3,1), (2,1)]) (.inl rfl) (.inr mw) (by decide +kernel) (geo.noc c3 (by decide))
theorem n12 : NoC L.R 4 ([1, 7, 8, 9].map (getB cv.reps)) := NoC.sym geo hq per_ok (mi := true) (r := 3) (σ := [(3,-3), (2,-3), (0,-4), (1,-3)]) (.inr qw) (.inr mw) (by decide +kernel) (geo.noc c1 (by decide))
theorem n13 : NoC L.R 4 ([1, 7, 8, 12].map (getB cv.reps)) := NoC.sym geo hq per_ok (mi := true) (r := 0) (σ := [(0,1), (1,1), (2,1), (3,1)]) (.inl rfl) (.inr mw) (by decide +kernel) (geo.noc c5 (by decide))
theorem n14 : NoC L.R 4 ([1, 7, 9, 13].map (getB cv.reps)) := NoC.sym geo hq per_ok (mi := true) (r := 3) (σ := [(2,-3), (3,-4), (0,-4), (1,-3)]) (.inr qw) (.inr mw) (by decide +kernel) (geo.noc c5 (by decide))
theorem n15 : NoC L.R 4 ([1, 7, 12, 13].map (getB cv.reps)) := NoC.sym geo hq per_ok (mi := true) (r := 0) (σ := [(0,1), (1,1), (3,1), (2,1)]) (.inl rfl) (.inr mw) (by decide +kernel) (geo.noc c7 (by decide))
theorem n16 : NoC L.R 4 ([2, 4, 10, 11].map (getB cv.reps)) := NoC.sym geo hq per_ok (mi := false) (r := 1) (σ := [(2,-1), (3,-1), (0,-2), (1,-1)]) (.inr qw) (.inl rfl) (by decide +kernel) (geo.noc c1 (by decide))
theorem n17 : NoC L.R 4 ([2, 4, 10, 15].map (getB cv.reps)) := NoC.sym geo hq per_ok (mi := false) (r := 1) (σ := [(2,-1), (3,-2), (0,-2), (1,-1)]) (.inr qw) (.inl rfl) (by decide +kernel) (geo.noc c5 (by decide))
theorem n18 : NoC L.R 4 ([2, 4, 11, 14].map (getB cv.reps)) := NoC.sym geo hq per_ok (mi := false) (r := 2) (σ := [(0,-3), (1,-3), (2,-3), (3,-3)]) (.inr qw) (.inl rfl) (by decide +kernel) (geo.noc c5 (by decide))
theorem n19 : NoC L.R 4 ([2, 4, 14, 15].map (getB cv.reps)) := NoC.sym geo hq per_ok (mi := false) (r := 2) (σ := [(0,-3), (1,-3), (3,-3), (2,-3)]) (.inr qw) (.inl rfl) (by decide +kernel) (geo.noc c7 (by decide))
theorem n20 : NoC L.R 4 ([3, 5, 8, 9].map (getB cv.reps)) := NoC.sym geo hq per_ok (mi := true) (r := 1) (σ := [(2,0), (3,0), (0,-1), (1,0)]) (.inr qw) (.inr mw) (by decide +kernel) (geo.noc c1 (by decide))
theorem n21 : NoC L.R 4 ([3, 5, 8, 12].map (getB cv.reps)) := NoC.sym geo hq per_ok (mi := true) (r := 1) (σ := [(2,0), (3,-1), (0,-1), (1,0)]) (.inr qw) (.inr mw) (by decide +kernel) (geo.noc c5 (by decide))
theorem n22 : NoC L.R 4 ([3, 5, 9, 13].map (getB cv.reps)) := NoC.sym geo hq per_ok (mi := true) (r := 2) (σ := [(0,-2), (1,-2), (2,-2), (3,-2)]) (.inr qw) (.inr mw) (by decide +kernel) (geo.noc c5 (by decide))
theorem n23 : NoC L.R 4 ([3, 5, 12, 13].map (getB cv.reps)) := NoC.sym geo hq per_ok (mi := true) (r := 2) (σ := [(0,-2), (1,-2), (2,-2), (3,-2)]) (.inr qw) (.inr mw) (by decide +kernel) (geo.noc c7 (by decide))
theorem n24 : NoC L.R 4 ([4, 6, 10, 11].map (getB cv.reps)) := NoC.sym geo hq per_ok (mi := false) (r := 1) (σ := [(2,-1), (3,-1), (1,-1), (0,-1)]) (.inr qw) (.inl rfl) (by decide +kernel) (geo.noc c3 (by decide))
theorem n25 : NoC L.R 4 ([4, 6, 10, 15].map (getB cv.reps)) := NoC.sym geo hq per_ok (mi := false) (r := 1) (σ := [(2,-1), (3,-2), (1,-1), (0,-1)]) (.inr qw) (.inl rfl) (by decide +kernel) (geo.noc c7 (by decide))
theorem n26 : NoC L.R 4 ([4, 6, 11, 14].map (getB cv.reps)) := NoC.sym geo hq per_ok (mi := false) (r := 3) (σ := [(2,-4), (3,-5), (0,-4), (1,-4)]) (.inr qw) (.inl rfl) (by decide +kernel) (geo.noc c7 (by decide))
theorem n27 : NoC L.R 4 ([4, 6, 14, 15].map (getB cv.reps)) := NoC.sym geo hq per_ok (mi := false) (r := 0) (σ := [(0,0), (1,0), (2,0), (3,0)]) (.inl rfl) (.inl rfl) (by decide +kernel) (geo.noc c27 (by decide))
theorem n28 : NoC L.R 4 ([5, 7, 8, 9].map (getB cv.reps)) := NoC.sym geo hq per_ok (mi := true) (r := 1) (σ := [(2,0), (3,0), (1,0), (0,0)]) (.inr qw) (.inr mw) (by decide +kernel) (geo.noc c3 (by decide))
theorem n29 : NoC L.R 4 ([5, 7, 8, 12].map (getB cv.reps)) := NoC.sym geo hq per_ok (mi := true) (r := 1) (σ := [(2,0), (3,-1), (1,0), (0,0)]) (.inr qw) (.inr mw) (by decide +kernel) (geo.noc c7 (by decide))
theorem n30 : NoC L.R 4 ([5, 7, 9, 13].map (getB cv.reps)) := NoC.sym geo hq per_ok (mi := true) (r := 3) (σ := [(2,-3), (3,-4), (0,-3), (1,-3)]) (.inr qw) (.inr mw) (by decide +kernel) (geo.noc c7 (by decide))
theorem n31 : NoC L.R 4 ([5, 7, 12, 13].map (getB cv.reps)) := NoC.sym geo hq per_ok (mi := true) (r := 0) (σ := [(0,1), (1,1), (3,1), (2,1)]) (.inl rfl) (.inr mw) (by decide +kernel) (geo.noc c27 (by decide))
theorem low (s : ℝ) (hs : s < ((22-√2-8*√3+√2*√3)*√(2-√2))/4) : ¬ Fits 4 (hexagon) (oct s) := fun hF => by
  have hg := fits_shift (B' := {w : ℂ | ∀ e ∈ L.R.W, e.1*w.re + e.2.1*w.im < e.2.2}) (0 : ℂ) (fun w hw e he => by
    obtain ⟨S0, hS⟩ : ∃ S0 : ℝ, S0 = ((22-√2-8*√3+√2*√3)*√(2-√2))/4 := ⟨_, rfl⟩
    rw [← hS] at hs
    have s0 : 0 < √(2:ℝ) := by positivity
    have s2 : √(2:ℝ)*√2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h := mul_lt_mul_of_pos_left hs (show 0 < (1+√2)/2 by positivity)
    simp only [oct, Set.mem_ofPred_eq, abs_le] at hw
    obtain ⟨⟨a, b⟩, ⟨c, d⟩, ⟨e, f⟩, g, i⟩ := hw
    have k (u : ℝ) (hu : u ≤ (2+√2)/2*s) : √2/2*u ≤ (1+√2)/2*s := by
      refine (mul_le_mul_of_nonneg_left hu (show 0 ≤ √2/2 by positivity)).trans_eq ?_
      linear_combination (s/4)*s2
    have b1 := k (w.re + w.im) f; have b2 := k (w.re - w.im) i; have b3 := k (-w.re + w.im) (by linarith); have b4 := k (-w.re - w.im) (by linarith)
    rw [WL, ← hS] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [add_zero] <;> linarith) hF
  rw [← kp] at hg
  refine joint_lower2 geo (n := 4) (D := cv) (T0 := 0) (T1 := 1151405884121) (done := [[0, 2, 10, 11], [0, 2, 10, 15], [0, 2, 11, 14], [0, 2, 14, 15], [0, 6, 10, 11], [0, 6, 10, 15], [0, 6, 11, 14], [0, 6, 14, 15], [1, 3, 8, 9], [1, 3, 8, 12], [1, 3, 9, 13], [1, 3, 12, 13], [1, 7, 8, 9], [1, 7, 8, 12], [1, 7, 9, 13], [1, 7, 12, 13], [2, 4, 10, 11], [2, 4, 10, 15], [2, 4, 11, 14], [2, 4, 14, 15], [3, 5, 8, 9], [3, 5, 8, 12], [3, 5, 9, 13], [3, 5, 12, 13], [4, 6, 10, 11], [4, 6, 10, 15], [4, 6, 11, 14], [4, 6, 14, 15], [5, 7, 8, 9], [5, 7, 8, 12], [5, 7, 9, 13], [5, 7, 12, 13]]) (bad := [(0,0), (0,1), (0,4), (0,5), (0,8), (0,13), (1,1), (1,4), (1,5), (1,10), (1,14), (2,2), (2,3), (2,6), (2,7), (2,9), (2,12), (3,3), (3,6), (3,7), (3,11), (3,15), (4,4), (4,5), (4,8), (4,13), (5,5), (5,10), (5,14), (6,6), (6,7), (6,9), (6,12), (7,7), (7,11), (7,15), (8,8), (8,11), (8,13), (8,15), (9,9), (9,10), (9,12), (9,14), (10,10), (10,12), (10,14), (11,11), (11,13), (11,15), (12,12), (12,14), (13,13), (13,15), (14,14), (15,15)])
    (by have := per_ok.2; simp only [cv] at this; push_cast at this ⊢; linarith) cov (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_ (fun w hw => hw) hg
  · exact List.forall_mem_cons.2 ⟨n0, List.forall_mem_cons.2 ⟨n1, List.forall_mem_cons.2 ⟨n2, List.forall_mem_cons.2 ⟨n3, List.forall_mem_cons.2 ⟨n4, List.forall_mem_cons.2 ⟨n5, List.forall_mem_cons.2 ⟨n6, List.forall_mem_cons.2 ⟨n7, List.forall_mem_cons.2 ⟨n8, List.forall_mem_cons.2 ⟨n9, List.forall_mem_cons.2 ⟨n10, List.forall_mem_cons.2 ⟨n11, List.forall_mem_cons.2 ⟨n12, List.forall_mem_cons.2 ⟨n13, List.forall_mem_cons.2 ⟨n14, List.forall_mem_cons.2 ⟨n15, List.forall_mem_cons.2 ⟨n16, List.forall_mem_cons.2 ⟨n17, List.forall_mem_cons.2 ⟨n18, List.forall_mem_cons.2 ⟨n19, List.forall_mem_cons.2 ⟨n20, List.forall_mem_cons.2 ⟨n21, List.forall_mem_cons.2 ⟨n22, List.forall_mem_cons.2 ⟨n23, List.forall_mem_cons.2 ⟨n24, List.forall_mem_cons.2 ⟨n25, List.forall_mem_cons.2 ⟨n26, List.forall_mem_cons.2 ⟨n27, List.forall_mem_cons.2 ⟨n28, List.forall_mem_cons.2 ⟨n29, List.forall_mem_cons.2 ⟨n30, List.forall_mem_cons.2 ⟨n31, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · exact List.forall_mem_cons.2 ⟨x0_0, List.forall_mem_cons.2 ⟨x0_1, List.forall_mem_cons.2 ⟨x0_4, List.forall_mem_cons.2 ⟨x0_5, List.forall_mem_cons.2 ⟨x0_8, List.forall_mem_cons.2 ⟨x0_13, List.forall_mem_cons.2 ⟨x1_1, List.forall_mem_cons.2 ⟨x1_4, List.forall_mem_cons.2 ⟨x1_5, List.forall_mem_cons.2 ⟨x1_10, List.forall_mem_cons.2 ⟨x1_14, List.forall_mem_cons.2 ⟨x2_2, List.forall_mem_cons.2 ⟨x2_3, List.forall_mem_cons.2 ⟨x2_6, List.forall_mem_cons.2 ⟨x2_7, List.forall_mem_cons.2 ⟨x2_9, List.forall_mem_cons.2 ⟨x2_12, List.forall_mem_cons.2 ⟨x3_3, List.forall_mem_cons.2 ⟨x3_6, List.forall_mem_cons.2 ⟨x3_7, List.forall_mem_cons.2 ⟨x3_11, List.forall_mem_cons.2 ⟨x3_15, List.forall_mem_cons.2 ⟨x4_4, List.forall_mem_cons.2 ⟨x4_5, List.forall_mem_cons.2 ⟨x4_8, List.forall_mem_cons.2 ⟨x4_13, List.forall_mem_cons.2 ⟨x5_5, List.forall_mem_cons.2 ⟨x5_10, List.forall_mem_cons.2 ⟨x5_14, List.forall_mem_cons.2 ⟨x6_6, List.forall_mem_cons.2 ⟨x6_7, List.forall_mem_cons.2 ⟨x6_9, List.forall_mem_cons.2 ⟨x6_12, List.forall_mem_cons.2 ⟨x7_7, List.forall_mem_cons.2 ⟨x7_11, List.forall_mem_cons.2 ⟨x7_15, List.forall_mem_cons.2 ⟨x8_8, List.forall_mem_cons.2 ⟨x8_11, List.forall_mem_cons.2 ⟨x8_13, List.forall_mem_cons.2 ⟨x8_15, List.forall_mem_cons.2 ⟨x9_9, List.forall_mem_cons.2 ⟨x9_10, List.forall_mem_cons.2 ⟨x9_12, List.forall_mem_cons.2 ⟨x9_14, List.forall_mem_cons.2 ⟨x10_10, List.forall_mem_cons.2 ⟨x10_12, List.forall_mem_cons.2 ⟨x10_14, List.forall_mem_cons.2 ⟨x11_11, List.forall_mem_cons.2 ⟨x11_13, List.forall_mem_cons.2 ⟨x11_15, List.forall_mem_cons.2 ⟨x12_12, List.forall_mem_cons.2 ⟨x12_14, List.forall_mem_cons.2 ⟨x13_13, List.forall_mem_cons.2 ⟨x13_15, List.forall_mem_cons.2 ⟨x14_14, List.forall_mem_cons.2 ⟨x15_15, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem main : IsLeast {s : ℝ | Fits 4 (hexagon) (oct s)} (((22-√2-8*√3+√2*√3)*√(2-√2))/4) := least_of up low
#print axioms main
end Packing.D_hexinoct4
