import Pack2.K6
import Pack2.D_octintri4_124
import Pack2.D_octintri4_126
import Pack2.D_octintri4_127
import Pack2.D_octintri4_20
import Pack2.D_octintri4_21
import Pack2.D_octintri4_23
import Pack2.D_octintri4_24
import Pack2.D_octintri4_53
import Pack2.D_octintri4_56
import Pack2.D_octintri4_57
import Pack2.D_octintri4_59
import Pack2.D_octintri4_60
import Pack2.D_octintri4_94
import Pack2.D_octintri4_96
/-! 만든 파일(joint/jmain.py). octintri4: 가둠 증서의 조립과 상계. 손으로 고치지 않는다. -/
namespace Packing.D_octintri4
open Packing.J Packing.K
set_option maxRecDepth 100000
noncomputable def p2 : Prob Q23 where
  L := 2
  edges := [(((2,0),(0,0)),((0,0),(0,0)),((1,1),(0,0))), (((0,1),(0,0)),((0,1),(0,0)),((1,1),(0,0))), (((0,0),(0,0)),((2,0),(0,0)),((1,1),(0,0))), (((0,-1),(0,0)),((0,1),(0,0)),((1,1),(0,0))), (((-2,0),(0,0)),((0,0),(0,0)),((1,1),(0,0))), (((0,-1),(0,0)),((0,-1),(0,0)),((1,1),(0,0))), (((0,0),(0,0)),((-2,0),(0,0)),((1,1),(0,0))), (((0,1),(0,0)),((0,-1),(0,0)),((1,1),(0,0)))]
  verts := [(((-1,0),(0,0)),((-1,-1),(0,0))), (((1,0),(0,0)),((-1,-1),(0,0))), (((1,1),(0,0)),((-1,0),(0,0))), (((1,1),(0,0)),((1,0),(0,0))), (((1,0),(0,0)),((1,1),(0,0))), (((-1,0),(0,0)),((1,1),(0,0))), (((-1,-1),(0,0)),((1,0),(0,0))), (((-1,-1),(0,0)),((-1,0),(0,0)))]
  walls := [(((0,0),(0,0)),((-3,0),(0,0)),((0,0),(0,0))), (((0,0),(-3,0)),((3,0),(0,0)),((0,0),(0,0))), (((0,0),(3,0)),((3,0),(0,0)),((33,21),(-6,-3)))]
  ell := false
  sites := []
  need := 1
noncomputable def poses : List (Pose Q23) := [⟨((0,1),(0,1)), ((0,-1),(0,1)), ((4,0),(0,0)), ((-33,-21),(35,22)), ((9,6),(3,3))⟩, ⟨((0,0),(-1,0)), ((-1,0),(0,0)), ((2,0),(0,0)), ((-27,-15),(39,24)), ((3,0),(3,3))⟩, ⟨((0,1),(0,1)), ((0,-1),(0,1)), ((4,0),(0,0)), ((-15,-9),(23,16)), ((57,36),(-15,-9))⟩, ⟨((1,0),(0,0)), ((0,0),(1,0)), ((2,0),(0,0)), ((3,3),(5,4)), ((3,0),(3,3))⟩]
theorem place : placeOK p2 12 poses = true := by decide +kernel
theorem size : ((-6-3*√2+11*√3+7*√2*√3)/3 : ℝ) = Q23.v ((-6,-3),(11,7))/((3:Int):ℝ) := by
  rw [v_Q23]; push_cast; ring
theorem up : Fits 4 (octagon) (tri ((-6-3*√2+11*√3+7*√2*√3)/3)) := by
  have h := upper place
  rw [← K_oct (t := ((0,1),(0,0))) (by rw [v_Q23]; norm_num) rfl, ← C_tri (p := p2) (t := ((0,0),(1,0))) (by rw [v_Q23]; norm_num) (q := 3) (S := ((-6,-3),(11,7))) (by norm_num) rfl rfl, ← size] at h
  exact h
theorem NL : L.R.N = [((√2)/2, (-√2)/2), (1, 0), ((√2)/2, (√2)/2), (0, 1), ((-√2)/2, (√2)/2), (-1, 0), ((-√2)/2, (-√2)/2), (0, -1)] := by
  simp only [LD.R, L, List.map_cons, List.map_nil, v2, List.cons.injEq, Prod.mk.injEq, and_true]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [v_Dn, v_Q23, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, add_zero, zero_add, one_mul, neg_mul, pow_zero, pow_one, div_one, zero_div] <;> ring
theorem hL : L.R.h = (1+√2)/2 := by simp only [LD.R, L, v_Dn, v_Q23, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, add_zero, zero_add, one_mul, neg_mul, pow_zero, pow_one, div_one, zero_div]; ring
theorem kp : KP L.R.N L.R.h = octagon := by
  ext w
  rw [octagon_eq]
  have s2 : √(2:ℝ)*√2 = 2 := Real.mul_self_sqrt (by norm_num)
  have k (u : ℝ) : √2/2*u ≤ 1/2 + 1/2*√2 ↔ u ≤ 1 + √2/2 := by
    rw [show 1/2 + 1/2*√2 = √2/2*(1 + √2/2) by linear_combination (-1/4)*s2]; exact mul_le_mul_iff_right₀ (by positivity)
  have a1 := k (w.re + w.im); have a2 := k (w.re - w.im); have a3 := k (-w.re + w.im); have a4 := k (-w.re - w.im)
  simp only [KP, NL, hL, Oct4.O0, Oct4.r2, Set.mem_ofPred_eq, List.forall_mem_cons, List.not_mem_nil, abs_le]
  constructor
  · rintro ⟨a, b, c, d, e, f, g, h, -⟩
    have b1 := a1.1 (by linarith); have b2 := a2.1 (by linarith); have b3 := a3.1 (by linarith); have b4 := a4.1 (by linarith)
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩, ⟨e, f⟩, g, h⟩
    have b1 := a1.2 (by linarith); have b2 := a2.2 (by linarith); have b3 := a3.2 (by linarith); have b4 := a4.2 (by linarith)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ h => h.elim⟩ <;> linarith
theorem geo : Geo L.R 8 (Real.pi/4) := geoC_ok geo0 (by positivity) (by rw [Real.cos_pi_div_four]; simp only [v_Dn, v_Q23, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, add_zero, zero_add, one_mul, neg_mul, pow_zero, pow_one, div_one, zero_div]; first | (norm_num; done) | (norm_num; ring)) (by rw [Real.sin_pi_div_four]; simp only [v_Dn, v_Q23, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, add_zero, zero_add, one_mul, neg_mul, pow_zero, pow_one, div_one, zero_div]; first | (norm_num; done) | (norm_num; ring))
theorem eq_F {F : Fd} {x y t : F.α} (h : eqF F x (F.mul y t) = true) : F.v x = F.v y*F.v t := by rw [← F.v_mul]; exact eqF_ok h
theorem vK : Q23.v ((0,0),(1,0)) = 6*(√3/6) := by rw [v_Q23]; push_cast; ring
theorem vs : Fq.v sh = ((-6-3*√2+11*√3+7*√2*√3)/3)*(√3/6) := by
  have h := eq_F (F := Q23) (x := Q23.mul (Q23.z 18) ((11,7),(-2,-1))) (y := Q23.mul (Q23.z 6) ((-6,-3),(11,7))) (t := ((0,0),(1,0))) (by decide +kernel)
  rw [Q23.v_mul, Q23.v_mul, vK] at h; simp only [Q23.v_z] at h
  rw [size]; simp only [sh, v_Dn]; push_cast at h ⊢
  linear_combination h/(108)
theorem ctr : sumP L.R.V = (0, 0) := by
  simp only [sumP, L, LD.R, v2, v_Dn, v_Q23, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, add_zero, zero_add, one_mul, neg_mul, pow_zero, pow_one, div_one, zero_div, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Prod.mk.injEq]
  constructor <;> ring
theorem le_F {F : Fd} {x : F.α} {N : Int} (h : F.nn (F.add (F.z N) (F.neg (F.mul (F.z 1099511627776) x))) = true) : F.v x*2^40 ≤ N := by
  have h := F.nn_ok h
  rw [F.v_add, F.v_neg, F.v_mul, F.v_z, F.v_z] at h; push_cast at h; linarith
theorem hb : 2*(((-6-3*√2+11*√3+7*√2*√3)/3)*(√3/6))*2^40 ≤ ((5502926848000:Int):ℝ) := by
  have h := le_F (F := Fq) (x := sh) (N := 2751463424000) (by decide +kernel)
  rw [vs] at h; push_cast at h ⊢; linarith
theorem S00 : 0 ≤ ((-6-3*√2+11*√3+7*√2*√3)/3 : ℝ) := by rw [size]; exact div_nonneg (Q23.nn_ok (by decide +kernel)) (by norm_num)
theorem WL : L.R.W = [((√3)/2, (1)/2, ((-6-3*√2+11*√3+7*√2*√3)/3)*(√3/6)), ((-√3)/2, (1)/2, ((-6-3*√2+11*√3+7*√2*√3)/3)*(√3/6)), (0, -1, ((-6-3*√2+11*√3+7*√2*√3)/3)*(√3/6))] := by
  simp only [LD.R, L, List.map_cons, List.map_nil, v3, List.cons.injEq, Prod.mk.injEq, and_true]
  refine ⟨⟨?_, ?_, vs⟩, ⟨?_, ?_, vs⟩, ⟨?_, ?_, vs⟩⟩ <;> simp only [v_Dn, v_Q23, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, add_zero, zero_add, one_mul, neg_mul, pow_zero, pow_one, div_one, zero_div] <;> ring
theorem sl : Sl L.R cv' (Real.pi/4) (-5502926848000) (5502926848000) (-5502926848000) (5502926848000) 0 431777206546 :=
  ((((((((((((((((((((((((((((s0).tr s1).tr s2).tr s3).tr s4).tr s5).tr s6).tr s7).tr s8).tr s9).tr s10).tr s11).tr s12).tr s13).tr s14).tr s15).tr s16).tr s17).tr s18).tr s19).tr s20).tr s21).tr s22).tr s23).tr s24).tr s25).tr s26).tr s27).tr s28
theorem hq : ((8:ℕ):ℝ)*(Real.pi/4) = 2*Real.pi := by push_cast; ring

theorem mw : MirW L.R.W := mw_ok (by decide +kernel)
theorem sv : SymV L.R (Real.pi/4) := symVC_ok sv0 (by rw [Real.cos_pi_div_four]; simp only [v_Dn, v_Q23, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, add_zero, zero_add, one_mul, neg_mul, pow_zero, pow_one, div_one, zero_div]; first | (norm_num; done) | (norm_num; ring)) (by rw [Real.sin_pi_div_four]; simp only [v_Dn, v_Q23, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, add_zero, zero_add, one_mul, neg_mul, pow_zero, pow_one, div_one, zero_div]; first | (norm_num; done) | (norm_num; ring))
theorem bx : ∀ x y θ, Val L.R x y θ → ((-5502926848000:Int):ℝ) ≤ x*2^40 ∧ x*2^40 ≤ ((5502926848000:Int):ℝ) ∧ ((-5502926848000:Int):ℝ) ≤ y*2^40 ∧ y*2^40 ≤ ((5502926848000:Int):ℝ) := fun x y θ hv => by
  have lV : 0 < L.R.V.length := by simp [L, LD.R]
  have h := hb; have S00 := S00
  obtain ⟨S0, hS⟩ : ∃ S0 : ℝ, S0 = (-6-3*√2+11*√3+7*√2*√3)/3 := ⟨_, rfl⟩
  rw [← hS] at h S00
  have h1 := ctr_in hv ctr lV (w := ((√3)/2, (1)/2, S0*(√3/6))) (by rw [WL, hS]; simp)
  have h2 := ctr_in hv ctr lV (w := ((-√3)/2, (1)/2, S0*(√3/6))) (by rw [WL, hS]; simp)
  have h3 := ctr_in hv ctr lV (w := (0, -1, S0*(√3/6))) (by rw [WL, hS]; simp)
  have s0 : 0 < √(3:ℝ) := by positivity
  have s3 : √(3:ℝ)*√3 = 3 := Real.mul_self_sqrt (by norm_num)
  have s1 : (3:ℝ)/2 ≤ √3 := (Real.le_sqrt' (by norm_num)).2 (by norm_num)
  simp only at h1 h2 h3
  have S1 : 3/2*S0 ≤ √3*S0 := mul_le_mul_of_nonneg_right s1 S00
  have a : x ≤ 2*(S0*(√3/6)) := by
    have : x ≤ S0/2 := le_of_mul_le_mul_left (by linarith) s0
    linarith
  have c : -(2*(S0*(√3/6))) ≤ x := by
    have : -(S0/2) ≤ x := le_of_mul_le_mul_left (by linarith) s0
    linarith
  have b : y ≤ 2*(S0*(√3/6)) := by linarith
  have d : -(2*(S0*(√3/6))) ≤ y := by linarith
  push_cast at h; generalize 2*(S0*(√3/6)) = u at *
  refine ⟨?_, ?_, ?_, ?_⟩ <;> push_cast <;> linarith
theorem cov : ∀ x y θ, Val L.R x y θ → ((0:Int):ℝ) ≤ θ*2^40 → θ*2^40 ≤ ((863554413091:Int):ℝ) → Good L.R cv (Real.pi/4) x y θ := fun x y θ hv _ _ => by
  refine Orb.good (D' := cv') geo hq per_ok (n := 1) (.inl rfl) rfl rfl rfl aM (.inl rfl) sR (VO.all geo.per0 sv (dom1 hq mw sv (.inl rfl) fun x y t t0 t1 v => ?_) x y θ hv)
  have b := bx x y t v
  have p := per_ok.2; simp only [cv] at p; push_cast at p
  exact VO.of (n := 1) (by norm_num) sl b.1 b.2.1 b.2.2.1 b.2.2.2 (by push_cast; positivity) (by push_cast; linarith) v
theorem n0 : NoC L.R 4 ([0, 3, 5, 6].map (getB cv.reps)) := NoC.sym geo hq per_ok (mi := false) (r := 0) (σ := [(0,0), (1,0), (2,0), (3,0)]) (.inl rfl) (.inl rfl) (by decide +kernel) (geo.noc c0 (by decide))
theorem n1 : NoC L.R 4 ([0, 3, 5, 7].map (getB cv.reps)) := NoC.sym geo hq per_ok (mi := false) (r := 0) (σ := [(0,0), (1,0), (2,0), (3,0)]) (.inl rfl) (.inl rfl) (by decide +kernel) (geo.noc c1 (by decide))
theorem n2 : NoC L.R 4 ([0, 3, 6, 8].map (getB cv.reps)) := NoC.sym geo hq per_ok (mi := false) (r := 0) (σ := [(0,0), (1,0), (2,0), (3,0)]) (.inl rfl) (.inl rfl) (by decide +kernel) (geo.noc c2 (by decide))
theorem n3 : NoC L.R 4 ([0, 3, 7, 8].map (getB cv.reps)) := NoC.sym geo hq per_ok (mi := false) (r := 0) (σ := [(0,0), (1,0), (2,0), (3,0)]) (.inl rfl) (.inl rfl) (by decide +kernel) (geo.noc c3 (by decide))
theorem n4 : NoC L.R 4 ([0, 4, 5, 6].map (getB cv.reps)) := NoC.sym geo hq per_ok (mi := true) (r := 0) (σ := [(0,0), (1,1), (3,1), (2,1)]) (.inl rfl) (.inr mw) (by decide +kernel) (geo.noc c0 (by decide))
theorem n5 : NoC L.R 4 ([0, 4, 5, 7].map (getB cv.reps)) := NoC.sym geo hq per_ok (mi := true) (r := 0) (σ := [(0,0), (1,1), (2,1), (3,0)]) (.inl rfl) (.inr mw) (by decide +kernel) (geo.noc c2 (by decide))
theorem n6 : NoC L.R 4 ([0, 4, 6, 8].map (getB cv.reps)) := NoC.sym geo hq per_ok (mi := true) (r := 0) (σ := [(0,0), (1,1), (2,1), (3,0)]) (.inl rfl) (.inr mw) (by decide +kernel) (geo.noc c1 (by decide))
theorem n7 : NoC L.R 4 ([0, 4, 7, 8].map (getB cv.reps)) := NoC.sym geo hq per_ok (mi := true) (r := 0) (σ := [(0,0), (1,1), (3,0), (2,0)]) (.inl rfl) (.inr mw) (by decide +kernel) (geo.noc c3 (by decide))
theorem n8 : NoC L.R 4 ([1, 3, 5, 6].map (getB cv.reps)) := NoC.sym geo hq per_ok (mi := false) (r := 0) (σ := [(0,0), (1,0), (2,0), (3,0)]) (.inl rfl) (.inl rfl) (by decide +kernel) (geo.noc c8 (by decide))
theorem n9 : NoC L.R 4 ([1, 3, 5, 7].map (getB cv.reps)) := NoC.sym geo hq per_ok (mi := false) (r := 0) (σ := [(0,0), (1,0), (2,0), (3,0)]) (.inl rfl) (.inl rfl) (by decide +kernel) (geo.noc c9 (by decide))
theorem n10 : NoC L.R 4 ([1, 3, 6, 8].map (getB cv.reps)) := NoC.sym geo hq per_ok (mi := false) (r := 0) (σ := [(0,0), (1,0), (2,0), (3,0)]) (.inl rfl) (.inl rfl) (by decide +kernel) (geo.noc c10 (by decide))
theorem n11 : NoC L.R 4 ([1, 3, 7, 8].map (getB cv.reps)) := NoC.sym geo hq per_ok (mi := false) (r := 0) (σ := [(0,0), (1,0), (2,0), (3,0)]) (.inl rfl) (.inl rfl) (by decide +kernel) (geo.noc c11 (by decide))
theorem n12 : NoC L.R 4 ([1, 4, 5, 6].map (getB cv.reps)) := NoC.sym geo hq per_ok (mi := false) (r := 0) (σ := [(0,0), (1,0), (2,0), (3,0)]) (.inl rfl) (.inl rfl) (by decide +kernel) (geo.noc c12 (by decide))
theorem n13 : NoC L.R 4 ([1, 4, 5, 7].map (getB cv.reps)) := NoC.sym geo hq per_ok (mi := false) (r := 0) (σ := [(0,0), (1,0), (2,0), (3,0)]) (.inl rfl) (.inl rfl) (by decide +kernel) (geo.noc c13 (by decide))
theorem n14 : NoC L.R 4 ([1, 4, 6, 8].map (getB cv.reps)) := NoC.sym geo hq per_ok (mi := false) (r := 0) (σ := [(0,0), (1,0), (2,0), (3,0)]) (.inl rfl) (.inl rfl) (by decide +kernel) (geo.noc c14 (by decide))
theorem n15 : NoC L.R 4 ([1, 4, 7, 8].map (getB cv.reps)) := NoC.sym geo hq per_ok (mi := false) (r := 0) (σ := [(0,0), (1,0), (2,0), (3,0)]) (.inl rfl) (.inl rfl) (by decide +kernel) (geo.noc c15 (by decide))
theorem n16 : NoC L.R 4 ([2, 3, 5, 6].map (getB cv.reps)) := NoC.sym geo hq per_ok (mi := true) (r := 0) (σ := [(0,1), (1,1), (3,1), (2,1)]) (.inl rfl) (.inr mw) (by decide +kernel) (geo.noc c12 (by decide))
theorem n17 : NoC L.R 4 ([2, 3, 5, 7].map (getB cv.reps)) := NoC.sym geo hq per_ok (mi := true) (r := 0) (σ := [(0,1), (1,1), (2,1), (3,0)]) (.inl rfl) (.inr mw) (by decide +kernel) (geo.noc c14 (by decide))
theorem n18 : NoC L.R 4 ([2, 3, 6, 8].map (getB cv.reps)) := NoC.sym geo hq per_ok (mi := true) (r := 0) (σ := [(0,1), (1,1), (2,1), (3,0)]) (.inl rfl) (.inr mw) (by decide +kernel) (geo.noc c13 (by decide))
theorem n19 : NoC L.R 4 ([2, 3, 7, 8].map (getB cv.reps)) := NoC.sym geo hq per_ok (mi := true) (r := 0) (σ := [(0,1), (1,1), (3,0), (2,0)]) (.inl rfl) (.inr mw) (by decide +kernel) (geo.noc c15 (by decide))
theorem n20 : NoC L.R 4 ([2, 4, 5, 6].map (getB cv.reps)) := NoC.sym geo hq per_ok (mi := true) (r := 0) (σ := [(0,1), (1,1), (3,1), (2,1)]) (.inl rfl) (.inr mw) (by decide +kernel) (geo.noc c8 (by decide))
theorem n21 : NoC L.R 4 ([2, 4, 5, 7].map (getB cv.reps)) := NoC.sym geo hq per_ok (mi := true) (r := 0) (σ := [(0,1), (1,1), (2,1), (3,0)]) (.inl rfl) (.inr mw) (by decide +kernel) (geo.noc c10 (by decide))
theorem n22 : NoC L.R 4 ([2, 4, 6, 8].map (getB cv.reps)) := NoC.sym geo hq per_ok (mi := true) (r := 0) (σ := [(0,1), (1,1), (2,1), (3,0)]) (.inl rfl) (.inr mw) (by decide +kernel) (geo.noc c9 (by decide))
theorem n23 : NoC L.R 4 ([2, 4, 7, 8].map (getB cv.reps)) := NoC.sym geo hq per_ok (mi := true) (r := 0) (σ := [(0,1), (1,1), (3,0), (2,0)]) (.inl rfl) (.inr mw) (by decide +kernel) (geo.noc c11 (by decide))
theorem low (s : ℝ) (hs : s < (-6-3*√2+11*√3+7*√2*√3)/3) : ¬ Fits 4 (octagon) (tri s) := fun hF => by
  have hg := fits_shift (B' := {w : ℂ | ∀ e ∈ L.R.W, e.1*w.re + e.2.1*w.im < e.2.2}) (⟨-(s/2), -(s*√3/6)⟩ : ℂ) (fun w hw e he => by
    obtain ⟨S0, hS⟩ : ∃ S0 : ℝ, S0 = (-6-3*√2+11*√3+7*√2*√3)/3 := ⟨_, rfl⟩
    rw [← hS] at hs
    have s0 : 0 < √(3:ℝ) := by positivity
    have h := mul_lt_mul_of_pos_left hs s0
    simp only [tri, Set.mem_ofPred_eq] at hw
    obtain ⟨a, b, c⟩ := hw
    rw [WL, ← hS] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> simp only [Complex.add_re, Complex.add_im] <;> linarith) hF
  rw [← kp] at hg
  refine joint_lower2 geo (n := 4) (D := cv) (T0 := 0) (T1 := 863554413091) (done := [[0, 3, 5, 6], [0, 3, 5, 7], [0, 3, 6, 8], [0, 3, 7, 8], [0, 4, 5, 6], [0, 4, 5, 7], [0, 4, 6, 8], [0, 4, 7, 8], [1, 3, 5, 6], [1, 3, 5, 7], [1, 3, 6, 8], [1, 3, 7, 8], [1, 4, 5, 6], [1, 4, 5, 7], [1, 4, 6, 8], [1, 4, 7, 8], [2, 3, 5, 6], [2, 3, 5, 7], [2, 3, 6, 8], [2, 3, 7, 8], [2, 4, 5, 6], [2, 4, 5, 7], [2, 4, 6, 8], [2, 4, 7, 8]]) (bad := [(0,0), (0,1), (0,2), (1,1), (1,2), (2,2), (3,3), (3,4), (4,4), (5,5), (5,8), (6,6), (6,7), (7,7), (8,8)])
    (by have := per_ok.2; simp only [cv] at this; push_cast at this ⊢; linarith) cov (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_ (fun w hw => hw) hg
  · exact List.forall_mem_cons.2 ⟨n0, List.forall_mem_cons.2 ⟨n1, List.forall_mem_cons.2 ⟨n2, List.forall_mem_cons.2 ⟨n3, List.forall_mem_cons.2 ⟨n4, List.forall_mem_cons.2 ⟨n5, List.forall_mem_cons.2 ⟨n6, List.forall_mem_cons.2 ⟨n7, List.forall_mem_cons.2 ⟨n8, List.forall_mem_cons.2 ⟨n9, List.forall_mem_cons.2 ⟨n10, List.forall_mem_cons.2 ⟨n11, List.forall_mem_cons.2 ⟨n12, List.forall_mem_cons.2 ⟨n13, List.forall_mem_cons.2 ⟨n14, List.forall_mem_cons.2 ⟨n15, List.forall_mem_cons.2 ⟨n16, List.forall_mem_cons.2 ⟨n17, List.forall_mem_cons.2 ⟨n18, List.forall_mem_cons.2 ⟨n19, List.forall_mem_cons.2 ⟨n20, List.forall_mem_cons.2 ⟨n21, List.forall_mem_cons.2 ⟨n22, List.forall_mem_cons.2 ⟨n23, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · exact List.forall_mem_cons.2 ⟨x0_0, List.forall_mem_cons.2 ⟨x0_1, List.forall_mem_cons.2 ⟨x0_2, List.forall_mem_cons.2 ⟨x1_1, List.forall_mem_cons.2 ⟨x1_2, List.forall_mem_cons.2 ⟨x2_2, List.forall_mem_cons.2 ⟨x3_3, List.forall_mem_cons.2 ⟨x3_4, List.forall_mem_cons.2 ⟨x4_4, List.forall_mem_cons.2 ⟨x5_5, List.forall_mem_cons.2 ⟨x5_8, List.forall_mem_cons.2 ⟨x6_6, List.forall_mem_cons.2 ⟨x6_7, List.forall_mem_cons.2 ⟨x7_7, List.forall_mem_cons.2 ⟨x8_8, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem main : IsLeast {s : ℝ | Fits 4 (octagon) (tri s)} ((-6-3*√2+11*√3+7*√2*√3)/3) := least_of up low
#print axioms main
end Packing.D_octintri4
