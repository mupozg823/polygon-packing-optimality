import Pack2.D_hexinsqu4_15
import Pack2.D_hexinsqu4_18
import Pack2.D_hexinsqu4_21
import Pack2.D_hexinsqu4_24
import Pack2.D_hexinsqu4_27
import Pack2.D_hexinsqu4_29
import Pack2.D_hexinsqu4_32
import Pack2.D_hexinsqu4_34
import Pack2.D_hexinsqu4_37
import Pack2.D_hexinsqu4_40
import Pack2.D_hexinsqu4_42
import Pack2.D_hexinsqu4_44
import Pack2.D_hexinsqu4_47
import Pack2.D_hexinsqu4_5
import Pack2.D_hexinsqu4_50
import Pack2.D_hexinsqu4_53
import Pack2.D_hexinsqu4_6
import Pack2.D_hexinsqu4_62
import Pack2.D_hexinsqu4_63
/-! 만든 파일(joint/jmain.py). hexinsqu4: 가둠 증서의 조립과 상계. 손으로 고치지 않는다. -/
namespace Packing.D_hexinsqu4
open Packing.J Packing.K
set_option maxRecDepth 100000
noncomputable def p2 : Prob Q23 where
  L := 2
  edges := [(((0,0),(0,0)),((2,0),(0,0)),((0,0),(1,0))), (((0,0),(0,0)),((-2,0),(0,0)),((0,0),(1,0))), (((0,0),(1,0)),((1,0),(0,0)),((0,0),(1,0))), (((0,0),(1,0)),((-1,0),(0,0)),((0,0),(1,0))), (((0,0),(-1,0)),((1,0),(0,0)),((0,0),(1,0))), (((0,0),(-1,0)),((-1,0),(0,0)),((0,0),(1,0)))]
  verts := [(((-1,0),(0,0)),((0,0),(-1,0))), (((1,0),(0,0)),((0,0),(-1,0))), (((2,0),(0,0)),((0,0),(0,0))), (((1,0),(0,0)),((0,0),(1,0))), (((-1,0),(0,0)),((0,0),(1,0))), (((-2,0),(0,0)),((0,0),(0,0)))]
  walls := [(((-2,0),(0,0)),((0,0),(0,0)),((0,0),(0,0))), (((0,0),(0,0)),((-2,0),(0,0)),((0,0),(0,0))), (((2,0),(0,0)),((0,0),(0,0)),((0,7),(0,-1))), (((0,0),(0,0)),((2,0),(0,0)),((0,7),(0,-1)))]
  ell := false
  sites := []
  need := 1
noncomputable def poses : List (Pose Q23) := [⟨((0,-1),(0,-1)), ((0,1),(0,-1)), ((4,0),(0,0)), ((0,13),(0,-3)), ((0,13),(0,-3))⟩, ⟨((0,1),(0,1)), ((0,-1),(0,1)), ((4,0),(0,0)), ((0,1),(0,1)), ((0,13),(0,-3))⟩, ⟨((0,1),(0,-1)), ((0,-1),(0,-1)), ((4,0),(0,0)), ((0,1),(0,1)), ((0,1),(0,1))⟩, ⟨((0,-1),(0,-1)), ((0,1),(0,-1)), ((4,0),(0,0)), ((0,13),(0,-3)), ((0,1),(0,1))⟩]
theorem place : placeOK p2 4 poses = true := by decide +kernel
theorem size : ((7*√2-√2*√3)/2 : ℝ) = Q23.v ((0,7),(0,-1))/((2:Int):ℝ) := by
  rw [v_Q23]; push_cast; ring
theorem up : Fits 4 (hexagon) (squ ((7*√2-√2*√3)/2)) := by
  have h := upper place
  rw [← K_hex (t := ((0,0),(1,0))) (by rw [v_Q23]; norm_num) rfl, ← C_squ (p := p2) (q := 2) (S := ((0,7),(0,-1))) (by norm_num) rfl rfl, ← size] at h
  exact h
theorem kp : KP L.R.N L.R.h = hexagon := by
  have s3 : √(3:ℝ)*√3 = 3 := Real.mul_self_sqrt (by norm_num)
  have s0 : 0 < √(3:ℝ) := by positivity
  ext w
  simp only [KP, L, LD.R, v2, hexagon, v_Dn, v_Q23, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, add_zero, zero_add, one_mul, neg_mul, pow_zero, pow_one, div_one, zero_div, Set.mem_ofPred_eq, List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, abs_le]
  constructor
  · rintro ⟨a, b, c, d, e, f, -⟩; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩, e, f⟩; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ h => h.elim⟩ <;> linarith
theorem geo : Geo L.R 6 (Real.pi/3) := geoC_ok geo0 (by positivity) (by rw [Real.cos_pi_div_three]; simp only [v_Dn, v_Q23, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, add_zero, zero_add, one_mul, neg_mul, pow_zero, pow_one, div_one, zero_div]; norm_num) (by rw [Real.sin_pi_div_three]; simp only [v_Dn, v_Q23, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, add_zero, zero_add, one_mul, neg_mul, pow_zero, pow_one, div_one, zero_div]; norm_num)
theorem vs : Fq.v sh = ((7*√2-√2*√3)/2)/2 := by simp only [sh, v_Dn, v_Q23, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, add_zero, zero_add, one_mul, neg_mul, pow_zero, pow_one, div_one, zero_div]; ring
theorem ctr : sumP L.R.V = (0, 0) := by
  simp only [sumP, L, LD.R, v2, v_Dn, v_Q23, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, add_zero, zero_add, one_mul, neg_mul, pow_zero, pow_one, div_one, zero_div, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Prod.mk.injEq]
  constructor <;> ring
theorem le_F {F : Fd} {x : F.α} {N : Int} (h : F.nn (F.add (F.z N) (F.neg (F.mul (F.z 1099511627776) x))) = true) : F.v x*2^40 ≤ N := by
  have h := F.nn_ok h
  rw [F.v_add, F.v_neg, F.v_mul, F.v_z, F.v_z] at h; push_cast at h; linarith
theorem hb : ((7*√2-√2*√3)/2)/2*2^40 ≤ ((2906619117568:Int):ℝ) := by rw [← vs]; exact le_F (F := Fq) (by decide +kernel)
theorem WL : L.R.W = [(1, 0, ((7*√2-√2*√3)/2)/2), (0, 1, ((7*√2-√2*√3)/2)/2), (-1, 0, ((7*√2-√2*√3)/2)/2), (0, -1, ((7*√2-√2*√3)/2)/2)] := by
  simp only [LD.R, L, List.map_cons, List.map_nil, v3, List.cons.injEq, Prod.mk.injEq, and_true]
  refine ⟨⟨?_, ?_, vs⟩, ⟨?_, ?_, vs⟩, ⟨?_, ?_, vs⟩, ⟨?_, ?_, vs⟩⟩ <;> simp only [v_Dn, v_Q23, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, add_zero, zero_add, one_mul, neg_mul, pow_zero, pow_one, div_one, zero_div] <;> norm_num
theorem sl : Sl L.R cv (Real.pi/3) (-2906619117568) (2906619117568) (-2906619117568) (2906619117568) 0 1151405884121 :=
  (((((((((((((((((((((((((s0).tr s1).tr s2).tr s3).tr s4).tr s5).tr s6).tr s7).tr s8).tr s9).tr s10).tr s11).tr s12).tr s13).tr s14).tr s15).tr s16).tr s17).tr s18).tr s19).tr s20).tr s21).tr s22).tr s23).tr s24).tr s25
theorem cov : ∀ x y θ, Val L.R x y θ → ((0:Int):ℝ) ≤ θ*2^40 → θ*2^40 ≤ ((1151405884121:Int):ℝ) → Good L.R cv (Real.pi/3) x y θ := fun x y θ hv h1 h2 => by
  have lV : 0 < L.R.V.length := by simp [L, LD.R]
  have a := ctr_in hv ctr lV (w := (1, 0, ((7*√2-√2*√3)/2)/2)) (by rw [WL]; simp)
  have b := ctr_in hv ctr lV (w := (0, 1, ((7*√2-√2*√3)/2)/2)) (by rw [WL]; simp)
  have c := ctr_in hv ctr lV (w := (-1, 0, ((7*√2-√2*√3)/2)/2)) (by rw [WL]; simp)
  have d := ctr_in hv ctr lV (w := (0, -1, ((7*√2-√2*√3)/2)/2)) (by rw [WL]; simp)
  have h := hb; simp only at a b c d
  push_cast at h; generalize ((7*√2-√2*√3)/2)/2 = u at *
  refine sl x y θ hv ?_ ?_ ?_ ?_ h1 h2 <;> push_cast <;> linarith
theorem low (s : ℝ) (hs : s < (7*√2-√2*√3)/2) : ¬ Fits 4 (hexagon) (squ s) := fun hF => by
  have hg := fits_shift (B' := {w : ℂ | ∀ e ∈ L.R.W, e.1*w.re + e.2.1*w.im < e.2.2}) (⟨-(s/2), -(s/2)⟩ : ℂ) (fun w hw e he => by
    obtain ⟨a, b, c, d⟩ := hw
    rw [WL] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp only [Complex.add_re, Complex.add_im] <;> linarith) hF
  rw [← kp] at hg
  refine joint_lower geo (n := 4) (D := cv) (T0 := 0) (T1 := 1151405884121) (PL := PL) (done := [[0, 1, 2, 3], [0, 1, 2, 6], [0, 1, 3, 5], [0, 1, 5, 6], [0, 2, 3, 4], [0, 2, 4, 6], [0, 3, 4, 5], [0, 4, 5, 6], [1, 2, 3, 7], [1, 2, 6, 7], [1, 3, 5, 7], [1, 5, 6, 7], [2, 3, 4, 7], [2, 4, 6, 7], [3, 4, 5, 7], [4, 5, 6, 7]]) (bad := [(0,0), (0,7), (1,1), (1,4), (2,2), (2,5), (3,3), (3,6), (4,4), (5,5), (6,6), (7,7)])
    (by have := per_ok.2; simp only [cv] at this; push_cast at this ⊢; linarith) cov (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_ (fun w hw => hw) hg
  · exact List.forall_mem_cons.2 ⟨c0, List.forall_mem_cons.2 ⟨c1, List.forall_mem_cons.2 ⟨c2, List.forall_mem_cons.2 ⟨c3, List.forall_mem_cons.2 ⟨c4, List.forall_mem_cons.2 ⟨c5, List.forall_mem_cons.2 ⟨c6, List.forall_mem_cons.2 ⟨c7, List.forall_mem_cons.2 ⟨c8, List.forall_mem_cons.2 ⟨c9, List.forall_mem_cons.2 ⟨c10, List.forall_mem_cons.2 ⟨c11, List.forall_mem_cons.2 ⟨c12, List.forall_mem_cons.2 ⟨c13, List.forall_mem_cons.2 ⟨c14, List.forall_mem_cons.2 ⟨c15, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · exact List.forall_mem_cons.2 ⟨x0_0, List.forall_mem_cons.2 ⟨x0_7, List.forall_mem_cons.2 ⟨x1_1, List.forall_mem_cons.2 ⟨x1_4, List.forall_mem_cons.2 ⟨x2_2, List.forall_mem_cons.2 ⟨x2_5, List.forall_mem_cons.2 ⟨x3_3, List.forall_mem_cons.2 ⟨x3_6, List.forall_mem_cons.2 ⟨x4_4, List.forall_mem_cons.2 ⟨x5_5, List.forall_mem_cons.2 ⟨x6_6, List.forall_mem_cons.2 ⟨x7_7, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem main : IsLeast {s : ℝ | Fits 4 (hexagon) (squ s)} ((7*√2-√2*√3)/2) := least_of up low
#print axioms main
end Packing.D_hexinsqu4
