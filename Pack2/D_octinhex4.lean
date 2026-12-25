import Pack2.K6
import Pack2.D_octinhex4_100
import Pack2.D_octinhex4_101
import Pack2.D_octinhex4_102
import Pack2.D_octinhex4_103
import Pack2.D_octinhex4_104
import Pack2.D_octinhex4_105
import Pack2.D_octinhex4_106
import Pack2.D_octinhex4_107
import Pack2.D_octinhex4_108
import Pack2.D_octinhex4_109
import Pack2.D_octinhex4_110
import Pack2.D_octinhex4_111
import Pack2.D_octinhex4_112
import Pack2.D_octinhex4_113
import Pack2.D_octinhex4_114
import Pack2.D_octinhex4_115
import Pack2.D_octinhex4_116
import Pack2.D_octinhex4_117
import Pack2.D_octinhex4_118
import Pack2.D_octinhex4_119
import Pack2.D_octinhex4_120
import Pack2.D_octinhex4_121
import Pack2.D_octinhex4_122
import Pack2.D_octinhex4_123
import Pack2.D_octinhex4_124
import Pack2.D_octinhex4_125
import Pack2.D_octinhex4_126
import Pack2.D_octinhex4_127
import Pack2.D_octinhex4_128
import Pack2.D_octinhex4_129
import Pack2.D_octinhex4_130
import Pack2.D_octinhex4_131
import Pack2.D_octinhex4_132
import Pack2.D_octinhex4_133
import Pack2.D_octinhex4_134
import Pack2.D_octinhex4_135
import Pack2.D_octinhex4_136
import Pack2.D_octinhex4_137
import Pack2.D_octinhex4_138
import Pack2.D_octinhex4_139
import Pack2.D_octinhex4_140
import Pack2.D_octinhex4_141
import Pack2.D_octinhex4_142
import Pack2.D_octinhex4_143
import Pack2.D_octinhex4_144
import Pack2.D_octinhex4_145
import Pack2.D_octinhex4_146
import Pack2.D_octinhex4_147
import Pack2.D_octinhex4_148
import Pack2.D_octinhex4_149
import Pack2.D_octinhex4_150
import Pack2.D_octinhex4_151
import Pack2.D_octinhex4_152
import Pack2.D_octinhex4_153
import Pack2.D_octinhex4_154
import Pack2.D_octinhex4_155
import Pack2.D_octinhex4_156
import Pack2.D_octinhex4_157
import Pack2.D_octinhex4_158
import Pack2.D_octinhex4_159
import Pack2.D_octinhex4_160
import Pack2.D_octinhex4_161
import Pack2.D_octinhex4_162
import Pack2.D_octinhex4_163
import Pack2.D_octinhex4_164
import Pack2.D_octinhex4_165
import Pack2.D_octinhex4_166
import Pack2.D_octinhex4_167
import Pack2.D_octinhex4_168
import Pack2.D_octinhex4_169
import Pack2.D_octinhex4_170
import Pack2.D_octinhex4_171
import Pack2.D_octinhex4_172
import Pack2.D_octinhex4_173
import Pack2.D_octinhex4_174
import Pack2.D_octinhex4_200
import Pack2.D_octinhex4_201
import Pack2.D_octinhex4_202
import Pack2.D_octinhex4_203
import Pack2.D_octinhex4_204
import Pack2.D_octinhex4_205
import Pack2.D_octinhex4_206
import Pack2.D_octinhex4_207
import Pack2.D_octinhex4_208
import Pack2.D_octinhex4_209
import Pack2.D_octinhex4_210
import Pack2.D_octinhex4_211
import Pack2.D_octinhex4_212
import Pack2.D_octinhex4_213
import Pack2.D_octinhex4_214
import Pack2.D_octinhex4_241
import Pack2.D_octinhex4_242
import Pack2.D_octinhex4_61
import Pack2.D_octinhex4_86
import Pack2.D_octinhex4_87
import Pack2.D_octinhex4_88
import Pack2.D_octinhex4_89
import Pack2.D_octinhex4_90
import Pack2.D_octinhex4_91
import Pack2.D_octinhex4_92
import Pack2.D_octinhex4_93
import Pack2.D_octinhex4_94
import Pack2.D_octinhex4_95
import Pack2.D_octinhex4_96
import Pack2.D_octinhex4_97
import Pack2.D_octinhex4_98
import Pack2.D_octinhex4_99
/-! 만든 파일(joint/jmain.py). octinhex4: 가둠 증서의 조립과 상계. 손으로 고치지 않는다. -/
namespace Packing.D_octinhex4
open Packing.J Packing.K
set_option maxRecDepth 100000
noncomputable def p2 : Prob Q23 where
  L := 2
  edges := [(((2,0),(0,0)),((0,0),(0,0)),((1,1),(0,0))), (((0,1),(0,0)),((0,1),(0,0)),((1,1),(0,0))), (((0,0),(0,0)),((2,0),(0,0)),((1,1),(0,0))), (((0,-1),(0,0)),((0,1),(0,0)),((1,1),(0,0))), (((-2,0),(0,0)),((0,0),(0,0)),((1,1),(0,0))), (((0,-1),(0,0)),((0,-1),(0,0)),((1,1),(0,0))), (((0,0),(0,0)),((-2,0),(0,0)),((1,1),(0,0))), (((0,1),(0,0)),((0,-1),(0,0)),((1,1),(0,0)))]
  verts := [(((-1,0),(0,0)),((-1,-1),(0,0))), (((1,0),(0,0)),((-1,-1),(0,0))), (((1,1),(0,0)),((-1,0),(0,0))), (((1,1),(0,0)),((1,0),(0,0))), (((1,0),(0,0)),((1,1),(0,0))), (((-1,0),(0,0)),((1,1),(0,0))), (((-1,-1),(0,0)),((1,0),(0,0))), (((-1,-1),(0,0)),((-1,0),(0,0)))]
  walls := [(((0,0),(0,0)),((6,0),(0,0)),((-48,-36),(33,24))), (((0,0),(0,0)),((-6,0),(0,0)),((-48,-36),(33,24))), (((0,0),(3,0)),((3,0),(0,0)),((-48,-36),(33,24))), (((0,0),(3,0)),((-3,0),(0,0)),((-48,-36),(33,24))), (((0,0),(-3,0)),((3,0),(0,0)),((-48,-36),(33,24))), (((0,0),(-3,0)),((-3,0),(0,0)),((-48,-36),(33,24)))]
  ell := false
  sites := []
  need := 1
noncomputable def poses : List (Pose Q23) := [⟨((0,-1),(0,-1)), ((0,1),(0,-1)), ((4,0),(0,0)), ((21,15),(-11,-8)), ((-33,-24),(21,15))⟩, ⟨((0,1),(0,1)), ((0,-1),(0,1)), ((4,0),(0,0)), ((-33,-24),(17,13)), ((-17,-13),(11,8))⟩, ⟨((0,-1),(0,1)), ((0,-1),(0,-1)), ((4,0),(0,0)), ((-21,-15),(11,8)), ((33,24),(-21,-15))⟩, ⟨((0,-1),(0,-1)), ((0,1),(0,-1)), ((4,0),(0,0)), ((33,24),(-17,-13)), ((17,13),(-11,-8))⟩]
theorem place : placeOK p2 4 poses = true := by decide +kernel
theorem size : ((33+24*√2-16*√3-12*√2*√3)/3 : ℝ) = Q23.v ((33,24),(-16,-12))/((3:Int):ℝ) := by
  rw [v_Q23]; push_cast; ring
theorem up : Fits 4 (octagon) (hex ((33+24*√2-16*√3-12*√2*√3)/3)) := by
  have h := upper place
  rw [← K_oct (t := ((0,1),(0,0))) (by rw [v_Q23]; norm_num) rfl, ← C_hex (p := p2) (t := ((0,0),(1,0))) (by rw [v_Q23]; norm_num) (q := 3) (S := ((33,24),(-16,-12))) (by norm_num) rfl rfl, ← size] at h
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
theorem geo : Geo L.R 8 (Real.pi/4) := geoC_ok geo0 (by positivity) (by rw [Real.cos_pi_div_four]; simp only [v_Dn, v_Q23, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, add_zero, zero_add, one_mul, neg_mul, pow_zero, pow_one, div_one, zero_div]; norm_num) (by rw [Real.sin_pi_div_four]; simp only [v_Dn, v_Q23, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, add_zero, zero_add, one_mul, neg_mul, pow_zero, pow_one, div_one, zero_div]; norm_num)
theorem eq_F {F : Fd} {x y t : F.α} (h : eqF F x (F.mul y t) = true) : F.v x = F.v y*F.v t := by rw [← F.v_mul]; exact eqF_ok h
theorem vK : Q23.v ((0,0),(1,0)) = 2*(√3/2) := by rw [v_Q23]; push_cast; ring
theorem vs : Fq.v sh = ((33+24*√2-16*√3-12*√2*√3)/3)*(√3/2) := by
  have h := eq_F (F := Q23) (x := Q23.mul (Q23.z 6) ((-16,-12),(11,8))) (y := Q23.mul (Q23.z 2) ((33,24),(-16,-12))) (t := ((0,0),(1,0))) (by decide +kernel)
  rw [Q23.v_mul, Q23.v_mul, vK] at h; simp only [Q23.v_z] at h
  rw [size]; simp only [sh, v_Dn]; push_cast at h ⊢
  linear_combination h/(12)
theorem ctr : sumP L.R.V = (0, 0) := by
  simp only [sumP, L, LD.R, v2, v_Dn, v_Q23, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, add_zero, zero_add, one_mul, neg_mul, pow_zero, pow_one, div_one, zero_div, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Prod.mk.injEq]
  constructor <;> ring
theorem le_F {F : Fd} {x : F.α} {N : Int} (h : F.nn (F.add (F.z N) (F.neg (F.mul (F.z 1099511627776) x))) = true) : F.v x*2^40 ≤ N := by
  have h := F.nn_ok h
  rw [F.v_add, F.v_neg, F.v_mul, F.v_z, F.v_z] at h; push_cast at h; linarith
theorem hb : ((33+24*√2-16*√3-12*√2*√3)/3)*2^40 ≤ ((3615288721408:Int):ℝ) := by
  have h := Q23.nn_ok (x := Q23.add (Q23.z 10845866164224) (Q23.neg (Q23.mul (Q23.z 1099511627776) ((33,24),(-16,-12))))) (by decide +kernel)
  rw [Q23.v_add, Q23.v_neg, Q23.v_mul, Q23.v_z, Q23.v_z] at h
  rw [size, div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]; push_cast at h ⊢; linarith
theorem S00 : 0 ≤ ((33+24*√2-16*√3-12*√2*√3)/3 : ℝ) := by rw [size]; exact div_nonneg (Q23.nn_ok (by decide +kernel)) (by norm_num)
theorem WL : L.R.W = [((√3)/2, (-1)/2, ((33+24*√2-16*√3-12*√2*√3)/3)*(√3/2)), ((√3)/2, (1)/2, ((33+24*√2-16*√3-12*√2*√3)/3)*(√3/2)), (0, 1, ((33+24*√2-16*√3-12*√2*√3)/3)*(√3/2)), ((-√3)/2, (1)/2, ((33+24*√2-16*√3-12*√2*√3)/3)*(√3/2)), ((-√3)/2, (-1)/2, ((33+24*√2-16*√3-12*√2*√3)/3)*(√3/2)), (0, -1, ((33+24*√2-16*√3-12*√2*√3)/3)*(√3/2))] := by
  simp only [LD.R, L, List.map_cons, List.map_nil, v3, List.cons.injEq, Prod.mk.injEq, and_true]
  refine ⟨⟨?_, ?_, vs⟩, ⟨?_, ?_, vs⟩, ⟨?_, ?_, vs⟩, ⟨?_, ?_, vs⟩, ⟨?_, ?_, vs⟩, ⟨?_, ?_, vs⟩⟩ <;> simp only [v_Dn, v_Q23, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, add_zero, zero_add, one_mul, neg_mul, pow_zero, pow_one, div_one, zero_div] <;> ring
theorem sl : Sl L.R cv (Real.pi/4) (-3615288721408) (3615288721408) (-3615288721408) (3615288721408) 0 863554413091 :=
  (((((((((((((((((((((((((((((((((((((((((((((((((s0).tr s1).tr s2).tr s3).tr s4).tr s5).tr s6).tr s7).tr s8).tr s9).tr s10).tr s11).tr s12).tr s13).tr s14).tr s15).tr s16).tr s17).tr s18).tr s19).tr s20).tr s21).tr s22).tr s23).tr s24).tr s25).tr s26).tr s27).tr s28).tr s29).tr s30).tr s31).tr s32).tr s33).tr s34).tr s35).tr s36).tr s37).tr s38).tr s39).tr s40).tr s41).tr s42).tr s43).tr s44).tr s45).tr s46).tr s47).tr s48).tr s49
theorem cov : ∀ x y θ, Val L.R x y θ → ((0:Int):ℝ) ≤ θ*2^40 → θ*2^40 ≤ ((863554413091:Int):ℝ) → Good L.R cv (Real.pi/4) x y θ := fun x y θ hv t1 t2 => by
  have lV : 0 < L.R.V.length := by simp [L, LD.R]
  have h := hb; have S00 := S00
  obtain ⟨S0, hS⟩ : ∃ S0 : ℝ, S0 = (33+24*√2-16*√3-12*√2*√3)/3 := ⟨_, rfl⟩
  rw [← hS] at h S00
  have h1 := ctr_in hv ctr lV (w := ((√3)/2, (-1)/2, S0*(√3/2))) (by rw [WL, hS]; simp)
  have h2 := ctr_in hv ctr lV (w := ((√3)/2, (1)/2, S0*(√3/2))) (by rw [WL, hS]; simp)
  have h3 := ctr_in hv ctr lV (w := (0, 1, S0*(√3/2))) (by rw [WL, hS]; simp)
  have h4 := ctr_in hv ctr lV (w := ((-√3)/2, (1)/2, S0*(√3/2))) (by rw [WL, hS]; simp)
  have h5 := ctr_in hv ctr lV (w := ((-√3)/2, (-1)/2, S0*(√3/2))) (by rw [WL, hS]; simp)
  have h6 := ctr_in hv ctr lV (w := (0, -1, S0*(√3/2))) (by rw [WL, hS]; simp)
  have s0 : 0 < √(3:ℝ) := by positivity
  have s1 : √(3:ℝ) ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  simp only at h1 h2 h3 h4 h5 h6
  have S1 : √3*S0 ≤ 2*S0 := mul_le_mul_of_nonneg_right s1 S00
  have a : x ≤ S0 := le_of_mul_le_mul_left (by linarith) s0
  have c : -S0 ≤ x := le_of_mul_le_mul_left (by linarith) s0
  have b : y ≤ S0 := by linarith
  have d : -S0 ≤ y := by linarith
  push_cast at h; generalize S0 = u at *
  refine sl x y θ hv ?_ ?_ ?_ ?_ t1 t2 <;> push_cast <;> linarith
theorem low (s : ℝ) (hs : s < (33+24*√2-16*√3-12*√2*√3)/3) : ¬ Fits 4 (octagon) (hex s) := fun hF => by
  have hg := fits_shift (B' := {w : ℂ | ∀ e ∈ L.R.W, e.1*w.re + e.2.1*w.im < e.2.2}) (0 : ℂ) (fun w hw e he => by
    obtain ⟨S0, hS⟩ : ∃ S0 : ℝ, S0 = (33+24*√2-16*√3-12*√2*√3)/3 := ⟨_, rfl⟩
    rw [← hS] at hs
    have s0 : 0 < √(3:ℝ) := by positivity
    have h := mul_lt_mul_of_pos_left hs s0
    simp only [hex, Set.mem_ofPred_eq, abs_le] at hw
    obtain ⟨⟨a, b⟩, ⟨c, d⟩, e, f⟩ := hw
    rw [WL, ← hS] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [add_zero] <;> linarith) hF
  rw [← kp] at hg
  refine joint_lower geo (n := 4) (D := cv) (T0 := 0) (T1 := 863554413091) (PL := PL) (done := [[0, 1, 2, 3], [0, 1, 2, 6], [0, 1, 2, 10], [0, 1, 3, 5], [0, 1, 3, 9], [0, 1, 5, 6], [0, 1, 5, 9], [0, 1, 5, 10], [0, 1, 6, 10], [0, 1, 9, 10], [0, 2, 3, 4], [0, 2, 3, 8], [0, 2, 4, 6], [0, 2, 4, 8], [0, 2, 4, 10], [0, 2, 6, 8], [0, 2, 6, 10], [0, 2, 8, 10], [0, 3, 4, 5], [0, 3, 4, 8], [0, 3, 4, 9], [0, 3, 5, 9], [0, 3, 8, 9], [0, 4, 5, 6], [0, 4, 5, 9], [0, 4, 5, 10], [0, 4, 6, 8], [0, 4, 6, 10], [0, 4, 8, 9], [0, 4, 8, 10], [0, 4, 9, 10], [0, 5, 6, 10], [0, 5, 9, 10], [0, 6, 8, 10], [0, 8, 9, 10], [1, 2, 3, 7], [1, 2, 3, 11], [1, 2, 6, 7], [1, 2, 6, 10], [1, 2, 6, 11], [1, 2, 7, 11], [1, 2, 10, 11], [1, 3, 5, 7], [1, 3, 5, 9], [1, 3, 5, 11], [1, 3, 7, 9], [1, 3, 7, 11], [1, 3, 9, 11], [1, 5, 6, 7], [1, 5, 6, 10], [1, 5, 6, 11], [1, 5, 7, 9], [1, 5, 7, 11], [1, 5, 9, 10], [1, 5, 9, 11], [1, 5, 10, 11], [1, 6, 7, 11], [1, 6, 10, 11], [1, 7, 9, 11], [1, 9, 10, 11], [2, 3, 4, 7], [2, 3, 4, 8], [2, 3, 7, 8], [2, 3, 7, 11], [2, 3, 8, 11], [2, 4, 6, 7], [2, 4, 6, 8], [2, 4, 6, 10], [2, 4, 7, 8], [2, 4, 8, 10], [2, 6, 7, 8], [2, 6, 7, 11], [2, 6, 8, 10], [2, 6, 8, 11], [2, 6, 10, 11], [2, 7, 8, 11], [2, 8, 10, 11], [3, 4, 5, 7], [3, 4, 5, 9], [3, 4, 7, 8], [3, 4, 7, 9], [3, 4, 8, 9], [3, 5, 7, 9], [3, 5, 7, 11], [3, 5, 9, 11], [3, 7, 8, 9], [3, 7, 8, 11], [3, 7, 9, 11], [3, 8, 9, 11], [4, 5, 6, 7], [4, 5, 6, 10], [4, 5, 7, 9], [4, 5, 9, 10], [4, 6, 7, 8], [4, 6, 8, 10], [4, 7, 8, 9], [4, 8, 9, 10], [5, 6, 7, 11], [5, 6, 10, 11], [5, 7, 9, 11], [5, 9, 10, 11], [6, 7, 8, 11], [6, 8, 10, 11], [7, 8, 9, 11], [8, 9, 10, 11]]) (bad := [(0,0), (0,7), (0,11), (1,1), (1,4), (1,8), (2,2), (2,5), (2,9), (3,3), (3,6), (3,10), (4,4), (4,11), (5,5), (5,8), (6,6), (6,9), (7,7), (7,10), (8,8), (9,9), (10,10), (11,11)])
    (by have := per_ok.2; simp only [cv] at this; push_cast at this ⊢; linarith) cov (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_ (fun w hw => hw) hg
  · exact List.forall_mem_cons.2 ⟨c0, List.forall_mem_cons.2 ⟨c1, List.forall_mem_cons.2 ⟨c2, List.forall_mem_cons.2 ⟨c3, List.forall_mem_cons.2 ⟨c4, List.forall_mem_cons.2 ⟨c5, List.forall_mem_cons.2 ⟨c6, List.forall_mem_cons.2 ⟨c7, List.forall_mem_cons.2 ⟨c8, List.forall_mem_cons.2 ⟨c9, List.forall_mem_cons.2 ⟨c10, List.forall_mem_cons.2 ⟨c11, List.forall_mem_cons.2 ⟨c12, List.forall_mem_cons.2 ⟨c13, List.forall_mem_cons.2 ⟨c14, List.forall_mem_cons.2 ⟨c15, List.forall_mem_cons.2 ⟨c16, List.forall_mem_cons.2 ⟨c17, List.forall_mem_cons.2 ⟨c18, List.forall_mem_cons.2 ⟨c19, List.forall_mem_cons.2 ⟨c20, List.forall_mem_cons.2 ⟨c21, List.forall_mem_cons.2 ⟨c22, List.forall_mem_cons.2 ⟨c23, List.forall_mem_cons.2 ⟨c24, List.forall_mem_cons.2 ⟨c25, List.forall_mem_cons.2 ⟨c26, List.forall_mem_cons.2 ⟨c27, List.forall_mem_cons.2 ⟨c28, List.forall_mem_cons.2 ⟨c29, List.forall_mem_cons.2 ⟨c30, List.forall_mem_cons.2 ⟨c31, List.forall_mem_cons.2 ⟨c32, List.forall_mem_cons.2 ⟨c33, List.forall_mem_cons.2 ⟨c34, List.forall_mem_cons.2 ⟨c35, List.forall_mem_cons.2 ⟨c36, List.forall_mem_cons.2 ⟨c37, List.forall_mem_cons.2 ⟨c38, List.forall_mem_cons.2 ⟨c39, List.forall_mem_cons.2 ⟨c40, List.forall_mem_cons.2 ⟨c41, List.forall_mem_cons.2 ⟨c42, List.forall_mem_cons.2 ⟨c43, List.forall_mem_cons.2 ⟨c44, List.forall_mem_cons.2 ⟨c45, List.forall_mem_cons.2 ⟨c46, List.forall_mem_cons.2 ⟨c47, List.forall_mem_cons.2 ⟨c48, List.forall_mem_cons.2 ⟨c49, List.forall_mem_cons.2 ⟨c50, List.forall_mem_cons.2 ⟨c51, List.forall_mem_cons.2 ⟨c52, List.forall_mem_cons.2 ⟨c53, List.forall_mem_cons.2 ⟨c54, List.forall_mem_cons.2 ⟨c55, List.forall_mem_cons.2 ⟨c56, List.forall_mem_cons.2 ⟨c57, List.forall_mem_cons.2 ⟨c58, List.forall_mem_cons.2 ⟨c59, List.forall_mem_cons.2 ⟨c60, List.forall_mem_cons.2 ⟨c61, List.forall_mem_cons.2 ⟨c62, List.forall_mem_cons.2 ⟨c63, List.forall_mem_cons.2 ⟨c64, List.forall_mem_cons.2 ⟨c65, List.forall_mem_cons.2 ⟨c66, List.forall_mem_cons.2 ⟨c67, List.forall_mem_cons.2 ⟨c68, List.forall_mem_cons.2 ⟨c69, List.forall_mem_cons.2 ⟨c70, List.forall_mem_cons.2 ⟨c71, List.forall_mem_cons.2 ⟨c72, List.forall_mem_cons.2 ⟨c73, List.forall_mem_cons.2 ⟨c74, List.forall_mem_cons.2 ⟨c75, List.forall_mem_cons.2 ⟨c76, List.forall_mem_cons.2 ⟨c77, List.forall_mem_cons.2 ⟨c78, List.forall_mem_cons.2 ⟨c79, List.forall_mem_cons.2 ⟨c80, List.forall_mem_cons.2 ⟨c81, List.forall_mem_cons.2 ⟨c82, List.forall_mem_cons.2 ⟨c83, List.forall_mem_cons.2 ⟨c84, List.forall_mem_cons.2 ⟨c85, List.forall_mem_cons.2 ⟨c86, List.forall_mem_cons.2 ⟨c87, List.forall_mem_cons.2 ⟨c88, List.forall_mem_cons.2 ⟨c89, List.forall_mem_cons.2 ⟨c90, List.forall_mem_cons.2 ⟨c91, List.forall_mem_cons.2 ⟨c92, List.forall_mem_cons.2 ⟨c93, List.forall_mem_cons.2 ⟨c94, List.forall_mem_cons.2 ⟨c95, List.forall_mem_cons.2 ⟨c96, List.forall_mem_cons.2 ⟨c97, List.forall_mem_cons.2 ⟨c98, List.forall_mem_cons.2 ⟨c99, List.forall_mem_cons.2 ⟨c100, List.forall_mem_cons.2 ⟨c101, List.forall_mem_cons.2 ⟨c102, List.forall_mem_cons.2 ⟨c103, List.forall_mem_cons.2 ⟨c104, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · exact List.forall_mem_cons.2 ⟨x0_0, List.forall_mem_cons.2 ⟨x0_7, List.forall_mem_cons.2 ⟨x0_11, List.forall_mem_cons.2 ⟨x1_1, List.forall_mem_cons.2 ⟨x1_4, List.forall_mem_cons.2 ⟨x1_8, List.forall_mem_cons.2 ⟨x2_2, List.forall_mem_cons.2 ⟨x2_5, List.forall_mem_cons.2 ⟨x2_9, List.forall_mem_cons.2 ⟨x3_3, List.forall_mem_cons.2 ⟨x3_6, List.forall_mem_cons.2 ⟨x3_10, List.forall_mem_cons.2 ⟨x4_4, List.forall_mem_cons.2 ⟨x4_11, List.forall_mem_cons.2 ⟨x5_5, List.forall_mem_cons.2 ⟨x5_8, List.forall_mem_cons.2 ⟨x6_6, List.forall_mem_cons.2 ⟨x6_9, List.forall_mem_cons.2 ⟨x7_7, List.forall_mem_cons.2 ⟨x7_10, List.forall_mem_cons.2 ⟨x8_8, List.forall_mem_cons.2 ⟨x9_9, List.forall_mem_cons.2 ⟨x10_10, List.forall_mem_cons.2 ⟨x11_11, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem main : IsLeast {s : ℝ | Fits 4 (octagon) (hex s)} ((33+24*√2-16*√3-12*√2*√3)/3) := least_of up low
#print axioms main
end Packing.D_octinhex4
