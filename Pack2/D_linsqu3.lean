import Pack2.D_linsqu3_1
import Pack2.D_linsqu3_2
import Pack2.D_linsqu3_3
import Pack2.D_linsqu3_4
import Pack2.D_linsqu3_5
import Pack2.D_linsqu3_6
import Pack2.D_linsqu3_7
import Pack2.D_linsqu3_8
import Pack2.D_linsqu3_9
import Pack2.D_linsqu3_10
import Pack2.D_linsqu3_11
import Pack2.D_linsqu3_12
import Pack2.D_linsqu3_13
import Pack2.D_linsqu3_14
import Pack2.D_linsqu3_15
import Pack2.D_linsqu3_16
import Pack2.D_linsqu3_17
import Pack2.D_linsqu3_18
import Pack2.D_linsqu3_19
import Pack2.D_linsqu3_20
import Pack2.D_linsqu3_21
import Pack2.D_linsqu3_22
import Pack2.D_linsqu3_23
/-! 만든 파일(py/genl.py). linsqu3 의 무게 증서(L 조각). 손으로 고치지 않는다. -/
namespace Packing.D_linsqu3
open Packing.K
set_option maxRecDepth 100000
noncomputable def arcs : List (ArcC Q2) := [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38, a39, a40, a41, a42, a43, a44, a45, a46, a47, a48, a49, a50, a51, a52, a53, a54, a55, a56, a57, a58, a59, a60, a61, a62, a63, a64, a65, a66, a67, a68, a69, a70, a71, a72, a73, a74, a75, a76, a77, a78, a79, a80, a81, a82, a83, a84, a85, a86, a87, a88, a89, a90, a91, a92, a93, a94, a95, a96, a97, a98]
theorem chn : chain Q2 ((Q2.z 1),(Q2.z 0)) (Q2.z (-1), Q2.z 0) arcs = true := by decide +kernel
theorem all : ∀ a ∈ arcs, arcL p a = true :=
  List.forall_mem_cons.2 ⟨h0, List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, List.forall_mem_cons.2 ⟨h3, List.forall_mem_cons.2 ⟨h4, List.forall_mem_cons.2 ⟨h5, List.forall_mem_cons.2 ⟨h6, List.forall_mem_cons.2 ⟨h7, List.forall_mem_cons.2 ⟨h8, List.forall_mem_cons.2 ⟨h9, List.forall_mem_cons.2 ⟨h10, List.forall_mem_cons.2 ⟨h11, List.forall_mem_cons.2 ⟨h12, List.forall_mem_cons.2 ⟨h13, List.forall_mem_cons.2 ⟨h14, List.forall_mem_cons.2 ⟨h15, List.forall_mem_cons.2 ⟨h16, List.forall_mem_cons.2 ⟨h17, List.forall_mem_cons.2 ⟨h18, List.forall_mem_cons.2 ⟨h19, List.forall_mem_cons.2 ⟨h20, List.forall_mem_cons.2 ⟨h21, List.forall_mem_cons.2 ⟨h22, List.forall_mem_cons.2 ⟨h23, List.forall_mem_cons.2 ⟨h24, List.forall_mem_cons.2 ⟨h25, List.forall_mem_cons.2 ⟨h26, List.forall_mem_cons.2 ⟨h27, List.forall_mem_cons.2 ⟨h28, List.forall_mem_cons.2 ⟨h29, List.forall_mem_cons.2 ⟨h30, List.forall_mem_cons.2 ⟨h31, List.forall_mem_cons.2 ⟨h32, List.forall_mem_cons.2 ⟨h33, List.forall_mem_cons.2 ⟨h34, List.forall_mem_cons.2 ⟨h35, List.forall_mem_cons.2 ⟨h36, List.forall_mem_cons.2 ⟨h37, List.forall_mem_cons.2 ⟨h38, List.forall_mem_cons.2 ⟨h39, List.forall_mem_cons.2 ⟨h40, List.forall_mem_cons.2 ⟨h41, List.forall_mem_cons.2 ⟨h42, List.forall_mem_cons.2 ⟨h43, List.forall_mem_cons.2 ⟨h44, List.forall_mem_cons.2 ⟨h45, List.forall_mem_cons.2 ⟨h46, List.forall_mem_cons.2 ⟨h47, List.forall_mem_cons.2 ⟨h48, List.forall_mem_cons.2 ⟨h49, List.forall_mem_cons.2 ⟨h50, List.forall_mem_cons.2 ⟨h51, List.forall_mem_cons.2 ⟨h52, List.forall_mem_cons.2 ⟨h53, List.forall_mem_cons.2 ⟨h54, List.forall_mem_cons.2 ⟨h55, List.forall_mem_cons.2 ⟨h56, List.forall_mem_cons.2 ⟨h57, List.forall_mem_cons.2 ⟨h58, List.forall_mem_cons.2 ⟨h59, List.forall_mem_cons.2 ⟨h60, List.forall_mem_cons.2 ⟨h61, List.forall_mem_cons.2 ⟨h62, List.forall_mem_cons.2 ⟨h63, List.forall_mem_cons.2 ⟨h64, List.forall_mem_cons.2 ⟨h65, List.forall_mem_cons.2 ⟨h66, List.forall_mem_cons.2 ⟨h67, List.forall_mem_cons.2 ⟨h68, List.forall_mem_cons.2 ⟨h69, List.forall_mem_cons.2 ⟨h70, List.forall_mem_cons.2 ⟨h71, List.forall_mem_cons.2 ⟨h72, List.forall_mem_cons.2 ⟨h73, List.forall_mem_cons.2 ⟨h74, List.forall_mem_cons.2 ⟨h75, List.forall_mem_cons.2 ⟨h76, List.forall_mem_cons.2 ⟨h77, List.forall_mem_cons.2 ⟨h78, List.forall_mem_cons.2 ⟨h79, List.forall_mem_cons.2 ⟨h80, List.forall_mem_cons.2 ⟨h81, List.forall_mem_cons.2 ⟨h82, List.forall_mem_cons.2 ⟨h83, List.forall_mem_cons.2 ⟨h84, List.forall_mem_cons.2 ⟨h85, List.forall_mem_cons.2 ⟨h86, List.forall_mem_cons.2 ⟨h87, List.forall_mem_cons.2 ⟨h88, List.forall_mem_cons.2 ⟨h89, List.forall_mem_cons.2 ⟨h90, List.forall_mem_cons.2 ⟨h91, List.forall_mem_cons.2 ⟨h92, List.forall_mem_cons.2 ⟨h93, List.forall_mem_cons.2 ⟨h94, List.forall_mem_cons.2 ⟨h95, List.forall_mem_cons.2 ⟨h96, List.forall_mem_cons.2 ⟨h97, List.forall_mem_cons.2 ⟨h98, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem size : ((3+3*√2)/2 : ℝ) = Q2.v (3,3)/((2:Int):ℝ) := by
  rw [v_Q2]; push_cast; ring
theorem pos : 0 < ((3+3*√2)/2 : ℝ) := by
  rw [size]; exact div_pos (Q2.pos_ok (x := (3,3)) (by decide +kernel)) (by norm_num)
theorem cont : squ ((3+3*√2)/2) = Cset p := by rw [size]; exact C_squ (p := p) (q := 2) (S := (3,3)) (by norm_num) rfl rfl
theorem main : IsLeast {s : ℝ | Fits 3 (ell 1) (squ s)} ((3+3*√2)/2) :=
  leastL head chn all (t := (0,1)) (by rw [v_Q2]; norm_num) rfl Cert.g_squ cont pos (upE place rfl (t := (0,1)) (by rw [v_Q2]; norm_num) rfl cont)
end Packing.D_linsqu3
