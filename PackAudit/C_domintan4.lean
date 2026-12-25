import PackAudit.C_domintan4_1
import PackAudit.C_domintan4_2
import PackAudit.C_domintan4_3
import PackAudit.C_domintan4_4
import PackAudit.C_domintan4_5
import PackAudit.C_domintan4_6
import PackAudit.C_domintan4_7
import PackAudit.C_domintan4_8
import PackAudit.C_domintan4_9
import PackAudit.C_domintan4_10
import PackAudit.C_domintan4_11
import PackAudit.C_domintan4_12
import PackAudit.C_domintan4_13
import PackAudit.C_domintan4_14
import PackAudit.C_domintan4_15
/-! 만든 파일(leancert/py/export.py). domintan4 의 무게 증서. 손으로 고치지 않는다. -/
namespace Packing.C_domintan4
open Packing.Cert
set_option maxRecDepth 100000
def arcs : List ArcC := [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38, a39, a40, a41, a42, a43, a44, a45, a46, a47, a48, a49, a50, a51, a52, a53, a54, a55, a56, a57]
theorem chn : chain p.d ((1,0),(0,0)) ((0,0),(1,0)) arcs = true := by decide +kernel
theorem all : ∀ a ∈ arcs, arcOK p a = true :=
  List.forall_mem_cons.2 ⟨h0, List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, List.forall_mem_cons.2 ⟨h3, List.forall_mem_cons.2 ⟨h4, List.forall_mem_cons.2 ⟨h5, List.forall_mem_cons.2 ⟨h6, List.forall_mem_cons.2 ⟨h7, List.forall_mem_cons.2 ⟨h8, List.forall_mem_cons.2 ⟨h9, List.forall_mem_cons.2 ⟨h10, List.forall_mem_cons.2 ⟨h11, List.forall_mem_cons.2 ⟨h12, List.forall_mem_cons.2 ⟨h13, List.forall_mem_cons.2 ⟨h14, List.forall_mem_cons.2 ⟨h15, List.forall_mem_cons.2 ⟨h16, List.forall_mem_cons.2 ⟨h17, List.forall_mem_cons.2 ⟨h18, List.forall_mem_cons.2 ⟨h19, List.forall_mem_cons.2 ⟨h20, List.forall_mem_cons.2 ⟨h21, List.forall_mem_cons.2 ⟨h22, List.forall_mem_cons.2 ⟨h23, List.forall_mem_cons.2 ⟨h24, List.forall_mem_cons.2 ⟨h25, List.forall_mem_cons.2 ⟨h26, List.forall_mem_cons.2 ⟨h27, List.forall_mem_cons.2 ⟨h28, List.forall_mem_cons.2 ⟨h29, List.forall_mem_cons.2 ⟨h30, List.forall_mem_cons.2 ⟨h31, List.forall_mem_cons.2 ⟨h32, List.forall_mem_cons.2 ⟨h33, List.forall_mem_cons.2 ⟨h34, List.forall_mem_cons.2 ⟨h35, List.forall_mem_cons.2 ⟨h36, List.forall_mem_cons.2 ⟨h37, List.forall_mem_cons.2 ⟨h38, List.forall_mem_cons.2 ⟨h39, List.forall_mem_cons.2 ⟨h40, List.forall_mem_cons.2 ⟨h41, List.forall_mem_cons.2 ⟨h42, List.forall_mem_cons.2 ⟨h43, List.forall_mem_cons.2 ⟨h44, List.forall_mem_cons.2 ⟨h45, List.forall_mem_cons.2 ⟨h46, List.forall_mem_cons.2 ⟨h47, List.forall_mem_cons.2 ⟨h48, List.forall_mem_cons.2 ⟨h49, List.forall_mem_cons.2 ⟨h50, List.forall_mem_cons.2 ⟨h51, List.forall_mem_cons.2 ⟨h52, List.forall_mem_cons.2 ⟨h53, List.forall_mem_cons.2 ⟨h54, List.forall_mem_cons.2 ⟨h55, List.forall_mem_cons.2 ⟨h56, List.forall_mem_cons.2 ⟨h57, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem size : (2+2*√2 : ℝ) = val p.d (2,2)/((1:Int):ℝ) := by
  simp only [val, p]; push_cast; ring
theorem main : Domintan4 :=
  least head chn all place rfl (K_dom rfl) g_tan (by rw [size]; exact C_tan (p := p) (q := 1) (S := (2,2)) (by norm_num) rfl rfl) (by positivity)
end Packing.C_domintan4
