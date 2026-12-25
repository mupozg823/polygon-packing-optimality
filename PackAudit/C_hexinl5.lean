import PackAudit.C_hexinl5_1
import PackAudit.C_hexinl5_2
import PackAudit.C_hexinl5_3
import PackAudit.C_hexinl5_4
import PackAudit.C_hexinl5_5
import PackAudit.C_hexinl5_6
import PackAudit.C_hexinl5_7
import PackAudit.C_hexinl5_8
import PackAudit.C_hexinl5_9
import PackAudit.C_hexinl5_10
import PackAudit.C_hexinl5_11
import PackAudit.C_hexinl5_12
import PackAudit.C_hexinl5_13
import PackAudit.C_hexinl5_14
import PackAudit.C_hexinl5_15
import PackAudit.C_hexinl5_16
import PackAudit.C_hexinl5_17
import PackAudit.C_hexinl5_18
import PackAudit.C_hexinl5_19
/-! 만든 파일(leancert/py/export.py). hexinl5 의 무게 증서. 손으로 고치지 않는다. -/
namespace Packing.C_hexinl5
open Packing.Cert
set_option maxRecDepth 100000
def arcs : List ArcC := [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18]
theorem chn : chain p.d ((1,0),(0,0)) ((0,1),(1,0)) arcs = true := by decide +kernel
theorem all : ∀ a ∈ arcs, arcOK p a = true :=
  List.forall_mem_cons.2 ⟨h0, List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, List.forall_mem_cons.2 ⟨h3, List.forall_mem_cons.2 ⟨h4, List.forall_mem_cons.2 ⟨h5, List.forall_mem_cons.2 ⟨h6, List.forall_mem_cons.2 ⟨h7, List.forall_mem_cons.2 ⟨h8, List.forall_mem_cons.2 ⟨h9, List.forall_mem_cons.2 ⟨h10, List.forall_mem_cons.2 ⟨h11, List.forall_mem_cons.2 ⟨h12, List.forall_mem_cons.2 ⟨h13, List.forall_mem_cons.2 ⟨h14, List.forall_mem_cons.2 ⟨h15, List.forall_mem_cons.2 ⟨h16, List.forall_mem_cons.2 ⟨h17, List.forall_mem_cons.2 ⟨h18, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem size : (3*√3/2 : ℝ) = val p.d (0,3)/((2:Int):ℝ) := by
  simp only [val, p]; push_cast; ring
theorem main : Hexinl5 :=
  least head chn all place rfl (K_hex rfl rfl) g_ell (by rw [size]; exact C_ell (p := p) (q := 2) (S := (0,3)) (by norm_num) rfl rfl) (by positivity)
end Packing.C_hexinl5
