import PackAudit.C_octinl5_1
import PackAudit.C_octinl5_2
import PackAudit.C_octinl5_3
import PackAudit.C_octinl5_4
import PackAudit.C_octinl5_5
import PackAudit.C_octinl5_6
import PackAudit.C_octinl5_7
/-! 만든 파일(leancert/py/export.py). octinl5 의 무게 증서. 손으로 고치지 않는다. -/
namespace Packing.C_octinl5
open Packing.Cert
set_option maxRecDepth 100000
def arcs : List ArcC := [a0, a1, a2, a3, a4, a5, a6]
theorem chn : chain p.d ((1,0),(0,0)) ((1,1),(1,0)) arcs = true := by decide +kernel
theorem all : ∀ a ∈ arcs, arcOK p a = true :=
  List.forall_mem_cons.2 ⟨h0, List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, List.forall_mem_cons.2 ⟨h3, List.forall_mem_cons.2 ⟨h4, List.forall_mem_cons.2 ⟨h5, List.forall_mem_cons.2 ⟨h6, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩
theorem size : ((5+4*√2)/3 : ℝ) = val p.d (5,4)/((3:Int):ℝ) := by
  simp only [val, p]; push_cast; ring
theorem main : Octinl5 :=
  least head chn all place rfl (K_oct rfl rfl) g_ell (by rw [size]; exact C_ell (p := p) (q := 3) (S := (5,4)) (by norm_num) rfl rfl) (by positivity)
end Packing.C_octinl5
