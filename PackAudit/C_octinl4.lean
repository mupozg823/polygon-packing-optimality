import PackAudit.C_octinl4_1
/-! 만든 파일(leancert/py/export.py). octinl4 의 무게 증서. 손으로 고치지 않는다. -/
namespace Packing.C_octinl4
open Packing.Cert
set_option maxRecDepth 100000
def arcs : List ArcC := [a0]
theorem chn : chain p.d ((1,0),(0,0)) ((1,1),(1,0)) arcs = true := by decide +kernel
theorem all : ∀ a ∈ arcs, arcOK p a = true :=
  List.forall_mem_cons.2 ⟨h0, List.forall_mem_nil _⟩
theorem size : ((6+5*√2)/4 : ℝ) = val p.d (6,5)/((4:Int):ℝ) := by
  simp only [val, p]; push_cast; ring
theorem main : Oct4Claim :=
  least head chn all place rfl (K_oct rfl rfl) g_ell (by rw [size]; exact C_ell (p := p) (q := 4) (S := (6,5)) (by norm_num) rfl rfl) (by positivity)
end Packing.C_octinl4
