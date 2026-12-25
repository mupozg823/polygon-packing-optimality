import Pack2.D_octintan5_1
import Pack2.D_octintan5_2
import Pack2.D_octintan5_3
import Pack2.D_octintan5_4
import Pack2.D_octintan5_5
import Pack2.D_octintan5_6
import Pack2.D_octintan5_7
import Pack2.D_octintan5_8
import Pack2.D_octintan5_9
import Pack2.D_octintan5_10
/-! 만든 파일(py/exp.py). octintan5 의 무게 증서. 손으로 고치지 않는다. -/
namespace Packing.D_octintan5
open Packing.Cert
set_option maxRecDepth 100000
def arcs : List ArcC := [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]
theorem chn : chain p.d ((1,0),(0,0)) ((1,1),(1,0)) arcs = true := by decide +kernel
theorem all : ∀ a ∈ arcs, arcOK p a = true :=
  List.forall_mem_cons.2 ⟨h0, List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, List.forall_mem_cons.2 ⟨h3, List.forall_mem_cons.2 ⟨h4, List.forall_mem_cons.2 ⟨h5, List.forall_mem_cons.2 ⟨h6, List.forall_mem_cons.2 ⟨h7, List.forall_mem_cons.2 ⟨h8, List.forall_mem_cons.2 ⟨h9, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem size : ((9+6*√2)/2 : ℝ) = val p.d (9,6)/((2:Int):ℝ) := by
  simp only [val, p]; push_cast; ring
theorem pos : 0 < ((9+6*√2)/2 : ℝ) := by
  rw [size]; exact div_pos (zpos_ok (d := p.d) (x := (9,6)) (by decide +kernel)) (by norm_num)
theorem main : IsLeast {s : ℝ | Fits 5 (octagon) (tan s)} ((9+6*√2)/2) :=
  least head chn all place rfl (K_oct rfl rfl) g_tan (by rw [size]; exact C_tan (p := p) (q := 2) (S := (9,6)) (by norm_num) rfl rfl) pos
end Packing.D_octintan5
