import Pack2.D_hexinhex5_1
import Pack2.D_hexinhex5_2
import Pack2.D_hexinhex5_3
import Pack2.D_hexinhex5_4
import Pack2.D_hexinhex5_5
import Pack2.D_hexinhex5_6
import Pack2.D_hexinhex5_7
import Pack2.D_hexinhex5_8
import Pack2.D_hexinhex5_9
import Pack2.D_hexinhex5_10
import Pack2.D_hexinhex5_11
import Pack2.D_hexinhex5_12
import Pack2.D_hexinhex5_13
import Pack2.D_hexinhex5_14
import Pack2.D_hexinhex5_15
import Pack2.D_hexinhex5_16
import Pack2.D_hexinhex5_17
import Pack2.D_hexinhex5_18
import Pack2.D_hexinhex5_19
import Pack2.D_hexinhex5_20
import Pack2.D_hexinhex5_21
import Pack2.D_hexinhex5_22
import Pack2.D_hexinhex5_23
import Pack2.D_hexinhex5_24
import Pack2.D_hexinhex5_25
import Pack2.D_hexinhex5_26
/-! 만든 파일(py/exp.py). hexinhex5 의 무게 증서. 손으로 고치지 않는다. -/
namespace Packing.D_hexinhex5
open Packing.Cert
set_option maxRecDepth 100000
def arcs : List ArcC := [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25]
theorem chn : chain p.d ((1,0),(0,0)) ((0,1),(1,0)) arcs = true := by decide +kernel
theorem all : ∀ a ∈ arcs, arcOK p a = true :=
  List.forall_mem_cons.2 ⟨h0, List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, List.forall_mem_cons.2 ⟨h3, List.forall_mem_cons.2 ⟨h4, List.forall_mem_cons.2 ⟨h5, List.forall_mem_cons.2 ⟨h6, List.forall_mem_cons.2 ⟨h7, List.forall_mem_cons.2 ⟨h8, List.forall_mem_cons.2 ⟨h9, List.forall_mem_cons.2 ⟨h10, List.forall_mem_cons.2 ⟨h11, List.forall_mem_cons.2 ⟨h12, List.forall_mem_cons.2 ⟨h13, List.forall_mem_cons.2 ⟨h14, List.forall_mem_cons.2 ⟨h15, List.forall_mem_cons.2 ⟨h16, List.forall_mem_cons.2 ⟨h17, List.forall_mem_cons.2 ⟨h18, List.forall_mem_cons.2 ⟨h19, List.forall_mem_cons.2 ⟨h20, List.forall_mem_cons.2 ⟨h21, List.forall_mem_cons.2 ⟨h22, List.forall_mem_cons.2 ⟨h23, List.forall_mem_cons.2 ⟨h24, List.forall_mem_cons.2 ⟨h25, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem size : (8/3 : ℝ) = val p.d (8,0)/((3:Int):ℝ) := by
  simp only [val, p]; push_cast; ring
theorem pos : 0 < (8/3 : ℝ) := by
  rw [size]; exact div_pos (zpos_ok (d := p.d) (x := (8,0)) (by decide +kernel)) (by norm_num)
theorem main : IsLeast {s : ℝ | Fits 5 (hexagon) (hex s)} (8/3) :=
  least head chn all place rfl (K_hex rfl rfl) g_hex (by rw [size]; exact C_hex (p := p) (q := 3) (S := (8,0)) (by norm_num) rfl rfl rfl) pos
end Packing.D_hexinhex5
