import Pack2.D_penindom4_1
import Pack2.D_penindom4_2
/-! 만든 파일(py/pk.py). penindom4 의 무게 증서. 손으로 고치지 않는다. -/
namespace Packing.D_penindom4
open Packing.K
set_option maxRecDepth 100000
noncomputable def arcs : List (ArcC QP) := [a0, a1, a2, a3, a4, a5]
theorem chn : chain QP ((QP.z 1),(QP.z 0)) (((6,2),(0,0)),((0,0),(1,1))) arcs = true := by decide +kernel
theorem all : ∀ a ∈ arcs, arcOK p a = true :=
  List.forall_mem_cons.2 ⟨h0, List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, List.forall_mem_cons.2 ⟨h3, List.forall_mem_cons.2 ⟨h4, List.forall_mem_cons.2 ⟨h5, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩
theorem size : ((-1220-236*√5+(723+363*√5)*√(10-2*√5))/796 : ℝ) = QP.v ((-1220,-236),(723,363))/((796:Int):ℝ) := by
  rw [v_QP]; push_cast; ring
theorem size2 : ((-1220-236*√5+(723+363*√5)*√(10-2*√5))/796 : ℝ) = QP.v ((-1220,-236),(723,363))/((796:Int):ℝ) := by
  rw [v_QP]; push_cast; ring
theorem pos : 0 < ((-1220-236*√5+(723+363*√5)*√(10-2*√5))/796 : ℝ) := by
  rw [size]; exact div_pos (QP.pos_ok (x := ((-1220,-236),(723,363))) (by decide +kernel)) (by norm_num)
theorem main : IsLeast {s : ℝ | Fits 4 (pentagon) (dom s)} ((-1220-236*√5+(723+363*√5)*√(10-2*√5))/796) :=
  least head chn all place rfl (K_pen (a := ((0,1),(0,0))) (r := ((0,0),(1,0))) (by rw [v_QP]; norm_num) (by rw [v_QP]; norm_num) rfl) (K_pen (a := ((0,1),(0,0))) (r := ((0,0),(1,0))) (by rw [v_QP]; norm_num) (by rw [v_QP]; norm_num) rfl) Cert.g_dom (by rw [size]; exact C_dom (p := p) (q := 796) (S := ((-1220,-236),(723,363))) (by norm_num) rfl rfl) (by rw [size2]; exact C_dom (p := p2) (q := 796) (S := ((-1220,-236),(723,363))) (by norm_num) rfl rfl) pos
end Packing.D_penindom4
