import Pack2.D_octinoct3_302
/-! 만든 파일(py/pk.py). octinoct3 의 무게 증서. 손으로 고치지 않는다. -/
namespace Packing.D_octinoct3
open Packing.K
set_option maxRecDepth 100000
noncomputable def arcs : List (ArcC Q2T) := [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35]
theorem chn : chain Q2T ((Q2T.z 1),(Q2T.z 0)) (((2,1),(0,0)),((0,1),(0,0))) arcs = true := by decide +kernel
theorem all : ∀ a ∈ arcs, arcOK p a = true :=
  List.forall_mem_cons.2 ⟨h0, List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, List.forall_mem_cons.2 ⟨h3, List.forall_mem_cons.2 ⟨h4, List.forall_mem_cons.2 ⟨h5, List.forall_mem_cons.2 ⟨h6, List.forall_mem_cons.2 ⟨h7, List.forall_mem_cons.2 ⟨h8, List.forall_mem_cons.2 ⟨h9, List.forall_mem_cons.2 ⟨h10, List.forall_mem_cons.2 ⟨h11, List.forall_mem_cons.2 ⟨h12, List.forall_mem_cons.2 ⟨h13, List.forall_mem_cons.2 ⟨h14, List.forall_mem_cons.2 ⟨h15, List.forall_mem_cons.2 ⟨h16, List.forall_mem_cons.2 ⟨h17, List.forall_mem_cons.2 ⟨h18, List.forall_mem_cons.2 ⟨h19, List.forall_mem_cons.2 ⟨h20, List.forall_mem_cons.2 ⟨h21, List.forall_mem_cons.2 ⟨h22, List.forall_mem_cons.2 ⟨h23, List.forall_mem_cons.2 ⟨h24, List.forall_mem_cons.2 ⟨h25, List.forall_mem_cons.2 ⟨h26, List.forall_mem_cons.2 ⟨h27, List.forall_mem_cons.2 ⟨h28, List.forall_mem_cons.2 ⟨h29, List.forall_mem_cons.2 ⟨h30, List.forall_mem_cons.2 ⟨h31, List.forall_mem_cons.2 ⟨h32, List.forall_mem_cons.2 ⟨h33, List.forall_mem_cons.2 ⟨h34, List.forall_mem_cons.2 ⟨h35, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem size : (5-2*√2 : ℝ) = Q2T.v ((5,-2),(0,0))/((1:Int):ℝ) := by
  rw [v_Q2T]; push_cast; ring
theorem size2 : (5-2*√2 : ℝ) = Q2T.v ((5,-2),(0,0))/((1:Int):ℝ) := by
  rw [v_Q2T]; push_cast; ring
theorem pos : 0 < (5-2*√2 : ℝ) := by
  rw [size]; exact div_pos (Q2T.pos_ok (x := ((5,-2),(0,0))) (by decide +kernel)) (by norm_num)
theorem main : IsLeast {s : ℝ | Fits 3 (octagon) (oct s)} (5-2*√2) :=
  least head chn all place rfl (K_oct (t := ((0,1),(0,0))) (by rw [v_Q2T]; norm_num) rfl) (K_oct (t := ((0,1),(0,0))) (by rw [v_Q2T]; norm_num) rfl) Cert.g_oct (by rw [size]; exact C_oct (p := p) (t := ((0,1),(0,0))) (by rw [v_Q2T]; norm_num) (q := 1) (S := ((5,-2),(0,0))) (by norm_num) rfl rfl) (by rw [size2]; exact C_oct (p := p2) (t := ((0,1),(0,0))) (by rw [v_Q2T]; norm_num) (q := 1) (S := ((5,-2),(0,0))) (by norm_num) rfl rfl) pos
end Packing.D_octinoct3
