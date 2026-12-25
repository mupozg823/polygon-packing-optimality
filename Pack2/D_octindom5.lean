import Pack2.Shapes2
/-! 만든 파일(py/exp.py). octindom5 의 무게 증서. 손으로 고치지 않는다. -/
namespace Packing.D_octindom5
open Packing.Cert
set_option maxRecDepth 100000
def p : Prob where
  d := 2
  L := 12
  edges := octE
  verts := [((6,6),(-6,0)), ((6,6),(6,0)), ((6,0),(6,6)), ((-6,0),(6,6)), ((-6,-6),(6,0)), ((-6,-6),(-6,0)), ((-6,0),(-6,-6)), ((6,0),(-6,-6))]
  walls := domW 6 (13,9)
  ell := false
  sites := [(((41,27),(13,9)), 1249750000), (((11,9),(13,9)), 1249750000), (((31,21),(13,9)), 1249750000), (((21,15),(13,9)), 1249750000)]
  need := 999990000
def poses : List Pose := [⟨(-2,0), (0,0), (2,0), (13,9), (3,3)⟩, ⟨(0,-1), (0,1), (2,0), (8,6), (10,6)⟩, ⟨(0,1), (0,1), (2,0), (3,3), (3,3)⟩, ⟨(0,0), (2,0), (2,0), (23,15), (3,3)⟩, ⟨(0,0), (-2,0), (2,0), (18,12), (10,6)⟩]
theorem place : placeOK p 6 poses = true := by decide +kernel
theorem head : headOK p ((1,1),(1,0)) 8 5 = true := by decide +kernel
def a0 : ArcC := arc! "1,0,0,0,1,1,1,0 s2 w s1 w W0.4,W1.6,O1.0 W0.4,W1.6,O1.1 s3 w W1.6,O3.0,O1.2 W1.6,O3.1,O1.2 W1.6,O2.0,O3.2 W1.6,O2.0,O3.3 O2.0,O1.2,O3.4 O2.0,O1.2,O3.5 W0.0,O3.6,O1.2 W1.6,O3.7,O1.2 s3 w W1.6,O3.0,O1.3 W1.6,O3.1,O1.3 W1.6,O2.0,O3.2 W1.6,O2.0,O3.3 W1.1,O2.0,O3.4 O2.0,O1.3,O3.5 O2.0,O1.3,O3.6 O2.0,O1.3,O3.7 s3 w W1.7,O3.0,O1.4 W1.6,O3.1,O1.4 W1.6,O2.0,O3.2 W1.6,O2.0,O3.3 W1.7,O2.0,O3.4 W3.2,O3.5,O2.0 W3.2,O1.4,O3.6 W3.2,O1.4,O3.7 s3 w W3.2,O1.5,O3.0 W0.0,O1.5,O3.1 O2.0,O3.2,O1.5 O2.0,O3.3,O1.5 W1.1,O2.0,O3.4 W3.2,O3.5,O2.0 W3.2,O1.5,O3.6 W3.2,O1.5,O3.7 W0.4,O1.6,W3.2 W0.4,O1.7,W3.2 s1 w W0.4,W1.6,O1.0 W0.4,W1.6,O1.1 s3 w W1.6,O3.0,O1.2 W1.6,O3.1,O1.2 W1.6,O2.1,O3.2 W1.6,O2.1,O3.3 W1.6,O2.1,O3.4 W0.0,O3.5,O2.1 W0.0,O3.6,O1.2 W1.6,O3.7,O1.2 s3 w W1.6,O3.0,O1.3 W1.6,O3.1,O1.3 W1.6,O2.1,O3.2 W1.6,O2.1,O3.3 W1.6,O2.1,O3.4 W0.0,O3.5,O2.1 O2.1,O1.3,O3.6 O2.1,O1.3,O3.7 s3 w W1.1,O3.0,O1.4 W1.6,O3.1,O1.4 W1.6,O2.1,O3.2 W1.6,O2.1,O3.3 W1.6,O2.1,O3.4 W0.0,O3.5,O2.1 O2.1,O1.4,O3.6 O2.1,O1.4,O3.7 W0.0,O1.5,O2.1 W0.4,O1.6,W3.2 W0.4,O1.7,W3.2 s0 w W1.6,O0.0,O2.2 W1.6,O0.1,O2.2 W1.6,W2.0,O0.2 W1.6,W2.0,O0.3 W2.0,O2.2,O0.4 W2.0,O2.2,O0.5 W0.0,O0.6,O2.2 W1.6,O0.7,O2.2 s0 w W1.6,O0.0,O2.3 W1.6,O0.1,O2.3 W1.6,W2.0,O0.2 W1.6,W2.0,O0.3 W2.0,W3.2,O0.4 W2.0,W3.2,O0.5 W3.2,O2.3,O0.6 W1.7,O0.7,O2.3 s0 w W1.7,O0.0,O2.4 W1.6,O0.1,O2.4 W1.6,W2.0,O0.2 W1.6,W2.0,O0.3 W2.0,W3.2,O0.4 W2.0,W3.2,O0.5 W3.2,O2.4,O0.6 W3.2,O2.4,O0.7 s0 w W3.2,O2.5,O0.0 W0.0,O2.5,O0.1 W2.0,O0.2,O2.5 W2.0,O0.3,O2.5 W2.0,W3.2,O0.4 W2.0,W3.2,O0.5 W3.2,O2.5,O0.6 W3.2,O2.5,O0.7 s1 w W0.4,W1.6,O1.0 W0.4,W1.6,O1.1 W0.0,O2.6,O1.2 s3 w O2.6,O3.0,O1.3 O2.6,O3.1,O1.3 W0.0,O2.6,O3.2 W3.2,O3.3,O2.6 W3.2,O3.4,O2.6 W3.2,O3.5,O2.6 W3.2,O1.3,O3.6 O2.6,O3.7,O1.3 s3 w O2.6,O3.0,O1.4 O2.6,O3.1,O1.4 W0.0,O2.6,O3.2 W3.2,O3.3,O2.6 W3.2,O3.4,O2.6 W3.2,O3.5,O2.6 W3.2,O1.4,O3.6 W3.2,O1.4,O3.7 s3 w W3.2,O1.5,O3.0 W0.0,O1.5,O3.1 W0.0,O2.6,O3.2 W3.2,O3.3,O2.6 W3.2,O3.4,O2.6 W3.2,O3.5,O2.6 W3.2,O1.5,O3.6 W3.2,O1.5,O3.7 W0.4,O1.6,W3.2 W0.4,O1.7,W3.2 s1 w W0.4,W1.6,O1.0 W0.4,W1.6,O1.1 s3 w W1.6,O3.0,O1.2 W1.6,O3.1,O1.2 W1.6,O2.7,O3.2 O2.7,O1.2,O3.3 O2.7,O1.2,O3.4 O2.7,O1.2,O3.5 W0.0,O3.6,O1.2 W1.6,O3.7,O1.2 s3 w W1.6,O3.0,O1.3 W1.6,O3.1,O1.3 W1.6,O2.7,O3.2 W1.7,O2.7,O3.3 W3.2,O3.4,O2.7 W3.2,O3.5,O2.7 W3.2,O1.3,O3.6 W1.7,O3.7,O1.3 s3 w W1.1,O3.0,O1.4 O2.7,O3.1,O1.4 O2.7,O3.2,O1.4 O2.7,O3.3,O1.4 W3.2,O3.4,O2.7 W3.2,O3.5,O2.7 W3.2,O1.4,O3.6 W3.2,O1.4,O3.7 s3 w W3.2,O1.5,O3.0 O2.7,O3.1,O1.5 O2.7,O3.2,O1.5 O2.7,O3.3,O1.5 W3.2,O3.4,O2.7 W3.2,O3.5,O2.7 W3.2,O1.5,O3.6 W3.2,O1.5,O3.7 W0.4,O1.6,W3.2 W0.4,O1.7,W3.2"
theorem h0 : arcOK p a0 = true := by decide +kernel
def arcs : List ArcC := [a0]
theorem chn : chain p.d ((1,0),(0,0)) ((1,1),(1,0)) arcs = true := by decide +kernel
theorem all : ∀ a ∈ arcs, arcOK p a = true :=
  List.forall_mem_cons.2 ⟨h0, List.forall_mem_nil _⟩
theorem size : ((13+9*√2)/6 : ℝ) = val p.d (13,9)/((6:Int):ℝ) := by
  simp only [val, p]; push_cast; ring
theorem pos : 0 < ((13+9*√2)/6 : ℝ) := by
  rw [size]; exact div_pos (zpos_ok (d := p.d) (x := (13,9)) (by decide +kernel)) (by norm_num)
theorem main : IsLeast {s : ℝ | Fits 5 (octagon) (dom s)} ((13+9*√2)/6) :=
  least head chn all place rfl (K_oct rfl rfl) g_dom (by rw [size]; exact C_dom (p := p) (q := 6) (S := (13,9)) (by norm_num) rfl rfl) pos
end Packing.D_octindom5
