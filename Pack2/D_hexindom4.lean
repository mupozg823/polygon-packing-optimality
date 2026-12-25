import Pack2.Shapes2
/-! 만든 파일(py/exp.py). hexindom4 의 무게 증서. 손으로 고치지 않는다. -/
namespace Packing.D_hexindom4
open Packing.Cert
set_option maxRecDepth 100000
def p : Prob where
  d := 3
  L := 6
  edges := hexE
  verts := [((6,0),(0,0)), ((3,0),(0,3)), ((-3,0),(0,3)), ((-6,0),(0,0)), ((-3,0),(0,-3)), ((3,0),(0,-3))]
  walls := domW 1 (22,-11)
  ell := false
  sites := [(((216,-110),(66,-33)), 1333000001), (((48,-22),(66,-33)), 1333000001), (((132,-66),(66,-33)), 1333000001)]
  need := 999990000
def poses : List Pose := [⟨(-2,0), (0,0), (2,0), (174,-88), (132,-69)⟩, ⟨(2,0), (0,0), (2,0), (6,0), (132,-69)⟩, ⟨(-1,0), (0,-1), (2,0), (90,-44), (0,3)⟩, ⟨(-2,0), (0,0), (2,0), (258,-132), (0,3)⟩]
theorem place : placeOK p 6 poses = true := by decide +kernel
theorem head : headOK p ((0,1),(1,0)) 6 4 = true := by decide +kernel
def a0 : ArcC := arc! "1,0,0,0,2,1,1,0 s2 w s0 w W1.4,W2.0,O0.0 W0.0,O0.1,O2.0 W1.4,O0.2,O2.0 W1.4,O0.3,O2.0 W1.4,W2.0,O0.4 W2.0,O2.0,O0.5 s1 w W0.0,O2.1,O1.0 W0.3,O1.1,W3.1 W0.3,O2.1,O1.2 W0.3,O1.3,W3.1 W3.1,O1.4,O2.1 W3.1,O1.5,O2.1 s1 w W1.4,O2.2,O1.0 W0.3,O1.1,W3.1 W0.3,W1.4,O1.2 W0.3,O1.3,W3.1 W1.4,O2.2,O1.4 W1.5,O2.2,O1.5 s1 w W1.4,O2.3,O1.0 W0.3,O1.1,W3.1 W0.3,W1.4,O1.2 W0.3,O1.3,W3.1 W1.5,O2.3,O1.4 W3.1,O1.5,O2.3 s0 w W1.4,W2.0,O0.0 W3.1,O2.4,O0.1 W1.4,O0.2,O2.4 W1.5,O0.3,O2.4 W1.4,W2.0,O0.4 W2.0,W3.1,O0.5 s0 w W1.4,W2.0,O0.0 W3.1,O2.5,O0.1 W1.5,O0.2,O2.5 W3.1,O2.5,O0.3 W1.4,W2.0,O0.4 W2.0,W3.1,O0.5"
theorem h0 : arcOK p a0 = true := by decide +kernel
def a1 : ArcC := arc! "2,1,1,0,0,1,1,0 s2 w s0 w W1.4,W2.5,O0.0 W1.5,O0.1,O2.0 W1.4,O0.2,O2.0 W1.4,O0.3,O2.0 W2.5,W3.1,O0.4 W2.5,W3.1,O0.5 s1 w W0.0,O2.1,O1.0 W0.2,O1.1,W3.1 W0.2,W1.4,O1.2 W0.2,W1.4,O1.3 W3.1,O1.4,O2.1 W3.1,O1.5,O2.1 s1 w W1.4,O2.2,O1.0 W0.2,O1.1,O2.2 W0.2,W1.4,O1.2 W0.2,W1.4,O1.3 W1.4,O2.2,O1.4 W0.0,O1.5,O2.2 s1 w W1.4,O2.3,O1.0 W0.2,O1.1,W3.1 W0.2,W1.4,O1.2 W0.2,W1.4,O1.3 W1.5,O2.3,O1.4 W3.1,O1.5,O2.3 s0 w W1.4,W2.5,O0.0 W3.1,O2.4,O0.1 W1.4,O0.2,O2.4 W1.5,O0.3,O2.4 W2.5,W3.1,O0.4 W2.5,W3.1,O0.5 s0 w W2.5,O0.0,O2.5 W3.1,O2.5,O0.1 W0.0,O2.5,O0.2 W3.1,O2.5,O0.3 W2.5,W3.1,O0.4 W2.5,W3.1,O0.5"
theorem h1 : arcOK p a1 = true := by decide +kernel
def arcs : List ArcC := [a0, a1]
theorem chn : chain p.d ((1,0),(0,0)) ((0,1),(1,0)) arcs = true := by decide +kernel
theorem all : ∀ a ∈ arcs, arcOK p a = true :=
  List.forall_mem_cons.2 ⟨h0, List.forall_mem_cons.2 ⟨h1, List.forall_mem_nil _⟩⟩
theorem size : (22-11*√3 : ℝ) = val p.d (22,-11)/((1:Int):ℝ) := by
  simp only [val, p]; push_cast; ring
theorem pos : 0 < (22-11*√3 : ℝ) := by
  rw [size]; exact div_pos (zpos_ok (d := p.d) (x := (22,-11)) (by decide +kernel)) (by norm_num)
theorem main : IsLeast {s : ℝ | Fits 4 (hexagon) (dom s)} (22-11*√3) :=
  least head chn all place rfl (K_hex rfl rfl) g_dom (by rw [size]; exact C_dom (p := p) (q := 1) (S := (22,-11)) (by norm_num) rfl rfl) pos
end Packing.D_hexindom4
