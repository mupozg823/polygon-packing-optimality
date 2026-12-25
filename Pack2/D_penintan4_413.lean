import Pack2.D_penintan4_0
/-! 만든 파일(py/pk.py, py/seg.py). penintan4 의 무게 증서. 손으로 고치지 않는다. -/
namespace Packing.D_penintan4
open Packing.K
set_option maxRecDepth 100000
noncomputable def b70_89 : List Ins := ins! "s7 s8 s10 s18 s4 w W0.4,O4.0,I8.0 O13.4,O4.1,O0.3 W1.1,I10.2,O4.2 W2.1,O4.3,I10.2 W2.1,I8.0,O4.4 W0.3,O18.0,I8.0 O13.4,O18.1,O0.3 W2.1,O18.2,O13.4 W2.1,O18.3,I10.2 W2.1,I8.0,O18.4 W0.1,O10.0,I8.0 O13.4,O10.1,O0.3 W2.1,O10.2,O13.4 W2.1,O10.3,O13.4 W2.1,I8.0,O10.4 W2.1,O0.3,O8.0 O13.4,O8.1,O0.3 W2.1,O8.2,O13.4 W2.1,O8.3,O13.4 W2.1,O0.3,O8.4 W2.1,O0.3,O7.0 O13.4,O7.1,O0.3 W2.1,O7.2,O13.4 W2.1,O7.3,O13.4 W2.1,O0.3,O7.4"
theorem t70_89 : segOK p (((((7,0),(0,0)),((0,0),(0,0))),(((5,0),(0,0)),((0,0),(0,0)))) : QP2.α × QP2.α) (((((6,2),(0,0)),((0,0),(0,0))),(((0,0),(1,1)),((0,0),(0,0)))) : QP2.α × QP2.α) b70_89 ⟨[], [(0,3),(13,4)], 0⟩ = true := by decide +kernel
noncomputable def b70_90 : List Ins := ins! "W0.3,O0.4,W2.1"
theorem t70_90 : segOK p (((((7,0),(0,0)),((0,0),(0,0))),(((5,0),(0,0)),((0,0),(0,0)))) : QP2.α × QP2.α) (((((6,2),(0,0)),((0,0),(0,0))),(((0,0),(1,1)),((0,0),(0,0)))) : QP2.α × QP2.α) b70_90 ⟨[], [(0,4),(13,4)], 0⟩ = true := by decide +kernel
end Packing.D_penintan4
