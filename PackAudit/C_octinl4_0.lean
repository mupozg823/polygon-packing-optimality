import PackAudit.CertData
/-! 만든 파일(leancert/py/export.py). octinl4 의 무게 증서. 손으로 고치지 않는다. -/
namespace Packing.C_octinl4
open Packing.Cert
set_option maxRecDepth 100000
def p : Prob where
  d := 2
  L := 4
  edges := octE
  verts := [((2,2),(-2,0)), ((2,2),(2,0)), ((2,0),(2,2)), ((-2,0),(2,2)), ((-2,-2),(2,0)), ((-2,-2),(-2,0)), ((-2,0),(-2,-2)), ((2,0),(-2,-2))]
  walls := ellW 4 (6,5)
  ell := true
  sites := [(((-4,-2),(2,1)), 1333000000), (((2,1),(-4,-2)), 1333000000), (((-2,-2),(-2,-2)), 1333000000)]
  need := 999990000
def poses : List Pose := [⟨(0,-1), (0,1), (2,0), (-2,-2), (4,3)⟩, ⟨(0,1), (0,1), (2,0), (-4,-3), (0,-1)⟩, ⟨(0,1), (0,1), (2,0), (4,3), (-4,-3)⟩, ⟨(0,0), (1,0), (1,0), (0,-1), (-4,-3)⟩]
theorem place : placeOK p 4 poses = true := by decide +kernel
theorem head : headOK p ((1,1),(1,0)) 8 4 = true := by decide +kernel
end Packing.C_octinl4
