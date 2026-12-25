import Pack2.D_octinhex4_0
import Pack2.D_octinhex4_1
import Pack2.D_octinhex4_2
import Pack2.D_octinhex4_3
import Pack2.D_octinhex4_4
import Pack2.D_octinhex4_5
import Pack2.D_octinhex4_6
/-! 만든 파일(joint/jemit.py). octinhex4 의 가둠 증서. 손으로 고치지 않는다. -/
namespace Packing.D_octinhex4
open Packing.J Packing.K
set_option maxRecDepth 100000
def b72_0 : List Bx := bx! "4 -1328025136676 -630584854324 -1929293805041 -1407045285689 -100021805441 677065213165 630584854324 1328025136676 -1929293805041 -1407045285689 186489199925 963576218531 -2129274678449 -1723197865833 -345233648518 345233648518 -383338391589 383338391589 1723197865833 2129274678449 -345233648518 345233648518 -383338391589 383338391589"
def l72_0 : List (List Nat) := nn! "6 16 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15"
theorem t72_0 : Cl L.R 8 4 PL (b72_0, toF (mkS PL l72_0) 0) := Cl.of env.1 rfl (F := []) (List.forall_mem_nil _) (T := tr! "C 0 3 D 1 p 0 7 1 C 0 4 D 1 p 0 0 1 C 0 5 D 1 p 0 1 1 C 0 6 D 1 p 0 2 1 C 0 7 D 1 p 0 3 1 C 0 8 D 1 p 0 5 1 C 0 9 D 1 p 0 6 1 C 0 10 D 1 p 0 7 1 C 0 14 D 1 p 0 3 1 C 0 15 D 1 p 0 4 1 C 1 0 D 1 p 1 5 1 C 1 1 D 1 p 1 6 1 C 1 5 D 1 p 1 2 1 C 1 6 D 1 p 1 3 1 C 1 7 D 1 p 1 4 1 C 1 9 D 1 p 1 5 1 C 1 10 D 1 p 1 6 1 C 1 11 D 1 p 1 7 1 C 1 12 D 1 p 1 0 1 C 1 13 D 1 p 1 1 1 C 2 4 D 1 p 2 1 1 C 2 5 D 1 p 2 2 1 C 2 6 D 1 p 2 3 1 C 2 7 D 1 p 2 4 1 C 2 8 D 1 p 2 4 1 C 2 9 D 1 p 2 5 1 C 2 10 D 1 p 2 6 1 C 2 11 D 1 p 2 7 1 C 3 0 D 1 p 3 5 1 C 3 1 D 1 p 3 6 1 C 3 6 D 1 p 3 3 1 C 3 7 D 1 p 3 4 1 C 3 11 D 1 p 3 7 1 C 3 12 D 1 p 3 0 1 C 3 13 D 1 p 3 1 1 C 3 14 D 1 p 3 2 1 C 4 0 D 1 p 4 5 1 C 4 4 D 1 p 4 1 1 C 4 5 D 1 p 4 2 1 C 4 6 D 1 p 4 3 1 C 4 7 D 1 p 4 4 1 C 4 9 D 1 p 4 5 1 C 4 10 D 1 p 4 6 1 C 4 11 D 1 p 4 7 1 C 4 12 D 1 p 4 0 1 C 4 13 D 1 p 4 1 1 C 5 3 D 1 p 5 7 1 C 5 4 D 1 p 5 0 1 C 5 5 D 1 p 5 1 1 C 5 6 D 1 p 5 3 1 C 5 7 D 1 p 5 4 1 C 5 8 D 1 p 5 4 1 C 5 9 D 1 p 5 5 1 C 5 10 D 1 p 5 7 1 C 5 11 D 1 p 5 0 1 C 5 15 D 1 p 5 3 1 D 3 o 0 1 o 0 2 o 1 3 1168785704510237190389760 2417851639229258349412352 2417851639229258349412352") (by decide +kernel)
theorem c72 : Cl L.R 8 4 PL ([2, 6, 8, 10].map (getB cv.reps), full PL 8) := t72_0
end Packing.D_octinhex4
