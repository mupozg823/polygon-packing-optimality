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
def b82_0 : List Bx := bx! "4 1294246090946 1797444060138 -1242400462832 -551933165796 -4398046575 582514189759 -1797444060138 -1294246090946 -1242400462832 -551933165796 281040223330 867952459664 1294246090946 1797444060138 551933165796 1242400462832 281040223330 867952459664 -332533281746 332533281746 -1866211763411 -1596291410583 -303265573017 303265573017"
def l82_0 : List (List Nat) := nn! "6 16 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15"
theorem t82_0 : Cl L.R 8 4 PL (b82_0, toF (mkS PL l82_0) 0) := Cl.of env.1 rfl (F := []) (List.forall_mem_nil _) (T := tr! "C 0 0 D 1 p 0 4 1 C 0 1 D 1 p 0 5 1 C 0 2 D 1 p 0 6 1 C 0 7 D 1 p 0 3 1 C 0 11 D 1 p 0 0 1 C 0 12 D 1 p 0 1 1 C 0 13 D 1 p 0 2 1 C 0 14 D 1 p 0 3 1 C 1 0 D 1 p 1 4 1 C 1 1 D 1 p 1 5 1 C 1 4 D 1 p 1 0 1 C 1 5 D 1 p 1 1 1 C 1 6 D 1 p 1 2 1 C 1 7 D 1 p 1 3 1 C 1 8 D 1 p 1 5 1 C 1 9 D 1 p 1 6 1 C 1 10 D 1 p 1 7 1 C 1 11 D 1 p 1 0 1 C 1 12 D 1 p 1 1 1 C 1 13 D 1 p 1 2 1 C 2 0 D 1 p 2 5 1 C 2 1 D 1 p 2 6 1 C 2 2 D 1 p 2 7 1 C 2 3 D 1 p 2 0 1 C 2 4 D 1 p 2 1 1 C 2 7 D 1 p 2 4 1 C 2 8 D 1 p 2 4 1 C 2 11 D 1 p 2 7 1 C 2 12 D 1 p 2 0 1 C 2 13 D 1 p 2 1 1 C 2 14 D 1 p 2 2 1 C 2 15 D 1 p 2 3 1 C 3 3 D 1 p 3 7 1 C 3 4 D 1 p 3 0 1 C 3 5 D 1 p 3 1 1 C 3 6 D 1 p 3 3 1 C 3 7 D 1 p 3 4 1 C 3 8 D 1 p 3 4 1 C 3 9 D 1 p 3 5 1 C 3 10 D 1 p 3 7 1 C 3 11 D 1 p 3 0 1 C 3 15 D 1 p 3 3 1 C 4 1 D 1 p 4 6 1 C 4 2 D 1 p 4 7 1 C 4 3 D 1 p 4 0 1 C 4 4 D 1 p 4 1 1 C 4 5 D 1 p 4 2 1 C 4 6 D 1 p 4 3 1 C 4 8 D 1 p 4 4 1 C 4 9 D 1 p 4 5 1 C 4 10 D 1 p 4 6 1 C 4 11 D 1 p 4 7 1 C 4 14 D 1 p 4 2 1 C 4 15 D 1 p 4 3 1 C 5 0 D 1 p 5 5 1 C 5 1 D 1 p 5 6 1 C 5 2 D 1 p 5 7 1 C 5 3 D 1 p 5 0 1 C 5 8 D 1 p 5 4 1 C 5 13 D 1 p 5 1 1 C 5 14 D 1 p 5 2 1 C 5 15 D 1 p 5 3 1 D 3 o 0 2 o 0 3 o 1 3 1123923222922975560859648 2417851639229258349412352 2417851639229258349412352") (by decide +kernel)
theorem c82 : Cl L.R 8 4 PL ([3, 5, 7, 9].map (getB cv.reps), full PL 8) := t82_0
end Packing.D_octinhex4
