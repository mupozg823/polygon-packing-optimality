import PackAudit.Shapes
/-! 증서 글자를 `List ArcC` 항으로 읽는 도구. 잘못 읽어도 거짓 정리는 나오지 않는다: 읽은 항을 커널이 다시 검산한다. -/
namespace Packing.Cert
open Lean Elab Term Meta
def eN (n : Nat) : Expr := mkRawNatLit n
def eI (i : Int) : Expr := match i with
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (eN n) | .negSucc n => mkApp (mkConst ``Int.negSucc) (eN n)
def tZ : Expr := mkConst ``Int
def tZ2 : Expr := mkApp2 (mkConst ``Prod [0,0]) tZ tZ
def tV : Expr := mkApp2 (mkConst ``Prod [0,0]) tZ2 tZ2
def ePair (a b : Expr) (x y : Expr) : Expr := mkApp4 (mkConst ``Prod.mk [0,0]) a b x y
def eZ2 (a b : Int) : Expr := ePair tZ tZ (eI a) (eI b)
def readRef (s : String) : Option Expr := do
  let c := s.front; let r := (s.drop 1).toString
  let two (k : Name) := do
    let [a,b] := r.splitOn "." | none
    some (mkApp2 (mkConst k) (eN (← a.toNat?)) (eN (← b.toNat?)))
  let one (k : Name) := do some (mkApp (mkConst k) (eN (← r.toNat?)))
  match c with
  | 'W' => two ``Ref.wall | 'I' => two ``Ref.inn | 'O' => two ``Ref.out
  | 'X' => one ``Ref.qx | 'Y' => one ``Ref.qy | 'Q' => one ``Ref.qe | _ => none
def readIns (s : String) : Option Expr :=
  match s with
  | "w" => some (mkConst ``Ins.w) | "q" => some (mkConst ``Ins.q) | "n" => some (mkConst ``Ins.n)
  | _ => if s.front == 's' then do some (mkApp (mkConst ``Ins.s) (eN (← (s.drop 1).toString.toNat?))) else do
    let [a,b,c] := s.splitOn "," | none
    some (mkApp3 (mkConst ``Ins.f) (← readRef a) (← readRef b) (← readRef c))
def eList (t : Expr) (l : List Expr) : Expr := l.foldr (fun a r => mkApp3 (mkConst ``List.cons [0]) t a r) (mkApp (mkConst ``List.nil [0]) t)
def readArc (s : String) : Option Expr := do
  let hd::tl := (s.splitOn " ").filter (· ≠ "") | none
  let ns ← (hd.splitOn ",").mapM String.toInt?
  let [a,b,c,d,e,f,g,h] := ns | none
  let is ← tl.mapM readIns
  let tL := mkApp (mkConst ``List [0]) (mkConst ``Ins)
  let P := ePair tZ2 tZ2 (eZ2 a b) (eZ2 c d); let Q := ePair tZ2 tZ2 (eZ2 e f) (eZ2 g h)
  some (ePair tV (mkApp2 (mkConst ``Prod [0,0]) tV tL) P (ePair tV tL Q (eList (mkConst ``Ins) is)))
elab "arc! " s:str : term => do
  match readArc s.getString with | some e => return e | none => throwError "증서 글자를 읽지 못함"
end Packing.Cert
