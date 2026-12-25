import Pack2.K5
/-! 일반 수 체계의 증서 글자를 항으로 읽는 도구. 잘못 읽어도 거짓 정리는 나오지 않는다: 읽은 항을 커널이 다시 검산한다. -/
namespace Packing.K
open Lean Elab Term Meta
def eN (n : Nat) : Expr := mkRawNatLit n
def eI (i : Int) : Expr := match i with
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (eN n) | .negSucc n => mkApp (mkConst ``Int.negSucc) (eN n)
/-- 정수 2^k 개짜리 겹쌍의 타입 -/
def tT : Nat → Expr
  | 0 => mkConst ``Int
  | k+1 => mkApp2 (mkConst ``Prod [0,0]) (tT k) (tT k)
def ePr (a b x y : Expr) : Expr := mkApp4 (mkConst ``Prod.mk [0,0]) a b x y
def eT : Nat → List Int → Expr
  | 0, l => eI (l.headD 0)
  | k+1, l => ePr (tT k) (tT k) (eT k (l.take (2^k))) (eT k (l.drop (2^k)))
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
/-- 글자: 겹 수 k, 그다음 P, Q 의 정수 4·2^k 개, 그다음 명령들 -/
def readArc (k : Nat) (s : String) : Option Expr := do
  let hd::tl := (s.splitOn " ").filter (· ≠ "") | none
  let ns ← (hd.splitOn ",").mapM String.toInt?
  let m := 2^k; if ns.length ≠ 4*m then none
  let e (i : Nat) := eT k ((ns.drop (i*m)).take m)
  let is ← tl.mapM readIns
  let tV := mkApp2 (mkConst ``Prod [0,0]) (tT k) (tT k)
  let tL := mkApp (mkConst ``List [0]) (mkConst ``Ins)
  let P := ePr (tT k) (tT k) (e 0) (e 1); let Q := ePr (tT k) (tT k) (e 2) (e 3)
  some (ePr tV (mkApp2 (mkConst ``Prod [0,0]) tV tL) P (ePr tV tL Q (eList (mkConst ``Ins) is)))
elab "arck! " k:num s:str : term => do
  match readArc k.getNat s.getString with | some e => return e | none => throwError "증서 글자를 읽지 못함"
end Packing.K
