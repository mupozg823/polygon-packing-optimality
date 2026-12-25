import Pack2.J7
/-! 나무의 글자를 읽어 식으로 바꾼다. 글자는 믿을 필요가 없다(읽은 식을 커널이 검산한다). -/
namespace Packing.J
open Lean Elab Term Meta

/-- 읽는 중의 글자와 자리 -/
structure Rd where
  s : Array String
  i : Nat
abbrev RM := StateT Rd (Except String)
def tk : RM String := do
  let r ← get
  if h : r.i < r.s.size then set { r with i := r.i+1 }; return r.s[r.i] else throw "글자가 모자람"
def tkN : RM Expr := do let x ← tk; match x.toNat? with | some n => return mkRawNatLit n | none => throw s!"수가 아님: {x}"
def tkn : RM Nat := do let x ← tk; match x.toNat? with | some n => return n | none => throw s!"수가 아님: {x}"
def tkZ : RM Expr := do
  let x ← tk
  match x.toInt? with
  | some (.ofNat n) => return mkApp (mkConst ``Int.ofNat) (mkRawNatLit n)
  | some (.negSucc n) => return mkApp (mkConst ``Int.negSucc) (mkRawNatLit n)
  | none => throw s!"수가 아님: {x}"
def many {α} (n : Nat) (f : RM α) : RM (List α) := (List.range n).mapM fun _ => f
def mkL (ty : Expr) (l : List Expr) : Expr := l.foldr (fun a b => mkApp3 (mkConst ``List.cons [0]) ty a b) (mkApp (mkConst ``List.nil [0]) ty)
def nat : Expr := mkConst ``Nat
def pr2 (a b : Expr) : Expr := mkApp2 (mkConst ``Prod [0, 0]) a b
def mk2 (A B a b : Expr) : Expr := mkApp4 (mkConst ``Prod.mk [0, 0]) A B a b
def rdRf : RM Expr := do
  match ← tk with
  | "w" => return mkApp3 (mkConst ``Rf.w) (← tkN) (← tkN) (← tkN)
  | "c" => return mkApp2 (mkConst ``Rf.cw) (← tkN) (← tkN)
  | "o" => return mkApp2 (mkConst ``Rf.c) (← tkN) (← tkN)
  | "p" => return mkApp2 (mkConst ``Rf.p) (← tkN) (← tkN)
  | x => throw s!"줄 이름이 아님: {x}"
partial def rdT : RM Expr := do
  let lN := mkApp (mkConst ``List [0]) nat
  match ← tk with
  | "D" => let n ← tkn; let rs ← many n rdRf; let ps ← many n tkN; return mkApp2 (mkConst ``Tr.dead) (mkL (mkConst ``Rf) rs) (mkL nat ps)
  | "N" =>
    let n ← tkn; let rs ← many n rdRf; let k ← tkn
    let ct := pr2 nat (pr2 nat lN)
    let cs ← many k do let i ← tkN; let c ← tkN; let ps ← many n tkN; return mk2 nat (pr2 nat lN) i (mk2 nat lN c (mkL nat ps))
    return mkApp3 (mkConst ``Tr.nar) (mkL (mkConst ``Rf) rs) (mkL ct cs) (← rdT)
  | "B" => let i ← tkN; let c ← tkN; let a ← rdT; return mkApp4 (mkConst ``Tr.bis) i c a (← rdT)
  | "C" => let i ← tkN; let c ← tkN; let a ← rdT; return mkApp4 (mkConst ``Tr.cut) i c a (← rdT)
  | "E" => return mkApp (mkConst ``Tr.done) (← tkN)
  | "F" => return mkApp (mkConst ``Tr.fin) (← tkN)
  | x => throw s!"마디 이름이 아님: {x}"
def rdBx : RM Expr := do return mkApp6 (mkConst ``Bx.mk) (← tkZ) (← tkZ) (← tkZ) (← tkZ) (← tkZ) (← tkZ)
def runR (s : String) (f : RM Expr) : TermElabM Expr :=
  match f.run ⟨((s.splitOn " ").filter (· ≠ "")).toArray, 0⟩ with
  | .ok (e, r) => if r.i = r.s.size then return e else throwError "글자가 남음"
  | .error e => throwError e
/-- 나무 -/
elab "tr! " s:str : term => runR s.getString rdT
/-- 칸의 목록: 개수, 여섯 수씩 -/
elab "bx! " s:str : term => runR s.getString do let n ← tkn; return mkL (mkConst ``Bx) (← many n rdBx)
/-- 정수 짝의 목록, 세 수의 목록 -/
elab "z2! " s:str : term => runR s.getString do
  let z : Expr := Lean.mkConst ``Int; let n ← tkn; return mkL (pr2 z z) (← many n do return mk2 z z (← tkZ) (← tkZ))
elab "z3! " s:str : term => runR s.getString do
  let z : Expr := Lean.mkConst ``Int; let n ← tkn; return mkL (pr2 z (pr2 z z)) (← many n do return mk2 z (pr2 z z) (← tkZ) (mk2 z z (← tkZ) (← tkZ)))
/-- 수 목록의 목록 -/
elab "nn! " s:str : term => runR s.getString do
  let ln := mkApp (Lean.mkConst ``List [0]) nat; let n ← tkn; return mkL ln (← many n do let k ← tkn; return mkL nat (← many k tkN))
end Packing.J
