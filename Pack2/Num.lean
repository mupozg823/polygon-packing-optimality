import PackAudit.Shapes
/-! 검산기가 쓰는 수. `Fd` 는 정확한 셈과 부호 판정이 있는 수 체계이고, `ext F r` 은 거기에 √r 을 붙인 것이다.
정수에서 시작해 √2, √3, √5, √(10-2√5) 따위를 차례로 붙인다. 기존 검산기(PackAudit.Cert)는 √d 하나만 받았다. -/
namespace Packing.K
open Real
set_option linter.unusedSimpArgs false

structure Fd where
  α : Type
  z : Int → α
  add : α → α → α
  neg : α → α
  mul : α → α → α
  /-- 참이면 0 이상 -/
  nn : α → Bool
  /-- 참이면 양수 -/
  pos : α → Bool
  /-- 숫자로 굳히고 넘긴다. 뜻은 `k x` 그대로다 -/
  f : α → (α → Bool) → Bool
  v : α → ℝ
  v_z : ∀ a : Int, v (z a) = a
  v_add : ∀ x y, v (add x y) = v x + v y
  v_neg : ∀ x, v (neg x) = - v x
  v_mul : ∀ x y, v (mul x y) = v x * v y
  nn_ok : ∀ {x}, nn x = true → 0 ≤ v x
  pos_ok : ∀ {x}, pos x = true → 0 < v x
  f_eq : ∀ x k, f x k = k x

abbrev Z0 : Fd where
  α := Int
  z a := a
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  nn a := Cert.ile 0 a
  pos a := Cert.ile 1 a
  f := Cert.fI
  v a := (a:ℝ)
  v_z _ := rfl
  v_add x y := by rw [show Int.add x y = x + y from rfl]; push_cast; rfl
  v_neg x := by rw [show Int.neg x = -x from rfl]; push_cast; rfl
  v_mul x y := by rw [show Int.mul x y = x * y from rfl]; push_cast; rfl
  nn_ok h := by exact_mod_cast Cert.ile_iff.1 h
  pos_ok {x} h := by
    have h1 := Cert.ile_iff.1 h
    have h2 : (0:Int) < x := by omega
    exact_mod_cast h2
  f_eq := Cert.fI_eq

section
variable (F : Fd) (r : F.α)
def eNN (x : F.α × F.α) : Bool := F.f x.1 fun X => F.f x.2 fun Y =>
  match F.nn X, F.nn Y with
  | true, true => true
  | true, false => F.f (F.add (F.mul X X) (F.neg (F.mul r (F.mul Y Y)))) F.nn
  | false, true => F.f (F.add (F.mul r (F.mul Y Y)) (F.neg (F.mul X X))) F.nn
  | false, false => false
def ePos (x : F.α × F.α) : Bool := F.f x.1 fun X => F.f x.2 fun Y =>
  match F.nn X, F.nn Y with
  | true, true => F.pos X || (F.pos Y && F.pos r)
  | true, false => F.f (F.add (F.mul X X) (F.neg (F.mul r (F.mul Y Y)))) F.pos
  | false, true => F.f (F.add (F.mul r (F.mul Y Y)) (F.neg (F.mul X X))) F.pos
  | false, false => false
variable {F r}
theorem eNN_ok (h : F.nn r = true) {x} (hx : eNN F r x = true) : 0 ≤ F.v x.1 + F.v x.2*√(F.v r) := by
  have hs : √(F.v r)*√(F.v r) = F.v r := mul_self_sqrt (F.nn_ok h)
  have h0 : 0 ≤ √(F.v r) := sqrt_nonneg _
  simp only [eNN, F.f_eq] at hx
  split at hx <;> rename_i h1 h2
  · have := F.nn_ok h1; have := F.nn_ok h2; positivity
  · have a := F.nn_ok h1; have c := F.nn_ok hx
    simp only [F.v_add, F.v_neg, F.v_mul] at c
    have : (F.v x.2*√(F.v r))^2 ≤ (F.v x.1)^2 := by nlinarith
    linarith [(abs_le_of_sq_le_sq' this a).1]
  · have b := F.nn_ok h2; have c := F.nn_ok hx
    simp only [F.v_add, F.v_neg, F.v_mul] at c
    have : (F.v x.1)^2 ≤ (F.v x.2*√(F.v r))^2 := by nlinarith
    linarith [(abs_le_of_sq_le_sq' this (by positivity)).1]
  · cases hx
theorem ePos_ok (h : F.nn r = true) {x} (hx : ePos F r x = true) : 0 < F.v x.1 + F.v x.2*√(F.v r) := by
  have hs : √(F.v r)*√(F.v r) = F.v r := mul_self_sqrt (F.nn_ok h)
  have h0 : 0 ≤ √(F.v r) := sqrt_nonneg _
  simp only [ePos, F.f_eq] at hx
  split at hx <;> rename_i h1 h2
  · have a := F.nn_ok h1; have b := F.nn_ok h2
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hx
    rcases hx with h | ⟨h, k⟩
    · have := F.pos_ok h; have := mul_nonneg b h0; linarith
    · have := mul_pos (F.pos_ok h) (sqrt_pos.2 (F.pos_ok k)); linarith
  · have a := F.nn_ok h1; have c := F.pos_ok hx
    simp only [F.v_add, F.v_neg, F.v_mul] at c
    have : (F.v x.2*√(F.v r))^2 < (F.v x.1)^2 := by nlinarith
    linarith [(abs_lt_of_sq_lt_sq' this a).1]
  · have b := F.nn_ok h2; have c := F.pos_ok hx
    simp only [F.v_add, F.v_neg, F.v_mul] at c
    have : (F.v x.1)^2 < (F.v x.2*√(F.v r))^2 := by nlinarith
    linarith [(abs_lt_of_sq_lt_sq' this (by positivity)).1]
  · cases hx
end

/-- √r 을 붙인다 -/
noncomputable abbrev ext (F : Fd) (r : F.α) (h : F.nn r = true) : Fd where
  α := F.α × F.α
  z a := (F.z a, F.z 0)
  add x y := (F.add x.1 y.1, F.add x.2 y.2)
  neg x := (F.neg x.1, F.neg x.2)
  mul x y := (F.add (F.mul x.1 y.1) (F.mul r (F.mul x.2 y.2)), F.add (F.mul x.1 y.2) (F.mul x.2 y.1))
  nn := eNN F r
  pos := ePos F r
  f x k := F.f x.1 fun a => F.f x.2 fun b => k (a, b)
  v x := F.v x.1 + F.v x.2*√(F.v r)
  v_z a := by simp only [F.v_z]; push_cast; ring
  v_add x y := by simp only [F.v_add]; ring
  v_neg x := by simp only [F.v_neg]; ring
  v_mul x y := by
    have hs : √(F.v r)*√(F.v r) = F.v r := mul_self_sqrt (F.nn_ok h)
    simp only [F.v_add, F.v_mul]; linear_combination (-(F.v x.2)*F.v y.2)*hs
  nn_ok := eNN_ok h
  pos_ok := ePos_ok h
  f_eq x k := by simp only [F.f_eq]

/-- 같은 셈을 한 번에 펼치는 함수로 바꿔 끼운다(커널이 겹겹의 정의를 풀지 않게). 뜻은 그대로다 -/
abbrev fast (F : Fd) (add' : F.α → F.α → F.α) (neg' : F.α → F.α) (mul' : F.α → F.α → F.α)
    (ha : ∀ x y, add' x y = F.add x y) (hn : ∀ x, neg' x = F.neg x) (hm : ∀ x y, mul' x y = F.mul x y) : Fd where
  α := F.α
  z := F.z
  add := add'
  neg := neg'
  mul := mul'
  nn := F.nn
  pos := F.pos
  f := F.f
  v := F.v
  v_z := F.v_z
  v_add x y := by rw [ha]; exact F.v_add x y
  v_neg x := by rw [hn]; exact F.v_neg x
  v_mul x y := by rw [hm]; exact F.v_mul x y
  nn_ok := F.nn_ok
  pos_ok := F.pos_ok
  f_eq := F.f_eq
abbrev I2 := Int × Int
abbrev I4 := I2 × I2
abbrev I8 := I4 × I4
def a2 (x y : I2) : I2 := (Int.add x.1 y.1, Int.add x.2 y.2)
def n2 (x : I2) : I2 := (Int.neg x.1, Int.neg x.2)
def m2 (d : Int) (x y : I2) : I2 := (Int.add (Int.mul x.1 y.1) (Int.mul d (Int.mul x.2 y.2)), Int.add (Int.mul x.1 y.2) (Int.mul x.2 y.1))
def a4 (x y : I4) : I4 := ((Int.add x.1.1 y.1.1, Int.add x.1.2 y.1.2), (Int.add x.2.1 y.2.1, Int.add x.2.2 y.2.2))
def n4 (x : I4) : I4 := ((Int.neg x.1.1, Int.neg x.1.2), (Int.neg x.2.1, Int.neg x.2.2))
def m4 (d : Int) (r : I2) (x y : I4) : I4 := (a2 (m2 d x.1 y.1) (m2 d r (m2 d x.2 y.2)), a2 (m2 d x.1 y.2) (m2 d x.2 y.1))
def a8 (x y : I8) : I8 := (a4 x.1 y.1, a4 x.2 y.2)
def n8 (x : I8) : I8 := (n4 x.1, n4 x.2)
def m8 (d : Int) (r : I2) (e : I4) (x y : I8) : I8 := (a4 (m4 d r x.1 y.1) (m4 d r e (m4 d r x.2 y.2)), a4 (m4 d r x.1 y.2) (m4 d r x.2 y.1))

/-! 쓰는 수 체계. 이름의 글자는 붙인 제곱근이다 -/
noncomputable def Q2 : Fd := fast (ext Z0 (2:Int) rfl) a2 n2 (m2 2) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
noncomputable def Q3 : Fd := fast (ext Z0 (3:Int) rfl) a2 n2 (m2 3) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
noncomputable def Q5 : Fd := fast (ext Z0 (5:Int) rfl) a2 n2 (m2 5) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
noncomputable def Q23 : Fd := fast (ext Q2 ((3:Int),(0:Int)) rfl) a4 n4 (m4 2 (3,0)) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
/-- √5 와 √(10-2√5). 정오각형의 각이 모두 여기 든다 -/
noncomputable def QP : Fd := fast (ext Q5 ((10:Int),(-2:Int)) rfl) a4 n4 (m4 5 (10,-2)) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
noncomputable def QP2 : Fd := fast (ext QP (((2:Int),(0:Int)),((0:Int),(0:Int))) rfl) a8 n8 (m8 5 (10,-2) ((2,0),(0,0))) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
noncomputable def QP3 : Fd := fast (ext QP (((3:Int),(0:Int)),((0:Int),(0:Int))) rfl) a8 n8 (m8 5 (10,-2) ((3,0),(0,0))) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
/-- √2 와 √(2-√2). 22.5° 의 값이 든다 -/
noncomputable def Q2T : Fd := fast (ext Q2 ((2:Int),(-1:Int)) rfl) a4 n4 (m4 2 (2,-1)) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
attribute [reducible] Q2 Q3 Q5 Q23 QP QP2 QP3 Q2T
theorem v_Q2 (a b : Int) : Q2.v (a, b) = a + b*√2 := by simp [Q2, ext]
theorem v_Q3 (a b : Int) : Q3.v (a, b) = a + b*√3 := by simp [Q3, ext]
theorem v_Q23 (a b c e : Int) : Q23.v ((a, b), (c, e)) = a + b*√2 + (c + e*√2)*√3 := by simp [Q23, Q2, ext]
theorem v_QP (a b c e : Int) : QP.v ((a, b), (c, e)) = a + b*√5 + (c + e*√5)*√(10-2*√5) := by
  simp [QP, Q5, ext, sub_eq_add_neg]
theorem v_Q2T (a b c e : Int) : Q2T.v ((a, b), (c, e)) = a + b*√2 + (c + e*√2)*√(2-√2) := by
  simp [Q2T, Q2, ext, sub_eq_add_neg]
example : (QP2.pos (((1,0),(0,0)),((0,0),(0,0))) && Q23.pos ((-3,1),(1,0))) = true := by decide +kernel
end Packing.K
namespace Packing.K
theorem v_QP2 (x y : QP.α) : QP2.v (x, y) = QP.v x + QP.v y*√2 := by
  have : QP.v (((2:Int),(0:Int)),((0:Int),(0:Int))) = 2 := by rw [v_QP]; norm_num
  change QP.v x + QP.v y*√(QP.v _) = _; rw [this]
theorem v_QP3 (x y : QP.α) : QP3.v (x, y) = QP.v x + QP.v y*√3 := by
  have : QP.v (((3:Int),(0:Int)),((0:Int),(0:Int))) = 3 := by rw [v_QP]; norm_num
  change QP.v x + QP.v y*√(QP.v _) = _; rw [this]
end Packing.K
