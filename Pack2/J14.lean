import Pack2.J13
import Pack2.K4
/-! 가둠 줄의 자료를 읽는 글자와 덮개를 잇는 정리. -/
namespace Packing.J
open Lean Elab Term Meta in
partial def rdX : RM Lean.Expr := do
  match ← tk with
  | "X" => let v ← tkZ; let a ← rdX; return mkApp3 (mkConst ``XT.bx) v a (← rdX)
  | "Y" => let v ← tkZ; let a ← rdX; return mkApp3 (mkConst ``XT.cy) v a (← rdX)
  | "O" => return mkApp2 (mkConst ``XT.out) (← tkN) (← tkN)
  | "A" => let n ← tkn; return mkApp (mkConst ``XT.at) (mkL nat (← many n tkN))
  | "R" => let r ← tkN; let s ← tkN; let n ← tkn; return mkApp3 (mkConst ``XT.rp) r s (mkL nat (← many n tkN))
  | x => throw s!"덮개 마디 이름이 아님: {x}"
/-- 덮개 나무 -/
elab "xt! " s:str : term => runR s.getString rdX
open Lean in
/-- 무게 점의 목록: 개수, (자리 둘, 무게)씩 -/
elab "at! " s:str : term => runR s.getString do
  let n ← tkn; return mkL (Lean.mkConst ``At) (← many n do return mkApp3 (Lean.mkConst ``At.mk) (← tkZ) (← tkZ) (← tkN))

open Real
def sumP (l : List (ℝ × ℝ)) : ℝ × ℝ := ((l.map Prod.fst).sum, (l.map Prod.snd).sum)
theorem sum_ctr {x y t : ℝ} {w : ℝ × ℝ × ℝ} : ∀ l : List (ℝ × ℝ), (∀ v ∈ l, w.1*(x + r1 t v) + w.2.1*(y + r2 t v) ≤ w.2.2) →
    l.length*(w.1*x + w.2.1*y) + (w.1*r1 t (sumP l) + w.2.1*r2 t (sumP l)) ≤ l.length*w.2.2
  | [], _ => by simp [sumP, r1, r2]
  | a::l, h => by
    have a1 := h a (List.mem_cons_self ..)
    have a2 := sum_ctr l fun v hv => h v (List.mem_cons_of_mem _ hv)
    simp only [sumP, List.map_cons, List.sum_cons, List.length_cons, r1, r2] at *
    push_cast; linarith
/-- 꼭짓점의 합이 0 이면 가운데도 그릇 안 -/
theorem ctr_in {R : EnvR} {x y t : ℝ} (hv : Val R x y t) (h0 : sumP R.V = (0, 0)) (hl : 0 < R.V.length) {w} (hw : w ∈ R.W) : w.1*x + w.2.1*y ≤ w.2.2 := by
  have := sum_ctr R.V (hv w hw)
  rw [h0] at this
  simp only [r1, r2, mul_zero, sub_zero, add_zero] at this
  exact le_of_mul_le_mul_left this (by exact_mod_cast hl)

/-- 각 [a, b] 의 덮개 -/
def Sl (R : EnvR) (D : CV) (per : ℝ) (X0 X1 Y0 Y1 a b : Int) : Prop := ∀ x y θ, Val R x y θ → (X0:ℝ) ≤ x*2^40 → x*2^40 ≤ X1 → (Y0:ℝ) ≤ y*2^40 → y*2^40 ≤ Y1 → (a:ℝ) ≤ θ*2^40 → θ*2^40 ≤ b → Good R D per x y θ
theorem Sl.tr {R D per X0 X1 Y0 Y1 a b c} (h : Sl R D per X0 X1 Y0 Y1 a b) (h' : Sl R D per X0 X1 Y0 Y1 b c) : Sl R D per X0 X1 Y0 Y1 a c := fun x y θ hv h1 h2 h3 h4 h5 h6 => by
  rcases le_total (θ*2^40) (b:ℝ) with g | g
  exacts [h x y θ hv h1 h2 h3 h4 h5 g, h' x y θ hv h1 h2 h3 h4 g h6]
theorem Sl.of {E R} (hE : EnvOK E R ∧ E.N.length = R.N.length) {D : CV} {per : ℝ} (hP : (D.per:ℝ) ≤ per*2^40 ∧ per*2^40 ≤ D.per + 1) {X X0 X1 Y0 Y1 a b} (h : chkT E D X ⟨X0, X1, Y0, Y1, a, b⟩ = true) : Sl R D per X0 X1 Y0 Y1 a b :=
  fun _ _ _ hv h1 h2 h3 h4 h5 h6 => chkT_ok hE.1 hE.2 hP h hv ⟨h1, h2, h3, h4, h5, h6⟩

/-- 나무 조각 하나 -/
theorem Cl.of {E R m} (hE : EnvOK E R) (hm : E.m = m) {n PL F B L T} (hFr : ∀ f ∈ F, Cl R m n PL f) (h : chkC E F B (mkS PL L) T = true) : Cl R m n PL (B, toF (mkS PL L) 0) := by
  subst hm; exact fun x y t hF => chkC_ok hE hF (fun f hf => hFr f hf x y t hF) h
theorem Cl.fr {F : Packing.K.Fd} {L : LD F} {n PL} {d : FD F} (h : frC L PL d n = true) : Cl L.R L.m n PL (d.B, d.es) := fun _ _ _ hF => frame_ok L PL d h hF
/-- 상계를 앞의 도구(Prob) 의 수 체계에서 가져와 묶는다 -/
theorem least_of {n : ℕ} {K : Set ℂ} {B : ℝ → Set ℂ} {S : ℝ} (up : Fits n K (B S)) (lo : ∀ s < S, ¬ Fits n K (B s)) : IsLeast {s | Fits n K (B s)} S :=
  ⟨up, fun s hs => not_lt.1 fun h => lo s h hs⟩
end Packing.J
