import Pack2.KData
/-! 나무 하나를 가지로 나눠 따로 확인하고 잇는다. 한 호의 확인이 메모리를 넘길 때 쓴다. -/
namespace Packing.K
variable {F : Fd}
def segOK (p : Prob F) (P Q : F.α × F.α) (l : List Ins) (g : Goal) : Bool :=
  let A := mkArc F P Q
  fP F A.C fun C => fP F A.S fun S => fP F A.R fun R => run p ⟨C, S, R⟩ l [g]
theorem segOK_eq (p : Prob F) (P Q l g) : segOK p P Q l g = run p (mkArc F P Q) l [g] := by simp only [segOK, fP_eq]
theorem outGoals_app (g : Goal) (j : Nat) : ∀ n r s, outGoals g j n (r ++ s) = outGoals g j n r ++ s
  | 0, _, _ => rfl
  | n+1, r, s => by simp only [outGoals]; rw [← List.cons_append, outGoals_app g j n]
theorem qGoals_app (g : Goal) : ∀ n r s, qGoals g n (r ++ s) = qGoals g n r ++ s
  | 0, _, _ => rfl
  | n+1, r, s => by simp only [qGoals]; rw [← List.cons_append, qGoals_app g n]
theorem run_app (p : Prob F) (A : Arc F) : ∀ l r l' r', run p A l r = true → run p A l' r' = true → run p A (l ++ l') (r ++ r') = true
  | [], [], _, _, _, h => h
  | [], _::_, _, _, h, _ => by cases h
  | _::_, [], _, _, h, _ => by cases h
  | .w::l, g::r, l', r', h, h' => by
    simp only [run, Bool.and_eq_true] at h
    simp only [List.cons_append, run, Bool.and_eq_true]; exact ⟨h.1, run_app p A l r l' r' h.2 h'⟩
  | .f a b c::l, g::r, l', r', h, h' => by
    simp only [run, Bool.and_eq_true] at h
    simp only [List.cons_append, run, Bool.and_eq_true]; exact ⟨h.1, run_app p A l r l' r' h.2 h'⟩
  | .n::l, g::r, l', r', h, h' => by
    simp only [run, Bool.and_eq_true] at h
    simp only [List.cons_append, run, Bool.and_eq_true]; exact ⟨h.1, run_app p A l r l' r' h.2 h'⟩
  | .s j::l, g::r, l', r', h, h' => by
    simp only [run, Bool.and_eq_true] at h
    simp only [List.cons_append, run, Bool.and_eq_true]
    refine ⟨h.1, ?_⟩
    have := run_app p A l _ l' r' h.2 h'
    rwa [List.cons_append, ← outGoals_app] at this
  | .q::l, g::r, l', r', h, h' => by
    simp only [run, Bool.and_eq_true] at h
    simp only [List.cons_append, run, Bool.and_eq_true]
    refine ⟨h.1, ?_⟩
    have := run_app p A l _ l' r' h.2 h'
    rwa [List.cons_append, List.cons_append, ← qGoals_app] at this
theorem run_all (p : Prob F) (A : Arc F) : ∀ (ls : List (List Ins)) (gs : List Goal), List.Forall₂ (fun l g => run p A l [g] = true) ls gs → run p A ls.flatten gs = true
  | _, _, .nil => rfl
  | l::_, g::_, .cons h t => by rw [List.flatten_cons]; exact run_app p A l [g] _ _ h (run_all p A _ _ t)
/-- 자리로 가르는 마디: 자식마다 따로 확인한 것을 잇는다 -/
theorem seg_s {p : Prob F} {P Q : F.α × F.α} {j : Nat} {g : Goal} {ls : List (List Ins)} (gs : List Goal)
    (h : (Nat.ble (j+1) p.sites.length && !(memN j g.ins)) = true) (e : ⟨j::g.ins, g.outs, g.q⟩ :: outGoals g j p.edges.length [] = gs)
    (H : List.Forall₂ (fun l g => segOK p P Q l g = true) ls gs) : segOK p P Q (.s j :: ls.flatten) g = true := by
  rw [segOK_eq]; simp only [run, Bool.and_eq_true] at h ⊢
  exact ⟨h, by rw [e]; exact run_all p _ _ _ (H.imp fun _ _ h => by rwa [segOK_eq] at h)⟩
theorem arc_seg {p : Prob F} {P Q : F.α × F.α} {l : List Ins} (h : segOK p P Q l ⟨[], [], 0⟩ = true) : arcOK p (P, Q, l) = true := h
open Lean Elab Term Meta
/-- 명령 글자만 읽는다 -/
elab "ins! " s:str : term => do
  match ((s.getString.splitOn " ").filter (· ≠ "")).mapM readIns with
  | some l => return eList (mkConst ``Ins) l | none => throwError "명령 글자를 읽지 못함"
end Packing.K
