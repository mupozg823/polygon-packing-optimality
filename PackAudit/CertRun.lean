import PackAudit.Cert
/-! 실행기 `run` 의 건전성: 통과하면 벽을 지키는 모든 자세가 무게 need 이상을 담는다. -/
namespace Packing.Cert
open Real

section
variable (p : Prob) (C S R c1 c2 : ℝ)
/-- 자리 s/L 이 놓인 조각의 변 e 안쪽 -/
def Inn (e : Z2 × Z2 × Z2) (s : Z2 × Z2) : Prop :=
  (val p.d e.1*C - val p.d e.2.1*S)*(val p.d s.1 - p.L*c1) + (val p.d e.1*S + val p.d e.2.1*C)*(val p.d s.2 - p.L*c2)
    ≤ val p.d e.2.2*p.L*R
/-- 놓인 꼭짓점 V/L 이 벽 안쪽(순부등식) -/
def Wal (N1 N2 H : Z2) (V : Z2 × Z2) : Prop :=
  val p.d N1*(p.L*R*c1 + (val p.d V.1*C - val p.d V.2*S)) + val p.d N2*(p.L*R*c2 + (val p.d V.1*S + val p.d V.2*C))
    < p.L*val p.d H*R
/-- 변 e 의 법선이 첫 사분면 속이고 구석이 그 변 밖 -/
def Qe (E : Z2 × Z2 × Z2) : Prop :=
  0 < val p.d E.1*C - val p.d E.2.1*S ∧ 0 < val p.d E.1*S + val p.d E.2.1*C ∧
  val p.d E.2.2*p.L*R < (val p.d E.1*C - val p.d E.2.1*S)*(0 - p.L*c1) + (val p.d E.1*S + val p.d E.2.1*C)*(0 - p.L*c2)
def Has (j : Nat) : Prop := j < p.sites.length ∧ ∀ s, p.sites[j]? = some s → ∀ e ∈ p.edges, Inn p C S R c1 c2 e s.1
def Good : Prop := ∃ T : List Nat, T.Nodup ∧ (∀ j ∈ T, Has p C S R c1 c2 j) ∧ p.need ≤ wsum p T
def QSat (q : Nat) : Prop :=
  (q = 1 → ∀ V ∈ p.verts, Wal p C S R c1 c2 (1,0) (0,0) (0,0) V) ∧
  (q = 2 → ∀ V ∈ p.verts, Wal p C S R c1 c2 (0,0) (1,0) (0,0) V) ∧
  (∀ e, q = 3+e → ∀ E, p.edges[e]? = some E → Qe p C S R c1 c2 E)
structure Sat (g : Goal) : Prop where
  nd : g.ins.Nodup
  ins : ∀ j ∈ g.ins, Has p C S R c1 c2 j
  outs : ∀ o ∈ g.outs, ∀ s E, p.sites[o.1]? = some s → p.edges[o.2]? = some E → ¬ Inn p C S R c1 c2 E s.1
  q : QSat p C S R c1 c2 g.q
end

theorem memN_ok {j : Nat} : ∀ {l}, memN j l = true ↔ j ∈ l
  | [] => by simp [memN]
  | a::l => by simp only [memN, Bool.or_eq_true, List.mem_cons, memN_ok (l := l), Nat.beq_eq]
theorem memO_ok {j e : Nat} : ∀ {l}, memO j e l = true → (j,e) ∈ l
  | [], h => by simp [memO] at h
  | a::l, h => by
    simp only [memO, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at h
    rcases h with ⟨h1, h2⟩ | h
    · exact List.mem_cons.2 (Or.inl (Prod.ext h1 h2))
    · exact List.mem_cons_of_mem _ (memO_ok h)
theorem outGoals_mem (g : Goal) (j : Nat) : ∀ n r x, x ∈ r ∨ (∃ e < n, x = ⟨g.ins, (j,e)::g.outs, g.q⟩) → x ∈ outGoals g j n r
  | 0, r, x, h => by rcases h with h | ⟨e, h, _⟩; exact h; omega
  | n+1, r, x, h => by
    refine outGoals_mem g j n _ x ?_
    rcases h with h | ⟨e, h, rfl⟩
    · exact Or.inl (List.mem_cons_of_mem _ h)
    · rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
      · exact Or.inr ⟨e, h, rfl⟩
      · exact Or.inl (List.mem_cons_self ..)
theorem qGoals_mem (g : Goal) : ∀ n r x, x ∈ r ∨ (∃ e < n, x = ⟨g.ins, g.outs, 3+e⟩) → x ∈ qGoals g n r
  | 0, r, x, h => by rcases h with h | ⟨e, h, _⟩; exact h; omega
  | n+1, r, x, h => by
    refine qGoals_mem g n _ x ?_
    rcases h with h | ⟨e, h, rfl⟩
    · exact Or.inl (List.mem_cons_of_mem _ h)
    · rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
      · exact Or.inr ⟨e, h, rfl⟩
      · exact Or.inl (List.mem_cons_self ..)

variable {p : Prob} {A : Arc} {u C S R c1 c2 : ℝ}

theorem wallCon_ok (hC : ev p.d A.C u = C) (hS : ev p.d A.S u = S) (hR : ev p.d A.R u = R) {N1 N2 H V}
    (h : Wal p C S R c1 c2 N1 N2 H V) : (wallCon p A N1 N2 H V).holds p.d u (p.L*R*c1) (p.L*R*c2) := by
  unfold Wal at h
  have : ev p.d (wallCon p A N1 N2 H V).a1 u*(p.L*R*c1) + ev p.d (wallCon p A N1 N2 H V).a2 u*(p.L*R*c2) < ev p.d (wallCon p A N1 N2 H V).b u := by
    simp only [wallCon, rotP, ev, ev_sub, ev_add, ev_sm, val_mul, val_int, hC, hS, hR, mul_zero, add_zero]
    push_cast; linarith
  exact ⟨this.le, fun _ => this⟩
theorem edgeB_ev (hC : ev p.d A.C u = C) (hS : ev p.d A.S u = S) (hR : ev p.d A.R u = R) (e : Z2 × Z2 × Z2) (s h) :
    ev p.d (edgeB p A (rotP p.d A e.1 e.2.1) h s) u = R*(val p.d h*p.L*R - ((val p.d e.1*C - val p.d e.2.1*S)*val p.d s.1
      + (val p.d e.1*S + val p.d e.2.1*C)*val p.d s.2)) := by
  simp only [edgeB, rotP, ev_mul, ev_sub, ev_add, ev_sm, val_mul, val_int, hC, hS, hR]; push_cast; ring
theorem innCon_ok (hC : ev p.d A.C u = C) (hS : ev p.d A.S u = S) (hR : ev p.d A.R u = R) (R0 : 0 < R) {e s}
    (h : Inn p C S R c1 c2 e s) : (innCon p A e s).holds p.d u (p.L*R*c1) (p.L*R*c2) := by
  refine ⟨?_, fun h => by cases h⟩
  unfold Inn at h
  have := mul_le_mul_of_nonneg_left h R0.le
  simp only [innCon, edgeB_ev hC hS hR, ev_neg]
  simp only [rotP, ev_sub, ev_add, ev_sm, hC, hS]; linarith
theorem outCon_ok (st) (hC : ev p.d A.C u = C) (hS : ev p.d A.S u = S) (hR : ev p.d A.R u = R) (R0 : 0 < R) {e s}
    (h : val p.d e.2.2*p.L*R ≤ (val p.d e.1*C - val p.d e.2.1*S)*(val p.d s.1 - p.L*c1) + (val p.d e.1*S + val p.d e.2.1*C)*(val p.d s.2 - p.L*c2))
    (h' : st = true → ¬ Inn p C S R c1 c2 e s) : (outCon st p A e s).holds p.d u (p.L*R*c1) (p.L*R*c2) := by
  constructor
  · have := mul_le_mul_of_nonneg_left h R0.le
    simp only [outCon, edgeB_ev hC hS hR, ev_neg]
    simp only [rotP, ev_sub, ev_add, ev_sm, hC, hS]; linarith
  · intro hs
    have h2 := h' hs; unfold Inn at h2; push Not at h2
    have := mul_lt_mul_of_pos_left h2 R0
    simp only [outCon, edgeB_ev hC hS hR, ev_neg]
    simp only [rotP, ev_sub, ev_add, ev_sm, hC, hS]; linarith

/-- 벽과 구석 조건 -/
structure Base (p : Prob) (C S R c1 c2 : ℝ) : Prop where
  wall : ∀ N ∈ p.walls, ∀ V ∈ p.verts, Wal p C S R c1 c2 N.1 N.2.1 N.2.2 V
  quad : p.ell = true → (∀ V ∈ p.verts, Wal p C S R c1 c2 (1,0) (0,0) (0,0) V) ∨ (∀ V ∈ p.verts, Wal p C S R c1 c2 (0,0) (1,0) (0,0) V) ∨
    ∃ E ∈ p.edges, Qe p C S R c1 c2 E

theorem con_ok (hC : ev p.d A.C u = C) (hS : ev p.d A.S u = S) (hR : ev p.d A.R u = R) (R0 : 0 < R)
    (B : Base p C S R c1 c2) {g : Goal} (G : Sat p C S R c1 c2 g) : ∀ {r c}, con p A g r = some c → c.holds p.d u (p.L*R*c1) (p.L*R*c2)
  | .wall a v, c, h => by
    simp only [con] at h; split at h
    · rename_i N V h1 h2; cases h
      exact wallCon_ok hC hS hR (B.wall N (List.mem_of_getElem? h1) V (List.mem_of_getElem? h2))
    · cases h
  | .inn j e, c, h => by
    simp only [con] at h; split at h
    · rename_i E s h1 h2 h3; cases h
      exact innCon_ok hC hS hR R0 ((G.ins j (memN_ok.1 h1)).2 s h3 E (List.mem_of_getElem? h2))
    · cases h
  | .out j e, c, h => by
    simp only [con] at h; split at h
    · rename_i E s h1 h2 h3; cases h
      have := G.outs _ (memO_ok h1) s E h3 h2
      refine outCon_ok true hC hS hR R0 ?_ (fun _ => this)
      unfold Inn at this; exact (not_le.1 this).le
    · cases h
  | .qx v, c, h => by
    simp only [con] at h; split at h
    · rename_i V h1 h2; cases h
      exact wallCon_ok hC hS hR (G.q.1 (Nat.eq_of_beq_eq_true h1) V (List.mem_of_getElem? h2))
    · cases h
  | .qy v, c, h => by
    simp only [con] at h; split at h
    · rename_i V h1 h2; cases h
      exact wallCon_ok hC hS hR (G.q.2.1 (Nat.eq_of_beq_eq_true h1) V (List.mem_of_getElem? h2))
    · cases h
  | .qe e, c, h => by
    simp only [con] at h; split at h
    · rename_i E h1 h2; cases h
      have := (G.q.2.2 e (Nat.eq_of_beq_eq_true h1) E h2).2.2
      have h3 : val p.d E.2.2*p.L*R < (val p.d E.1*C - val p.d E.2.1*S)*(val p.d (0,0) - p.L*c1) + (val p.d E.1*S + val p.d E.2.1*C)*(val p.d (0,0) - p.L*c2) := by
        simpa [val] using this
      exact outCon_ok true hC hS hR R0 h3.le (fun _ => not_le.2 h3)
    · cases h

theorem run_ok (hu : 0 ≤ u) (hC : ev p.d A.C u = C) (hS : ev p.d A.S u = S) (hR : ev p.d A.R u = R) (R0 : 0 < R)
    (B : Base p C S R c1 c2) : ∀ l gs, run p A l gs = true → ∀ g ∈ gs, Sat p C S R c1 c2 g → Good p C S R c1 c2
  | [], [], _, g, hg, _ => by cases hg
  | [], _::_, h, _, _, _ => by cases h
  | _::_, [], h, _, _, _ => by cases h
  | .w::l, g0::r, h, g, hg, G => by
    simp only [run, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hg with rfl | hg
    · exact ⟨g.ins, G.nd, G.ins, Nat.le_of_ble_eq_true h.1⟩
    · exact run_ok hu hC hS hR R0 B l r h.2 g hg G
  | .f a b c::l, g0::r, h, g, hg, G => by
    simp only [run, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hg with rfl | hg
    · have h1 := h.1; split at h1
      · rename_i x y z e1 e2 e3
        exact (contra_ok hu h1 (con_ok hC hS hR R0 B G e1) (con_ok hC hS hR R0 B G e2) (con_ok hC hS hR R0 B G e3)).elim
      · cases h1
    · exact run_ok hu hC hS hR R0 B l r h.2 g hg G
  | .s j::l, g0::r, h, g, hg, G => by
    simp only [run, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rcases List.mem_cons.1 hg with rfl | hg
    · by_cases H : Has p C S R c1 c2 j
      · refine run_ok hu hC hS hR R0 B l _ h3 _ (List.mem_cons_self ..) ⟨?_, ?_, G.outs, G.q⟩
        · refine List.nodup_cons.2 ⟨fun hj => ?_, G.nd⟩
          rw [memN_ok.2 hj] at h2; cases h2
        · intro i hi; rcases List.mem_cons.1 hi with rfl | hi
          · exact H
          · exact G.ins i hi
      · have hj : j < p.sites.length := Nat.le_of_ble_eq_true h1
        have : ∃ (e : Nat) (E : Z2 × Z2 × Z2), p.edges[e]? = some E ∧ ¬ Inn p C S R c1 c2 E (p.sites[j]).1 := by
          by_contra hc; push Not at hc
          refine H ⟨hj, fun s hs E hE => ?_⟩
          obtain ⟨e, he⟩ := List.getElem?_of_mem hE
          rw [List.getElem?_eq_getElem hj] at hs; cases hs
          exact hc e E he
        obtain ⟨e, E, he, hE⟩ := this
        have elt : e < p.edges.length := by
          by_contra hh; rw [List.getElem?_eq_none (by omega)] at he; cases he
        refine run_ok hu hC hS hR R0 B l _ h3 ⟨g.ins, (j,e)::g.outs, g.q⟩
          (List.mem_cons_of_mem _ (outGoals_mem g j _ _ _ (Or.inr ⟨e, elt, rfl⟩))) ⟨G.nd, G.ins, ?_, G.q⟩
        intro o ho s E' h4 h5
        rcases List.mem_cons.1 ho with rfl | ho
        · simp only at h4 h5
          rw [he] at h5; cases h5; rw [List.getElem?_eq_getElem hj] at h4; cases h4; exact hE
        · exact G.outs o ho s E' h4 h5
    · exact run_ok hu hC hS hR R0 B l _ h3 g (List.mem_cons_of_mem _ (outGoals_mem _ _ _ _ _ (Or.inl hg))) G
  | .q::l, g0::r, h, g, hg, G => by
    simp only [run, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rcases List.mem_cons.1 hg with rfl | hg
    · rcases B.quad h1 with hx | hy | ⟨E, hE, hq⟩
      · exact run_ok hu hC hS hR R0 B l _ h3 ⟨g.ins, g.outs, 1⟩ (List.mem_cons_self ..)
          ⟨G.nd, G.ins, G.outs, fun _ => hx, fun h => by simp at h, fun e h => by simp only at h; omega⟩
      · exact run_ok hu hC hS hR R0 B l _ h3 ⟨g.ins, g.outs, 2⟩ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          ⟨G.nd, G.ins, G.outs, fun h => by simp at h, fun _ => hy, fun e h => by simp only at h; omega⟩
      · obtain ⟨e, he⟩ := List.getElem?_of_mem hE
        have elt : e < p.edges.length := by
          by_contra hh; rw [List.getElem?_eq_none (by omega)] at he; cases he
        refine run_ok hu hC hS hR R0 B l _ h3 ⟨g.ins, g.outs, 3+e⟩
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (qGoals_mem _ _ _ _ (Or.inr ⟨e, elt, rfl⟩))))
          ⟨G.nd, G.ins, G.outs, fun h => by simp only at h; omega, fun h => by simp only at h; omega, fun e' h' E' hE' => ?_⟩
        simp only at h'
        have : e' = e := by omega
        subst this; rw [he] at hE'; cases hE'; exact hq
    · exact run_ok hu hC hS hR R0 B l _ h3 g
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (qGoals_mem _ _ _ _ (Or.inl hg)))) G
  | .n::l, g0::r, h, g, hg, G => by
    simp only [run, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rcases List.mem_cons.1 hg with rfl | hg
    · have h1 := Nat.le_of_ble_eq_true h1
      split at h2
      · rename_i E he
        obtain ⟨q1, q2, -⟩ := G.q.2.2 (g.q-3) (by omega) E he
        simp only [nullE, Bool.or_eq_true] at h2
        rcases h2 with h2 | h2 <;> have := pnn_ok hu h2 <;>
          simp only [rotP, ev_neg, ev_sub, ev_add, ev_sm, hC, hS] at this <;> exfalso <;> linarith
      · cases h2
    · exact run_ok hu hC hS hR R0 B l r h3 g hg G
end Packing.Cert
