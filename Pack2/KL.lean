import Pack2.K6
/-! L 조각(`ell 1`)용 무게 증서 검산기. 조각은 도미노 둘의 합이고(변 0~3 과 4~7), 꺾인 귀 정사각형의 가운데가 원점이라 별 모양이다.
자리 i = 2j+b 는 「자리 j 가 부분 b 안에 있다」는 뜻이다. 그릇은 볼록한 것만 받는다. -/
namespace Packing.K
open Real
open Packing.Cert (small_all Grow)
variable {F : Fd}

def halfA (p : Prob F) : Prob F := {p with edges := p.edges.take 4}
def halfB (p : Prob F) : Prob F := {p with edges := p.edges.drop 4}
def Lset (p : Prob F) : Set ℂ := Kset (halfA p) ∪ Kset (halfB p)

/-! ## 계산하는 쪽 -/
structure GoalL where
  ins : List Nat
  outs : List (Nat × Nat)
def conL (p : Prob F) (A : Arc F) (g : GoalL) : Ref → Option (Con F)
  | .wall a v => match p.walls[a]?, p.verts[v]? with
    | some N, some V => some (wallCon p A N.1 N.2.1 N.2.2 V)
    | _, _ => none
  | .inn j e => match memN (Nat.add (Nat.mul 2 j) (Nat.div e 4)) g.ins, p.edges[e]?, p.sites[j]? with
    | true, some E, some s => some (innCon p A E s.1)
    | _, _, _ => none
  | .out j e => match memO j e g.outs, p.edges[e]?, p.sites[j]? with
    | true, some E, some s => some (outCon true p A E s.1)
    | _, _, _ => none
  | _ => none
def wsumL (p : Prob F) : List Nat → Nat
  | [] => 0
  | i::l => (match p.sites[Nat.div i 2]? with | some s => s.2 | none => 0) + wsumL p l
def runL (p : Prob F) (A : Arc F) : List Ins → List GoalL → Bool
  | [], [] => true
  | [], _::_ => false
  | _::_, [] => false
  | i::l, g::r => match i with
    | .w => Nat.ble p.need (wsumL p g.ins) && runL p A l r
    | .f a b c => (match conL p A g a, conL p A g b, conL p A g c with
        | some x, some y, some z => contra F x y z
        | _, _, _ => false) && runL p A l r
    | .s i => Nat.ble (Nat.div i 2+1) p.sites.length && !(memN (Nat.mul 2 (Nat.div i 2)) g.ins) && !(memN (Nat.mul 2 (Nat.div i 2)+1) g.ins) &&
        runL p A l (⟨i::g.ins, g.outs⟩ :: ⟨g.ins, (Nat.div i 2,4*Nat.mod i 2)::g.outs⟩ :: ⟨g.ins, (Nat.div i 2,4*Nat.mod i 2+1)::g.outs⟩ ::
          ⟨g.ins, (Nat.div i 2,4*Nat.mod i 2+2)::g.outs⟩ :: ⟨g.ins, (Nat.div i 2,4*Nat.mod i 2+3)::g.outs⟩ :: r)
    | .q => false
    | .n => false
def arcL (p : Prob F) (a : ArcC F) : Bool :=
  let A := mkArc F a.1 a.2.1
  fP F A.C fun C => fP F A.S fun S => fP F A.R fun R => runL p ⟨C, S, R⟩ a.2.2 [⟨[], []⟩]
def mirL (p q : Prob F) : Bool :=
  p.edges.all fun e => q.edges.any fun e' => zeq F (F.neg e.1) e'.1 && zeq F e.2.1 e'.2.1 && zeq F e.2.2 e'.2.2
def inK (p : Prob F) (V : F.α × F.α) : Bool :=
  p.edges.all fun e => F.nn (F.add (F.mul (F.z p.L) e.2.2) (F.neg (F.add (F.mul e.1 V.1) (F.mul e.2.1 V.2))))
def headL (p : Prob F) (n : Nat) : Bool :=
  Nat.ble 1 p.L && Nat.beq p.edges.length 8 && mirL (halfA p) (halfB p) && mirL (halfB p) (halfA p) && !p.ell &&
  symOK (halfA p) (F.z (-1), F.z 0) && symOK (halfB p) (F.z (-1), F.z 0) &&
  (p.edges.all fun e => F.pos e.2.2) && (p.walls.all fun N => F.pos (F.add (F.mul N.1 N.1) (F.mul N.2.1 N.2.1))) &&
  (p.verts.all fun V => inK (halfA p) V || inK (halfB p) V) && Nat.blt ((p.sites.map (·.2)).sum) (n*p.need)

/-! ## 뜻 -/
section
variable (p : Prob F) (C S R c1 c2 : ℝ)
def HasL (i : Nat) : Prop := i/2 < p.sites.length ∧ ∀ s, p.sites[i/2]? = some s → ∀ e E, p.edges[e]? = some E → e/4 = i%2 → Inn p C S R c1 c2 E s.1
def GoodL : Prop := ∃ T : List Nat, (T.map (·/2)).Nodup ∧ (∀ i ∈ T, HasL p C S R c1 c2 i) ∧ p.need ≤ wsumL p T
structure SatL (g : GoalL) : Prop where
  nd : (g.ins.map (·/2)).Nodup
  ins : ∀ i ∈ g.ins, HasL p C S R c1 c2 i
  outs : ∀ o ∈ g.outs, ∀ s E, p.sites[o.1]? = some s → p.edges[o.2]? = some E → ¬ Inn p C S R c1 c2 E s.1
def BaseL : Prop := ∀ N ∈ p.walls, ∀ V ∈ p.verts, Wal p C S R c1 c2 N.1 N.2.1 N.2.2 V
end
variable {p : Prob F} {A : Arc F} {u C S R c1 c2 : ℝ}
theorem conL_ok (hC : ev F A.C u = C) (hS : ev F A.S u = S) (hR : ev F A.R u = R) (R0 : 0 < R)
    (B : BaseL p C S R c1 c2) (h8 : p.edges.length = 8) {g : GoalL} (G : SatL p C S R c1 c2 g) : ∀ {r c}, conL p A g r = some c → c.holds u (p.L*R*c1) (p.L*R*c2)
  | .wall a v, c, h => by
    simp only [conL] at h; split at h
    · rename_i N V h1 h2; cases h
      exact wallCon_ok hC hS hR (B N (List.mem_of_getElem? h1) V (List.mem_of_getElem? h2))
    · cases h
  | .inn j e, c, h => by
    simp only [conL] at h; split at h
    · rename_i E s h1 h2 h3; cases h
      have h1 : 2*j+e/4 ∈ g.ins := memN_ok.1 h1
      have hl := (G.ins _ h1).2
      have e8 : e < 8 := by
        by_contra hh; rw [List.getElem?_eq_none (by omega)] at h2; cases h2
      have a1 : (2*j+e/4)/2 = j := by omega
      have a2 : e/4 = (2*j+e/4)%2 := by omega
      exact innCon_ok hC hS hR R0 (hl s (by rw [a1]; exact h3) e E h2 a2)
    · cases h
  | .out j e, c, h => by
    simp only [conL] at h; split at h
    · rename_i E s h1 h2 h3; cases h
      have := G.outs _ (memO_ok h1) s E h3 h2
      refine outCon_ok true hC hS hR R0 ?_ (fun _ => this)
      unfold Inn at this; exact (not_le.1 this).le
    · cases h
  | .qx _, _, h => by simp [conL] at h
  | .qy _, _, h => by simp [conL] at h
  | .qe _, _, h => by simp [conL] at h

theorem runL_ok (hu : 0 ≤ u) (hC : ev F A.C u = C) (hS : ev F A.S u = S) (hR : ev F A.R u = R) (R0 : 0 < R)
    (B : BaseL p C S R c1 c2) (h8 : p.edges.length = 8) : ∀ l gs, runL p A l gs = true → ∀ g ∈ gs, SatL p C S R c1 c2 g → GoodL p C S R c1 c2
  | [], [], _, g, hg, _ => by cases hg
  | [], _::_, h, _, _, _ => by cases h
  | _::_, [], h, _, _, _ => by cases h
  | .w::l, g0::r, h, g, hg, G => by
    simp only [runL, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hg with rfl | hg
    · exact ⟨g.ins, G.nd, G.ins, Nat.le_of_ble_eq_true h.1⟩
    · exact runL_ok hu hC hS hR R0 B h8 l r h.2 g hg G
  | .f a b c::l, g0::r, h, g, hg, G => by
    simp only [runL, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hg with rfl | hg
    · have h1 := h.1; split at h1
      · rename_i x y z e1 e2 e3
        exact (contra_ok hu h1 (conL_ok hC hS hR R0 B h8 G e1) (conL_ok hC hS hR R0 B h8 G e2) (conL_ok hC hS hR R0 B h8 G e3)).elim
      · cases h1
    · exact runL_ok hu hC hS hR R0 B h8 l r h.2 g hg G
  | .q::l, g0::r, h, g, hg, G => by simp [runL] at h
  | .n::l, g0::r, h, g, hg, G => by simp [runL] at h
  | .s i::l, g0::r, h, g, hg, G => by
    simp only [runL, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨h1, h2⟩, h2'⟩, h3⟩ := h
    have h1 : i/2 < p.sites.length := Nat.le_of_ble_eq_true h1
    change memN (2*(i/2)) g0.ins = false at h2; change memN (2*(i/2)+1) g0.ins = false at h2'
    have h2 : 2*(i/2) ∉ g0.ins := fun k => by rw [memN_ok.2 k] at h2; cases h2
    have h2' : 2*(i/2)+1 ∉ g0.ins := fun k => by rw [memN_ok.2 k] at h2'; cases h2'
    change runL p A l (⟨i::g0.ins, g0.outs⟩ :: ⟨g0.ins, (i/2,4*(i%2))::g0.outs⟩ :: ⟨g0.ins, (i/2,4*(i%2)+1)::g0.outs⟩ ::
          ⟨g0.ins, (i/2,4*(i%2)+2)::g0.outs⟩ :: ⟨g0.ins, (i/2,4*(i%2)+3)::g0.outs⟩ :: r) = true at h3
    rcases List.mem_cons.1 hg with rfl | hg
    · by_cases H : HasL p C S R c1 c2 i
      · refine runL_ok hu hC hS hR R0 B h8 l _ h3 _ (List.mem_cons_self ..) ⟨?_, ?_, G.outs⟩
        · refine List.nodup_cons.2 ⟨fun hj => ?_, G.nd⟩
          obtain ⟨k, hk, e⟩ := List.mem_map.1 hj
          have e : k/2 = i/2 := e
          rcases (by omega : k = 2*(i/2) ∨ k = 2*(i/2)+1) with e | e
          · rw [e] at hk; exact h2 hk
          · rw [e] at hk; exact h2' hk
        · intro k hk; rcases List.mem_cons.1 hk with rfl | hk
          · exact H
          · exact G.ins k hk
      · have : ∃ (e : Nat) (E : F.α × F.α × F.α), p.edges[e]? = some E ∧ e/4 = i%2 ∧ ¬ Inn p C S R c1 c2 E (p.sites[i/2]).1 := by
          by_contra hc; push Not at hc
          refine H ⟨h1, fun s hs e E hE he => ?_⟩
          rw [List.getElem?_eq_getElem h1] at hs; cases hs
          exact hc e E hE he
        obtain ⟨e, E, he, h4, hE⟩ := this
        have sat : SatL p C S R c1 c2 ⟨g.ins, (i/2,e)::g.outs⟩ := ⟨G.nd, G.ins, fun o ho s E' h5 h6 => by
          rcases List.mem_cons.1 ho with rfl | ho
          · simp only at h5 h6
            rw [he] at h6; cases h6; rw [List.getElem?_eq_getElem h1] at h5; cases h5; exact hE
          · exact G.outs o ho s E' h5 h6⟩
        refine runL_ok hu hC hS hR R0 B h8 l _ h3 _ ?_ sat
        rcases (by omega : e = 4*(i%2) ∨ e = 4*(i%2)+1 ∨ e = 4*(i%2)+2 ∨ e = 4*(i%2)+3) with e | e | e | e <;> rw [e] <;> simp
    · exact runL_ok hu hC hS hR R0 B h8 l _ h3 g (by simp [hg]) G

/-- 별 모양 조각의 무게 정리(`not_fits_of_weights` 에서 볼록성 대신 안쪽으로 줄이는 성질만 쓴다) -/
theorem not_fits_star {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} (hK : ∀ t : ℝ, 0 < t → t < 1 → ∀ x ∈ K, t • x ∈ interior K) {B : ℝ → Set E} {σ : ℝ}
    (hB : ∀ s, 0 < s → s < σ → ∀ x ∈ B s, (σ/s) • x ∈ B σ) {ι : Type*} [DecidableEq ι] (I : Finset ι) (site : ι → E) (w : ι → ℕ)
    {need n : ℕ} (tot : ∑ j ∈ I, w j < n*need)
    (core : ∀ f : E ≃ᵢ E, (∃ r : ℝ, 1 < r ∧ ∀ x ∈ K, f 0 + r • (f x - f 0) ∈ B σ) → ∃ T ⊆ I, (∀ j ∈ T, site j ∈ f '' K) ∧ need ≤ ∑ j ∈ T, w j)
    {s : ℝ} (hs0 : 0 < s) (hs : s < σ) : ¬ Fits n K (B s) := by
  rintro ⟨f, hin, hd⟩
  set l := σ/s with hl
  have hl1 : 1 < l := (one_lt_div hs0).2 hs
  have l0 : 0 < l := by linarith
  have li : l⁻¹ < 1 := inv_lt_one_of_one_lt₀ hl1
  have key : ∀ i, ∃ T ⊆ I, (∀ j ∈ T, l⁻¹ • site j ∈ interior (f i '' K)) ∧ need ≤ ∑ j ∈ T, w j := by
    intro i
    let g : E ≃ᵢ E := (f i).trans (IsometryEquiv.addRight ((l-1) • f i 0))
    have hg : ∀ x, g x = l • f i (l⁻¹ • x) := by
      intro x
      change f i x + (l-1) • f i 0 = _
      rw [iso_smul, smul_add, smul_smul, smul_smul, mul_inv_cancel₀ l0.ne', one_smul, mul_sub, mul_one, mul_inv_cancel₀ l0.ne']
    obtain ⟨T, hT, hj, hw⟩ := core g ⟨l, hl1, fun x hx => by
      have e : g 0 + l • (g x - g 0) = l • f i x := by
        change (f i 0 + (l-1) • f i 0) + l • ((f i x + (l-1) • f i 0) - (f i 0 + (l-1) • f i 0)) = _
        module
      rw [e]; exact hB s hs0 hs _ (hin i ⟨x, hx, rfl⟩)⟩
    refine ⟨T, hT, fun j hjT => ?_, hw⟩
    obtain ⟨x, hx, hxj⟩ := hj j hjT
    have := (f i).toHomeomorph.image_interior K
    change f i '' interior K = interior (f i '' K) at this
    rw [← this]
    exact ⟨_, hK _ (inv_pos.2 l0) li x hx, by rw [← hxj, hg, smul_smul, inv_mul_cancel₀ l0.ne', one_smul]⟩
  choose T hT hj hw using key
  have dis : ∀ a ∈ (Finset.univ : Finset (Fin n)), ∀ b ∈ (Finset.univ : Finset (Fin n)), a ≠ b → Disjoint (T a) (T b) := by
    intro a _ b _ hab
    rw [Finset.disjoint_left]
    exact fun j ha hb => (Set.disjoint_left.1 (hd a b hab)) (hj a j ha) (hj b j hb)
  have h1 : n*need ≤ ∑ i : Fin n, ∑ j ∈ T i, w j := by
    calc n*need = ∑ _i : Fin n, need := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => hw i
  rw [← Finset.sum_biUnion dis] at h1
  have h2 : ∑ j ∈ Finset.univ.biUnion T, w j ≤ ∑ j ∈ I, w j :=
    Finset.sum_le_sum_of_subset (Finset.biUnion_subset.2 fun i _ => hT i)
  omega

theorem halfA_mem {p : Prob F} {e} (h : e ∈ (halfA p).edges) : e ∈ p.edges := List.mem_of_mem_take h
theorem halfB_mem {p : Prob F} {e} (h : e ∈ (halfB p).edges) : e ∈ p.edges := List.mem_of_mem_drop h
theorem Lstar {p : Prob F} (h : ∀ e ∈ p.edges, 0 < F.v e.2.2) (t : ℝ) (t0 : 0 < t) (t1 : t < 1) (x : ℂ) (hx : x ∈ Lset p) : t • x ∈ interior (Lset p) := by
  have one : ∀ q : Prob F, (∀ e ∈ q.edges, 0 < F.v e.2.2) → x ∈ Kset q → t • x ∈ interior (Kset q) := fun q hq hx =>
    (Kset_convex q).combo_self_interior_subset_interior t0.le (sub_pos.2 t1) (by ring)
      ⟨t • x, ⟨x, hx, rfl⟩, (1-t) • (0:ℂ), ⟨0, Kset_zero hq, rfl⟩, by simp⟩
  rcases hx with hx | hx
  · exact interior_mono Set.subset_union_left (one _ (fun e he => h e (halfA_mem he)) hx)
  · exact interior_mono Set.subset_union_right (one _ (fun e he => h e (halfB_mem he)) hx)

/-- 놓인 조각의 점은 합동 변환의 상에 든다. 뒤집으면 두 부분이 서로 바뀐다 -/
theorem mem_of_PlL {p : Prob F} (hm : mirL (halfA p) (halfB p) = true) (hm' : mirL (halfB p) (halfA p) = true) (f : ℂ ≃ᵢ ℂ) :
    ∃ m k c1 c2 : ℝ, (0 < k ∨ (k = 0 ∧ 0 < m)) ∧ f 0 = ⟨c1, c2⟩ ∧
    ∀ x y, Pl (halfA p) m k c1 c2 x y ∨ Pl (halfB p) m k c1 c2 x y → (⟨x, y⟩ : ℂ) ∈ f '' Lset p := by
  obtain ⟨b, t, c, h⟩ := iso_move f
  have key : ∃ m k : ℝ, (0 < k ∨ (k = 0 ∧ 0 < m)) ∧ m^2-k^2 = cos t ∧ 2*m*k = sin t ∧ m^2+k^2 = 1 := by
    have a1 : cos (t/2)^2 - sin (t/2)^2 = cos t := by
      have h1 := cos_two_mul (t/2); rw [mul_div_cancel₀ t two_ne_zero] at h1
      have h2 := cos_sq_add_sin_sq (t/2); linarith
    have a2 : 2*cos (t/2)*sin (t/2) = sin t := by
      have := sin_two_mul (t/2); rw [mul_div_cancel₀ t two_ne_zero] at this; rw [this]; ring
    have a3 := cos_sq_add_sin_sq (t/2)
    rcases lt_trichotomy (sin (t/2)) 0 with h | h | h
    · exact ⟨-cos (t/2), -sin (t/2), Or.inl (by linarith), by linarith [a1], by linarith [a2], by linarith [a3]⟩
    · rcases lt_trichotomy (cos (t/2)) 0 with h' | h' | h'
      · exact ⟨-cos (t/2), -sin (t/2), Or.inr ⟨by rw [h, neg_zero], by linarith⟩, by linarith [a1], by linarith [a2], by linarith [a3]⟩
      · rw [h, h'] at a3; norm_num at a3
      · exact ⟨cos (t/2), sin (t/2), Or.inr ⟨h, h'⟩, a1, a2, a3⟩
    · exact ⟨cos (t/2), sin (t/2), Or.inl h, a1, a2, a3⟩
  obtain ⟨m, k, hk, e1, e2, e3⟩ := key
  have f0 : f 0 = ⟨c.1, c.2⟩ := by
    apply xy.injective; rw [h]; cases b <;> simp [xy_apply, Oct4.move]
  refine ⟨m, k, c.1, c.2, hk, f0, fun x y hP => ?_⟩
  have hu := cos_sq_add_sin_sq t
  set X := cos t*(x-c.1) + sin t*(y-c.2) with hX
  set Y := cos t*(y-c.2) - sin t*(x-c.1) with hY
  have hK : ∀ q : Prob F, Pl q m k c.1 c.2 x y → ∀ e ∈ q.edges, F.v e.1*X + F.v e.2.1*Y ≤ F.v e.2.2 := fun q hP e he => by
    have := hP e he; rw [e1, e2, e3] at this; rw [hX, hY]; linarith
  have flip : ∀ q q' : Prob F, mirL q' q = true → Pl q m k c.1 c.2 x y → (⟨-X, Y⟩ : ℂ) ∈ Kset q' := fun q q' hm hP e he => by
    simp only [mirL, List.all_eq_true, List.any_eq_true, Bool.and_eq_true] at hm
    obtain ⟨e', he', ⟨h1, h2⟩, h3⟩ := hm e he
    have := hK q hP e' he'
    rw [← zeq_ok h1, ← zeq_ok h2, ← zeq_ok h3, F.v_neg] at this
    simp only; linarith
  refine ⟨⟨if b then -X else X, Y⟩, ?_, ?_⟩
  · cases b
    · exact hP.imp (hK _) (hK _)
    · rcases hP with hP | hP
      · exact Or.inr (flip _ _ hm' hP)
      · exact Or.inl (flip _ _ hm hP)
  · apply xy.injective
    rw [h]; simp only [xy_apply, Oct4.move]
    have r1 : c.1 + (cos t*X - sin t*Y) = x := by rw [hX, hY]; linear_combination (x-c.1)*hu
    have r2 : c.2 + (sin t*X + cos t*Y) = y := by rw [hX, hY]; linear_combination (y-c.2)*hu
    cases b <;> simp only [ite_true, Bool.false_eq_true, ite_false, neg_neg, r1, r2]

theorem coreL {p : Prob F} {n : Nat} {arcs : List (ArcC F)} (hh : headL p n = true)
    (hc : chain F ((F.z 1),(F.z 0)) (F.z (-1), F.z 0) arcs = true) (ha : ∀ a ∈ arcs, arcL p a = true) (f : ℂ ≃ᵢ ℂ)
    (hf : ∃ r : ℝ, 1 < r ∧ ∀ x ∈ Lset p, f 0 + r • (f x - f 0) ∈ Cset p) :
    ∃ T ⊆ Finset.range p.sites.length, (∀ j ∈ T, siteC p j ∈ f '' Lset p) ∧ p.need ≤ ∑ j ∈ T, siteW p j := by
  simp only [headL, Bool.and_eq_true] at hh
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hL, h8⟩, hm⟩, hm'⟩, -⟩, hsA⟩, hsB⟩, hE⟩, hN⟩, hV⟩, -⟩ := hh
  have h8 : p.edges.length = 8 := Nat.eq_of_beq_eq_true h8
  obtain ⟨r, r1, hf⟩ := hf
  have L0 : (0:ℝ) < p.L := by exact_mod_cast Nat.le_of_ble_eq_true hL
  set H : F.α × F.α := (F.z (-1), F.z 0) with hHd
  have vm : F.v H.1 = -1 := by simp [hHd, F.v_z]
  have v0 : F.v H.2 = 0 := by simp [hHd, F.v_z]
  have c1p : cpow F H 1 = cmul F H ((F.z 1),(F.z 0)) := rfl
  have hz : F.v (cpow F H 1).2 = 0 := by rw [c1p]; simp [cmul, F.v_add, F.v_mul, F.v_z, v0]
  have hn : F.v (cpow F H 1).1 < 0 := by rw [c1p]; simp [cmul, F.v_add, F.v_neg, F.v_mul, F.v_z, vm, v0]
  obtain ⟨m0, k0, c1, c2, hk, f0, hmem⟩ := mem_of_PlL hm hm' f
  have hH : 0 < F.v H.2 ∨ (F.v H.2 = 0 ∧ F.v H.1 < 0) := Or.inr ⟨v0, by rw [vm]; norm_num⟩
  have h2 : 0 < (F.v H.1)^2+(F.v H.2)^2 := by rw [vm, v0]; norm_num
  obtain ⟨N, a, ha', t, u, t0, u0, em, ek, w2⟩ := cover F hH hz hn hc hk
  obtain ⟨eC, eS, eR⟩ := mkArc_ok F a.1 a.2.1 u
  set m := F.v a.1.1 + u*F.v a.2.1.1; set k := F.v a.1.2 + u*F.v a.2.1.2
  have hin : ∀ x y, Pl (halfA p) m k c1 c2 x y ∨ Pl (halfB p) m k c1 c2 x y → (⟨x, y⟩ : ℂ) ∈ f '' Lset p := fun x y h => by
    refine hmem x y (h.imp (fun h => Pl_back hsA h2 N ?_) (fun h => Pl_back hsB h2 N ?_)) <;>
      (rw [em, ek]; exact Pl_scale t0 h)
  have R0 : 0 < m^2+k^2 := by
    rcases eq_or_ne m 0 with h | h
    · rcases eq_or_ne k 0 with h' | h'
      · rw [h, mul_zero] at em; rw [h', mul_zero] at ek; rw [em, ek] at w2; norm_num at w2
      · positivity
    · positivity
  have hf' : ∀ x y : ℝ, (⟨x, y⟩ : ℂ) ∈ f '' Lset p → (⟨c1 + r*(x-c1), c2 + r*(y-c2)⟩ : ℂ) ∈ Cset p := fun x y ⟨z, hz, e⟩ => by
    have := hf z hz
    rw [e, f0] at this
    convert this using 1
    apply Complex.ext <;> simp
  have cen : ∀ N1 N2 H : ℝ, 0 < N1^2+N2^2 → (∀ x y : ℝ, Pl (halfA p) m k c1 c2 x y → N1*(c1 + r*(x-c1)) + N2*(c2 + r*(y-c2)) ≤ H) →
      N1*c1 + N2*c2 < H := fun N1 N2 H hN h => by
    obtain ⟨T, T0, hT⟩ := small_all ((halfA p).edges.map fun e => (F.v e.1*(m^2-k^2) - F.v e.2.1*(2*m*k), F.v e.1*(2*m*k) + F.v e.2.1*(m^2-k^2),
      F.v e.2.2*(m^2+k^2))) (fun e δ => δ*(e.1*N1+e.2.1*N2) ≤ e.2.2) (by
        simp only [List.forall_mem_map]; intro e he
        have h0 := mul_pos (F.pos_ok ((List.all_eq_true.1 hE) e (halfA_mem he))) R0
        set a := (F.v e.1*(m^2-k^2) - F.v e.2.1*(2*m*k))*N1 + (F.v e.1*(2*m*k) + F.v e.2.1*(m^2-k^2))*N2
        refine ⟨F.v e.2.2*(m^2+k^2)/(|a|+1), by positivity, fun δ d0 hd => ?_⟩
        rw [le_div_iff₀ (by positivity)] at hd
        have := mul_le_mul_of_nonneg_left (le_abs_self a) d0.le
        linarith)
    have hT := hT T T0 le_rfl; simp only [List.forall_mem_map] at hT
    have := h (c1+T*N1) (c2+T*N2) fun e he => by have := hT e he; linarith
    have p1 : 0 < r*T*(N1^2+N2^2) := by positivity
    nlinarith
  have str : ∀ N1 N2 H v1 v2 : ℝ, N1*c1 + N2*c2 < H → N1*(c1+r*v1) + N2*(c2+r*v2) ≤ H → N1*(c1+v1) + N2*(c2+v2) < H := fun N1 N2 H v1 v2 h1 h2 => by
    by_contra hc; push Not at hc
    have : 0 < N1*v1+N2*v2 := by linarith
    nlinarith
  have vtx1 : ∀ q : Prob F, q.L = p.L → ∀ V, inK q V = true → Pl q m k c1 c2 (c1 + (F.v V.1*(m^2-k^2) - F.v V.2*(2*m*k))/(p.L*(m^2+k^2))) (c2 + (F.v V.1*(2*m*k) + F.v V.2*(m^2-k^2))/(p.L*(m^2+k^2))) := fun q hq V hV e he => by
    simp only [inK, List.all_eq_true] at hV
    have := F.nn_ok (hV e he)
    simp only [F.v_add, F.v_neg, F.v_mul, F.v_z, hq] at this; push_cast at this
    have e0 : (F.v e.1*(m^2-k^2) - F.v e.2.1*(2*m*k))*(c1 + (F.v V.1*(m^2-k^2) - F.v V.2*(2*m*k))/(p.L*(m^2+k^2))-c1)
      + (F.v e.1*(2*m*k) + F.v e.2.1*(m^2-k^2))*(c2 + (F.v V.1*(2*m*k) + F.v V.2*(m^2-k^2))/(p.L*(m^2+k^2))-c2)
      = (F.v e.1*F.v V.1 + F.v e.2.1*F.v V.2)*(m^2+k^2)/p.L := by field_simp; ring
    rw [e0, div_le_iff₀ L0]
    have := mul_nonneg this R0.le; linarith
  have vtxP : ∀ V ∈ p.verts, Pl (halfA p) m k c1 c2 (c1 + (F.v V.1*(m^2-k^2) - F.v V.2*(2*m*k))/(p.L*(m^2+k^2))) (c2 + (F.v V.1*(2*m*k) + F.v V.2*(m^2-k^2))/(p.L*(m^2+k^2)))
      ∨ Pl (halfB p) m k c1 c2 (c1 + (F.v V.1*(m^2-k^2) - F.v V.2*(2*m*k))/(p.L*(m^2+k^2))) (c2 + (F.v V.1*(2*m*k) + F.v V.2*(m^2-k^2))/(p.L*(m^2+k^2))) := fun V hv => by
    have := (List.all_eq_true.1 hV) V hv
    rw [Bool.or_eq_true] at this
    exact this.imp (vtx1 (halfA p) rfl V) (vtx1 (halfB p) rfl V)
  have wal : ∀ N1 N2 H : F.α, ∀ V : F.α × F.α, F.v N1*(c1 + (F.v V.1*(m^2-k^2) - F.v V.2*(2*m*k))/(p.L*(m^2+k^2))) +
      F.v N2*(c2 + (F.v V.1*(2*m*k) + F.v V.2*(m^2-k^2))/(p.L*(m^2+k^2))) < F.v H →
      Wal p (m^2-k^2) (2*m*k) (m^2+k^2) c1 c2 N1 N2 H V := fun N1 N2 H V h => by
    unfold Wal
    have := mul_lt_mul_of_pos_left h (mul_pos L0 R0)
    have e0 : (p.L*(m^2+k^2))*(F.v N1*(c1 + (F.v V.1*(m^2-k^2) - F.v V.2*(2*m*k))/(p.L*(m^2+k^2))) +
      F.v N2*(c2 + (F.v V.1*(2*m*k) + F.v V.2*(m^2-k^2))/(p.L*(m^2+k^2)))) =
      F.v N1*(p.L*(m^2+k^2)*c1 + (F.v V.1*(m^2-k^2) - F.v V.2*(2*m*k))) + F.v N2*(p.L*(m^2+k^2)*c2 + (F.v V.1*(2*m*k) + F.v V.2*(m^2-k^2))) := by
      field_simp
    linarith
  have base : BaseL p (m^2-k^2) (2*m*k) (m^2+k^2) c1 c2 := by
    refine fun N hNm V hv => wal _ _ _ _ (str _ _ _ _ _ (cen _ _ _ ?_ fun x y h => (hf' x y (hin x y (Or.inl h))).1 N hNm) ?_)
    · have := F.pos_ok ((List.all_eq_true.1 hN) N hNm); simp only [F.v_add, F.v_mul] at this; linarith
    · have := (hf' _ _ (hin _ _ (vtxP V hv))).1 N hNm; simpa only [add_sub_cancel_left] using this
  have ok : runL p (mkArc F a.1 a.2.1) a.2.2 [⟨[], []⟩] = true := by have := ha a ha'; simpa only [arcL, fP_eq] using this
  obtain ⟨T, nd, hT, hw⟩ := runL_ok u0 eC eS eR R0 base h8 _ _ ok _ (List.mem_singleton.2 rfl)
    ⟨List.nodup_nil, (by intro _ h; cases h), (by intro _ h; cases h)⟩
  refine ⟨(T.map (·/2)).toFinset, fun j hj => ?_, fun j hj => ?_, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hj)
    exact Finset.mem_range.2 (hT i hi).1
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hj)
    obtain ⟨h1, h3⟩ := hT i hi
    have h3 := h3 _ (List.getElem?_eq_getElem h1)
    simp only [siteC, List.getElem?_eq_getElem h1]
    have pt : ∀ e E, p.edges[e]? = some E → e/4 = i%2 → (F.v E.1*(m^2-k^2) - F.v E.2.1*(2*m*k))*(F.v (p.sites[i/2]).1.1/p.L-c1) +
        (F.v E.1*(2*m*k) + F.v E.2.1*(m^2-k^2))*(F.v (p.sites[i/2]).1.2/p.L-c2) ≤ F.v E.2.2*(m^2+k^2) := fun e E he h4 => by
      have := h3 e E he h4; unfold Inn at this
      have e0 : (F.v E.1*(m^2-k^2) - F.v E.2.1*(2*m*k))*(F.v (p.sites[i/2]).1.1/p.L-c1) +
        (F.v E.1*(2*m*k) + F.v E.2.1*(m^2-k^2))*(F.v (p.sites[i/2]).1.2/p.L-c2) =
        ((F.v E.1*(m^2-k^2) - F.v E.2.1*(2*m*k))*(F.v (p.sites[i/2]).1.1-p.L*c1) +
        (F.v E.1*(2*m*k) + F.v E.2.1*(m^2-k^2))*(F.v (p.sites[i/2]).1.2-p.L*c2))/p.L := by field_simp
      rw [e0, div_le_iff₀ L0]; linarith
    refine hin _ _ ?_
    rcases Nat.mod_two_eq_zero_or_one i with hb | hb
    · refine Or.inl fun E hE => ?_
      obtain ⟨e, he⟩ := List.getElem?_of_mem hE
      change (p.edges.take 4)[e]? = some E at he
      rw [List.getElem?_take] at he
      split at he
      · exact pt e E he (by omega)
      · cases he
    · refine Or.inr fun E hE => ?_
      obtain ⟨e, he⟩ := List.getElem?_of_mem hE
      change (p.edges.drop 4)[e]? = some E at he
      rw [List.getElem?_drop] at he
      have : 4+e < 8 := by
        by_contra hh; rw [List.getElem?_eq_none (by omega)] at he; cases he
      exact pt (4+e) E he (by omega)
  · rw [List.sum_toFinset _ nd]
    have : ∀ T, wsumL p T = ((T.map (·/2)).map (siteW p)).sum := by
      intro T; induction T with
      | nil => rfl
      | cons a l ih => simp only [wsumL, List.map_cons, List.sum_cons, ih]; rfl
    rw [← this]; exact hw

theorem lowerL {p : Prob F} {n : Nat} {arcs : List (ArcC F)} (hh : headL p n = true)
    (hc : chain F ((F.z 1),(F.z 0)) (F.z (-1), F.z 0) arcs = true) (ha : ∀ a ∈ arcs, arcL p a = true)
    {K : Set ℂ} (hK : K = Lset p) {B : ℝ → Set ℂ} (g : Grow B) {σ : ℝ} (hB : B σ ⊆ Cset p) (σ0 : 0 < σ)
    {s : ℝ} (h : Fits n K (B s)) : σ ≤ s := by
  subst hK
  by_contra hs; push Not at hs
  have hh' := hh
  simp only [headL, Bool.and_eq_true] at hh'
  obtain ⟨⟨⟨⟨-, he⟩, -⟩, -⟩, tot⟩ := hh'
  have tot := Nat.lt_of_lt_of_eq (Nat.le_of_ble_eq_true tot) rfl
  obtain ⟨f, h1, h2⟩ := h
  have h : Fits n (Lset p) (B (max s (σ/2))) := ⟨f, fun i => (h1 i).trans (g.mono _ _ (le_max_left ..)), h2⟩
  refine not_fits_star (Lstar fun e h => F.pos_ok ((List.all_eq_true.1 he) e h)) (B := B) (σ := σ) ?_
    (Finset.range p.sites.length) (siteC p) (siteW p) (need := p.need) (n := n) ?_ (fun f ⟨r, r1, hf⟩ => coreL hh hc ha f ⟨r, r1, fun x hx => hB (hf x hx)⟩)
    (lt_max_of_lt_right (by linarith)) (max_lt hs (by linarith)) h
  · intro s h0 _ x hx
    have := g.sc (σ/s) s h0 (div_pos σ0 h0) x hx
    rwa [div_mul_cancel₀ _ h0.ne'] at this
  · have e : ∑ j ∈ Finset.range p.sites.length, siteW p j = (p.sites.map (·.2)).sum := sum_sites p.sites
    rw [e]; exact tot

/-! ## 배치 -/
def apartX (p q : Prob F) (D : Nat) (P Q : Pose F) : Bool :=
  p.edges.any fun e => let r := side p D P e
    F.pos (dot F r.1 r.2.1 r.1 r.2.1) && sup q D Q (F.neg r.1) (F.neg r.2.1) (F.neg r.2.2)
def apartL (p : Prob F) (D : Nat) (P Q : Pose F) : Bool :=
  let a := halfA p; let b := halfB p
  let t := fun x y => apartX x y D P Q || apartX y x D Q P
  t a a && t a b && t b a && t b b
def pairsL (p : Prob F) (D : Nat) : List (Pose F) → Bool
  | [] => true
  | P::l => (l.all fun Q => apartL p D P Q) && pairsL p D l
def placeL (p : Prob F) (D : Nat) (l : List (Pose F)) : Bool :=
  Nat.ble 1 D && !p.ell && l.all (fun P => poseOK (halfA p) D P && poseOK (halfB p) D P) && pairsL p D l

noncomputable def img (D : Nat) (P : Pose F) (K : Set ℂ) : Set ℂ := (fun z => (⟨px D P z, py D P z⟩ : ℂ)) '' K
theorem apartX_ok {p q : Prob F} {D : Nat} {P Q : Pose F} (hD : 0 < (D:ℝ)) (hR : 0 < F.v P.R) (hu : F.v P.C^2+F.v P.S^2 = F.v P.R^2) (hR' : 0 < F.v Q.R)
    (h : apartX p q D P Q = true) : Disjoint (interior (img D P (Kset p))) (interior (img D Q (Kset q))) := by
  simp only [apartX, List.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨e, he, h1, h2⟩ := h
  have h1 := F.pos_ok h1; rw [val_dot] at h1
  rw [Set.disjoint_left]
  intro z hz hz'
  have a1 := half_int (c := F.v (side p D P e).2.2/D) (by linarith : 0 < (F.v (side p D P e).1)^2+(F.v (side p D P e).2.1)^2)
    (by rintro _ ⟨w, hw, rfl⟩; exact side_ok hD hR hu he hw) hz
  obtain ⟨w, hw, rfl⟩ := interior_subset hz'
  have := sup_ok hD hR' h2 hw
  simp only [F.v_neg] at this
  rw [neg_div] at this; simp only at a1; linarith
theorem open_pick {V X Y : Set ℂ} (hV : IsOpen V) (hn : V.Nonempty) (hs : V ⊆ X ∪ Y) (hX : IsClosed X) :
    ∃ W, IsOpen W ∧ W.Nonempty ∧ W ⊆ V ∧ (W ⊆ interior X ∨ W ⊆ interior Y) := by
  by_cases h : V ⊆ X
  · exact ⟨V, hV, hn, le_rfl, Or.inl (hV.subset_interior_iff.2 h)⟩
  · obtain ⟨x, hx, hx'⟩ := Set.not_subset.1 h
    have o : IsOpen (V \ X) := hV.sdiff hX
    exact ⟨V \ X, o, ⟨x, hx, hx'⟩, Set.sdiff_subset, Or.inr (o.subset_interior_iff.2 fun y hy => (hs hy.1).resolve_left hy.2)⟩
theorem disj_union {A B C D : Set ℂ} (hA : IsClosed A) (hC : IsClosed C) (h1 : Disjoint (interior A) (interior C)) (h2 : Disjoint (interior A) (interior D))
    (h3 : Disjoint (interior B) (interior C)) (h4 : Disjoint (interior B) (interior D)) : Disjoint (interior (A ∪ B)) (interior (C ∪ D)) := by
  rw [Set.disjoint_iff_inter_eq_empty]
  by_contra hne
  obtain ⟨W, o, n, s, h⟩ := open_pick (isOpen_interior.inter isOpen_interior) (Set.nonempty_iff_ne_empty.2 hne) (Set.inter_subset_left.trans interior_subset) hA
  obtain ⟨W', -, ⟨x, hx⟩, s', h'⟩ := open_pick o n ((s.trans Set.inter_subset_right).trans interior_subset) hC
  rcases h with h | h <;> rcases h' with h' | h'
  · exact Set.disjoint_left.1 h1 (h (s' hx)) (h' hx)
  · exact Set.disjoint_left.1 h2 (h (s' hx)) (h' hx)
  · exact Set.disjoint_left.1 h3 (h (s' hx)) (h' hx)
  · exact Set.disjoint_left.1 h4 (h (s' hx)) (h' hx)
theorem Kset_closed (p : Prob F) : IsClosed (Kset p) := by
  have : Kset p = ⋂ e ∈ {e | e ∈ p.edges}, {z : ℂ | F.v e.1*z.re + F.v e.2.1*z.im ≤ F.v e.2.2} := by ext; simp [Kset]
  rw [this]
  exact isClosed_biInter fun e _ => isClosed_le (by fun_prop) (by fun_prop)
theorem pairsL_ok {p : Prob F} {D : Nat} : ∀ {l : List (Pose F)}, pairsL p D l = true → ∀ i j : Fin l.length, i < j → apartL p D l[i] l[j] = true
  | [], _, i, _, _ => i.elim0
  | P::l, h, i, j, hij => by
    simp only [pairsL, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨j, hj⟩ := j; obtain ⟨i, hi⟩ := i
    cases j with
    | zero => exact absurd hij (Nat.not_lt_zero _)
    | succ j =>
      cases i with
      | zero => exact h.1 _ (List.getElem_mem (by simpa using hj))
      | succ i => exact pairsL_ok h.2 ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩ (by simpa [Fin.lt_def] using hij)
theorem upperL {p : Prob F} {D : Nat} {l : List (Pose F)} (h : placeL p D l = true) : Fits l.length (Lset p) (Cset p) := by
  simp only [placeL, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hD, hell⟩, hP⟩, hpair⟩ := h
  have hD : 0 < (D:ℝ) := by exact_mod_cast Nat.le_of_ble_eq_true hD
  have u : ∀ P ∈ l, 0 < F.v P.R ∧ F.v P.C^2+F.v P.S^2 = F.v P.R^2 := fun P hp => by
    have := (hP P hp).1; simp only [poseOK, Bool.and_eq_true] at this
    have h2 := zeq_ok this.1.1.2; rw [val_dot, F.v_mul] at h2
    exact ⟨F.pos_ok this.1.1.1, by linarith⟩
  have key : ∀ i : Fin l.length, ∃ f : ℂ ≃ᵢ ℂ, ∀ K, f '' K = img D l[i] K := fun i => by
    obtain ⟨f, hf⟩ := pose_iso (D := D) (u _ (List.getElem_mem i.2)).1 (u _ (List.getElem_mem i.2)).2
    exact ⟨f, fun K => Set.image_congr fun z _ => hf z⟩
  choose f hf using key
  have ins : ∀ q : Prob F, q.walls = p.walls → ∀ P ∈ l, poseOK q D P = true → img D P (Kset q) ⊆ Cset p := fun q hq P hp h => by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hR, hu⟩ := u _ hp
    simp only [poseOK, Bool.and_eq_true, List.all_eq_true] at h
    refine ⟨fun N hN => ?_, fun h' => by rw [h'] at hell; cases hell⟩
    have := sup_ok hD hR (h.1.2 N (by rw [hq]; exact hN)) hz
    rw [F.v_mul, F.v_z] at this; push_cast at this; rwa [mul_div_cancel_left₀ _ hD.ne'] at this
  have cl : ∀ (i : Fin l.length) (q : Prob F), IsClosed (img D l[i] (Kset q)) := fun i q => by
    rw [← hf i]; exact (f i).toHomeomorph.isClosedMap _ (Kset_closed q)
  have pr : ∀ i j : Fin l.length, i < j → Disjoint (interior (f i '' Lset p)) (interior (f j '' Lset p)) := fun i j hij => by
    obtain ⟨hR, hu⟩ := u _ (List.getElem_mem i.2); obtain ⟨hR', hu'⟩ := u _ (List.getElem_mem j.2)
    have h := pairsL_ok hpair i j hij
    simp only [apartL, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩ := h
    have t : ∀ x y : Prob F, (apartX x y D l[i] l[j] = true ∨ apartX y x D l[j] l[i] = true) →
        Disjoint (interior (img D l[i] (Kset x))) (interior (img D l[j] (Kset y))) := fun x y h =>
      h.elim (apartX_ok hD hR hu hR') fun h => (apartX_ok hD hR' hu' hR h).symm
    rw [Lset, Set.image_union, Set.image_union, hf, hf, hf, hf]
    exact disj_union (cl i _) (cl j _) (t _ _ a1) (t _ _ a2) (t _ _ a3) (t _ _ a4)
  refine ⟨f, fun i => ?_, fun i j hij => ?_⟩
  · rw [Lset, Set.image_union, hf, hf]
    have := hP _ (List.getElem_mem i.2)
    exact Set.union_subset (ins (halfA p) rfl _ (List.getElem_mem i.2) this.1) (ins (halfB p) rfl _ (List.getElem_mem i.2) this.2)
  · rcases lt_or_gt_of_ne hij with h | h
    · exact pr i j h
    · exact (pr j i h).symm

/-! ## `ell 1` 과 맞추기 -/
/-- 대칭축을 y 축에 놓은 L 조각. u = (x+y)/√2, v = (y-x)/√2 에서 [-1/2,3/2]×[-1/2,1/2] 와 [-1/2,1/2]×[-1/2,3/2] 의 합 -/
def ellC : Set ℂ := {z | (2*z.re+2*z.im ≤ 3*√2 ∧ -(2*z.re)+2*z.im ≤ √2 ∧ -(2*z.re)-2*z.im ≤ √2 ∧ 2*z.re-2*z.im ≤ √2) ∨
  (2*z.re+2*z.im ≤ √2 ∧ -(2*z.re)+2*z.im ≤ 3*√2 ∧ -(2*z.re)-2*z.im ≤ √2 ∧ 2*z.re-2*z.im ≤ √2)}
/-- t 는 √2 -/
def ellE (F : Fd) (t : F.α) : List (F.α × F.α × F.α) := let w := F.mul (F.z 3) t
  [(F.z 2,F.z 2,w), (F.z (-2),F.z 2,t), (F.z (-2),F.z (-2),t), (F.z 2,F.z (-2),t),
   (F.z 2,F.z 2,t), (F.z (-2),F.z 2,w), (F.z (-2),F.z (-2),t), (F.z 2,F.z (-2),t)]
theorem K_ell {p : Prob F} {t : F.α} (ht : F.v t = √2) (h : p.edges = ellE F t) : ellC = Lset p := by
  ext z; simp only [ellC, Lset, Kset, halfA, halfB, h, ellE, List.take, List.drop, Set.mem_union, F.v_z, F.v_mul, ht, Set.mem_ofPred_eq, List.forall_mem_cons, List.not_mem_nil]
  push_cast
  constructor
  · rintro (⟨a, b, c, d⟩ | ⟨a, b, c, d⟩)
    · refine Or.inl ⟨?_, ?_, ?_, ?_, fun _ h => h.elim⟩ <;> linarith
    · refine Or.inr ⟨?_, ?_, ?_, ?_, fun _ h => h.elim⟩ <;> linarith
  · rintro (⟨a, b, c, d, -⟩ | ⟨a, b, c, d, -⟩)
    · refine Or.inl ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    · refine Or.inr ⟨?_, ?_, ?_, ?_⟩ <;> linarith
theorem ell_iso : ∃ g : ℂ ≃ᵢ ℂ, ell 1 = g '' ellC := by
  have h2 : √2*√2 = 2 := mul_self_sqrt (by norm_num)
  have s0 : 0 < √2 := by positivity
  have hn : ‖(⟨√2/2, -(√2/2)⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_mk]; linear_combination h2/2
  obtain ⟨w, hw⟩ : ∃ w : Circle, (w : ℂ) = ⟨√2/2, -(√2/2)⟩ := ⟨(⟨_, mem_sphere_zero_iff_norm.2 hn⟩ : Metric.sphere (0:ℂ) 1), rfl⟩
  refine ⟨(rotation w).toIsometryEquiv.trans (IsometryEquiv.addRight (⟨-1/2, -1/2⟩ : ℂ)), ?_⟩
  have ap : ∀ z : ℂ, ((rotation w).toIsometryEquiv.trans (IsometryEquiv.addRight (⟨-1/2, -1/2⟩ : ℂ))) z = ⟨√2/2*(z.re+z.im) - 1/2, √2/2*(z.im-z.re) - 1/2⟩ := fun z => by
    change rotation w z + (⟨-1/2, -1/2⟩ : ℂ) = _
    rw [rotation_apply, hw]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re]; ring
    · simp only [Complex.add_im, Complex.mul_im]; ring
  -- √2·a ≤ √2·b 와 a ≤ b
  have up : ∀ a b : ℝ, 2*a ≤ b*√2 → √2/2*a ≤ b/2 := fun a b h => by
    have h' := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ √2/4)
    have e : √2/4*(b*√2) = b/2 := by linear_combination (b/4)*h2
    linarith
  ext z; constructor
  · rintro ⟨h1, h3, h4⟩
    rw [abs_le] at h1 h3
    have mk : ∀ a b : ℝ, a ≤ b → a*√2 ≤ b*√2 := fun a b h => mul_le_mul_of_nonneg_right h s0.le
    refine ⟨⟨√2/2*(z.re - z.im), √2/2*(z.re + z.im + 1)⟩, ?_, ?_⟩
    · have q1 := mk _ _ h1.1; have q2 := mk _ _ h1.2; have q3 := mk _ _ h3.1; have q4 := mk _ _ h3.2
      rcases le_or_gt z.im 0 with y | y
      · have q5 := mk _ _ y
        refine Or.inl ⟨?_, ?_, ?_, ?_⟩ <;> simp only <;> linarith
      · have x : z.re ≤ 0 := by by_contra k; exact h4 ⟨not_le.1 k, y⟩
        have q5 := mk _ _ x
        refine Or.inr ⟨?_, ?_, ?_, ?_⟩ <;> simp only <;> linarith
    · rw [ap]; apply Complex.ext
      · simp only; linear_combination (z.re/2 + 1/4)*h2
      · simp only; linear_combination (z.im/2 + 1/4)*h2
  · rintro ⟨y, hy, rfl⟩
    rw [ap]
    have q3 := up (y.re+y.im) 3; have q1 := up (y.re+y.im) 1; have q2 := up (y.im-y.re) 1; have q4 := up (y.im-y.re) 3
    have q5 := up (-(y.re+y.im)) 1; have q6 := up (-(y.im-y.re)) 1
    rcases hy with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
    · have q3 := q3 (by linarith); have q2 := q2 (by linarith); have q5 := q5 (by linarith); have q6 := q6 (by linarith)
      refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, fun h => ?_⟩
      all_goals first | (simp only; linarith) | (have h := h.2; simp only at h; linarith)
    · have q1 := q1 (by linarith); have q4 := q4 (by linarith); have q5 := q5 (by linarith); have q6 := q6 (by linarith)
      refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, fun h => ?_⟩
      all_goals first | (simp only; linarith) | (have h := h.1; simp only at h; linarith)

/-- 배치가 통과하면 상계 -/
theorem upE {p : Prob F} {D n : Nat} {l : List (Pose F)} (h : placeL p D l = true) (hl : l.length = n) {t : F.α} (ht : F.v t = √2) (he : p.edges = ellE F t)
    {C : Set ℂ} (hC : C = Cset p) : Fits n ellC C := by rw [K_ell ht he, hC, ← hl]; exact upperL h
theorem leastL {p : Prob F} {n : Nat} {arcs : List (ArcC F)} (hh : headL p n = true)
    (hc : chain F ((F.z 1),(F.z 0)) (F.z (-1), F.z 0) arcs = true) (ha : ∀ a ∈ arcs, arcL p a = true) {t : F.α} (ht : F.v t = √2) (he : p.edges = ellE F t)
    {B : ℝ → Set ℂ} (g : Grow B) {σ : ℝ} (hB : B σ = Cset p) (σ0 : 0 < σ) (up : Fits n ellC (B σ)) : IsLeast {s | Fits n (ell 1) (B s)} σ := by
  obtain ⟨i, hi⟩ := ell_iso
  exact of_iso i hi ⟨up, fun _ h => lowerL hh hc ha (K_ell ht he) g hB.le σ0 h⟩
end Packing.K
