/- 사실 A(분리축)와 배치 → 부등식. 모두 실수 위의 정리이고 sorry 가 없다. -/
import Mathlib.Analysis.Convex.Radon
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Data.Finset.Sum
import Mathlib.Tactic
namespace Pack
open Set

abbrev Pt := ℝ × ℝ
def dot (n x : Pt) : ℝ := n.1 * x.1 + n.2 * x.2

/-- 볼록다각형: 유한 개 반평면 n_i·x ≤ h_i 의 교집합 -/
structure Poly where
  ι : Type
  [fin : Fintype ι]
  n : ι → Pt
  h : ι → ℝ
  hn : ∀ i, n i ≠ 0
attribute [instance] Poly.fin

def Poly.body (P : Poly) : Set Pt := {x | ∀ i, dot (P.n i) x ≤ P.h i}
def Poly.inner (P : Poly) : Set Pt := {x | ∀ i, dot (P.n i) x < P.h i}

theorem dot_cont (n : Pt) : Continuous (dot n) := by unfold dot; fun_prop

theorem dot_self_pos {n : Pt} (h : n ≠ 0) : 0 < dot n n := by
  unfold dot
  by_contra hc
  apply h
  have h1 : n.1 = 0 := by nlinarith [sq_nonneg n.1, sq_nonneg n.2]
  have h2 : n.2 = 0 := by nlinarith [sq_nonneg n.1, sq_nonneg n.2]
  exact Prod.ext h1 h2

/-- 강한 부등식으로 쓴 집합이 정말 위상적 내부다 -/
theorem Poly.interior_body (P : Poly) : interior P.body = P.inner := by
  apply Subset.antisymm
  · intro x hx i
    have hle : dot (P.n i) x ≤ P.h i := interior_subset hx i
    refine lt_of_le_of_ne hle fun heq => ?_
    have hc : Continuous fun t : ℝ => x + t • P.n i := by fun_prop
    have h0 : (fun t : ℝ => x + t • P.n i) ⁻¹' interior P.body ∈ nhds (0 : ℝ) :=
      (isOpen_interior.preimage hc).mem_nhds (by simpa using hx)
    obtain ⟨e, he, hb⟩ := Metric.mem_nhds_iff.1 h0
    have h1 : x + (e / 2) • P.n i ∈ P.body :=
      interior_subset (hb (by simp [Real.dist_eq, abs_of_pos he]; linarith))
    have h2 := h1 i
    have h3 := dot_self_pos (P.hn i)
    have h4 : dot (P.n i) (x + (e / 2) • P.n i) = dot (P.n i) x + e / 2 * dot (P.n i) (P.n i) := by
      simp [dot]; ring
    nlinarith
  · apply interior_maximal
    · intro x hx i; exact (hx i).le
    · have : P.inner = ⋂ i, {x | dot (P.n i) x < P.h i} := by ext x; simp [Poly.inner]
      rw [this]
      exact isOpen_iInter_of_finite fun i => isOpen_lt (dot_cont _) continuous_const

/-- 몸체의 점을 내부로 조금 옮겨도 m·x < c 는 남는다 -/
theorem Poly.push (P : Poly) (ne : P.inner.Nonempty) {m x : Pt} {c : ℝ} (hx : x ∈ P.body)
    (hc : dot m x < c) : ∃ y ∈ P.inner, dot m y < c := by
  obtain ⟨a, ha⟩ := ne
  by_cases h : dot m a < c
  · exact ⟨a, ha, h⟩
  · push Not at h
    set D := dot m a - dot m x with hD
    have hDp : 0 < D := by linarith
    set t := (c - dot m x) / (2 * D) with ht
    have ht0 : 0 < t := by apply div_pos <;> linarith
    have ht1 : t < 1 := by rw [ht, div_lt_one (by linarith)]; linarith
    have htD : t * D = (c - dot m x) / 2 := by rw [ht]; field_simp
    refine ⟨(1 - t) • x + t • a, fun i => ?_, ?_⟩
    · have h1 := hx i
      have h2 := ha i
      have : dot (P.n i) ((1 - t) • x + t • a) = (1 - t) * dot (P.n i) x + t * dot (P.n i) a := by
        simp [dot]; ring
      rw [this]; nlinarith
    · have : dot m ((1 - t) • x + t • a) = dot m x + t * D := by simp [dot, hD]; ring
      rw [this, htD]; linarith

theorem convex_half (m : Pt) (c : ℝ) : Convex ℝ {x | dot m x < c} := by
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq] at *
  have : dot m (a • x + b • y) = a * dot m x + b * dot m y := by simp [dot]; ring
  rw [this]
  rcases ha.eq_or_lt with rfl | ha'
  · have : b = 1 := by linarith
    subst this; linarith
  · have h1 := mul_lt_mul_of_pos_left hx ha'
    have h2 := mul_le_mul_of_nonneg_left hy.le hb
    have h3 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
    linarith

/-- **사실 A.** 내부가 겹치지 않는 두 볼록다각형은 둘 중 하나의 어떤 변의 직선으로 갈린다 (닿는 것 허용) -/
theorem factA (A B : Poly) (hA : A.inner.Nonempty) (hB : B.inner.Nonempty)
    (hd : A.inner ∩ B.inner = ∅) :
    (∃ i, ∀ y ∈ B.body, A.h i ≤ dot (A.n i) y) ∨ (∃ j, ∀ x ∈ A.body, B.h j ≤ dot (B.n j) x) := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  let F : A.ι ⊕ B.ι → Set Pt :=
    Sum.elim (fun i => {x | dot (A.n i) x < A.h i}) (fun j => {x | dot (B.n j) x < B.h j})
  have key : (⋂ k ∈ (Finset.univ : Finset (A.ι ⊕ B.ι)), F k).Nonempty := by
    apply Convex.helly_theorem' (𝕜 := ℝ)
    · rintro (i | j) _
      · exact convex_half _ _
      · exact convex_half _ _
    · intro I _ hI
      have hdim : Module.finrank ℝ Pt = 2 := by simp [Pt]
      rw [hdim] at hI
      have hcard := Finset.card_toLeft_add_card_toRight (u := I)
      have fin (x : Pt) (ha : ∀ i ∈ I.toLeft, dot (A.n i) x < A.h i)
          (hb : ∀ j ∈ I.toRight, dot (B.n j) x < B.h j) : (⋂ k ∈ I, F k).Nonempty := by
        refine ⟨x, mem_iInter₂.2 ?_⟩
        rintro (i | j) hk
        · exact ha i (Finset.mem_toLeft.2 hk)
        · exact hb j (Finset.mem_toRight.2 hk)
      by_cases hr : I.toRight.card ≤ 1
      · rcases I.toRight.eq_empty_or_nonempty with he | ⟨j, hj⟩
        · obtain ⟨a, ha⟩ := hA
          exact fin a (fun i _ => ha i) (by simp [he])
        obtain ⟨x, hx, hxj⟩ := h2 j
        obtain ⟨y, hy, hyj⟩ := A.push hA hx hxj
        refine fin y (fun i _ => hy i) (fun j' hj' => ?_)
        have := Finset.card_le_one.1 hr j hj j' hj'; subst this; exact hyj
      · have hl : I.toLeft.card ≤ 1 := by omega
        rcases I.toLeft.eq_empty_or_nonempty with he | ⟨i, hi⟩
        · obtain ⟨b, hb⟩ := hB
          exact fin b (by simp [he]) (fun j _ => hb j)
        obtain ⟨x, hx, hxi⟩ := h1 i
        obtain ⟨y, hy, hyi⟩ := B.push hB hx hxi
        refine fin y (fun i' hi' => ?_) (fun j _ => hy j)
        have := Finset.card_le_one.1 hl i hi i' hi'; subst this; exact hyi
  obtain ⟨x, hx⟩ := key
  have hx' := mem_iInter₂.1 hx
  have : x ∈ A.inner ∩ B.inner :=
    ⟨fun i => hx' (Sum.inl i) (Finset.mem_univ _), fun j => hx' (Sum.inr j) (Finset.mem_univ _)⟩
  rw [hd] at this; exact this

/-! ### 자세: 각도 θ 로 돌리고 p 만큼 옮긴 사본 -/
noncomputable def rot (t : ℝ) (x : Pt) : Pt :=
  (Real.cos t * x.1 - Real.sin t * x.2, Real.sin t * x.1 + Real.cos t * x.2)

theorem dot_rot (t : ℝ) (x y : Pt) : dot (rot t x) (rot t y) = dot x y := by
  have := Real.sin_sq_add_cos_sq t
  simp only [dot, rot]; linear_combination (x.1 * y.1 + x.2 * y.2) * this

theorem rot_ne {t : ℝ} {x : Pt} (h : x ≠ 0) : rot t x ≠ 0 := by
  intro h0
  have h1 := dot_self_pos h
  rw [← dot_rot t, h0] at h1
  simp [dot] at h1

/-- 놓인 사본도 다각형이다 -/
noncomputable def Poly.place (P : Poly) (t : ℝ) (p : Pt) : Poly where
  ι := P.ι
  n i := rot t (P.n i)
  h i := P.h i + dot (rot t (P.n i)) p
  hn i := rot_ne (P.hn i)

theorem dot_place (P : Poly) (t : ℝ) (p v : Pt) (i : P.ι) :
    dot (rot t (P.n i)) (rot t v + p) = dot (P.n i) v + dot (rot t (P.n i)) p := by
  rw [← dot_rot t (P.n i) v]; simp [dot]; ring

theorem rot_inv (t : ℝ) (x : Pt) : rot t (rot (-t) x) = x := by
  have := Real.sin_sq_add_cos_sq t
  ext
  · simp only [rot, Real.cos_neg, Real.sin_neg]; linear_combination x.1 * this
  · simp only [rot, Real.cos_neg, Real.sin_neg]; linear_combination x.2 * this

/-- place 의 몸체는 정말로 v ↦ R(θ)v + p 의 상이다 -/
theorem Poly.place_body (P : Poly) (t : ℝ) (p : Pt) :
    (P.place t p).body = (fun v => rot t v + p) '' P.body := by
  ext x; constructor
  · intro hx
    refine ⟨rot (-t) (x - p), fun i => ?_, by simp [rot_inv]⟩
    have h1 : dot (rot t (P.n i)) x ≤ P.h i + dot (rot t (P.n i)) p := hx i
    have h2 := dot_place P t p (rot (-t) (x - p)) i
    rw [rot_inv, sub_add_cancel] at h2; linarith
  · rintro ⟨v, hv, rfl⟩ i
    have h2 := dot_place P t p v i
    have := hv i
    show dot (rot t (P.n i)) (rot t v + p) ≤ P.h i + dot (rot t (P.n i)) p
    linarith

theorem Poly.place_inner_ne (P : Poly) (t : ℝ) (p : Pt) (h : P.inner.Nonempty) :
    (P.place t p).inner.Nonempty := by
  obtain ⟨v, hv⟩ := h
  refine ⟨rot t v + p, fun i => ?_⟩
  have h2 := dot_place P t p v i
  have := hv i
  show dot (rot t (P.n i)) (rot t v + p) < P.h i + dot (rot t (P.n i)) p
  linarith

/-- METHOD 3절의 분리 부등식: K 의 변 e 와 상대 K' 의 모든 점 v -/
def Sep (K K' : Poly) (t t' : ℝ) (p p' : Pt) (e : K.ι) : Prop :=
  ∀ v ∈ K'.body, 0 ≤ dot (rot t (K.n e)) (p' + rot t' v - p) - K.h e

/-- 사본의 내부가 서로소면 분리변 선택지 가운데 적어도 하나에서 분리 부등식이 모두 성립한다 (분할 나무 S 마디의 빠짐없음) -/
theorem sep_cover (K K' : Poly) (hK : K.inner.Nonempty) (hK' : K'.inner.Nonempty)
    (t t' : ℝ) (p p' : Pt)
    (hd : interior (K.place t p).body ∩ interior (K'.place t' p').body = ∅) :
    (∃ e, Sep K K' t t' p p' e) ∨ (∃ e, Sep K' K t' t p' p e) := by
  rw [Poly.interior_body, Poly.interior_body] at hd
  have conv (P Q : Poly) (a b : ℝ) (x y : Pt) (i : P.ι)
      (h : ∀ z ∈ (Q.place b y).body, (P.place a x).h i ≤ dot ((P.place a x).n i) z) :
      Sep P Q a b x y i := by
    intro v hv
    have h1 := h (rot b v + y) (by rw [Poly.place_body]; exact ⟨v, hv, rfl⟩)
    have h2 : P.h i + dot (rot a (P.n i)) x ≤ dot (rot a (P.n i)) (rot b v + y) := h1
    have h3 : dot (rot a (P.n i)) (y + rot b v - x)
        = dot (rot a (P.n i)) (rot b v + y) - dot (rot a (P.n i)) x := by simp [dot]; ring
    rw [h3]; linarith
  rcases factA _ _ (K.place_inner_ne t p hK) (K'.place_inner_ne t' p' hK') hd with ⟨i, h⟩ | ⟨j, h⟩
  · exact Or.inl ⟨i, conv K K' t t' p p' i h⟩
  · exact Or.inr ⟨j, conv K' K t' t p' p j h⟩

/-- 벽 부등식: 사본이 s·C 안이면 s·b_j − a_j·p − a_j·R(θ)v ≥ 0 -/
theorem wall (C K : Poly) (s t : ℝ) (p : Pt)
    (h : ∀ x ∈ (K.place t p).body, ∀ j, dot (C.n j) x ≤ s * C.h j) :
    ∀ j, ∀ v ∈ K.body, 0 ≤ s * C.h j - dot (C.n j) p - dot (C.n j) (rot t v) := by
  intro j v hv
  have h1 := h (rot t v + p) (by rw [Poly.place_body]; exact ⟨v, hv, rfl⟩) j
  have : dot (C.n j) (rot t v + p) = dot (C.n j) (rot t v) + dot (C.n j) p := by simp [dot]; ring
  linarith

/-- 부록 B 의 핵심: 접촉 법선에 수직으로 옮기면 접촉의 값이 그대로다 (양쪽 조각이 모두 미끄러져도) -/
theorem slide_sep (m p p' q e e' : Pt) (c c' h : ℝ) (he : dot m e = 0) (he' : dot m e' = 0) :
    dot m ((p' + c' • e') + q - (p + c • e)) - h = dot m (p' + q - p) - h := by
  have : dot m ((p' + c' • e') + q - (p + c • e)) = dot m (p' + q - p) + c' * dot m e' - c * dot m e := by
    simp [dot]; ring
  rw [this, he, he']; ring

#print axioms factA
#print axioms sep_cover
#print axioms wall
#print axioms slide_sep
#print axioms Poly.interior_body
end Pack
