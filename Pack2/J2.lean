import Pack2.J1
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
/-! 가둠 줄의 기하: 등거리변환에서 자세 (x, y, θ) 로, 속이 서로소인 볼록 다각형 둘을 한쪽의 변이 가른다. -/
namespace Packing.J
open Real Set Module

/-- 변의 단위 법선 목록 E, 중심에서 변까지 거리 h 인 도형 -/
def KP (E : List (ℝ × ℝ)) (h : ℝ) : Set ℂ := {z | ∀ e ∈ E, e.1*z.re + e.2*z.im ≤ h}
/-- 점 z 가 자세 (x, y, t) 의 조각의 순하게 안쪽 -/
def Ins (E : List (ℝ × ℝ)) (h x y t : ℝ) (z : ℂ) : Prop := ∀ e ∈ E, r1 t e*(z.re - x) + r2 t e*(z.im - y) < h

theorem rot_dot (t : ℝ) (a b : ℝ × ℝ) : r1 t a*r1 t b + r2 t a*r2 t b = a.1*b.1 + a.2*b.2 := by
  simp only [r1, r2]; linear_combination (a.1*b.1 + a.2*b.2)*cos_sq_add_sin_sq t

theorem half_lt {n1 n2 c : ℝ} {z b : ℂ} (hz : n1*z.re + n2*z.im < c) : ∃ T > 0, ∀ e, 0 < e → e ≤ T → n1*(z.re + e*(b.re - z.re)) + n2*(z.im + e*(b.im - z.im)) < c := by
  have p0 : 0 < c - (n1*z.re + n2*z.im) := by linarith
  refine ⟨(c - (n1*z.re + n2*z.im))/(|n1*(b.re - z.re) + n2*(b.im - z.im)| + 1), by positivity, fun e e0 he => ?_⟩
  rw [le_div_iff₀ (by positivity)] at he
  have := mul_le_mul_of_nonneg_left (le_abs_self (n1*(b.re - z.re) + n2*(b.im - z.im))) e0.le
  linarith

/-- 열린 반평면 두 모음이 함께 만나지 않으면 한쪽 모음의 직선 하나가 다른 쪽을 가른다(헬리) -/
theorem sep_edge {m k : ℕ} (n : Fin m → ℝ × ℝ) (c : Fin m → ℝ) (n' : Fin k → ℝ × ℝ) (c' : Fin k → ℝ) {a0 b0 : ℂ}
    (ha : ∀ i, (n i).1*a0.re + (n i).2*a0.im < c i) (hb : ∀ j, (n' j).1*b0.re + (n' j).2*b0.im < c' j)
    (hd : ¬ ∃ z : ℂ, (∀ i, (n i).1*z.re + (n i).2*z.im < c i) ∧ ∀ j, (n' j).1*z.re + (n' j).2*z.im < c' j) :
    (∃ i, ∀ z : ℂ, (∀ j, (n' j).1*z.re + (n' j).2*z.im ≤ c' j) → c i ≤ (n i).1*z.re + (n i).2*z.im) ∨
    (∃ j, ∀ z : ℂ, (∀ i, (n i).1*z.re + (n i).2*z.im ≤ c i) → c' j ≤ (n' j).1*z.re + (n' j).2*z.im) := by
  classical
  let F : Fin m ⊕ Fin k → Set ℂ := Sum.elim (fun i => {z | (n i).1*z.re + (n i).2*z.im < c i}) (fun j => {z | (n' j).1*z.re + (n' j).2*z.im < c' j})
  have cv : ∀ a b d : ℝ, Convex ℝ {z : ℂ | a*z.re + b*z.im < d} := fun a b d => by
    intro z hz w hw p q hp hq hpq
    simp only [mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul] at *
    rcases eq_or_lt_of_le hp with h | h
    · have : q = 1 := by linarith
      subst this; rw [← h]; linarith
    · have := mul_lt_mul_of_pos_left hz h; have := mul_le_mul_of_nonneg_left hw.le hq
      have e : d = p*d + q*d := by rw [← add_mul, hpq, one_mul]
      linarith
  have key : ∃ I : Finset (Fin m ⊕ Fin k), I.card ≤ 3 ∧ ¬ (⋂ i ∈ I, F i).Nonempty := by
    by_contra hc
    push Not at hc
    have := Convex.helly_theorem' (𝕜 := ℝ) (F := F) (s := Finset.univ) (by
      rintro (i | j) _
      · exact cv _ _ _
      · exact cv _ _ _) (fun I _ hI => hc I (by rwa [Complex.finrank_real_complex] at hI))
    obtain ⟨z, hz⟩ := this
    simp only [Finset.mem_univ, iInter_true, mem_iInter] at hz
    exact hd ⟨z, fun i => hz (Sum.inl i), fun j => hz (Sum.inr j)⟩
  obtain ⟨I, hI, hE⟩ := key
  have hcard : I.toLeft.card + I.toRight.card ≤ 3 := by rw [Finset.card_toLeft_add_card_toRight]; exact hI
  have not : ∀ z : ℂ, ¬ ((∀ i ∈ I.toLeft, (n i).1*z.re + (n i).2*z.im < c i) ∧ ∀ j ∈ I.toRight, (n' j).1*z.re + (n' j).2*z.im < c' j) := fun z ⟨h1, h2⟩ =>
    hE ⟨z, by
      simp only [mem_iInter]
      rintro (i | j) hi
      · exact h1 i (Finset.mem_toLeft.2 hi)
      · exact h2 j (Finset.mem_toRight.2 hi)⟩
  -- 한쪽에 직선이 하나뿐인 경우의 마무리
  have fin1 : ∀ {p q : ℕ} (u : Fin p → ℝ × ℝ) (d : Fin p → ℝ) (u' : Fin q → ℝ × ℝ) (d' : Fin q → ℝ) (w0 : ℂ), (∀ j, (u' j).1*w0.re + (u' j).2*w0.im < d' j) →
      ∀ i, (∀ z : ℂ, (∀ j, (u' j).1*z.re + (u' j).2*z.im < d' j) → ¬ ((u i).1*z.re + (u i).2*z.im < d i)) →
      ∀ z : ℂ, (∀ j, (u' j).1*z.re + (u' j).2*z.im ≤ d' j) → d i ≤ (u i).1*z.re + (u i).2*z.im := by
    intro p q u d u' d' w0 hw i hi z hz
    by_contra hc; push Not at hc
    obtain ⟨T, T0, hT⟩ := half_lt (b := w0) hc
    set e := min T 1 with he
    have e0 : 0 < e := lt_min T0 one_pos
    have e1 : e ≤ 1 := min_le_right _ _
    refine hi ⟨z.re + e*(w0.re - z.re), z.im + e*(w0.im - z.im)⟩ (fun j => ?_) (hT e e0 (min_le_left _ _))
    have h1 := mul_lt_mul_of_pos_left (hw j) e0
    have h2 := mul_le_mul_of_nonneg_left (hz j) (sub_nonneg.2 e1)
    simp only; linarith
  rcases Nat.lt_or_ge I.toLeft.card 2 with h | h
  · rcases Nat.eq_zero_or_pos I.toLeft.card with h0 | h0
    · refine absurd ⟨fun i hi => ?_, fun j _ => hb j⟩ (not b0)
      rw [Finset.card_eq_zero.1 h0] at hi; simp at hi
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.1 (by omega : I.toLeft.card = 1)
      refine Or.inl ⟨i, fin1 n c n' c' b0 hb i fun z hz h' => not z ⟨fun i' hi' => ?_, fun j _ => hz j⟩⟩
      rw [hi, Finset.mem_singleton] at hi'; rw [hi']; exact h'
  · rcases Nat.eq_zero_or_pos I.toRight.card with h0 | h0
    · refine absurd ⟨fun i _ => ha i, fun j hj => ?_⟩ (not a0)
      rw [Finset.card_eq_zero.1 h0] at hj; simp at hj
    · obtain ⟨j, hj⟩ := Finset.card_eq_one.1 (by omega : I.toRight.card = 1)
      refine Or.inr ⟨j, fin1 n' c' n c a0 ha j fun z hz h' => not z ⟨fun i _ => hz i, fun j' hj' => ?_⟩⟩
      rw [hj, Finset.mem_singleton] at hj'; rw [hj']; exact h'

/-- 조각 i 의 변 e 가 조각 j 를 바깥에 둔다 -/
def Bey (E : List (ℝ × ℝ)) (h xi yi ti xj yj tj : ℝ) (e : ℝ × ℝ) : Prop :=
  ∀ z ∈ KP E h, h ≤ r1 ti e*(xj - xi + r1 tj (z.re, z.im)) + r2 ti e*(yj - yi + r2 tj (z.re, z.im))

theorem sep_pose {E : List (ℝ × ℝ)} {h xi yi ti xj yj tj : ℝ} (h0 : 0 < h) (hd : ∀ z, ¬ (Ins E h xi yi ti z ∧ Ins E h xj yj tj z)) :
    (∃ e, ∃ he : e < E.length, Bey E h xi yi ti xj yj tj E[e]) ∨ (∃ e, ∃ he : e < E.length, Bey E h xj yj tj xi yi ti E[e]) := by
  have mk : ∀ (x y t : ℝ) (z : ℂ), Ins E h x y t z ↔ ∀ i : Fin E.length, (r1 t E[i])*z.re + (r2 t E[i])*z.im < h + r1 t E[i]*x + r2 t E[i]*y := fun x y t z => by
    constructor
    · intro H i; have := H _ (List.getElem_mem i.2); simp only [Fin.getElem_fin]; linarith
    · intro H e he; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he; have := H ⟨i, hi⟩; simp only [Fin.getElem_fin] at this; linarith
  have c0 : ∀ x y t : ℝ, Ins E h x y t ⟨x, y⟩ := fun x y t e _ => by simp only [sub_self, mul_zero, add_zero]; exact h0
  -- 돌려 옮긴 점은 닫힌 부등식을 지킨다
  have mv : ∀ (x y t : ℝ) (z : ℂ), z ∈ KP E h → ∀ i : Fin E.length, r1 t E[i]*(x + r1 t (z.re, z.im)) + r2 t E[i]*(y + r2 t (z.re, z.im)) ≤ h + r1 t E[i]*x + r2 t E[i]*y := fun x y t z hz i => by
    have := hz _ (List.getElem_mem i.2); have e := rot_dot t E[i] (z.re, z.im); simp only [Fin.getElem_fin] at *; linarith
  rcases sep_edge (fun i : Fin E.length => (r1 ti E[i], r2 ti E[i])) (fun i => h + r1 ti E[i]*xi + r2 ti E[i]*yi)
    (fun i : Fin E.length => (r1 tj E[i], r2 tj E[i])) (fun i => h + r1 tj E[i]*xj + r2 tj E[i]*yj) (a0 := ⟨xi, yi⟩) (b0 := ⟨xj, yj⟩)
    ((mk _ _ _ _).1 (c0 _ _ _)) ((mk _ _ _ _).1 (c0 _ _ _)) (fun ⟨z, h1, h2⟩ => hd z ⟨(mk _ _ _ _).2 h1, (mk _ _ _ _).2 h2⟩) with ⟨i, hi⟩ | ⟨i, hi⟩
  · refine Or.inl ⟨i, i.2, fun z hz => ?_⟩
    have := hi ⟨xj + r1 tj (z.re, z.im), yj + r2 tj (z.re, z.im)⟩ (mv _ _ _ z hz); simp only [Fin.getElem_fin] at *; linarith
  · refine Or.inr ⟨i, i.2, fun z hz => ?_⟩
    have := hi ⟨xi + r1 ti (z.re, z.im), yi + r2 ti (z.re, z.im)⟩ (mv _ _ _ z hz); simp only [Fin.getElem_fin] at *; linarith

/-- 안쪽 원의 점: 단위 벡터 (a, b) 쪽으로 h 만큼 간 점을 자세 t 로 되돌린 것은 조각 안에 있다 -/
theorem disc_mem {E : List (ℝ × ℝ)} {h : ℝ} (h0 : 0 < h) (hu : ∀ e ∈ E, e.1^2 + e.2^2 = 1) (t a b : ℝ) (hab : a^2 + b^2 = 1) :
    ∃ z ∈ KP E h, r1 t (z.re, z.im) = h*a ∧ r2 t (z.re, z.im) = h*b := by
  refine ⟨⟨h*(cos t*a + sin t*b), h*(cos t*b - sin t*a)⟩, fun e he => ?_, ?_, ?_⟩
  · have h1 := hu e he
    have h2 : (cos t*a + sin t*b)^2 + (cos t*b - sin t*a)^2 = 1 := by have := cos_sq_add_sin_sq t; linear_combination (a^2+b^2)*this + hab
    have : e.1*(cos t*a + sin t*b) + e.2*(cos t*b - sin t*a) ≤ 1 := by
      nlinarith [sq_nonneg (e.1 - (cos t*a + sin t*b)), sq_nonneg (e.2 - (cos t*b - sin t*a))]
    have := mul_le_mul_of_nonneg_left this h0.le
    simp only; linarith
  · simp only [r1]; linear_combination h*a*cos_sq_add_sin_sq t
  · simp only [r2]; linear_combination h*b*cos_sq_add_sin_sq t

theorem bey_circ {E : List (ℝ × ℝ)} {h xi yi ti xj yj tj : ℝ} (h0 : 0 < h) (hu : ∀ e ∈ E, e.1^2 + e.2^2 = 1) {e : ℝ × ℝ} (he : e ∈ E)
    (H : Bey E h xi yi ti xj yj tj e) : 4*h^2 ≤ (xj - xi)^2 + (yj - yi)^2 := by
  have h1 : (r1 ti e)^2 + (r2 ti e)^2 = 1 := by have := rot_dot ti e e; have := hu e he; nlinarith
  obtain ⟨z, hz, e1, e2⟩ := disc_mem h0 hu tj (-(r1 ti e)) (-(r2 ti e)) (by linarith [neg_sq (r1 ti e), neg_sq (r2 ti e)])
  have := H z hz; rw [e1, e2] at this
  have h2 : 2*h ≤ r1 ti e*(xj - xi) + r2 ti e*(yj - yi) := by nlinarith
  have h3 : (r1 ti e*(xj - xi) + r2 ti e*(yj - yi))^2 ≤ (xj - xi)^2 + (yj - yi)^2 := by
    have : (r1 ti e*(xj - xi) + r2 ti e*(yj - yi))^2 + (r1 ti e*(yj - yi) - r2 ti e*(xj - xi))^2 = ((r1 ti e)^2 + (r2 ti e)^2)*((xj - xi)^2 + (yj - yi)^2) := by ring
    rw [h1, one_mul] at this; linarith [sq_nonneg (r1 ti e*(yj - yi) - r2 ti e*(xj - xi))]
  nlinarith

/-- 조각 n 개의 자세. 벽 W 안에 있고, W' 의 벽에는 닿지 않으며, 속이 서로소다 -/
structure Cfg (E : List (ℝ × ℝ)) (h : ℝ) (W W' : List (ℝ × ℝ × ℝ)) (n : ℕ) (x y t : ℕ → ℝ) : Prop where
  wall : ∀ i < n, ∀ w ∈ W, ∀ z ∈ KP E h, w.1*(x i + r1 (t i) (z.re, z.im)) + w.2.1*(y i + r2 (t i) (z.re, z.im)) ≤ w.2.2
  str : ∀ i < n, ∀ w ∈ W', ∀ z ∈ KP E h, w.1*(x i + r1 (t i) (z.re, z.im)) + w.2.1*(y i + r2 (t i) (z.re, z.im)) < w.2.2
  dis : ∀ i < n, ∀ j < n, i ≠ j → ∀ z, ¬ (Ins E h (x i) (y i) (t i) z ∧ Ins E h (x j) (y j) (t j) z)

/-- 거울 대칭: y 축에 비춘 변도 변이다 -/
def Mir (E : List (ℝ × ℝ)) : Prop := ∀ e ∈ E, (-e.1, e.2) ∈ E

theorem pose_of_iso {E : List (ℝ × ℝ)} {h : ℝ} (hm : Mir E) (f : ℂ ≃ᵢ ℂ) : ∃ x y t : ℝ,
    (∀ z ∈ KP E h, (⟨x + r1 t (z.re, z.im), y + r2 t (z.re, z.im)⟩ : ℂ) ∈ f '' KP E h) ∧ ∀ z, Ins E h x y t z → z ∈ interior (f '' KP E h) := by
  obtain ⟨b, t, c, H⟩ := iso_move f
  have mem : ∀ z ∈ KP E h, (⟨c.1 + r1 t (z.re, z.im), c.2 + r2 t (z.re, z.im)⟩ : ℂ) ∈ f '' KP E h := fun z hz => by
    refine ⟨⟨if b then -z.re else z.re, z.im⟩, fun e he => ?_, ?_⟩
    · cases b
      · exact hz e he
      · have := hz _ (hm e he); simp only [ite_true] at *; linarith
    · apply xy.injective
      rw [H]; simp only [xy_apply, Oct4.move, r1, r2]
      cases b <;> simp
  refine ⟨c.1, c.2, t, mem, fun z hz => ?_⟩
  have sub : {z : ℂ | Ins E h c.1 c.2 t z} ⊆ f '' KP E h := fun z hz => by
    have := mem ⟨cos t*(z.re - c.1) + sin t*(z.im - c.2), cos t*(z.im - c.2) - sin t*(z.re - c.1)⟩ (fun e he => by
      have := (hz e he).le; simp only [r1, r2] at this; simp only; linarith)
    convert this using 1
    apply Complex.ext
    · simp only [r1]; linear_combination -(z.re - c.1)*cos_sq_add_sin_sq t
    · simp only [r2]; linear_combination -(z.im - c.2)*cos_sq_add_sin_sq t
  refine interior_maximal sub ?_ hz
  have : {z : ℂ | Ins E h c.1 c.2 t z} = ⋂ e ∈ {e | e ∈ E}, {z : ℂ | r1 t e*(z.re - c.1) + r2 t e*(z.im - c.2) < h} := by ext z; simp [Ins]
  rw [this]
  refine (List.finite_toSet E).isOpen_biInter fun e _ => isOpen_lt ?_ continuous_const
  exact ((continuous_const.mul (Complex.continuous_re.sub continuous_const)).add (continuous_const.mul (Complex.continuous_im.sub continuous_const)))

theorem cfg_of_fits {E : List (ℝ × ℝ)} {h : ℝ} (hm : Mir E) {W W' : List (ℝ × ℝ × ℝ)} {n : ℕ} {B : Set ℂ}
    (hW : ∀ z ∈ B, ∀ w ∈ W, w.1*z.re + w.2.1*z.im ≤ w.2.2) (hW' : ∀ z ∈ B, ∀ w ∈ W', w.1*z.re + w.2.1*z.im < w.2.2)
    (H : Fits n (KP E h) B) : ∃ x y t, Cfg E h W W' n x y t := by
  obtain ⟨f, f1, f2⟩ := H
  choose x y t h1 h2 using fun i => pose_of_iso (h := h) hm (f i)
  refine ⟨fun i => if hi : i < n then x ⟨i, hi⟩ else 0, fun i => if hi : i < n then y ⟨i, hi⟩ else 0, fun i => if hi : i < n then t ⟨i, hi⟩ else 0, ?_, ?_, ?_⟩
  · intro i hi w hw z hz; simp only [hi, dite_true]; exact hW _ (f1 _ (h1 ⟨i, hi⟩ z hz)) w hw
  · intro i hi w hw z hz; simp only [hi, dite_true]; exact hW' _ (f1 _ (h1 ⟨i, hi⟩ z hz)) w hw
  · intro i hi j hj ij z hz; simp only [hi, hj, dite_true] at hz
    exact Set.disjoint_left.1 (f2 ⟨i, hi⟩ ⟨j, hj⟩ (fun e => ij (Fin.mk.inj_iff.1 e))) (h2 _ z hz.1) (h2 _ z hz.2)
end Packing.J
