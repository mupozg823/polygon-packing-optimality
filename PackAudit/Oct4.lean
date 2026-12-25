import PackAudit.Oct4Geom
import PackAudit.Oct4Edge
/-! 본 정리: 한 변이 1 인 정팔각형 4개가 크기 s 의 L 에 들어간다 ↔ (6+5√2)/4 ≤ s. native_decide 를 쓰지 않는다. -/
namespace Oct4
open Pack Set

noncomputable def nrm (C S : ℝ) : Fin 8 → Pt :=
  ![(C,S),(C-S,C+S),(-S,C),(-(C+S),C-S),(-C,-S),(-(C-S),-(C+S)),(S,-C),(C+S,-(C-S))]
noncomputable def base : Fin 8 → ℝ :=
  ![(1+r2)/2,1+r2/2,(1+r2)/2,1+r2/2,(1+r2)/2,1+r2/2,(1+r2)/2,1+r2/2]
theorem base_pos (k) : 0 < base k := by
  have := r2pos; fin_cases k <;> simp [base] <;> linarith
theorem nrm_ne {C S : ℝ} (hu : C^2+S^2 = 1) (k) : nrm C S k ≠ 0 := by
  intro h
  fin_cases k <;> simp [nrm, Prod.ext_iff] at h <;> obtain ⟨h1, h2⟩ := h <;> nlinarith
noncomputable def octP (C S : ℝ) (hu : C^2+S^2 = 1) (c : Pt) : Poly :=
  { ι := Fin 8, n := nrm C S, h := fun k => base k + dot (nrm C S k) c, hn := nrm_ne hu }

theorem octP_body (C S : ℝ) (hu : C^2+S^2 = 1) (c p : Pt) : p ∈ (octP C S hu c).body ↔ Oct C S c p := by
  constructor
  · intro h
    have h0 := h (0 : Fin 8); have h1 := h (1 : Fin 8); have h2 := h (2 : Fin 8); have h3 := h (3 : Fin 8)
    have h4 := h (4 : Fin 8); have h5 := h (5 : Fin 8); have h6 := h (6 : Fin 8); have h7 := h (7 : Fin 8)
    simp [octP, nrm, base, dot] at h0 h1 h2 h3 h4 h5 h6 h7
    refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;> linarith
  · rintro ⟨h1, h2, h3, h4⟩
    rw [abs_le] at h1 h2 h3 h4
    intro k
    change Fin 8 at k
    fin_cases k <;> simp [octP, nrm, base, dot] <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

theorem oct_local {C S : ℝ} (hu : C^2+S^2 = 1) (c : Pt) (a d : ℝ) (h1 : |a| ≤ (1+r2)/2) (h2 : |d| ≤ (1+r2)/2)
    (h3 : |a+d| ≤ 1+r2/2) (h4 : |a-d| ≤ 1+r2/2) : Oct C S c (c.1+(C*a-S*d), c.2+(S*a+C*d)) := by
  unfold Oct
  rw [show C*(c.1+(C*a-S*d)-c.1)+S*(c.2+(S*a+C*d)-c.2) = a by linear_combination a*hu,
    show C*(c.2+(S*a+C*d)-c.2)-S*(c.1+(C*a-S*d)-c.1) = d by linear_combination d*hu,
    show (C-S)*(c.1+(C*a-S*d)-c.1)+(C+S)*(c.2+(S*a+C*d)-c.2) = a+d by linear_combination (a+d)*hu,
    show (C+S)*(c.1+(C*a-S*d)-c.1)-(C-S)*(c.2+(S*a+C*d)-c.2) = a-d by linear_combination (a-d)*hu]
  exact ⟨h1, h2, h3, h4⟩

/-- 가로, 세로 반폭 -/
noncomputable def Eo (C S : ℝ) : ℝ := (1+r2)/2*C + S/2

theorem four_pts {C S : ℝ} (hu : C^2+S^2 = 1) (c : Pt) :
    (∃ y, Oct C S c (c.1+Eo C S, y)) ∧ (∃ y, Oct C S c (c.1-Eo C S, y)) ∧
    (∃ x, Oct C S c (x, c.2+Eo C S)) ∧ (∃ x, Oct C S c (x, c.2-Eo C S)) := by
  have hp := r2pos
  have A : ∀ a d : ℝ, (a = (1+r2)/2 ∧ d = -(1/2)) ∨ (a = -((1+r2)/2) ∧ d = 1/2) ∨ (a = 1/2 ∧ d = (1+r2)/2) ∨ (a = -(1/2) ∧ d = -((1+r2)/2)) →
      Oct C S c (c.1+(C*a-S*d), c.2+(S*a+C*d)) := by
    rintro a d (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> apply oct_local hu <;> rw [abs_le] <;> constructor <;> linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := A _ _ (Or.inl ⟨rfl, rfl⟩); rw [show c.1+(C*((1+r2)/2)-S*(-(1/2))) = c.1+Eo C S by unfold Eo; ring] at this; exact ⟨_, this⟩
  · have := A _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩)); rw [show c.1+(C*(-((1+r2)/2))-S*(1/2)) = c.1-Eo C S by unfold Eo; ring] at this; exact ⟨_, this⟩
  · have := A _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))); rw [show c.2+(S*(1/2)+C*((1+r2)/2)) = c.2+Eo C S by unfold Eo; ring] at this; exact ⟨_, this⟩
  · have := A _ _ (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))); rw [show c.2+(S*(-(1/2))+C*(-((1+r2)/2))) = c.2-Eo C S by unfold Eo; ring] at this; exact ⟨_, this⟩

noncomputable def quadP : Poly :=
  { ι := Fin 2, n := ![(-1,0),(0,-1)], h := fun _ => 0, hn := by intro i; fin_cases i <;> simp [Prod.ext_iff] }
theorem quad_body {y : Pt} (h1 : 0 ≤ y.1) (h2 : 0 ≤ y.2) : y ∈ quadP.body := by
  intro i; change Fin 2 at i; fin_cases i <;> simp [quadP, dot] <;> assumption

/-- 네 가지 경우 -/
def Cases (C S : ℝ) (c : Pt) : Prop :=
  c.1 ≤ -Eo C S ∨ c.2 ≤ -Eo C S ∨ C*c.1+S*c.2 ≤ -((1+r2)/2) ∨ (C-S)*c.1+(C+S)*c.2 ≤ -(1+r2/2)

theorem conditions {C S s : ℝ} (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) (c : Pt)
    (hsub : {p | Oct C S c p} ⊆ Lbox s) :
    (c.1+Eo C S ≤ s ∧ -c.1+Eo C S ≤ s ∧ c.2+Eo C S ≤ s ∧ -c.2+Eo C S ≤ s) ∧ Cases C S c := by
  have hp := r2pos; have h2 := r2sq
  obtain ⟨⟨y1, p1⟩, ⟨y2, p2⟩, ⟨x1, p3⟩, ⟨x2, p4⟩⟩ := four_pts hu c
  have b1 := (abs_le.1 (hsub p1).1).2; have b2 := (abs_le.1 (hsub p2).1).1
  have b3 := (abs_le.1 (hsub p3).2.1).2; have b4 := (abs_le.1 (hsub p4).2.1).1
  refine ⟨⟨by simpa using b1, by simp at b2; linarith, by simpa using b3, by simp at b4; linarith⟩, ?_⟩
  have hA : (octP C S hu c).inner.Nonempty := ⟨c, fun k => by
    have := base_pos k; simp only [octP]; linarith⟩
  have hB : quadP.inner.Nonempty := ⟨(1,1), fun i => by change Fin 2 at i; fin_cases i <;> simp [quadP, dot]⟩
  have hd : (octP C S hu c).inner ∩ quadP.inner = ∅ := by
    ext p; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro ha hb
    have := (hsub ((octP_body C S hu c p).1 fun i => (ha i).le)).2.2
    have q1 := hb (0 : Fin 2); have q2 := hb (1 : Fin 2)
    simp [quadP, dot] at q1 q2
    exact this ⟨q1, q2⟩
  have hC : 0 < C := by nlinarith
  rcases factA _ _ hA hB hd with ⟨k, hk⟩ | ⟨k, hk⟩
  · have h0 := hk 0 (quad_body le_rfl le_rfl)
    have n1 : 0 ≤ (nrm C S k).1 := by
      by_contra hn; push Not at hn
      have hh : base k + dot (nrm C S k) c ≤ 0 := by simpa [octP, dot] using h0
      have := hk ((base k + dot (nrm C S k) c - 1)/(nrm C S k).1, 0)
        (quad_body (div_nonneg_of_nonpos (by linarith) hn.le) le_rfl)
      simp only [octP, dot] at this
      rw [mul_div_cancel₀ _ hn.ne] at this
      simp only [dot] at *; linarith
    have n2 : 0 ≤ (nrm C S k).2 := by
      by_contra hn; push Not at hn
      have hh : base k + dot (nrm C S k) c ≤ 0 := by simpa [octP, dot] using h0
      have := hk (0, (base k + dot (nrm C S k) c - 1)/(nrm C S k).2)
        (quad_body le_rfl (div_nonneg_of_nonpos (by linarith) hn.le))
      simp only [octP, dot] at this
      rw [mul_div_cancel₀ _ hn.ne] at this
      simp only [dot] at *; linarith
    have hh : base k + dot (nrm C S k) c ≤ 0 := by simpa [octP, dot] using h0
    clear hk h0
    change Fin 8 at k
    unfold Cases Eo
    fin_cases k <;> simp [nrm, base, dot] at n1 n2 hh
    · right; right; left; linarith
    · right; right; right; linarith
    · have hS0 : S = 0 := by linarith
      have hC1 : C = 1 := by nlinarith
      subst hS0; subst hC1
      right; left; linarith
    · nlinarith
    · nlinarith
    · nlinarith
    · nlinarith
    · have hE : C = S := by linarith
      subst hE
      have hc : C = r2/2 := by nlinarith
      left; rw [hc] at hh ⊢; nlinarith
  · unfold Cases
    change Fin 2 at k
    fin_cases k
    · left; have := hk _ ((octP_body C S hu c _).2 p1); simp [quadP, dot] at this; linarith
    · right; left; have := hk _ ((octP_body C S hu c _).2 p3); simp [quadP, dot] at this; linarith

/-- 자리 세 개 -/
noncomputable def site : Fin 3 → Pt := ![(-(2+r2)/2, (2+r2)/4), ((2+r2)/4, -(2+r2)/2), (-(1+r2)/2, -(1+r2)/2)]

theorem to_oct {C S : ℝ} {c q : Pt}
    (h : |C*(q.1-c.1)+S*(q.2-c.2)| ≤ (1+r2)/2 ∧ |C*(q.2-c.2)-S*(q.1-c.1)| ≤ (1+r2)/2 ∧
      |r2/2*((C-S)*(q.1-c.1)+(C+S)*(q.2-c.2))| ≤ (1+r2)/2 ∧ |r2/2*((C+S)*(q.1-c.1)-(C-S)*(q.2-c.2))| ≤ (1+r2)/2) :
    Oct C S c q := ⟨h.1, h.2.1, (scale_abs _).1 h.2.2.1, (scale_abs _).1 h.2.2.2⟩

theorem caseA {C S : ℝ} (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) (c : Pt)
    (hx : c.1 ≤ -Eo C S) (hm : -c.1 ≤ (6+5*r2)/4 - Eo C S) (h1 : c.2 ≤ (6+5*r2)/4 - Eo C S) (h2 : -c.2 ≤ (6+5*r2)/4 - Eo C S) :
    Oct C S c (site 0) ∨ Oct C S c (site 2) := by
  have hr := r2sq
  unfold Eo at *
  rcases le_total (-r2/4+(C+(r2-1)*S-1)*((1+r2)/2-S/4)) c.2 with hy | hy
  · left
    obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := a1 r2 C S c.1 c.2 hr r2lo r2hi hu hS hCS (by linarith) (by linarith) (by linarith) (by linarith)
    apply to_oct; simp only [site, Matrix.cons_val_zero, abs_le]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
  · right
    obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := a3 r2 C S c.1 c.2 hr r2lo r2hi hu hS hCS (by linarith) (by linarith) (by linarith) (by linarith)
    apply to_oct; simp only [site, Matrix.cons_val, abs_le]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

theorem caseC {C S : ℝ} (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) (c : Pt)
    (hL : C*c.1+S*c.2 ≤ -((1+r2)/2)) (hx : -Eo C S < c.1) (hy : -Eo C S < c.2) :
    Oct C S c (site 0) ∨ Oct C S c (site 2) := by
  have hr := r2sq
  unfold Eo at *
  have hS0 : 0 < S := by
    rcases hS.eq_or_lt with h | h
    · subst h
      have hC1 : C = 1 := by nlinarith
      subst hC1; linarith
    · exact h
  rcases le_total (-1/5) c.2 with h | h
  · left
    obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := c1 r2 C S c.1 c.2 hr r2lo r2hi hu hS hCS hS0 (by linarith) (by linarith) (by linarith)
    apply to_oct; simp only [site, Matrix.cons_val_zero, abs_le]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
  · right
    obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := c3 r2 C S c.1 c.2 hr r2lo r2hi hu hS hCS hS0 (by linarith) (by linarith) (by linarith) (by linarith)
    apply to_oct; simp only [site, Matrix.cons_val, abs_le]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

/-- y = x 에 되비추기 -/
theorem oct_mirror (C S : ℝ) (c p : Pt) :
    Oct C S c p ↔ Oct (r2/2*(C+S)) (r2/2*(C-S)) (c.2, c.1) (p.2, p.1) := by
  unfold Oct
  simp only
  rw [show r2/2*(C+S)*(p.2-c.2)+r2/2*(C-S)*(p.1-c.1) = r2/2*((C-S)*(p.1-c.1)+(C+S)*(p.2-c.2)) by ring,
    show r2/2*(C+S)*(p.1-c.1)-r2/2*(C-S)*(p.2-c.2) = r2/2*((C+S)*(p.1-c.1)-(C-S)*(p.2-c.2)) by ring,
    show (r2/2*(C+S)-r2/2*(C-S))*(p.2-c.2)+(r2/2*(C+S)+r2/2*(C-S))*(p.1-c.1) = r2*(C*(p.1-c.1)+S*(p.2-c.2)) by ring,
    show (r2/2*(C+S)+r2/2*(C-S))*(p.2-c.2)-(r2/2*(C+S)-r2/2*(C-S))*(p.1-c.1) = r2*(C*(p.2-c.2)-S*(p.1-c.1)) by ring,
    scale_abs, scale_abs, scale_abs', scale_abs']
  tauto

/-- 핵심: L 그릇의 속에 든 팔각형은 어떤 각도에서도 자리 셋 가운데 하나를 담는다 -/
theorem core {C S : ℝ} (hu : C^2+S^2 = 1) (hS : 0 ≤ S) (hCS : S ≤ C) (c : Pt)
    (b1 : c.1+Eo C S ≤ (6+5*r2)/4) (b2 : -c.1+Eo C S ≤ (6+5*r2)/4) (b3 : c.2+Eo C S ≤ (6+5*r2)/4)
    (b4 : -c.2+Eo C S ≤ (6+5*r2)/4) (h : Cases C S c) : ∃ j, Oct C S c (site j) := by
  have hr := r2sq; have hp := r2pos
  have hu' : (r2/2*(C+S))^2+(r2/2*(C-S))^2 = 1 := by linear_combination (C^2+S^2)/2*hr + hu
  have hS' : 0 ≤ r2/2*(C-S) := mul_nonneg (by linarith) (by linarith)
  have hCS' : r2/2*(C-S) ≤ r2/2*(C+S) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hE : Eo (r2/2*(C+S)) (r2/2*(C-S)) = Eo C S := by unfold Eo; linear_combination (C+S)/4*hr
  have wr : ∀ {C S c}, Oct C S c (site 0) ∨ Oct C S c (site 2) → ∃ j, Oct C S c (site j) := fun h => h.elim (fun h => ⟨0, h⟩) fun h => ⟨2, h⟩
  have wm : Oct (r2/2*(C+S)) (r2/2*(C-S)) (c.2, c.1) (site 0) ∨ Oct (r2/2*(C+S)) (r2/2*(C-S)) (c.2, c.1) (site 2) → ∃ j, Oct C S c (site j) := by
    rintro (h | h)
    · exact ⟨1, (oct_mirror C S c _).2 h⟩
    · exact ⟨2, (oct_mirror C S c _).2 h⟩
  by_cases ha : c.1 ≤ -Eo C S
  · exact wr (caseA hu hS hCS c ha (by linarith) (by linarith) (by linarith))
  by_cases hb : c.2 ≤ -Eo C S
  · exact wm (caseA hu' hS' hCS' (c.2, c.1) (by rw [hE]; exact hb) (by rw [hE]; simp only; linarith) (by rw [hE]; simp only; linarith) (by rw [hE]; simp only; linarith))
  push Not at ha hb
  rcases h with h | h | h | h
  · linarith
  · linarith
  · exact wr (caseC hu hS hCS c h ha hb)
  · refine wm (caseC hu' hS' hCS' (c.2, c.1) ?_ (by rw [hE]; exact hb) (by rw [hE]; exact ha))
    simp only; nlinarith [mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ r2/2)]

/-- 아래쪽: 더 작은 L 에는 들어가지 않는다 -/
theorem lower {s : ℝ} (h : Packs 4 s) : (6+5*r2)/4 ≤ s := by
  by_contra hs; push Not at hs
  obtain ⟨b, t, c, hin, hdis⟩ := h
  have hp := r2pos
  have key : ∀ i, ∃ j, (s/((6+5*r2)/4)) • site j ∈ interior (move (b i) (t i) (c i) '' O0) := by
    intro i
    obtain ⟨C, S, hu, hS, hCS, H⟩ := sector (Real.cos (t i)) (Real.sin (t i)) (by linarith [Real.sin_sq_add_cos_sq (t i)])
    have him : move (b i) (t i) (c i) '' O0 = {p | Oct C S (c i) p} := by
      rw [image_eq]; ext p; exact H (c i) p
    have hsub := hin i; rw [him] at hsub
    obtain ⟨⟨b1, b2, b3, b4⟩, hc⟩ := conditions hu hS hCS (c i) hsub
    have hEp : 0 < Eo C S := by unfold Eo; have : 0 < C := by nlinarith
                                positivity
    have s0 : 0 < s := by linarith
    set l := (6+5*r2)/4/s with hl
    have hl1 : 1 < l := (one_lt_div s0).2 hs
    have hls : l*s = (6+5*r2)/4 := div_mul_cancel₀ _ s0.ne'
    have hm : s/((6+5*r2)/4) = l⁻¹ := by rw [hl, inv_div]
    have g : ∀ z, z+Eo C S ≤ s → l*z+Eo C S ≤ (6+5*r2)/4 := fun z hz => by
      rw [← hls]; nlinarith [mul_le_mul_of_nonneg_left hz (by linarith : 0 ≤ l), mul_pos (sub_pos.2 hl1) hEp]
    have g2 : ∀ z e : ℝ, 0 < e → z ≤ -e → l*z ≤ -e := fun z e he hz => by
      nlinarith [mul_le_mul_of_nonneg_left hz (by linarith : 0 ≤ l), mul_pos (sub_pos.2 hl1) he]
    have hc' : Cases C S (l*(c i).1, l*(c i).2) := by
      rcases hc with h | h | h | h
      · exact Or.inl (g2 _ _ hEp h)
      · exact Or.inr (Or.inl (g2 _ _ hEp h))
      · refine Or.inr (Or.inr (Or.inl ?_)); have := g2 _ _ (by positivity) h; simp only; linarith
      · refine Or.inr (Or.inr (Or.inr ?_)); have := g2 _ _ (by positivity) h; simp only; linarith
    obtain ⟨j, hj⟩ := core hu hS hCS (l*(c i).1, l*(c i).2) (g _ b1) (by have := g _ b2; simp only; linarith)
      (g _ b3) (by have := g _ b4; simp only; linarith) hc'
    refine ⟨j, ?_⟩
    have hbody : {p | Oct C S (c i) p} = (octP C S hu (c i)).body := by ext p; exact (octP_body C S hu (c i) p).symm
    rw [him, hbody, Poly.interior_body, hm]
    have hj' := (octP_body C S hu _ _).2 hj
    intro k
    have h1 := hj' k
    simp only [octP, dot] at h1 ⊢
    have hb := base_pos k
    have l0 : 0 < l := by linarith
    have hi : l⁻¹*l = 1 := inv_mul_cancel₀ l0.ne'
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.2 l0).le
    have h3 : l⁻¹ < 1 := inv_lt_one_of_one_lt₀ hl1
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have h4 : l⁻¹*(base k + ((nrm C S k).1*(l*(c i).1)+(nrm C S k).2*(l*(c i).2))) = l⁻¹*base k + ((nrm C S k).1*(c i).1+(nrm C S k).2*(c i).2) := by
      linear_combination ((nrm C S k).1*(c i).1+(nrm C S k).2*(c i).2)*hi
    rw [h4] at h2
    nlinarith
  choose f hf using key
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have : (s/((6+5*r2)/4)) • site (f i) ∈ (∅ : Set Pt) := by
    rw [← hdis i j hij]; exact ⟨hf i, by rw [he]; exact hf j⟩
  exact this

/-- 위쪽: (6+5√2)/4 이상이면 들어간다 -/
theorem upper {s : ℝ} (hs : (6+5*r2)/4 ≤ s) : Packs 4 s := by
  have hp := r2pos
  let c : Fin 4 → Pt := ![(-(1+r2)/2,(4+3*r2)/4), (-(4+3*r2)/4,-r2/4), ((4+3*r2)/4,-(4+3*r2)/4), (-r2/4,-(4+3*r2)/4)]
  have him : ∀ i, move false 0 (c i) '' O0 = {p | Oct 1 0 (c i) p} := fun i => by rw [image_eq]; simp
  refine ⟨fun _ => false, fun _ => 0, c, fun i => ?_, fun i j hij => ?_⟩
  · rw [him]
    rintro p ⟨h1, h2, h3, h4⟩
    rw [abs_le] at h1 h2 h3 h4
    fin_cases i <;> simp [c] at h1 h2 h3 h4 <;>
      refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩, fun h => ?_⟩ <;> linarith [h.1, h.2]
  · have hint : ∀ i p, p ∈ interior (move false 0 (c i) '' O0) →
        (p.1-(c i).1 < (1+r2)/2 ∧ -(p.1-(c i).1) < (1+r2)/2) ∧ (p.2-(c i).2 < (1+r2)/2 ∧ -(p.2-(c i).2) < (1+r2)/2) ∧
        ((p.1-(c i).1)-(p.2-(c i).2) < 1+r2/2 ∧ -(p.1-(c i).1)+(p.2-(c i).2) < 1+r2/2) := by
      intro i p hpi
      have hu : (1:ℝ)^2+0^2 = 1 := by norm_num
      have hbody : {p | Oct 1 0 (c i) p} = (octP 1 0 hu (c i)).body := by ext p; exact (octP_body 1 0 hu (c i) p).symm
      rw [him, hbody, Poly.interior_body] at hpi
      have h0 := hpi (0 : Fin 8); have h2 := hpi (2 : Fin 8); have h3 := hpi (3 : Fin 8)
      have h4 := hpi (4 : Fin 8); have h6 := hpi (6 : Fin 8); have h7 := hpi (7 : Fin 8)
      simp [octP, nrm, base, dot] at h0 h2 h3 h4 h6 h7
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
    ext p; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro hi hj
    obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩ := hint i p hi
    obtain ⟨⟨d1, d2⟩, ⟨d3, d4⟩, d5, d6⟩ := hint j p hj
    fin_cases i <;> fin_cases j <;> simp [c] at hij a1 a2 a3 a4 a5 a6 d1 d2 d3 d4 d5 d6 <;> linarith

/-- 정팔각형 네 개와 L 그릇의 최적값 -/
theorem oct4_in_L (s : ℝ) : Packs 4 s ↔ (6+5*Real.sqrt 2)/4 ≤ s := ⟨lower, upper⟩
end Oct4
#print axioms Oct4.oct4_in_L
