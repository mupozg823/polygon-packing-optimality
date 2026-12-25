import PackAudit.Geom
/-! 팔각형 네 개와 L 그릇: 기하 부분. 정의는 이 파일에서 새로 적는다. -/
namespace Oct4
open Pack Set

noncomputable abbrev r2 : ℝ := Real.sqrt 2
/-- 한 변이 1 인 정팔각형(중심이 원점, 변 하나가 가로) -/
def O0 : Set Pt := {p | |p.1| ≤ (1+r2)/2 ∧ |p.2| ≤ (1+r2)/2 ∧ |p.1+p.2| ≤ 1+r2/2 ∧ |p.1-p.2| ≤ 1+r2/2}
/-- 뒤집기(b), 회전(t), 옮기기(c) -/
noncomputable def move (b : Bool) (t : ℝ) (c p : Pt) : Pt :=
  let x := if b then -p.1 else p.1
  (c.1 + (Real.cos t * x - Real.sin t * p.2), c.2 + (Real.sin t * x + Real.cos t * p.2))
/-- 크기 s 의 L 그릇: 네모 [-s,s]² 에서 열린 첫 사분면을 뺀 것 -/
def Lbox (s : ℝ) : Set Pt := {p | |p.1| ≤ s ∧ |p.2| ≤ s ∧ ¬ (0 < p.1 ∧ 0 < p.2)}
/-- n 개가 속이 겹치지 않게 들어간다 -/
def Packs (n : ℕ) (s : ℝ) : Prop := ∃ (b : Fin n → Bool) (t : Fin n → ℝ) (c : Fin n → Pt),
  (∀ i, move (b i) (t i) (c i) '' O0 ⊆ Lbox s) ∧
  ∀ i j, i ≠ j → interior (move (b i) (t i) (c i) '' O0) ∩ interior (move (b j) (t j) (c j) '' O0) = ∅

theorem r2sq : r2^2 = 2 := Real.sq_sqrt (by norm_num)
theorem r2pos : 0 < r2 := Real.sqrt_pos.2 (by norm_num)
theorem r2lo : 1.4142135 < r2 := by
  have := r2sq; have := r2pos; by_contra h; push Not at h; nlinarith
theorem r2hi : r2 < 1.4142136 := by
  have := r2sq; have := r2pos; by_contra h; push Not at h; nlinarith

/-- 방향 (C,S) 로 돌리고 c 로 옮긴 팔각형 -/
def Oct (C S : ℝ) (c p : Pt) : Prop :=
  |C*(p.1-c.1)+S*(p.2-c.2)| ≤ (1+r2)/2 ∧ |C*(p.2-c.2)-S*(p.1-c.1)| ≤ (1+r2)/2 ∧
  |(C-S)*(p.1-c.1)+(C+S)*(p.2-c.2)| ≤ 1+r2/2 ∧ |(C+S)*(p.1-c.1)-(C-S)*(p.2-c.2)| ≤ 1+r2/2

theorem image_eq (b : Bool) (t : ℝ) (c : Pt) :
    move b t c '' O0 = {p | Oct (Real.cos t) (Real.sin t) c p} := by
  have hu := Real.sin_sq_add_cos_sq t
  set C := Real.cos t; set S := Real.sin t
  ext p
  simp only [mem_image, mem_setOf_eq]
  constructor
  · rintro ⟨q, ⟨h1, h2, h3, h4⟩, rfl⟩
    have e1 : C*((move b t c q).1-c.1)+S*((move b t c q).2-c.2) = if b then -q.1 else q.1 := by
      simp only [move]; linear_combination (if b then -q.1 else q.1)*hu
    have e2 : C*((move b t c q).2-c.2)-S*((move b t c q).1-c.1) = q.2 := by
      simp only [move]; linear_combination q.2*hu
    have e3 : (C-S)*((move b t c q).1-c.1)+(C+S)*((move b t c q).2-c.2) = (if b then -q.1 else q.1) + q.2 := by
      linear_combination e1+e2
    have e4 : (C+S)*((move b t c q).1-c.1)-(C-S)*((move b t c q).2-c.2) = (if b then -q.1 else q.1) - q.2 := by
      linear_combination e1-e2
    unfold Oct
    rw [e1, e2, e3, e4]
    cases b
    · exact ⟨h1, h2, h3, h4⟩
    · refine ⟨by simpa using h1, h2, ?_, ?_⟩
      · simp only [if_true]; rw [show -q.1+q.2 = -(q.1-q.2) by ring, abs_neg]; exact h4
      · simp only [if_true]; rw [show -q.1-q.2 = -(q.1+q.2) by ring, abs_neg]; exact h3
  · rintro ⟨h1, h2, h3, h4⟩
    set a := C*(p.1-c.1)+S*(p.2-c.2) with ha
    set d := C*(p.2-c.2)-S*(p.1-c.1) with hd
    have e3 : (C-S)*(p.1-c.1)+(C+S)*(p.2-c.2) = a+d := by rw [ha, hd]; ring
    have e4 : (C+S)*(p.1-c.1)-(C-S)*(p.2-c.2) = a-d := by rw [ha, hd]; ring
    rw [e3] at h3; rw [e4] at h4
    refine ⟨(if b then -a else a, d), ?_, ?_⟩
    · cases b
      · exact ⟨h1, h2, h3, h4⟩
      · refine ⟨by simpa using h1, h2, ?_, ?_⟩
        · simp only [if_true]; rw [show -a+d = -(a-d) by ring, abs_neg]; exact h4
        · simp only [if_true]; rw [show -a-d = -(a+d) by ring, abs_neg]; exact h3
    · have : (if b = true then -(if b = true then -a else a) else (if b = true then -a else a)) = a := by cases b <;> simp
      simp only [move, this]
      ext
      · simp only [ha, hd]; linear_combination (p.1-c.1)*hu
      · simp only [ha, hd]; linear_combination (p.2-c.2)*hu

theorem oct_rot90 (C S : ℝ) (c p : Pt) : Oct C S c p ↔ Oct S (-C) c p := by
  unfold Oct
  rw [show S*(p.1-c.1)+(-C)*(p.2-c.2) = -(C*(p.2-c.2)-S*(p.1-c.1)) by ring,
    show S*(p.2-c.2)-(-C)*(p.1-c.1) = C*(p.1-c.1)+S*(p.2-c.2) by ring,
    show (S-(-C))*(p.1-c.1)+(S+(-C))*(p.2-c.2) = (C+S)*(p.1-c.1)-(C-S)*(p.2-c.2) by ring,
    show (S+(-C))*(p.1-c.1)-(S-(-C))*(p.2-c.2) = -((C-S)*(p.1-c.1)+(C+S)*(p.2-c.2)) by ring, abs_neg, abs_neg]
  tauto

theorem scale_abs (z : ℝ) : |r2/2*z| ≤ (1+r2)/2 ↔ |z| ≤ 1+r2/2 := by
  have h := r2sq; have hp := r2pos
  rw [abs_mul, abs_of_pos (by linarith : 0 < r2/2)]
  constructor <;> intro H <;> nlinarith [abs_nonneg z]
theorem scale_abs' (z : ℝ) : |r2*z| ≤ 1+r2/2 ↔ |z| ≤ (1+r2)/2 := by
  have h := r2sq; have hp := r2pos
  rw [abs_mul, abs_of_pos hp]
  constructor <;> intro H <;> nlinarith [abs_nonneg z]

theorem oct_rot45 (C S : ℝ) (c p : Pt) : Oct C S c p ↔ Oct (r2/2*(C+S)) (r2/2*(S-C)) c p := by
  unfold Oct
  rw [show r2/2*(C+S)*(p.1-c.1)+r2/2*(S-C)*(p.2-c.2) = r2/2*((C+S)*(p.1-c.1)-(C-S)*(p.2-c.2)) by ring,
    show r2/2*(C+S)*(p.2-c.2)-r2/2*(S-C)*(p.1-c.1) = r2/2*((C-S)*(p.1-c.1)+(C+S)*(p.2-c.2)) by ring,
    show (r2/2*(C+S)-r2/2*(S-C))*(p.1-c.1)+(r2/2*(C+S)+r2/2*(S-C))*(p.2-c.2) = r2*(C*(p.1-c.1)+S*(p.2-c.2)) by ring,
    show (r2/2*(C+S)+r2/2*(S-C))*(p.1-c.1)-(r2/2*(C+S)-r2/2*(S-C))*(p.2-c.2) = -(r2*(C*(p.2-c.2)-S*(p.1-c.1))) by ring,
    abs_neg, scale_abs, scale_abs, scale_abs', scale_abs']
  tauto

/-- 회전은 0도에서 45도로 줄일 수 있다 -/
theorem sector (C S : ℝ) (hu : C^2+S^2 = 1) :
    ∃ C' S' : ℝ, C'^2+S'^2 = 1 ∧ 0 ≤ S' ∧ S' ≤ C' ∧ ∀ c p, Oct C S c p ↔ Oct C' S' c p := by
  have q1 : ∃ C1 S1 : ℝ, C1^2+S1^2 = 1 ∧ 0 ≤ C1 ∧ 0 ≤ S1 ∧ ∀ c p, Oct C S c p ↔ Oct C1 S1 c p := by
    rcases le_total 0 C with hC | hC <;> rcases le_total 0 S with hS | hS
    · exact ⟨C, S, hu, hC, hS, fun _ _ => Iff.rfl⟩
    · refine ⟨-S, C, by linarith [hu], by linarith, hC, fun c p => ?_⟩
      rw [oct_rot90, oct_rot90, oct_rot90]; simp
    · exact ⟨S, -C, by linarith [hu, neg_sq C], hS, by linarith, fun c p => oct_rot90 C S c p⟩
    · refine ⟨-C, -S, by linarith [hu, neg_sq C, neg_sq S], by linarith, by linarith, fun c p => ?_⟩
      rw [oct_rot90, oct_rot90]
  obtain ⟨C1, S1, h1, hC, hS, H⟩ := q1
  rcases le_total S1 C1 with h | h
  · exact ⟨C1, S1, h1, hS, h, H⟩
  · have hp := r2pos; have h2 := r2sq
    refine ⟨r2/2*(C1+S1), r2/2*(S1-C1), ?_, mul_nonneg (by linarith) (by linarith), ?_, fun c p => (H c p).trans (oct_rot45 C1 S1 c p)⟩
    · linear_combination (C1^2+S1^2)/2*h2 + h1
    · exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
end Oct4
