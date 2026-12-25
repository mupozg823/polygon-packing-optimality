import Mathlib.Tactic
/-! L 그릇의 구석 보조정리: 볼록다각형이 열린 첫 사분면과 안 만나면 모두 x ≤ 0 이거나 모두 y ≤ 0 이거나,
법선이 첫 사분면 속인 변 하나가 구석을 가른다. 「다섯 영역」 규칙이 빠짐없다는 말이다. -/
namespace Packing.Cert

theorem small_all (l : List (ℝ × ℝ × ℝ)) (P : ℝ × ℝ × ℝ → ℝ → Prop)
    (h : ∀ e ∈ l, ∃ D > 0, ∀ δ, 0 < δ → δ ≤ D → P e δ) : ∃ D > 0, ∀ δ, 0 < δ → δ ≤ D → ∀ e ∈ l, P e δ := by
  induction l with
  | nil => exact ⟨1, one_pos, fun _ _ _ e he => by cases he⟩
  | cons a l ih =>
    obtain ⟨D1, h1, k1⟩ := h a (List.mem_cons_self ..)
    obtain ⟨D2, h2, k2⟩ := ih fun e he => h e (List.mem_cons_of_mem _ he)
    refine ⟨min D1 D2, lt_min h1 h2, fun δ h0 hd e he => ?_⟩
    rcases List.mem_cons.1 he with rfl | he
    · exact k1 δ h0 (hd.trans (min_le_left ..))
    · exact k2 δ h0 (hd.trans (min_le_right ..)) e he

/-- l 은 변 (a,b,h): a x + b y ≤ h -/
theorem quad (l : List (ℝ × ℝ × ℝ)) (hdis : ∀ x y, 0 < x → 0 < y → ¬ ∀ e ∈ l, e.1*x+e.2.1*y ≤ e.2.2) :
    (∀ x y, (∀ e ∈ l, e.1*x+e.2.1*y ≤ e.2.2) → x ≤ 0) ∨ (∀ x y, (∀ e ∈ l, e.1*x+e.2.1*y ≤ e.2.2) → y ≤ 0) ∨
    ∃ e ∈ l, 0 < e.1 ∧ 0 < e.2.1 ∧ e.2.2 ≤ 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨p1, p2, hp, p0⟩, ⟨q1, q2, hq, q0⟩, hE⟩ := hc
  have hp2 : p2 ≤ 0 := by by_contra h; push Not at h; exact hdis p1 p2 p0 h hp
  have hq1 : q1 ≤ 0 := by by_contra h; push Not at h; exact hdis q1 q2 h q0 hq
  -- 선분 pq 는 구석의 위로 지나지 않는다
  have hX : p1*q2 ≤ p2*q1 := by
    by_contra h; push Not at h
    -- 선분 위의 점 (1-t)p + t q 가 첫 사분면에 든다
    have hs : 0 < (p1 - q1) := by linarith
    have hs' : 0 < (q2 - p2) := by linarith
    set t1 := p1/(p1-q1) with ht1
    set t0 := (-p2)/(q2-p2) with ht0
    have lt : t0 < t1 := by rw [ht0, ht1, div_lt_div_iff₀ hs' hs]; nlinarith
    have a0 : 0 ≤ t0 := div_nonneg (by linarith) hs'.le
    have a1 : t1 ≤ 1 := by rw [ht1, div_le_one hs]; linarith
    set t := (t0+t1)/2 with ht
    have b0 : t0 < t := by rw [ht]; linarith
    have b1 : t < t1 := by rw [ht]; linarith
    have c0 : -p2 < t*(q2-p2) := by rwa [ht0, div_lt_iff₀ hs'] at b0
    have c1 : t*(p1-q1) < p1 := by rwa [ht1, lt_div_iff₀ hs] at b1
    refine hdis ((1-t)*p1+t*q1) ((1-t)*p2+t*q2) (by linarith) (by linarith) fun e he => ?_
    have h1 := mul_le_mul_of_nonneg_left (hp e he) (by linarith : 0 ≤ 1-t)
    have h2 := mul_le_mul_of_nonneg_left (hq e he) (by linarith : 0 ≤ t)
    linarith
  obtain ⟨D, D0, hD⟩ := small_all l (fun e δ => e.1*δ+e.2.1*δ ≤ e.2.2) (by
    intro e he
    have h1 := hp e he; have h2 := hq e he
    by_cases ha : 0 < e.1 <;> by_cases hb : 0 < e.2.1
    · have hh := hE e he ha hb
      refine ⟨e.2.2/(e.1+e.2.1), div_pos hh (by linarith), fun δ _ hd => ?_⟩
      rw [le_div_iff₀ (by linarith)] at hd; linarith
    · push Not at hb
      refine ⟨p1, p0, fun δ h0 hd => ?_⟩
      have := mul_le_mul_of_nonneg_left hd ha.le
      have := mul_nonneg_of_nonpos_of_nonpos hb hp2
      have := mul_nonpos_of_nonpos_of_nonneg hb h0.le
      linarith
    · push Not at ha
      refine ⟨q2, q0, fun δ h0 hd => ?_⟩
      have := mul_le_mul_of_nonneg_left hd hb.le
      have := mul_nonneg_of_nonpos_of_nonpos ha hq1
      have := mul_nonpos_of_nonpos_of_nonneg ha h0.le
      linarith
    · push Not at ha hb
      refine ⟨1, one_pos, fun δ h0 _ => ?_⟩
      have := mul_nonpos_of_nonpos_of_nonneg ha h0.le
      have := mul_nonpos_of_nonpos_of_nonneg hb h0.le
      have k : 0 ≤ (q2 + -p2)*e.2.2 := by
        have a1 := mul_le_mul_of_nonneg_left h1 q0.le
        have a2 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ -p2)
        have a3 := mul_nonneg_of_nonpos_of_nonpos ha (by linarith : p1*q2-p2*q1 ≤ 0)
        nlinarith
      have : 0 ≤ e.2.2 := nonneg_of_mul_nonneg_right k (by linarith)
      linarith)
  exact hdis D D D0 D0 (hD D D0 le_rfl)
end Packing.Cert
