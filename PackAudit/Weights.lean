import PackAudit.Sites
/-! 자리 정리의 무게 판: 조각마다 담는 자리의 무게가 need 이상이고 무게의 합이 n·need 보다 작으면 n 개가 들어가지 않는다.
작은 그릇의 배치를 늘리면 조각은 r > 1 배로 부풀려도 그릇 안이다. 그래서 벽 조건을 순부등식으로 쓸 수 있다. -/
namespace Packing
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem not_fits_of_weights {K : Set E} (hK : Convex ℝ K) (h0 : (0 : E) ∈ interior K) {B : ℝ → Set E} {σ : ℝ}
    (hB : ∀ s, 0 < s → s < σ → ∀ x ∈ B s, (σ/s) • x ∈ B σ) {ι : Type*} [DecidableEq ι] (I : Finset ι) (site : ι → E) (w : ι → ℕ)
    {need n : ℕ} (tot : ∑ j ∈ I, w j < n*need)
    (core : ∀ f : E ≃ᵢ E, (∃ r : ℝ, 1 < r ∧ ∀ x ∈ K, f 0 + r • (f x - f 0) ∈ B σ) → ∃ T ⊆ I, (∀ j ∈ T, site j ∈ f '' K) ∧ need ≤ ∑ j ∈ T, w j)
    {s : ℝ} (hs0 : 0 < s) (hs : s < σ) : ¬ Fits n K (B s) := by
  rintro ⟨f, hin, hd⟩
  set l := σ/s with hl
  have hl1 : 1 < l := (one_lt_div hs0).2 hs
  have l0 : 0 < l := by linarith
  have li : l⁻¹ < 1 := inv_lt_one_of_one_lt₀ hl1
  have hint : ∀ x ∈ K, l⁻¹ • x ∈ interior K := fun x hx =>
    hK.combo_self_interior_subset_interior (inv_pos.2 l0).le (sub_pos.2 li) (by ring)
      ⟨l⁻¹ • x, ⟨x, hx, rfl⟩, (1-l⁻¹) • (0:E), ⟨0, h0, rfl⟩, by simp⟩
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
    exact ⟨_, hint x hx, by rw [← hxj, hg, smul_smul, inv_mul_cancel₀ l0.ne', one_smul]⟩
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
end Packing
