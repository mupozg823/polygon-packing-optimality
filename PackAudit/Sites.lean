import PackAudit.Statement
/-! 자리 정리: 문제마다 새로 볼 것은 `core`(딱 맞는 그릇에 든 조각은 자리 하나를 담는다) 하나다. 차원과 도형에 매이지 않는다. -/
namespace Packing
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- 합동 변환은 아핀이다(Mazur-Ulam) -/
theorem iso_smul (f : E ≃ᵢ E) (a : ℝ) (x : E) : f (a • x) = a • f x + (1-a) • f 0 := by
  have h := f.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap.apply_lineMap 0 x a
  have e : ∀ y, f.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap y = f y := fun _ => rfl
  rw [e, e, e, AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module, smul_zero, zero_add] at h
  rw [h, add_comm]

/-- 그릇이 닮은꼴로 커지고, 크기 σ 의 그릇에 든 조각마다 자리 m 개 가운데 하나를 담으면,
σ 보다 작은 그릇에는 m 개보다 많이 들어가지 않는다. -/
theorem not_fits_of_sites {K : Set E} (hK : Convex ℝ K) (h0 : (0 : E) ∈ interior K) {B : ℝ → Set E} {σ : ℝ}
    (hB : ∀ s, 0 < s → s < σ → ∀ x ∈ B s, (σ/s) • x ∈ B σ) {m n : ℕ} (hmn : m < n) (site : Fin m → E)
    (core : ∀ f : E ≃ᵢ E, f '' K ⊆ B σ → ∃ j, site j ∈ f '' K) {s : ℝ} (hs0 : 0 < s) (hs : s < σ) :
    ¬ Fits n K (B s) := by
  rintro ⟨f, hin, hd⟩
  set l := σ/s with hl
  have hl1 : 1 < l := (one_lt_div hs0).2 hs
  have l0 : 0 < l := by linarith
  have li : l⁻¹ < 1 := inv_lt_one_of_one_lt₀ hl1
  have hint : ∀ x ∈ K, l⁻¹ • x ∈ interior K := fun x hx =>
    hK.combo_self_interior_subset_interior (inv_pos.2 l0).le (sub_pos.2 li) (by ring)
      ⟨l⁻¹ • x, ⟨x, hx, rfl⟩, (1-l⁻¹) • (0:E), ⟨0, h0, rfl⟩, by simp⟩
  have key : ∀ i, ∃ j, l⁻¹ • site j ∈ interior (f i '' K) := by
    intro i
    let g : E ≃ᵢ E := (f i).trans (IsometryEquiv.addRight ((l-1) • f i 0))
    have hg : ∀ x, g x = l • f i (l⁻¹ • x) := by
      intro x
      change f i x + (l-1) • f i 0 = _
      rw [iso_smul, smul_add, smul_smul, smul_smul, mul_inv_cancel₀ l0.ne', one_smul, mul_sub, mul_one, mul_inv_cancel₀ l0.ne']
    obtain ⟨j, x, hx, hxj⟩ := core g (by
      rintro _ ⟨x, hx, rfl⟩
      rw [hg]; exact hB s hs0 hs _ (hin i ⟨_, interior_subset (hint x hx), rfl⟩))
    refine ⟨j, ?_⟩
    have := (f i).toHomeomorph.image_interior K
    change f i '' interior K = interior (f i '' K) at this
    rw [← this]
    exact ⟨_, hint x hx, by rw [← hxj, hg, smul_smul, inv_mul_cancel₀ l0.ne', one_smul]⟩
  choose j hj using key
  obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt j (by simpa using hmn)
  exact (Set.disjoint_left.1 (hd a b hab)) (hj a) (he ▸ hj b)
end Packing
