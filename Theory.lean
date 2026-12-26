import PackAudit.Weights
import PackAudit.Statement2
import Pack2.Defs3
import Rows.Chain
import Rows.Octagon
import Rows.Hexagon
import Rows.HexagonTips
import Rows.HexagonTwo
import Rows.PentagonLow
import Rows.TwoPieces
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Complex.Convex
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
/-!
# General theorems

`Optima.lean` settles single problems. The statements here hold for whole classes of pieces and containers, most of them in
every real normed space, and their proofs use no certificates. `THEORY.md` explains them in words.
-/
open Packing
namespace Theory

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Two pieces.** Let `K` be convex and let `B` be symmetric about 0. Two copies of `K` fit in `B` exactly when one copy
fits in `B` without having 0 in its interior. -/
theorem two_pieces {K B : Set E} (hK : Convex ℝ K) (hB : ∀ x ∈ B, -x ∈ B) :
    Fits 2 K B ↔ ∃ f : E ≃ᵢ E, f '' K ⊆ B ∧ (0 : E) ∉ interior (f '' K) := by
  constructor
  · rintro ⟨f, hin, hd⟩
    by_cases h : (0 : E) ∈ interior (f 0 '' K)
    · exact ⟨f 1, hin 1, fun h' => Set.disjoint_left.1 (hd 0 1 (by decide)) h h'⟩
    · exact ⟨f 0, hin 0, h⟩
  · rintro ⟨f, hin, h0⟩
    have cv : Convex ℝ (f '' K) := by
      have := hK.affine_image (f.toRealAffineIsometryEquiv.toAffineEquiv : E →ᵃ[ℝ] E)
      simpa using this
    obtain ⟨φ, hφ⟩ := geometric_hahn_banach_open_point cv.interior isOpen_interior h0
    have hφ' : ∀ a ∈ interior (f '' K), φ a < 0 := fun a ha => by simpa using hφ a ha
    let g : E ≃ᵢ E := f.trans (IsometryEquiv.neg E)
    have hg : g '' K = (fun x => -x) '' (f '' K) := by rw [Set.image_image]; rfl
    have hgi : ∀ x ∈ interior (g '' K), -x ∈ interior (f '' K) := by
      intro x hx
      rw [hg] at hx
      have := (Homeomorph.neg E).image_interior (f '' K)
      change (fun x => -x) '' interior (f '' K) = interior ((fun x => -x) '' (f '' K)) at this
      rw [← this] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      simpa using hy
    have dis : Disjoint (interior (f '' K)) (interior (g '' K)) := by
      rw [Set.disjoint_left]
      intro x h1 h2
      have a := hφ' x h1
      have b := hφ' _ (hgi x h2)
      rw [map_neg] at b
      linarith
    refine ⟨![f, g], fun i => ?_, fun i j hij => ?_⟩
    · fin_cases i
      · exact hin
      · change g '' K ⊆ B
        rw [hg]
        rintro _ ⟨y, hy, rfl⟩
        exact hB y (hin hy)
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact dis
      · exact dis.symm
      · exact absurd rfl hij
end

/-- **When weighted points cannot work.** Suppose some family `P` of placements covers every point at most `k` times and has at
least `n * k` members. Then for any weighted points of total weight below `n * need`, some placement in `P` covers weight below
`need`. So no choice of points and weights proves that `n` pieces need more room. -/
theorem weights_cannot {E ι κ : Type*} (P : Finset κ) (place : κ → Set E) {k n need : ℕ} (hk : 0 < k)
    (cover : ∀ x : E, ∀ Q ⊆ P, (∀ j ∈ Q, x ∈ place j) → Q.card ≤ k) (many : n*k ≤ P.card)
    (I : Finset ι) (site : ι → E) (w : ι → ℕ) (tot : ∑ i ∈ I, w i < n*need) :
    ∃ j ∈ P, ∀ T ⊆ I, (∀ i ∈ T, site i ∈ place j) → ∑ i ∈ T, w i < need := by
  classical
  by_contra! h
  have h1 : ∀ j ∈ P, need ≤ ∑ i ∈ I, if site i ∈ place j then w i else 0 := by
    intro j hj
    obtain ⟨T, hT, hs, hw⟩ := h j hj
    refine hw.trans ?_
    rw [← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset fun i hi => Finset.mem_filter.2 ⟨hT hi, hs i hi⟩
  have h2 : P.card*need ≤ ∑ i ∈ I, k*w i := by
    calc P.card*need = ∑ _j ∈ P, need := by simp
      _ ≤ ∑ j ∈ P, ∑ i ∈ I, if site i ∈ place j then w i else 0 := Finset.sum_le_sum h1
      _ = ∑ i ∈ I, ∑ j ∈ P, if site i ∈ place j then w i else 0 := Finset.sum_comm
      _ ≤ _ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (cover (site i) _ (Finset.filter_subset _ _) fun j hj => (Finset.mem_filter.1 hj).2)
  rw [← Finset.mul_sum] at h2
  have h3 : k*(n*need) ≤ k*∑ i ∈ I, w i := by
    calc k*(n*need) = n*k*need := by ring
      _ ≤ P.card*need := Nat.mul_le_mul_right _ many
      _ ≤ _ := h2
  exact absurd (Nat.le_of_mul_le_mul_left h3 hk) (not_le.2 tot)

/-- The link to the lower-bound method. If the family in `weights_cannot` consists of copies of `K` with room to spare in the
container `C`, the hypothesis `core` of `Packing.not_fits_of_weights` fails for all points and weights of total below `n * need`. -/
theorem no_weight_proof {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K C : Set E} (P : Finset κ) (g : κ → (E ≃ᵢ E))
    (room : ∀ j ∈ P, ∃ r : ℝ, 1 < r ∧ ∀ x ∈ K, g j 0 + r • (g j x - g j 0) ∈ C) {k n need : ℕ} (hk : 0 < k)
    (cover : ∀ x : E, ∀ Q ⊆ P, (∀ j ∈ Q, x ∈ g j '' K) → Q.card ≤ k) (many : n*k ≤ P.card)
    (I : Finset ι) (site : ι → E) (w : ι → ℕ) (tot : ∑ i ∈ I, w i < n*need) :
    ¬ ∀ f : E ≃ᵢ E, (∃ r : ℝ, 1 < r ∧ ∀ x ∈ K, f 0 + r • (f x - f 0) ∈ C) →
      ∃ T ⊆ I, (∀ i ∈ T, site i ∈ f '' K) ∧ need ≤ ∑ i ∈ T, w i := by
  intro core
  obtain ⟨j, hj, h⟩ := weights_cannot P (fun j => g j '' K) hk cover many I site w tot
  obtain ⟨T, hT, hs, hw⟩ := core (g j) (room j hj)
  exact absurd (h T hT hs) (not_lt.2 hw)

open MeasureTheory in
/-- The same limit for any measure in place of weighted points, so also for weight spread along segments or over regions. -/
theorem measure_cannot {E κ : Type*} [MeasurableSpace E] (μ : Measure E) (P : Finset κ) (place : κ → Set E)
    (meas : ∀ j ∈ P, MeasurableSet (place j)) {k n : ℕ} (hk : 0 < k)
    (cover : ∀ x : E, ∀ Q ⊆ P, (∀ j ∈ Q, x ∈ place j) → Q.card ≤ k) (many : n*k ≤ P.card) (tot : μ Set.univ < n) :
    ∃ j ∈ P, μ (place j) < 1 := by
  classical
  by_contra! h
  have h1 : (P.card : ENNReal) ≤ k * μ Set.univ := by
    calc (P.card : ENNReal) = ∑ _j ∈ P, 1 := by simp
      _ ≤ ∑ j ∈ P, μ (place j) := Finset.sum_le_sum h
      _ = ∑ j ∈ P, ∫⁻ x, (place j).indicator 1 x ∂μ := Finset.sum_congr rfl fun j hj => (lintegral_indicator_one (meas j hj)).symm
      _ = ∫⁻ x, ∑ j ∈ P, (place j).indicator 1 x ∂μ := (lintegral_finsetSum' _ fun j hj => (measurable_one.indicator (meas j hj)).aemeasurable).symm
      _ ≤ ∫⁻ _x, (k : ENNReal) ∂μ := by
        refine lintegral_mono fun x => ?_
        have e : ∑ j ∈ P, (place j).indicator (1 : E → ENNReal) x = ((P.filter fun j => x ∈ place j).card : ENNReal) := by
          simp [Set.indicator_apply]
        rw [e]
        exact_mod_cast cover x _ (Finset.filter_subset _ _) fun j hj => (Finset.mem_filter.1 hj).2
      _ = _ := lintegral_const _
  have h2 : (k : ENNReal) * μ Set.univ < k * n :=
    ENNReal.mul_lt_mul_right (by exact_mod_cast hk.ne') (ENNReal.natCast_ne_top k) tot
  have h3 : (k : ENNReal) * n ≤ P.card := by exact_mod_cast (by rw [Nat.mul_comm]; exact many : k*n ≤ P.card)
  exact absurd (h3.trans h1) (not_le.2 h2)

/-- **Two equal rectangles in a disc**, for every pair of side lengths `b ≤ a`: the least radius is √((a/2)² + b²). -/
theorem two_rectangles_in_disc {a b : ℝ} (hb : 0 < b) (hab : b ≤ a) :
    IsLeast {r : ℝ | Fits 2 (box a b) (cir r)} (√((a/2)^2 + b^2)) := by
  have cv : Convex ℝ (box a b) := by
    have : box a b = (Complex.reLm ⁻¹' Set.Icc (-(a/2)) (a/2)) ∩ (Complex.imLm ⁻¹' Set.Icc (-(b/2)) (b/2)) := by
      ext z; simp [box, abs_le]
    rw [this]
    exact ((convex_Icc _ _).linear_preimage _).inter ((convex_Icc _ _).linear_preimage _)
  have sym : ∀ r : ℝ, ∀ x ∈ cir r, -x ∈ cir r := fun r x hx => by simpa [cir] using hx
  constructor
  · refine (two_pieces cv (sym _)).2 ⟨IsometryEquiv.addRight (⟨0, b/2⟩ : ℂ), ?_, ?_⟩
    · rintro _ ⟨z, ⟨h1, h2⟩, rfl⟩
      rw [abs_le] at h1 h2
      simp only [cir, IsometryEquiv.addRight_apply, Metric.mem_closedBall, dist_zero_right]
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      apply Real.sqrt_le_sqrt
      simp only [Complex.add_re, Complex.add_im, add_zero]
      nlinarith
    · intro h
      have : (0 : ℂ) ∈ interior {z : ℂ | 0 ≤ z.im} := by
        refine interior_mono ?_ h
        rintro _ ⟨z, ⟨_, h2⟩, rfl⟩
        rw [abs_le] at h2
        simp only [IsometryEquiv.addRight_apply, Set.mem_ofPred_eq, Complex.add_im]
        linarith
      rw [Complex.interior_setOfPred_le_im] at this
      simp at this
  · intro r hr
    obtain ⟨f, hin, h0⟩ := (two_pieces cv (sym r)).1 hr
    set c := f.symm 0 with hc
    have far : ∀ x ∈ box a b, dist x c ≤ r := by
      intro x hx
      have := hin ⟨x, hx, rfl⟩
      rw [cir, Metric.mem_closedBall, ← f.apply_symm_apply 0, f.dist_eq] at this
      exact this
    have hcn : ¬ (|c.re| < a/2 ∧ |c.im| < b/2) := by
      rintro ⟨h1, h2⟩
      apply h0
      have e := f.toHomeomorph.image_interior (box a b)
      change f '' interior (box a b) = interior (f '' box a b) at e
      rw [← e]
      refine ⟨c, ?_, by simp [hc]⟩
      refine mem_interior.2 ⟨{z | |z.re| < a/2 ∧ |z.im| < b/2}, fun z hz => ⟨hz.1.le, hz.2.le⟩, ?_, h1, h2⟩
      exact (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
        (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
    have corner : ∃ x ∈ box a b, (|c.re|+a/2)^2 + (|c.im|+b/2)^2 ≤ dist x c^2 := by
      have ha : 0 < a := hb.trans_le hab
      refine ⟨⟨if 0 ≤ c.re then -(a/2) else a/2, if 0 ≤ c.im then -(b/2) else b/2⟩, ⟨?_, ?_⟩, ?_⟩
      · dsimp only; rw [abs_le]; split_ifs <;> constructor <;> linarith
      · dsimp only; rw [abs_le]; split_ifs <;> constructor <;> linarith
      · rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im]
        split_ifs with h1 h2 h2
        · rw [abs_of_nonneg h1, abs_of_nonneg h2]; nlinarith
        · rw [abs_of_nonneg h1, abs_of_neg (not_le.1 h2)]; nlinarith
        · rw [abs_of_neg (not_le.1 h1), abs_of_nonneg h2]; nlinarith
        · rw [abs_of_neg (not_le.1 h1), abs_of_neg (not_le.1 h2)]; nlinarith
    obtain ⟨x, hx, hd⟩ := corner
    have hr' := far x hx
    have r0 : 0 ≤ r := dist_nonneg.trans hr'
    have sq : dist x c^2 ≤ r^2 := by gcongr
    refine Real.sqrt_le_iff.2 ⟨r0, le_trans ?_ (hd.trans sq)⟩
    have p := abs_nonneg c.re
    have q := abs_nonneg c.im
    rcases not_and_or.1 hcn with h | h
    · nlinarith [not_lt.1 h]
    · nlinarith [not_lt.1 h]

/-! ## One row of points -/

/-- The rectangle of width `a` and height `b`. -/
theorem def_rect (a b : ℝ) : Rows.rect a b = {z : ℂ | 0 ≤ z.re ∧ z.re ≤ a ∧ 0 ≤ z.im ∧ z.im ≤ b} := rfl

/-- **One row of points.** Suppose that every copy of `K` in the rectangle of width `L` and height `H` contains in its interior an open segment of
length at least `δ` on the line at height `y`, which ends at least `e` from the left wall and starts at least `e` from the right wall. If `n + 2` copies fit,
then `L ≥ n*δ + 2*e`. Nothing is asked of the shape of `K`. -/
theorem one_row {K : Set ℂ} {L H y δ e : ℝ} (hδ : 0 < δ) {n : ℕ}
    (chord : ∀ f : ℂ ≃ᵢ ℂ, f '' K ⊆ Rows.rect L H →
      ∃ x x', x + δ ≤ x' ∧ e ≤ x' ∧ x ≤ L - e ∧ ∀ t, x < t → t < x' → (⟨t, y⟩ : ℂ) ∈ interior (f '' K))
    (h : Fits (n+2) K (Rows.rect L H)) : n*δ + 2*e ≤ L := Rows.row_bound hδ chord h

/-- **The growth rule for convex pieces.** `P` is convex, lies in the strip of height `H` and meets the middle line exactly from `l` to `l + D`. It reaches at most
`m` further on both sides and has no horizontal chord longer than `2*D`. If every copy in a rectangle of height `H` has a middle chord of length at least `D`, then
`n + 2` copies fit in width `(n+2)*D + 2*m` and need width `(n+2)*D`. -/
theorem chain_growth {P : Set ℂ} {H l D m : ℝ} (n : ℕ) (cv : Convex ℝ P) (hD : 0 < D)
    (inside : ∀ z ∈ P, l - m ≤ z.re ∧ z.re ≤ l + D + m ∧ 0 ≤ z.im ∧ z.im ≤ H)
    (left : (⟨l, H/2⟩ : ℂ) ∈ P) (right : (⟨l+D, H/2⟩ : ℂ) ∈ P) (left' : (⟨l, H/2⟩ : ℂ) ∉ interior P) (right' : (⟨l+D, H/2⟩ : ℂ) ∉ interior P)
    (short : ∀ z ∈ interior P, z + ((2*D : ℝ) : ℂ) ∉ interior P) (ne : (interior P).Nonempty)
    (chord : ∀ L, ∀ f : ℂ ≃ᵢ ℂ, f '' P ⊆ Rows.rect L H →
      ∃ x, 0 ≤ x ∧ x + D ≤ L ∧ ∀ t, x < t → t < x + D → (⟨t, H/2⟩ : ℂ) ∈ interior (f '' P)) :
    Fits (n+2) P (Rows.rect ((n+2)*D + 2*m) H) ∧ ∀ L, Fits (n+2) P (Rows.rect L H) → (n+2)*D ≤ L :=
  Rows.growth n cv hD inside left right left' right' short ne chord

/-- **The exact rule for convex pieces.** If in addition the middle chord of every copy ends at least `D + m` from the left wall and starts at least `D + m` from the
right wall, then `(n+2)*D + 2*m` is the least width. -/
theorem chain_exact {P : Set ℂ} {H l D m : ℝ} (n : ℕ) (cv : Convex ℝ P) (hD : 0 < D)
    (inside : ∀ z ∈ P, l - m ≤ z.re ∧ z.re ≤ l + D + m ∧ 0 ≤ z.im ∧ z.im ≤ H)
    (left : (⟨l, H/2⟩ : ℂ) ∈ P) (right : (⟨l+D, H/2⟩ : ℂ) ∈ P) (left' : (⟨l, H/2⟩ : ℂ) ∉ interior P) (right' : (⟨l+D, H/2⟩ : ℂ) ∉ interior P)
    (short : ∀ z ∈ interior P, z + ((2*D : ℝ) : ℂ) ∉ interior P) (ne : (interior P).Nonempty)
    (chord : ∀ L, ∀ f : ℂ ≃ᵢ ℂ, f '' P ⊆ Rows.rect L H →
      ∃ x x', x + D ≤ x' ∧ D + m ≤ x' ∧ x ≤ L - (D + m) ∧ ∀ t, x < t → t < x' → (⟨t, H/2⟩ : ℂ) ∈ interior (f '' P)) :
    IsLeast {L : ℝ | Fits (n+2) P (Rows.rect L H)} ((n+2)*D + 2*m) :=
  Rows.criterion n cv hD inside left right left' right' short ne chord

/-- **Octagons in a rectangle, any number of them.** For every height `H` with `11/3 ≤ H ≤ (5+3√2)/2`, the least width that holds `n + 1` regular octagons
of side 1 is `n*(3+2√2-H) + 1+√2`. -/
theorem octagons_in_rectangle (n : ℕ) {H : ℝ} (h1 : 11/3 ≤ H) (h2 : H ≤ (5+3*√2)/2) :
    IsLeast {L : ℝ | Fits (n+1) octagon (Rows.rect L H)} (n*(3+2*√2-H) + (1+√2)) := Rows.Octagon.octagons n h1 h2

/-- The same for containers of one shape, `q` times as wide as high: `s` is the least height whenever it solves the linear equation and lies in the range. -/
theorem octagons_in_shape (n : ℕ) {q s : ℝ} (hq : 0 < q) (hs : s*(n+q) = n*(3+2*√2) + (1+√2)) (h1 : 11/3 ≤ s) (h2 : s ≤ (5+3*√2)/2) :
    IsLeast {s : ℝ | Fits (n+1) octagon (Rows.rect (q*s) s)} s := Rows.Octagon.octagons_ratio n hq hs h1 h2

/-- 4, 5 and 6 octagons in a 2:1 rectangle at once, with no certificate. The values agree with `octindom4`, `octindom5` and `octindom6` in `Optima.lean`. -/
theorem octagons_in_domino {n : ℕ} (h : n = 3 ∨ n = 4 ∨ n = 5) : IsLeast {s : ℝ | Fits (n+1) octagon (dom s)} ((n*(3+2*√2) + (1+√2))/(n+2)) := by
  have r1 : 1.4142 < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have r2 : √2 < 1.4143 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  exact octagons_in_shape n (q := 2) (s := (n*(3+2*√2) + (1+√2))/(n+2)) (by norm_num) (by field_simp)
    (by rcases h with rfl | rfl | rfl <;> push_cast <;> linarith) (by rcases h with rfl | rfl | rfl <;> push_cast <;> linarith)

/-- **Hexagons in a rectangle, lying flat.** For every height `H` with `5√3-6 ≤ H ≤ 7√3/4`, the least width that holds `n + 2` regular hexagons
of side 1 is `(n+1)*(3-H/√3) + 2`. -/
theorem hexagons_in_rectangle (n : ℕ) {H : ℝ} (h1 : 5*√3-6 ≤ H) (h2 : H ≤ 7*√3/4) :
    IsLeast {L : ℝ | Fits (n+2) hexagon (Rows.rect L H)} ((n+1)*(3-H/√3) + 2) := Rows.Hexagon.hexagons_flat n h1 h2

/-- **Hexagons in a rectangle, on a corner.** For every height `H` with `(12-3√3)/2 ≤ H < 2√3`, the least width that holds `n + 1` regular hexagons
of side 1 is `√3*(n*(4-H)+1)`. At `H = 2√3` two flat hexagons fit on top of each other and the formula ends. -/
theorem hexagons_in_higher_rectangle (n : ℕ) {H : ℝ} (h1 : (12-3*√3)/2 ≤ H) (h2 : H < 2*√3) :
    IsLeast {L : ℝ | Fits (n+1) hexagon (Rows.rect L H)} (√3*(n*(4-H)+1)) := Rows.Hexagon.hexagons_high n h1 h2

/-- 4 and 6 hexagons in a 2:1 rectangle, one from each formula, with no certificate. The values agree with `hexindom4` and `hexindom6` in `Optima.lean`. -/
theorem hexagons_in_domino : IsLeast {s : ℝ | Fits 4 hexagon (dom s)} (22-11*√3) ∧ IsLeast {s : ℝ | Fits 6 hexagon (dom s)} ((315-42*√3)/71) := by
  have hr : √3^2 = 3 := Real.sq_sqrt (by norm_num)
  have r1 : 1.732 < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have r2 : √3 < 1.7321 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor
  · have e : 3/√3 = √3 := by rw [div_eq_iff (by linarith)]; linarith
    refine Rows.Hexagon.flat_ratio 2 (q := 2) (by norm_num) ?_ (by linarith) (by linarith)
    push_cast; rw [show ((2:ℝ)+1)/√3 = √3 by rw [← e]; norm_num]; linear_combination (-11)*hr
  · refine Rows.Hexagon.high_ratio 5 (q := 2) (by norm_num) ?_ (by linarith) (by linarith)
    push_cast; linear_combination (-(210/71))*hr

/-- The place of the second hexagon behind a first one turned by `θ`: how far its centre is from the wall when the first one touches the wall and the floor
and the second one lies flat at the ceiling with a corner on the line through the upper right side of the first. This line separates the two. They need not touch. -/
theorem def_tip (H θ : ℝ) : Rows.Tips.tip H θ = Real.cos θ + (√3+(√3*Real.cos θ+Real.sin θ)
    -(H-√3/2-(√3*Real.cos θ+Real.sin θ)/2)*(Real.cos θ+√3*Real.sin θ))/(√3*Real.cos θ-Real.sin θ) := rfl

/-- **Three or more hexagons in a rectangle, up to height 13/4.** From `7√3/4` on, `n + 3` regular hexagons of side 1 fit into width `L` exactly when they fit
in a zigzag whose other hexagons lie flat and whose first and last one are turned by one angle `θ` between 0° and 30°, in opposite directions if the number of hexagons is odd and in the same direction if it is even. -/
theorem hexagons_with_turned_ends (n : ℕ) {H L : ℝ} (h1 : 7*√3/4 ≤ H) (h2 : H ≤ 13/4) :
    Fits (n+3) hexagon (Rows.rect L H) ↔ ∃ θ ∈ Set.Icc 0 (Real.pi/6), 2*Rows.Tips.tip H θ + n*(3-H/√3) ≤ L := Rows.Tips.hexagons_tips n h1 h2

/-- For three or more hexagons the formula of `hexagons_in_rectangle` holds up to the height `15√3/8` and fails above it, up to 13/4. -/
theorem flat_hexagons_end (n : ℕ) {H : ℝ} (h1 : 5*√3-6 ≤ H) (h2 : H ≤ 13/4) :
    IsLeast {L : ℝ | Fits (n+3) hexagon (Rows.rect L H)} ((n+2)*(3-H/√3) + 2) ↔ H ≤ 15*√3/8 := Rows.Tips.hexagons_flat_iff n h1 h2

/-- The height of the 2:1 rectangle around five hexagons whose first and last one are turned by `θ`. -/
theorem def_five (θ : ℝ) : Rows.Tips.five θ = ((Real.cos θ+3)*(√3*Real.cos θ-Real.sin θ) + (√3+√3*Real.cos θ+Real.sin θ)*(1+(Real.cos θ+√3*Real.sin θ)/2))
    / ((1+1/√3)*(√3*Real.cos θ-Real.sin θ) + (Real.cos θ+√3*Real.sin θ)) := rfl

/-- **Five hexagons in a 2:1 rectangle.** The least height is the least value of `five`. It lies between 3.2487102 and 3.2487103. -/
theorem five_hexagons_in_domino : ∃ θ ∈ Set.Icc 0 (Real.pi/6), (∀ φ ∈ Set.Icc 0 (Real.pi/6), Rows.Tips.five θ ≤ Rows.Tips.five φ) ∧
    IsLeast {s : ℝ | Fits 5 hexagon (dom s)} (Rows.Tips.five θ) ∧ 3.2487102 < Rows.Tips.five θ ∧ Rows.Tips.five θ < 3.2487103 := Rows.Tips.five_hexagons

/-- **Two hexagons lying flat, every height.** For two hexagons the formula of `hexagons_in_rectangle` is `5 - H/√3`. It gives the least width exactly for `5√3-6 ≤ H ≤ 7√3/4`
and at the two single heights `√3` and `5√3-3`. -/
theorem two_flat_hexagons {H : ℝ} : IsLeast {L : ℝ | Fits 2 hexagon (Rows.rect L H)} (5-H/√3) ↔ (5*√3-6 ≤ H ∧ H ≤ 7*√3/4) ∨ H = √3 ∨ H = 5*√3-3 :=
  Rows.HexTwo.flat_two_iff.trans or_left_comm

/-- **Two hexagons on a corner, every height.** For two hexagons the formula of `hexagons_in_higher_rectangle` is `√3*(5-H)`. It gives the least width exactly for `13/4 ≤ H < 2√3`
and at the single height 4. -/
theorem two_hexagons_on_corner {H : ℝ} : IsLeast {L : ℝ | Fits 2 hexagon (Rows.rect L H)} (√3*(5-H)) ↔ (13/4 ≤ H ∧ H < 2*√3) ∨ H = 4 := Rows.HexTwo.high_two_all

/-- No larger interval of heights will do for either formula. -/
theorem two_hexagon_intervals {I : Set ℝ} (hI : I.OrdConnected) :
    (Set.Icc (5*√3-6) (7*√3/4) ⊆ I → (∀ H ∈ I, IsLeast {L : ℝ | Fits 2 hexagon (Rows.rect L H)} (5-H/√3)) → I = Set.Icc (5*√3-6) (7*√3/4)) ∧
    (Set.Ico (13/4) (2*√3) ⊆ I → (∀ H ∈ I, IsLeast {L : ℝ | Fits 2 hexagon (Rows.rect L H)} (√3*(5-H))) → I = Set.Ico (13/4) (2*√3)) :=
  ⟨Rows.HexTwo.flat_two_max hI, Rows.HexTwo.high_two_max hI⟩

/-- Outside each of the four ends, as close to it as you like, there is a height at which two hexagons have a strictly narrower packing than the formula says. -/
theorem two_hexagons_outside {ε : ℝ} (h : 0 < ε) :
    ((∃ H, 5*√3-6-ε < H ∧ H < 5*√3-6 ∧ ∃ L < 5-H/√3, Fits 2 hexagon (Rows.rect L H)) ∧ ∃ H, 7*√3/4 < H ∧ H < 7*√3/4+ε ∧ ∃ L < 5-H/√3, Fits 2 hexagon (Rows.rect L H)) ∧
    (∃ H, 13/4-ε < H ∧ H < 13/4 ∧ ∃ L < √3*(5-H), Fits 2 hexagon (Rows.rect L H)) ∧ ∃ H, 2*√3 < H ∧ H < 2*√3+ε ∧ ∃ L < √3*(5-H), Fits 2 hexagon (Rows.rect L H) :=
  ⟨Rows.HexTwo.flat_two_near h, (Rows.HexTwo.high_two_near h).1, Rows.HexTwo.high_two_right h⟩

/-- **Pentagons in a rectangle.** `φ` is the golden ratio. For every height `H` with `√5φ²/(1+tan 54°) ≤ H ≤ φ³·sin 36°`, the least width that holds `n + 2` regular
pentagons of side 1 is `(n+1)*(φ³-H·tan 54°) + φ`. -/
theorem pentagons_in_rectangle (n : ℕ) {H : ℝ} (h1 : √5*Real.goldenRatio^2/(1+Real.tan (3*Real.pi/10)) ≤ H) (h2 : H ≤ Real.goldenRatio^3*Real.sin (Real.pi/5)) :
    IsLeast {L : ℝ | Fits (n+2) pentagon (Rows.rect L H)} ((n+1)*(Real.goldenRatio^3-H*Real.tan (3*Real.pi/10)) + Real.goldenRatio) := Rows.Pentagon.pentagons n h1 h2

/-- **Three or more pentagons in a rectangle.** The formula holds from height 2.26 on. This is `pentagons_in_rectangle` with a longer range, for `n + 3` pentagons. -/
theorem three_pentagons_in_rectangle (n : ℕ) {H : ℝ} (h1 : 2.26 ≤ H) (h2 : H ≤ Real.goldenRatio^3*Real.sin (Real.pi/5)) :
    IsLeast {L : ℝ | Fits (n+3) pentagon (Rows.rect L H)} ((n+2)*(Real.goldenRatio^3-H*Real.tan (3*Real.pi/10)) + Real.goldenRatio) := Rows.Pentagon.Low.pentagons_all n h1 h2

/-- 4 and 5 pentagons in a 2:1 rectangle, with no certificate. The values agree with `penindom4` and `penindom5` in `Optima.lean`. -/
theorem pentagons_in_domino : IsLeast {s : ℝ | Fits 4 pentagon (dom s)} ((-1220-236*√5+(723+363*√5)*√(10-2*√5))/796) ∧
    IsLeast {s : ℝ | Fits 5 pentagon (dom s)} ((-105-√5+(54+32*√5)*√(10-2*√5))/76) := by
  have e : Real.goldenRatio = (1+√5)/2 := rfl
  have a1 : 2.236 < √5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have a2 : √5 < 2.2361 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hA : √5^2 = 5 := Real.sq_sqrt (by norm_num)
  have hR : √(10-2*√5)^2 = 10-2*√5 := Real.sq_sqrt (by linarith)
  have r1 : 2.351 < √(10-2*√5) := by rw [Real.lt_sqrt (by norm_num)]; linarith
  have r2 : √(10-2*√5) < 2.3512 := by rw [Real.sqrt_lt' (by norm_num)]; linarith
  refine ⟨Rows.Pentagon.Low.ratio_low 1 (q := 2) (by norm_num) ?_ ?_ ?_, Rows.Pentagon.ratio 3 (q := 2) (by norm_num) ?_ ?_ ?_⟩
  · rw [Rows.Pentagon.tan54, Packing.K.sin36, e]
    generalize √(10-2*√5) = R at hR ⊢; generalize √5 = A at hA hR ⊢
    push_cast; linear_combination (3267/15920*A^2 + 747/995*A + 2169/3184)*hR + (-1563/1990*A - 531/3980*R - 1143/1990)*hA
  · generalize √(10-2*√5) = R at r1 r2 ⊢; generalize √5 = A at a1 a2 ⊢
    have := mul_le_mul a1.le r1.le (by norm_num) (by linarith)
    linarith
  · rw [Rows.Pentagon.ends.2, Packing.K.sin36, e]
    generalize √(10-2*√5) = R at r1 r2 ⊢; generalize √5 = A at a1 a2 ⊢
    have := mul_le_mul a1.le r1.le (by norm_num) (by linarith)
    have := mul_le_mul a2.le r2.le (by linarith) (by norm_num)
    linarith
  · rw [Rows.Pentagon.tan54, Packing.K.sin36, e]
    generalize √(10-2*√5) = R at hR ⊢; generalize √5 = A at hA hR ⊢
    push_cast; linear_combination (24/95*A^2 + 161/190*A + 27/38)*hR + (-191/190*A - 3/380*R - 127/190)*hA
  · rw [Rows.Pentagon.ends.1, Packing.K.sin36, e]
    generalize √(10-2*√5) = R at r1 r2 ⊢; generalize √5 = A at a1 a2 ⊢
    have := mul_le_mul a1.le r1.le (by norm_num) (by linarith)
    have := mul_le_mul a2.le r2.le (by linarith) (by norm_num)
    linarith
  · rw [Rows.Pentagon.ends.2, Packing.K.sin36, e]
    generalize √(10-2*√5) = R at r1 r2 ⊢; generalize √5 = A at a1 a2 ⊢
    have := mul_le_mul a1.le r1.le (by norm_num) (by linarith)
    have := mul_le_mul a2.le r2.le (by linarith) (by norm_num)
    linarith

/-- **A bound for two pieces.** Let `K` be convex with an interior and let `B` be symmetric about 0 and reach at most `R` from 0. If two copies of `K` fit in `B`, then `K` fits
in a strip of height `R`. So `R` is at least the least width of `K`. -/
theorem two_pieces_strip {K B : Set ℂ} (hK : Convex ℝ K) (ne : (interior K).Nonempty) (hB : ∀ x ∈ B, -x ∈ B) {R : ℝ} (R0 : 0 ≤ R) (hR : ∀ z ∈ B, z.re^2+z.im^2 ≤ R^2)
    (h : Fits 2 K B) : ∃ g : ℂ ≃ᵢ ℂ, ∀ z ∈ g '' K, 0 ≤ z.im ∧ z.im ≤ R :=
  Rows.Two.strip (fun f => by simpa using hK.affine_image (f.toRealAffineIsometryEquiv.toAffineEquiv : ℂ →ᵃ[ℝ] ℂ)) ne R0 hR ((two_pieces hK hB).1 h)

/-- Two regular pentagons in a regular hexagon. -/
theorem two_pentagons_in_hexagon : IsLeast {s : ℝ | Fits 2 pentagon (hex s)} (√(5+2*√5)/2) := by
  have sym : ∀ s : ℝ, ∀ x ∈ hex s, -x ∈ hex s := by
    rintro s x ⟨h1, h2, h3⟩
    refine ⟨by simpa using h1, ?_, ?_⟩
    · rw [Complex.neg_re, Complex.neg_im, show √3 * -x.re + -x.im = -(√3*x.re+x.im) by ring, abs_neg]; exact h2
    · rw [Complex.neg_re, Complex.neg_im, show √3 * -x.re - -x.im = -(√3*x.re-x.im) by ring, abs_neg]; exact h3
  rw [Rows.Two.tall]
  exact ⟨(two_pieces Rows.Two.pentagon_convex (sym _)).2 Rows.Two.hexagon_case.1, fun s hs => Rows.Two.hexagon_case.2 s ((two_pieces Rows.Two.pentagon_convex (sym s)).1 hs)⟩

/-- Two regular pentagons in a regular octagon. -/
theorem two_pentagons_in_octagon : IsLeast {s : ℝ | Fits 2 pentagon (oct s)} (√(2-√2)*(√(5+2*√5)/2)) := by
  have sym : ∀ s : ℝ, ∀ x ∈ oct s, -x ∈ oct s := by
    rintro s x ⟨h1, h2, h3, h4⟩
    refine ⟨by simpa using h1, by simpa using h2, ?_, ?_⟩
    · rw [Complex.neg_re, Complex.neg_im, show -x.re + -x.im = -(x.re+x.im) by ring, abs_neg]; exact h3
    · rw [Complex.neg_re, Complex.neg_im, show -x.re - -x.im = -(x.re-x.im) by ring, abs_neg]; exact h4
  rw [Rows.Two.tall]
  exact ⟨(two_pieces Rows.Two.pentagon_convex (sym _)).2 Rows.Two.octagon_case.1, fun s hs => Rows.Two.octagon_case.2 s ((two_pieces Rows.Two.pentagon_convex (sym s)).1 hs)⟩

/-- info: 'Theory.two_pieces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms two_pieces
/-- info: 'Theory.weights_cannot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms weights_cannot
/-- info: 'Theory.no_weight_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms no_weight_proof
/-- info: 'Theory.measure_cannot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms measure_cannot
/-- info: 'Theory.two_rectangles_in_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms two_rectangles_in_disc
/-- info: 'Theory.one_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms one_row
/-- info: 'Theory.chain_growth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chain_growth
/-- info: 'Theory.chain_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chain_exact
/-- info: 'Theory.octagons_in_rectangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms octagons_in_rectangle
/-- info: 'Theory.octagons_in_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms octagons_in_shape
/-- info: 'Theory.octagons_in_domino' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms octagons_in_domino
/-- info: 'Theory.hexagons_in_rectangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hexagons_in_rectangle
/-- info: 'Theory.hexagons_in_higher_rectangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hexagons_in_higher_rectangle
/-- info: 'Theory.hexagons_in_domino' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hexagons_in_domino
/-- info: 'Theory.hexagons_with_turned_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hexagons_with_turned_ends
/-- info: 'Theory.flat_hexagons_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms flat_hexagons_end
/-- info: 'Theory.five_hexagons_in_domino' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms five_hexagons_in_domino
/-- info: 'Theory.pentagons_in_rectangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pentagons_in_rectangle
/-- info: 'Theory.three_pentagons_in_rectangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms three_pentagons_in_rectangle
/-- info: 'Theory.pentagons_in_domino' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pentagons_in_domino
/-- info: 'Theory.two_pieces_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms two_pieces_strip
/-- info: 'Theory.two_pentagons_in_hexagon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms two_pentagons_in_hexagon
/-- info: 'Theory.two_pentagons_in_octagon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms two_pentagons_in_octagon
/-- info: 'Theory.two_flat_hexagons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms two_flat_hexagons
/-- info: 'Theory.two_hexagons_on_corner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms two_hexagons_on_corner
/-- info: 'Theory.two_hexagon_intervals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms two_hexagon_intervals
/-- info: 'Theory.two_hexagons_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms two_hexagons_outside
end Theory
