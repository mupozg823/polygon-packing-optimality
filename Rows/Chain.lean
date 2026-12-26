import Rows
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Complex.Convex
/-!
# The chain

One rule behind the zigzags of `Rows/Octagon.lean` and `Rows/Hexagon.lean`, for any convex piece: turn it by half a turn about the end of its middle chord,
again and again. `chain` is the packing, `growth` and `criterion` say when it cannot be improved.
-/
open Real Packing Set
namespace Rows

/-- **The chain.** Let `P` be convex in the strip `0 ≤ im ≤ H` and let it meet the middle line exactly from `l` to `l + D`, with overhang at most `m`
on both sides. Turn it by half a turn about the right end of that segment, turn the result about its right end, and so on. Neighbours are kept apart by a line
through the common end. Copies two steps apart are translates by `2*D`, and they are kept apart when `P` has no horizontal chord longer than `2*D`. -/
theorem chain {P : Set ℂ} {H l D m : ℝ} (n : ℕ) (cv : Convex ℝ P) (hD : 0 < D)
    (inside : ∀ z ∈ P, l - m ≤ z.re ∧ z.re ≤ l + D + m ∧ 0 ≤ z.im ∧ z.im ≤ H)
    (hl : (⟨l, H/2⟩ : ℂ) ∈ P) (hr : (⟨l+D, H/2⟩ : ℂ) ∈ P) (hl' : (⟨l, H/2⟩ : ℂ) ∉ interior P) (hr' : (⟨l+D, H/2⟩ : ℂ) ∉ interior P)
    (short : ∀ z ∈ interior P, z + ((2*D : ℝ) : ℂ) ∉ interior P) (ne : (interior P).Nonempty) :
    Fits n P (rect (n*D + 2*m) H) := by
  -- the two kinds of copies
  let s : ℝ := m - l
  let T : ℝ → ℂ ≃ᵢ ℂ := fun a => IsometryEquiv.addRight (a : ℂ)
  let U : ℝ → ℂ ≃ᵢ ℂ := fun a => (IsometryEquiv.neg ℂ).trans (IsometryEquiv.addRight (⟨a, H⟩ : ℂ))
  have hT : ∀ a z, T a z = z + (a:ℂ) := fun _ _ => rfl
  have hU : ∀ a z, U a z = -z + (⟨a, H⟩ : ℂ) := fun _ _ => rfl
  have iT : ∀ a w, w ∈ interior (T a '' P) → w - (a:ℂ) ∈ interior P := by
    intro a w hw
    have := (T a).toHomeomorph.image_interior P
    change T a '' interior P = interior (T a '' P) at this
    rw [← this] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    rw [hT]; simpa using hz
  have iU : ∀ a w, w ∈ interior (U a '' P) → (⟨a, H⟩ : ℂ) - w ∈ interior P := by
    intro a w hw
    have := (U a).toHomeomorph.image_interior P
    change U a '' interior P = interior (U a '' P) at this
    rw [← this] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    rw [hU]; simpa using hz
  let f : ℕ → ℂ ≃ᵢ ℂ := fun i => if Even i then T (s + i*D) else U (s + 2*l + (i+1)*D)
  -- supporting lines at the two ends
  obtain ⟨φ, hφ⟩ := geometric_hahn_banach_open_point cv.interior isOpen_interior hr'
  obtain ⟨ψ, hψ⟩ := geometric_hahn_banach_open_point cv.interior isOpen_interior hl'
  have cl : ∀ (χ : ℂ →L[ℝ] ℝ) (c : ℝ), (∀ a ∈ interior P, χ a < c) → ∀ a ∈ P, χ a ≤ c := by
    intro χ c h a ha
    have : a ∈ closure (interior P) := by rw [cv.closure_interior_eq_closure_of_nonempty_interior ne]; exact subset_closure ha
    exact closure_minimal (fun z hz => (h z hz).le) (isClosed_le χ.continuous continuous_const) this
  have lin : ∀ (χ : ℂ →L[ℝ] ℝ) (x : ℝ), χ (x:ℂ) = x * χ 1 := by
    intro χ x
    have : (x:ℂ) = x • (1:ℂ) := by simp
    rw [this, map_smul, smul_eq_mul]
  have pt : (⟨l+D, H/2⟩ : ℂ) = ⟨l, H/2⟩ + ((D:ℝ):ℂ) := by apply Complex.ext <;> simp
  have φ1 : 0 ≤ φ 1 := by
    have := cl φ _ hφ _ hl
    rw [pt, map_add, lin] at this
    nlinarith
  have ψ1 : ψ 1 ≤ 0 := by
    have := cl ψ _ hψ _ hr
    rw [pt, map_add, lin] at this
    nlinarith
  have twice : ∀ x : ℝ, (⟨2*l + x, H⟩ : ℂ) = ⟨l, H/2⟩ + ⟨l, H/2⟩ + ((x:ℝ):ℂ) := fun x => by apply Complex.ext <;> (simp; try ring)
  refine ⟨fun i => f i, fun i => ?_, ?_⟩
  · have i1 : ((i:ℕ):ℝ) + 1 ≤ n := by exact_mod_cast i.2
    have i0 : (0:ℝ) ≤ ((i:ℕ):ℝ) := Nat.cast_nonneg _
    have p0 := mul_nonneg i0 hD.le
    have p1 := mul_le_mul_of_nonneg_right i1 hD.le
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨a, b, c, d⟩ := inside z hz
    by_cases h : Even (i:ℕ)
    · simp only [f, h, ite_eq_left, hT]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, s] <;> linarith
    · simp only [f, h, ite_eq_right, not_false_eq_true, hU]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, s] <;> linarith
  · -- translates never meet
    have far : ∀ k : ℕ, ∀ z ∈ interior P, z + ((2*(k+1)*D : ℝ) : ℂ) ∉ interior P := by
      intro k z hz hz'
      refine short z hz ?_
      have k0 : (0:ℝ) < k+1 := by positivity
      have := cv.interior hz hz' (a := k/(k+1)) (b := 1/(k+1)) (by positivity) (by positivity) (by field_simp)
      convert this using 1
      have kc : ((k:ℂ)+1) ≠ 0 := by exact_mod_cast k0.ne'
      simp only [Complex.real_smul]; push_cast; field_simp; ring
    have main : ∀ i j : ℕ, i < j → Disjoint (interior (f i '' P)) (interior (f j '' P)) := by
      intro i j hij
      rw [Set.disjoint_left]
      intro w h1 h2
      have hc : (i:ℝ) + 1 ≤ j := by exact_mod_cast hij
      by_cases hi : Even i <;> by_cases hj : Even j
      · obtain ⟨k, hk⟩ : ∃ k, j = i + 2*(k+1) := by
          obtain ⟨a, rfl⟩ := hi; obtain ⟨b, rfl⟩ := hj; exact ⟨b-a-1, by omega⟩
        simp only [f, hi, hj, ite_eq_left] at h1 h2
        refine far k _ (iT _ _ h2) ?_
        have e : w - ((s + (j:ℝ)*D : ℝ):ℂ) + ((2*(k+1)*D : ℝ):ℂ) = w - ((s + (i:ℝ)*D : ℝ):ℂ) := by rw [hk]; push_cast; ring
        rw [e]; exact iT _ _ h1
      · simp only [f, hi, hj, ite_eq_left, ite_eq_right, not_false_eq_true] at h1 h2
        have a := hφ _ (iT _ _ h1)
        have b := hφ _ (iU _ _ h2)
        rw [show s + 2*l + ((j:ℝ)+1)*D = 2*l + (s + ((j:ℝ)+1)*D) by ring, twice, map_sub, map_add, map_add, lin, pt, map_add, lin] at b
        rw [map_sub, lin, pt, map_add, lin] at a
        nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ j - (i+1)) hD.le) φ1]
      · simp only [f, hi, hj, ite_eq_left, ite_eq_right, not_false_eq_true] at h1 h2
        have a := hψ _ (iU _ _ h1)
        have b := hψ _ (iT _ _ h2)
        rw [show s + 2*l + ((i:ℝ)+1)*D = 2*l + (s + ((i:ℝ)+1)*D) by ring, twice, map_sub, map_add, map_add, lin] at a
        rw [map_sub, lin] at b
        nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ j - (i+1)) hD.le) (neg_nonneg.2 ψ1)]
      · obtain ⟨k, hk⟩ : ∃ k, j = i + 2*(k+1) := by
          rw [Nat.not_even_iff_odd] at hi hj
          obtain ⟨a, rfl⟩ := hi; obtain ⟨b, rfl⟩ := hj; exact ⟨b-a-1, by omega⟩
        simp only [f, hi, hj, ite_eq_right, not_false_eq_true] at h1 h2
        refine far k _ (iU _ _ h1) ?_
        have e : (⟨s + 2*l + ((i:ℝ)+1)*D, H⟩ : ℂ) - w + ((2*(k+1)*D : ℝ):ℂ) = ⟨s + 2*l + ((j:ℝ)+1)*D, H⟩ - w := by
          rw [hk]; apply Complex.ext <;> (simp; try ring)
        rw [e]; exact iU _ _ h2
    intro i j hij
    rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h) : (i:ℕ) ≠ j) with h | h
    · exact main _ _ h
    · exact (main _ _ h).symm

/-- **The growth rule.** Under the same conditions on `P`, if every copy in a rectangle of height `H` has a middle chord at least as long, then `n` copies
need width `n*D` and fit in width `n*D + 2*m`. So the width per piece tends to the shortest middle chord. -/
theorem growth {P : Set ℂ} {H l D m : ℝ} (n : ℕ) (cv : Convex ℝ P) (hD : 0 < D)
    (inside : ∀ z ∈ P, l - m ≤ z.re ∧ z.re ≤ l + D + m ∧ 0 ≤ z.im ∧ z.im ≤ H)
    (hl : (⟨l, H/2⟩ : ℂ) ∈ P) (hr : (⟨l+D, H/2⟩ : ℂ) ∈ P) (hl' : (⟨l, H/2⟩ : ℂ) ∉ interior P) (hr' : (⟨l+D, H/2⟩ : ℂ) ∉ interior P)
    (short : ∀ z ∈ interior P, z + ((2*D : ℝ) : ℂ) ∉ interior P) (ne : (interior P).Nonempty)
    (chord : ∀ L, ∀ f : ℂ ≃ᵢ ℂ, f '' P ⊆ rect L H →
      ∃ x, 0 ≤ x ∧ x + D ≤ L ∧ ∀ t, x < t → t < x + D → (⟨t, H/2⟩ : ℂ) ∈ interior (f '' P)) :
    Fits (n+2) P (rect ((n+2)*D + 2*m) H) ∧ ∀ L, Fits (n+2) P (rect L H) → (n+2)*D ≤ L := by
  constructor
  · have := chain (m := m) (n+2) cv hD inside hl hr hl' hr' short ne
    push_cast at this; exact this
  · intro L hL
    have := row_bound (e := D) hD (fun f hf => by
      obtain ⟨x, h1, h2, h3⟩ := chord L f hf
      exact ⟨x, x+D, le_rfl, by linarith, by linarith, h3⟩) hL
    linarith

/-- **The exact criterion.** Let `P` be convex, placed in the strip of height `H` with middle chord from `l` to `l + D` and overhang `m` on both sides, and with no
horizontal chord longer than `2*D`. If every copy in a rectangle of height `H` has a middle chord at least as long that reaches at least as far from both walls, then
the chain is optimal for every number of copies. -/
theorem criterion {P : Set ℂ} {H l D m : ℝ} (n : ℕ) (cv : Convex ℝ P) (hD : 0 < D)
    (inside : ∀ z ∈ P, l - m ≤ z.re ∧ z.re ≤ l + D + m ∧ 0 ≤ z.im ∧ z.im ≤ H)
    (hl : (⟨l, H/2⟩ : ℂ) ∈ P) (hr : (⟨l+D, H/2⟩ : ℂ) ∈ P) (hl' : (⟨l, H/2⟩ : ℂ) ∉ interior P) (hr' : (⟨l+D, H/2⟩ : ℂ) ∉ interior P)
    (short : ∀ z ∈ interior P, z + ((2*D : ℝ) : ℂ) ∉ interior P) (ne : (interior P).Nonempty)
    (chord : ∀ L, ∀ f : ℂ ≃ᵢ ℂ, f '' P ⊆ rect L H →
      ∃ x x', x + D ≤ x' ∧ D + m ≤ x' ∧ x ≤ L - (D + m) ∧ ∀ t, x < t → t < x' → (⟨t, H/2⟩ : ℂ) ∈ interior (f '' P)) :
    IsLeast {L : ℝ | Fits (n+2) P (rect L H)} ((n+2)*D + 2*m) := by
  constructor
  · have := chain (m := m) (n+2) cv hD inside hl hr hl' hr' short ne
    push_cast at this; exact this
  · intro L hL
    have := row_bound hD (chord L) hL
    linarith
end Rows
