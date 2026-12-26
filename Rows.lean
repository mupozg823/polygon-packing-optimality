import PackAudit.Shapes
import Mathlib.Topology.Algebra.Module.FiniteDimension
/-!
# One row of points

The proofs behind the last statements of `Theory.lean`. `Optima.lean` proves single values with certificates. Here one short argument gives
the exact minimum for every number of pieces, with no certificate. `THEORY.md` explains it in words.

This file holds what does not depend on the piece: the lower bound (`row_bound`), the packing (`zigzag`) and containers of one shape (`ratio`).
`Rows/Octagon.lean` and `Rows/Hexagon.lean` supply the geometry of one piece.
-/
open Real Packing Set
namespace Rows

/-- The rectangle of width `a` and height `b` with a corner at 0. `rect (2*s) s` is the container `dom s`, `rect s s` is `squ s`. -/
def rect (a b : ℝ) : Set ℂ := {z | 0 ≤ z.re ∧ z.re ≤ a ∧ 0 ≤ z.im ∧ z.im ≤ b}

/-- **The row lemma.** Every copy of `K` in the rectangle contains in its interior an open segment of length at least `δ` on the line at height `y`,
which ends at least `e` from the left wall and starts at least `e` from the right wall. -/
theorem row_bound {K : Set ℂ} {L H y δ e : ℝ} (hδ : 0 < δ) {n : ℕ}
    (chord : ∀ f : ℂ ≃ᵢ ℂ, f '' K ⊆ rect L H → ∃ x x', x + δ ≤ x' ∧ e ≤ x' ∧ x ≤ L - e ∧ ∀ t, x < t → t < x' → (⟨t, y⟩ : ℂ) ∈ interior (f '' K))
    (h : Fits (n+2) K (rect L H)) : n*δ + 2*e ≤ L := by
  by_contra! hL
  obtain ⟨f, hin, hd⟩ := h
  -- slightly closer points, slightly nearer to the walls
  set g := n*δ + 2*e - L with hg
  have g0 : 0 < g := by linarith
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨η, η0, hη, hηδ⟩ : ∃ η, 0 < η ∧ (n+2)*η < g ∧ η < δ := by
    refine ⟨min (g/(2*(n+2))) (δ/2), lt_min (by positivity) (by linarith), ?_, (min_le_right _ _).trans_lt (by linarith)⟩
    calc (n+2)*min (g/(2*(n+2))) (δ/2) ≤ (n+2)*(g/(2*(n+2))) := by gcongr; exact min_le_left _ _
      _ = g/2 := by field_simp
      _ < g := by linarith
  let p : ℕ → ℝ := fun j => (e-η) + j*(δ-η)
  have hit : ∀ i, ∃ j : Fin (n+1), (⟨p j, y⟩ : ℂ) ∈ interior (f i '' K) := by
    intro i
    obtain ⟨x, x', h0, h1, h2, h3⟩ := chord (f i) (hin i)
    have last : x < p n := by
      have : p n = (e-η) + n*(δ-η) := rfl
      rw [this]; nlinarith
    classical
    have ex : ∃ j, x < p j := ⟨n, last⟩
    refine ⟨⟨Nat.find ex, Nat.lt_succ_of_le (Nat.find_min' ex last)⟩, h3 _ (Nat.find_spec ex) ?_⟩
    change p (Nat.find ex) < x'
    rcases Nat.eq_zero_or_pos (Nat.find ex) with h0 | h0
    · rw [h0]; have : p 0 = e-η := by simp [p]
      rw [this]; linarith
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
      have := Nat.find_min ex (m := m) (by omega)
      rw [hm]
      have e1 : p (m+1) = p m + (δ-η) := by simp only [p]; push_cast; ring
      change p (m+1) < _
      rw [e1]; linarith
  choose j hj using hit
  obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt j (by simp)
  exact Set.disjoint_left.1 (hd a b hab) (hj a) (he ▸ hj b)

/-- A set on one side of a line has its interior strictly on that side. -/
theorem strict_side {A : Set ℂ} {a b c : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) (h : ∀ z ∈ A, a*z.re + b*z.im ≤ c) :
    ∀ z ∈ interior A, a*z.re + b*z.im < c := by
  let φ : ℂ →L[ℝ] ℝ := a • Complex.reCLM + b • Complex.imCLM
  have hφ : ∀ z, φ z = a*z.re + b*z.im := fun z => by simp [φ]
  have sq : 0 < a*a + b*b := by
    rcases hab with h | h
    · have := mul_self_pos.2 h; nlinarith [mul_self_nonneg b]
    · have := mul_self_pos.2 h; nlinarith [mul_self_nonneg a]
  have sur : Function.Surjective φ := fun t => ⟨⟨t/(a*a+b*b)*a, t/(a*a+b*b)*b⟩, by
    rw [hφ, show a*(t/(a*a+b*b)*a) + b*(t/(a*a+b*b)*b) = t/(a*a+b*b)*(a*a+b*b) by ring, div_mul_cancel₀ _ sq.ne']⟩
  have op : IsOpen (φ '' interior A) := (φ.toLinearMap.isOpenMap_of_finiteDimensional sur) _ isOpen_interior
  have sub : φ '' interior A ⊆ Iio c := by
    rw [← interior_Iic]
    refine interior_maximal ?_ op
    rintro _ ⟨z, hz, rfl⟩
    rw [hφ]; exact h z (interior_subset hz)
  intro z hz
  have := sub ⟨z, hz, rfl⟩
  rwa [hφ] at this

/-- **The zigzag.** Copies of `K`, alternately on the floor and at the ceiling, each a step `d` to the right of the last. Neighbours are kept apart by
a sloping line, copies two steps apart by a vertical one. -/
theorem zigzag {K : Set ℂ} {p q α β γ d H : ℝ} (n : ℕ) (hα : 0 < α) (box : ∀ z ∈ K, |z.re| ≤ p ∧ |z.im| ≤ q)
    (slope : ∀ z ∈ K, |α*z.re + β*z.im| ≤ γ ∧ |α*z.re - β*z.im| ≤ γ) (d0 : 0 ≤ d) (hp : p ≤ d) (hq : 2*q ≤ H) (touch : 2*γ ≤ α*d + β*(H-2*q)) :
    Fits (n+1) K (rect (n*d + 2*p) H) := by
  let c : ℕ → ℂ := fun i => ⟨p + i*d, if Even i then q else H-q⟩
  have inv : ∀ (w z : ℂ), z ∈ (IsometryEquiv.addRight w) '' K ↔ z - w ∈ K := by
    intro w z; constructor
    · rintro ⟨x, hx, rfl⟩; simpa using hx
    · intro h; exact ⟨z-w, h, by simp⟩
  have im : ∀ i, (c i).im = q ∨ (c i).im = H-q := fun i => by
    by_cases h : Even i
    · left; simp [c, h]
    · right; simp [c, h]
  refine ⟨fun i => IsometryEquiv.addRight (c i), fun i => ?_, ?_⟩
  · intro z hz
    obtain ⟨a, b⟩ := box _ ((inv _ _).1 hz)
    rw [abs_le] at a b
    simp only [Complex.sub_re, Complex.sub_im] at a b
    have i1 : ((i:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 i.2
    have i0 : (0:ℝ) ≤ ((i:ℕ):ℝ) := Nat.cast_nonneg _
    have p1 := mul_le_mul_of_nonneg_right i1 d0
    have p0 := mul_nonneg i0 d0
    have e : (c i).re = p + ((i:ℕ):ℝ)*d := rfl
    rw [e] at a
    refine ⟨by linarith, by linarith, ?_, ?_⟩ <;> rcases im i with h | h <;> rw [h] at b <;> linarith
  · have main : ∀ i j : ℕ, i < j → Disjoint (interior ((IsometryEquiv.addRight (c i)) '' K)) (interior ((IsometryEquiv.addRight (c j)) '' K)) := by
      intro i j hij
      rw [Set.disjoint_left]
      intro z hz hz'
      have side : ∀ (k : ℕ) (a b m : ℝ), (a ≠ 0 ∨ b ≠ 0) → (∀ w ∈ K, a*w.re+b*w.im ≤ m) → z ∈ interior ((IsometryEquiv.addRight (c k)) '' K) →
          a*(z.re-(c k).re) + b*(z.im-(c k).im) < m := by
        intro k a b m hab hw hk
        have := strict_side (c := m + (a*(c k).re + b*(c k).im)) hab (fun w hw' => by
          have := hw _ ((inv _ _).1 hw')
          simp only [Complex.sub_re, Complex.sub_im] at this
          linarith) z hk
        linarith
      have ei : (c i).re = p + (i:ℝ)*d := rfl
      have ej : (c j).re = p + (j:ℝ)*d := rfl
      rcases Nat.lt_or_ge (i+1) j with h | h
      · -- two or more steps apart: a vertical line
        have a := side i 1 0 p (by simp) (fun w hw => by have := (abs_le.1 (box w hw).1).2; linarith) hz
        have b := side j (-1) 0 p (by simp) (fun w hw => by have := (abs_le.1 (box w hw).1).1; linarith) hz'
        have h' : (i:ℝ)+2 ≤ j := by exact_mod_cast h
        have := mul_le_mul_of_nonneg_right h' d0
        rw [ei] at a; rw [ej] at b
        linarith
      · -- neighbours: a sloping line
        obtain rfl : j = i+1 := by omega
        rw [Nat.cast_add, Nat.cast_one] at ej
        by_cases he : Even i
        · have hi : (c i).im = q := by simp [c, he]
          have hj : (c (i+1)).im = H-q := by simp [c, Nat.even_add_one, he]
          have a := side i α β γ (Or.inl hα.ne') (fun w hw => (abs_le.1 (slope w hw).1).2) hz
          have b := side (i+1) (-α) (-β) γ (Or.inl (neg_ne_zero.2 hα.ne')) (fun w hw => by have := (abs_le.1 (slope w hw).1).1; linarith) hz'
          rw [ei, hi] at a; rw [ej, hj] at b
          linarith
        · have hi : (c i).im = H-q := by simp [c, he]
          have hj : (c (i+1)).im = q := by simp [c, Nat.even_add_one, he]
          have a := side i α (-β) γ (Or.inl hα.ne') (fun w hw => by have := (abs_le.1 (slope w hw).2).2; linarith) hz
          have b := side (i+1) (-α) β γ (Or.inl (neg_ne_zero.2 hα.ne')) (fun w hw => by have := (abs_le.1 (slope w hw).2).1; linarith) hz'
          rw [ei, hi] at a; rw [ej, hj] at b
          linarith
    intro i j hij
    rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h) : (i:ℕ) ≠ j) with h | h
    · exact main _ _ h
    · exact (main _ _ h).symm

/-- From rectangles of one height to rectangles of one shape, `q` times as wide as high. -/
theorem ratio {K : Set ℂ} {n : ℕ} {q s : ℝ} (hq : 0 < q) (h : IsLeast {L : ℝ | Fits n K (rect L s)} (q*s)) :
    IsLeast {s : ℝ | Fits n K (rect (q*s) s)} s := by
  refine ⟨h.1, fun t ht => ?_⟩
  by_contra! hlt
  obtain ⟨f, hin, hd⟩ := ht
  have : q*s ≤ q*t := h.2 ⟨f, fun i z hz => by
    obtain ⟨a, b, c, d⟩ := hin i hz
    exact ⟨a, b, c, d.trans hlt.le⟩, hd⟩
  exact absurd (le_of_mul_le_mul_left this hq) (not_le.2 hlt)
end Rows
