import Rows.HexagonPair
import Mathlib.Analysis.LocallyConvex.Separation
/-!
# Three or more regular hexagons in a rectangle, where turning the two ends helps

`Rows/Hexagon.lean` settles heights up to 7√3/4 by looking at one chord of each piece. That argument stops there. Here the height goes from 7√3/4 to 13/4.
Above 15√3/8 the narrowest packing turns the first and the last hexagon a little, and all others lie flat.

The proof. Each piece in the rectangle holds a segment of length `D = 3-H/√3` on the line at half height, and these segments do not overlap. By the key lemma in `Rows/HexagonPair.lean`
the middle of the segment of every piece but the first is far enough from the left wall, and the same holds on the right. The rest is counting.
-/
open Real Packing Set
namespace Rows.Tips
open Rows.Hexagon

/-! ## From placed hexagons to `P` -/

theorem pose (f : ℂ ≃ᵢ ℂ) : ∃ C S : ℝ, ∃ o : ℂ, C^2+S^2 = 1 ∧ √3 * |S| ≤ C ∧ ∀ z, z ∈ f '' hexagon ↔ P √3 C S (z.re-o.re) (z.im-o.im) := by
  obtain ⟨hr, r1, r2⟩ := three
  obtain ⟨c, s, o, hu, hs, hf⟩ := placed f
  have a2 : ∀ x y : ℝ, |x/2| ≤ y/2 ↔ |x| ≤ y := fun x y => by rw [abs_div, abs_two]; constructor <;> intro h <;> linarith
  have a3 : ∀ x y : ℝ, |2*x| ≤ y ↔ |x| ≤ y/2 := fun x y => by rw [abs_mul, abs_two]; constructor <;> intro h <;> linarith
  rcases abs_cases s with ⟨e, h⟩ | ⟨e, h⟩ <;> rw [e] at hs
  · refine ⟨(√3*c+s)/2, (√3*s-c)/2, o, by linear_combination (c^2/4+s^2/4)*hr + hu, ?_, fun z => (hf z).trans ?_⟩
    · rw [abs_of_nonpos (by linarith)]; linarith [(by linear_combination (-s/2)*hr : √3*(-((√3*s-c)/2)) = (√3*c-3*s)/2)]
    · generalize z.re-o.re = a; generalize z.im-o.im = b
      have e1 : (√3*c+s)/2*b-(√3*s-c)/2*a = ((c-√3*s)*a+(s+√3*c)*b)/2 := by ring
      have e2 : (√3*((√3*c+s)/2)-(√3*s-c)/2)*a+((√3*c+s)/2+√3*((√3*s-c)/2))*b = 2*(c*a+s*b) := by linear_combination (c*a/2+s*b/2)*hr
      have e3 : (√3*((√3*c+s)/2)+(√3*s-c)/2)*a-((√3*c+s)/2-√3*((√3*s-c)/2))*b = (c+√3*s)*a+(s-√3*c)*b := by linear_combination (c*a/2+s*b/2)*hr
      rw [Q, P, e1, e2, e3, a2, a3]; tauto
  · refine ⟨(√3*c-s)/2, (√3*s+c)/2, o, by linear_combination (c^2/4+s^2/4)*hr + hu, ?_, fun z => (hf z).trans ?_⟩
    · rw [abs_of_nonneg (by linarith)]; linarith [(by linear_combination (s/2)*hr : √3*((√3*s+c)/2) = (√3*c+3*s)/2)]
    · generalize z.re-o.re = a; generalize z.im-o.im = b
      have e1 : (√3*c-s)/2*b-(√3*s+c)/2*a = (-((c+√3*s)*a+(s-√3*c)*b))/2 := by ring
      have e2 : (√3*((√3*c-s)/2)-(√3*s+c)/2)*a+((√3*c-s)/2+√3*((√3*s+c)/2))*b = (c-√3*s)*a+(s+√3*c)*b := by linear_combination (c*a/2+s*b/2)*hr
      have e3 : (√3*((√3*c-s)/2)+(√3*s+c)/2)*a-((√3*c-s)/2-√3*((√3*s+c)/2))*b = 2*(c*a+s*b) := by linear_combination (c*a/2+s*b/2)*hr
      rw [Q, P, e1, e2, e3, a2, a3, abs_neg]; tauto

/-- A hexagon in the rectangle: centre `o`, turn (C,S). -/
structure Piece (A : Set ℂ) (L H : ℝ) (C S : ℝ) (o : ℂ) : Prop where
  unit : C^2+S^2 = 1
  turn : √3 * |S| ≤ C
  mem : ∀ z, z ∈ A ↔ P √3 C S (z.re-o.re) (z.im-o.im)
  left : C ≤ o.re
  right : o.re ≤ L-C
  low : (√3*C+|S|)/2 ≤ o.im
  high : o.im ≤ H-(√3*C+|S|)/2

theorem Piece.pt {A : Set ℂ} {L H C S : ℝ} {o : ℂ} (h : Piece A L H C S o) {x y : ℝ} (hp : P √3 C S x y) : (⟨o.re+x, o.im+y⟩ : ℂ) ∈ A :=
  (h.mem _).2 (by simpa using hp)

theorem piece {f : ℂ ≃ᵢ ℂ} {L H : ℝ} (hin : f '' hexagon ⊆ rect L H) : ∃ C S : ℝ, ∃ o : ℂ, Piece (f '' hexagon) L H C S o := by
  obtain ⟨hr, r1, r2⟩ := three
  obtain ⟨C, S, o, hu, ht, hf⟩ := pose f
  have pt : ∀ x y : ℝ, P √3 C S x y → 0 ≤ o.re + x ∧ o.re + x ≤ L ∧ 0 ≤ o.im + y ∧ o.im + y ≤ H := fun x y hp => hin ((hf ⟨o.re+x, o.im+y⟩).2 (by simpa using hp))
  have p0 : P √3 C S C S := by
    refine ⟨?_, ?_, ?_⟩
    · rw [show C*S-S*C = 0 by ring, abs_zero]; linarith
    · rw [show (√3*C-S)*C+(C+√3*S)*S = √3 by linear_combination √3*hu, abs_of_pos (by linarith)]
    · rw [show (√3*C+S)*C-(C-√3*S)*S = √3 by linear_combination √3*hu, abs_of_pos (by linarith)]
  have p1 := corner (r := √3) (by linarith) hu
  have p2 := P_mirror (corner (r := √3) (c := C) (s := -S) (by linarith) (by rwa [neg_sq]))
  rw [neg_neg] at p2
  obtain ⟨-, a1, -, -⟩ := pt _ _ p0
  obtain ⟨a2, -, -, -⟩ := pt _ _ (P_neg p0)
  obtain ⟨-, -, -, b1⟩ := pt _ _ p1
  obtain ⟨-, -, b2, -⟩ := pt _ _ (P_neg p1)
  obtain ⟨-, -, -, b3⟩ := pt _ _ p2
  obtain ⟨-, -, b4, -⟩ := pt _ _ (P_neg p2)
  refine ⟨C, S, o, hu, ht, hf, by linarith, by linarith, ?_, ?_⟩ <;> rcases abs_cases S with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith

/-! ## Left and right -/

/-- At every height `A` lies to the left of `B`. -/
def Left (A B : Set ℂ) : Prop := ∀ v ∈ A, ∀ w ∈ B, v.im = w.im → v.re ≤ w.re

/-- Two convex pieces with separate interiors that both meet the line at height `h` lie side by side, if one of them has points below and above that line. -/
theorem order {A B : Set ℂ} {h x x' x1 y1 x2 y2 : ℝ} (ca : Convex ℝ A) (cb : Convex ℝ B) (ia : (interior A).Nonempty) (ib : (interior B).Nonempty) (hd : Disjoint (interior A) (interior B))
    (ma : (⟨x, h⟩ : ℂ) ∈ A) (mb : (⟨x', h⟩ : ℂ) ∈ B) (m1 : (⟨x1, y1⟩ : ℂ) ∈ A) (m2 : (⟨x2, y2⟩ : ℂ) ∈ A) (l1 : y1 < h) (l2 : h < y2) : Left A B ∨ Left B A := by
  obtain ⟨φ, u, h1, h3⟩ := geometric_hahn_banach_open ca.interior isOpen_interior cb.interior hd
  have cl : ∀ (A : Set ℂ), Convex ℝ A → (interior A).Nonempty → ∀ z ∈ A, z ∈ closure (interior A) := fun A cv ne z hz => by
    rw [cv.closure_interior_eq_closure_of_nonempty_interior ne]; exact subset_closure hz
  have k1 : ∀ z ∈ A, φ z ≤ u := fun z hz => closure_minimal (fun w hw => (h1 w hw).le) (isClosed_le φ.continuous continuous_const) (cl A ca ia z hz)
  have k2 : ∀ z ∈ B, u ≤ φ z := fun z hz => closure_minimal (fun w hw => h3 w hw) (isClosed_le continuous_const φ.continuous) (cl B cb ib z hz)
  have lin : ∀ z : ℂ, φ z = z.re * φ 1 + z.im * φ Complex.I := by
    intro z
    have : z = z.re • (1:ℂ) + z.im • Complex.I := by simp
    conv_lhs => rw [this]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rcases lt_trichotomy (φ 1) 0 with h0 | h0 | h0
  · right; intro v hv w hw e
    have a := k1 w hw; have b := k2 v hv
    rw [lin] at a b; rw [e] at b
    by_contra! hlt; have := mul_lt_mul_of_neg_right hlt h0; linarith
  · exfalso
    have a := k1 _ ma; have b := k2 _ mb
    rw [lin, h0] at a b
    simp only [mul_zero, zero_add] at a b
    -- the separating line would be the middle line, but `A` reaches both sides of it
    have t1 := k1 _ m1; have t2 := k1 _ m2
    rw [lin, h0] at t1 t2
    simp only [mul_zero, zero_add] at t1 t2
    have ne : φ Complex.I ≠ 0 := by
      intro hI
      obtain ⟨z, hz⟩ := ia
      have q1 := h1 z hz
      rw [lin, h0, hI] at q1; rw [hI] at b
      linarith
    rcases lt_or_gt_of_ne ne with hn | hp
    · have := mul_lt_mul_of_neg_right l1 hn; linarith
    · have := mul_lt_mul_of_pos_right l2 hp; linarith
  · left; intro v hv w hw e
    have a := k1 v hv; have b := k2 w hw
    rw [lin] at a b; rw [e] at a
    by_contra! hlt; have := mul_lt_mul_of_pos_right hlt h0; linarith

/-! ## Counting -/

theorem spaced {ι : Type*} (s : Finset ι) (μ : ι → ℝ) {D A B : ℝ} {k : ℕ} (hD : 0 < D) (hk : s.card = k+1) (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → D ≤ |μ i - μ j|)
    (lo : ∀ i ∈ s, A ≤ μ i) (hi : ∀ i ∈ s, μ i ≤ B) : k*D ≤ B-A := by
  by_contra! hlt
  have fl : ∀ i ∈ s, ⌊(μ i - A)/D⌋₊ ∈ Finset.range k := fun i hi' => by
    rw [Finset.mem_range, Nat.floor_lt (div_nonneg (by linarith [lo i hi']) hD.le), div_lt_iff₀ hD]; linarith [hi i hi']
  obtain ⟨i, h1, j, h2, h3, h4⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by rw [hk, Finset.card_range]; omega) fl
  have a1 := Nat.floor_le (div_nonneg (by linarith [lo i h1] : 0 ≤ μ i - A) hD.le)
  have a2 := Nat.lt_floor_add_one ((μ i - A)/D)
  have b1 := Nat.floor_le (div_nonneg (by linarith [lo j h2] : 0 ≤ μ j - A) hD.le)
  have b2 := Nat.lt_floor_add_one ((μ j - A)/D)
  rw [h4] at a1 a2
  have c := sep i h1 j h2 h3
  have : |(μ i - A)/D - (μ j - A)/D| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
  rw [← sub_div, abs_div, abs_of_pos hD, div_lt_one hD, show μ i - A - (μ j - A) = μ i - μ j by ring] at this
  linarith

/-- **The count.** Every piece has a segment of length at least `D` around `μ` at height `h`, and `μ` is at least `M` away from a wall if there is a piece on that side. -/
theorem count {n : ℕ} {A : Fin (n+3) → Set ℂ} {μ : Fin (n+3) → ℝ} {h L D M : ℝ} (D0 : 0 < D) (ord : ∀ i j, i ≠ j → Left (A i) (A j) ∨ Left (A j) (A i))
    (seg : ∀ i, ∃ p q, (⟨p, h⟩ : ℂ) ∈ A i ∧ (⟨q, h⟩ : ℂ) ∈ A i ∧ p ≤ μ i - D/2 ∧ μ i + D/2 ≤ q)
    (fromLeft : ∀ i j, Left (A j) (A i) → M ≤ μ i) (fromRight : ∀ i j, Left (A i) (A j) → μ i ≤ L-M) : 2*M + n*D ≤ L := by
  have far : ∀ i j, Left (A i) (A j) → μ i + D ≤ μ j := fun i j hij => by
    obtain ⟨-, q, -, a2, -, a4⟩ := seg i
    obtain ⟨p, -, a1, -, a3, -⟩ := seg j
    have := hij _ a2 _ a1 rfl
    simp only at this; linarith
  obtain ⟨a, ha⟩ := Finite.exists_min μ
  obtain ⟨b, hb⟩ := Finite.exists_max μ
  have sa : ∀ i, i ≠ a → M ≤ μ i := fun i hi => fromLeft i a ((ord a i hi.symm).resolve_right fun h => by linarith [far i a h, ha i])
  have sb : ∀ i, i ≠ b → μ i ≤ L-M := fun i hi => fromRight i b ((ord i b hi).resolve_right fun h => by linarith [far b i h, hb i])
  have hab : a ≠ b := by
    rintro rfl
    obtain ⟨i, hi⟩ := exists_ne a
    rcases ord i a hi with h | h
    · linarith [far _ _ h, ha i]
    · linarith [far _ _ h, hb i]
  have := spaced ((Finset.univ.erase a).erase b) μ (k := n) (A := M) (B := L-M) D0
    (by rw [Finset.card_erase_of_mem (by simp [hab.symm]), Finset.card_erase_of_mem (by simp)]; simp)
    (fun i _ j _ hij => by
      rcases ord i j hij with h | h
      · rw [abs_sub_comm]; exact (by linarith [far _ _ h] : D ≤ μ j - μ i).trans (le_abs_self _)
      · exact (by linarith [far _ _ h] : D ≤ μ i - μ j).trans (le_abs_self _))
    (fun i hi => sa i (by simp at hi; tauto)) (fun i hi => sb i (by simp at hi; tauto))
  linarith

/-- **The lower bound.** -/
theorem lower {n : ℕ} {L H D M : ℝ} (hH : H = √3*(3-D)) (D1 : 1.1235 ≤ D) (D2 : D ≤ 5/4) (h2 : H ≤ 13/4) (M1 : M ≤ 1+D) (hM : Tip √3 H M)
    (h : Fits (n+3) hexagon (rect L H)) : 2*M + n*D ≤ L := by
  obtain ⟨hr, r1, r2⟩ := three
  obtain ⟨f, hin, hd⟩ := h
  choose C S o hp using fun i => piece (hin i)
  have hz : ∀ i, |(o i).im - H/2| ≤ (H-(√3*C i+|S i|))/2 := fun i => abs_le.2 ⟨by linarith [(hp i).low], by linarith [(hp i).high]⟩
  choose m hm using fun i => near hr r1 r2 (hp i).unit (hp i).turn hH D1 D2 h2 M1 hM (hz i)
  have cv : ∀ i, Convex ℝ (f i '' hexagon) := fun i a ha b hb s t hs ht hst => by
    rw [(hp i).mem] at ha hb ⊢
    obtain rfl : t = 1-s := by linarith
    have := P_mix ha hb hs (by linarith)
    convert this using 1 <;> simp <;> ring
  have ne : ∀ i, (interior (f i '' hexagon)).Nonempty := fun i => by
    have := (f i).toHomeomorph.image_interior hexagon
    change f i '' interior hexagon = interior (f i '' hexagon) at this
    rw [← this]
    refine Set.Nonempty.image _ ⟨0, mem_interior.2 ⟨{z | |z.im| < √3/2 ∧ |√3*z.re + z.im| < √3 ∧ |√3*z.re - z.im| < √3}, fun z hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩, ?_, ?_⟩⟩
    · have op : ∀ (g : ℂ → ℝ) (m : ℝ), Continuous g → IsOpen {z | |g z| < m} := fun g m hg => isOpen_lt hg.abs continuous_const
      have cr := Complex.continuous_re; have ci := Complex.continuous_im
      exact (op _ _ ci).inter ((op (fun z => √3*z.re+z.im) _ (by fun_prop)).inter (op (fun z => √3*z.re-z.im) _ (by fun_prop)))
    · simp
  have ord : ∀ i j, i ≠ j → Left (f i '' hexagon) (f j '' hexagon) ∨ Left (f j '' hexagon) (f i '' hexagon) := fun i j hij => by
    obtain ⟨⟨e1, e2, a1, -⟩, -⟩ := hm i
    obtain ⟨⟨e1', e2', a1', -⟩, -⟩ := hm j
    have q1 := (hp i).pt a1; have q2 := (hp j).pt a1'
    rw [show (o i).im + -((o i).im - H/2) = H/2 by ring] at q1
    rw [show (o j).im + -((o j).im - H/2) = H/2 by ring] at q2
    obtain ⟨x0, hx⟩ : ∃ x, P √3 (C i) (S i) x ((√3*C i+|S i|)/2) := by
      have p1 := corner (r := √3) (by linarith) (hp i).unit
      have p2 := P_mirror (corner (r := √3) (c := C i) (s := -S i) (by linarith) (by rw [neg_sq]; exact (hp i).unit))
      rw [neg_neg] at p2
      rcases abs_cases (S i) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
      · exact ⟨_, p1⟩
      · exact ⟨_, p2⟩
    have g := (half_width (hp i).unit (hp i).turn).1
    have l := (hp i).low; have l' := (hp i).high
    exact order (cv i) (cv j) (ne i) (ne j) (hd i j hij) q1 q2 ((hp i).pt (P_neg hx)) ((hp i).pt hx) (by linarith) (by linarith)
  have fromLeft : ∀ i j, Left (f j '' hexagon) (f i '' hexagon) → M ≤ (o i).re + m i := fun i j hij => by
    obtain ⟨⟨x, y, X, Y, w1, w2, w3, w4⟩, -⟩ := (hm i).2 (C j) (S j) (o j).im (hp j).unit (hp j).turn (hp j).low (hp j).high
    have := hij _ ((hp j).pt w1) _ ((hp i).pt w2) (by simp only; linarith)
    have := (hp j).left
    simp only at *; linarith
  have fromRight : ∀ i j, Left (f i '' hexagon) (f j '' hexagon) → (o i).re + m i ≤ L-M := fun i j hij => by
    obtain ⟨-, ⟨x, y, X, Y, w1, w2, w3, w4⟩⟩ := (hm i).2 (C j) (-S j) (o j).im (by rw [neg_sq]; exact (hp j).unit) (by rw [abs_neg]; exact (hp j).turn) (by rw [abs_neg]; exact (hp j).low) (by rw [abs_neg]; exact (hp j).high)
    have w1' := P_mirror w1; have w2' := P_mirror w2
    rw [neg_neg] at w1' w2'
    have := hij _ ((hp i).pt w2') _ ((hp j).pt w1') (by simp only; linarith)
    have := (hp j).right
    simp only at *; linarith
  exact count (A := fun i => f i '' hexagon) (μ := fun i => (o i).re + m i) (h := H/2) (by linarith) ord (fun i => by
    obtain ⟨⟨e1, e2, a1, a2, a3, a4, -⟩, -⟩ := hm i
    have q1 := (hp i).pt a1; have q2 := (hp i).pt a2
    rw [show (o i).im + -((o i).im - H/2) = H/2 by ring] at q1 q2
    exact ⟨_, _, q1, q2, by linarith, by linarith⟩) fromLeft fromRight

/-! ## The packing -/

/-- A hexagon can be placed at any point with any turn. -/
theorem place {C S : ℝ} (hu : C^2+S^2 = 1) (o : ℂ) : ∃ f : ℂ ≃ᵢ ℂ, ∀ z, z ∈ f '' hexagon ↔ P √3 C S (z.re-o.re) (z.im-o.im) := by
  have nz : (⟨C, S⟩ : ℂ) ≠ 0 := by
    intro h
    have h1 := congrArg Complex.re h; have h2 := congrArg Complex.im h
    simp only [Complex.zero_re, Complex.zero_im] at h1 h2
    rw [h1, h2] at hu; norm_num at hu
  have nn : ‖(⟨C, S⟩ : ℂ)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← hu, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  let a : Circle := ⟨⟨C, S⟩, mem_sphere_zero_iff_norm.2 nn⟩
  refine ⟨(rotation a).toIsometryEquiv.trans (IsometryEquiv.addRight o), fun z => ?_⟩
  have im : ∀ w, ((rotation a).toIsometryEquiv.trans (IsometryEquiv.addRight o)) w = ⟨C, S⟩*w+o := fun w => rfl
  have key : ∀ w, w ∈ hexagon ↔ P √3 C S (C*w.re-S*w.im) (C*w.im+S*w.re) := by
    intro w
    change (|w.im| ≤ √3/2 ∧ |√3*w.re + w.im| ≤ √3 ∧ |√3*w.re - w.im| ≤ √3) ↔ _
    rw [P, show C*(C*w.im+S*w.re)-S*(C*w.re-S*w.im) = w.im by linear_combination w.im*hu,
      show (√3*C-S)*(C*w.re-S*w.im)+(C+√3*S)*(C*w.im+S*w.re) = √3*w.re+w.im by linear_combination (√3*w.re+w.im)*hu,
      show (√3*C+S)*(C*w.re-S*w.im)-(C-√3*S)*(C*w.im+S*w.re) = √3*w.re-w.im by linear_combination (√3*w.re-w.im)*hu]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [im]
    have := (key w).1 hw
    convert this using 1 <;> simp
  · intro h
    refine ⟨((rotation a).toIsometryEquiv.trans (IsometryEquiv.addRight o)).symm z, ?_, by simp⟩
    obtain ⟨w, hw⟩ : ∃ w, w = ((rotation a).toIsometryEquiv.trans (IsometryEquiv.addRight o)).symm z := ⟨_, rfl⟩
    have e : z = ⟨C, S⟩*w+o := by rw [← im, hw]; simp
    rw [← hw, key]
    convert h using 1 <;> rw [e] <;> simp

/-- Two sets on the two sides of a line. -/
theorem apart {A B : Set ℂ} {a b m : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) (hA : ∀ z ∈ A, a*z.re+b*z.im ≤ m) (hB : ∀ z ∈ B, m ≤ a*z.re+b*z.im) : Disjoint (interior A) (interior B) := by
  rw [Set.disjoint_left]
  intro z hz hz'
  have h1 := strict_side hab hA z hz
  have h2 := strict_side (a := -a) (b := -b) (c := -m) (by rcases hab with h | h <;> simp [h]) (fun w hw => by linarith [hB w hw]) z hz'
  linarith

theorem P_box {C S x y : ℝ} (hu : C^2+S^2 = 1) (ht : √3 * |S| ≤ C) (h : P √3 C S x y) : |x| ≤ C ∧ |y| ≤ (√3*C+|S|)/2 := by
  obtain ⟨hr, r1, r2⟩ := three
  obtain ⟨h1, h2, h3⟩ := h
  rw [abs_le] at h1 h2 h3
  have r0 : 0 < √3 := by linarith
  have a1 : 0 ≤ C+√3*S := by linarith [mul_le_mul_of_nonneg_left (neg_abs_le S) r0.le]
  have a2 : 0 ≤ C-√3*S := by linarith [mul_le_mul_of_nonneg_left (le_abs_self S) r0.le]
  have t : |S| ≤ √3*C := by nlinarith [abs_nonneg S]
  have b1 : 0 ≤ √3*C-S := by linarith [le_abs_self S]
  have b2 : 0 ≤ √3*C+S := by linarith [neg_abs_le S]
  constructor
  · have e : 2*(√3*x) = (C-√3*S)*((√3*C-S)*x+(C+√3*S)*y) + (C+√3*S)*((√3*C+S)*x-(C-√3*S)*y) := by linear_combination (-(2*√3*x))*hu
    have p1 := mul_le_mul_of_nonneg_left h2.1 a2; have p2 := mul_le_mul_of_nonneg_left h2.2 a2
    have q1 := mul_le_mul_of_nonneg_left h3.1 a1; have q2 := mul_le_mul_of_nonneg_left h3.2 a1
    exact abs_le.2 ⟨le_of_mul_le_mul_left (by linarith : √3*(-C) ≤ √3*x) r0, le_of_mul_le_mul_left (by linarith : √3*x ≤ √3*C) r0⟩
  · rcases abs_cases S with ⟨e, h⟩ | ⟨e, h⟩ <;> rw [e]
    · have e : √3*y = (√3*C-S)*(C*y-S*x) + S*((√3*C-S)*x+(C+√3*S)*y) := by linear_combination (-(√3*y))*hu
      have p1 := mul_le_mul_of_nonneg_left h1.1 b1; have p2 := mul_le_mul_of_nonneg_left h1.2 b1
      have q1 := mul_le_mul_of_nonneg_left h2.1 h; have q2 := mul_le_mul_of_nonneg_left h2.2 h
      exact abs_le.2 ⟨le_of_mul_le_mul_left (by linarith : √3*(-((√3*C+S)/2)) ≤ √3*y) r0, le_of_mul_le_mul_left (by linarith : √3*y ≤ √3*((√3*C+S)/2)) r0⟩
    · have e : √3*y = (√3*C+S)*(C*y-S*x) + S*((√3*C+S)*x-(C-√3*S)*y) := by linear_combination (-(√3*y))*hu
      have p1 := mul_le_mul_of_nonneg_left h1.1 b2; have p2 := mul_le_mul_of_nonneg_left h1.2 b2
      have q1 := mul_le_mul_of_nonneg_left h3.1 (by linarith : 0 ≤ -S); have q2 := mul_le_mul_of_nonneg_left h3.2 (by linarith : 0 ≤ -S)
      exact abs_le.2 ⟨le_of_mul_le_mul_left (by linarith : √3*(-((√3*C+-S)/2)) ≤ √3*y) r0, le_of_mul_le_mul_left (by linarith : √3*y ≤ √3*((√3*C+-S)/2)) r0⟩

/-- **The packing.** The first and the last hexagon are turned by θ, cos θ = c, sin θ = s; those between lie flat. `X` is the place of the second centre. -/
theorem pack {n : ℕ} {c s H D X L : ℝ} (hu : c^2+s^2 = 1) (hs : 0 ≤ s) (hc : √3*s ≤ c) (hH : H = √3*(3-D)) (D1 : 1 ≤ D) (hH2 : 2 ≤ H)
    (hX : X*(√3*c-s) = c*(√3*c-s) + √3+(√3*c+s)-(H-√3/2-(√3*c+s)/2)*(c+√3*s)) (X2 : 2 ≤ X) (hL : 2*X+n*D ≤ L) : Fits (n+3) hexagon (rect L H) := by
  obtain ⟨hr, r1, r2⟩ := three
  obtain ⟨s1, c1, c2, -⟩ := arc hr r1 r2 hu hs hc
  have r0 : 0 < √3 := by linarith
  have hsa : √3 * |s| ≤ c := by rwa [abs_of_nonneg hs]
  obtain ⟨g1, g2⟩ := half_width hu hsa
  rw [abs_of_nonneg hs] at g1 g2
  -- the pieces: turn, half height, place along the row; even ones on the floor, odd ones at the ceiling
  let C : ℕ → ℝ := fun i => if i = 0 ∨ i = n+2 then c else 1
  let S : ℕ → ℝ := fun i => if i = 0 then s else if i = n+2 then (if Even n then -s else s) else 0
  let g : ℕ → ℝ := fun i => if i = 0 ∨ i = n+2 then (√3*c+s)/2 else √3/2
  let x : ℕ → ℝ := fun i => if i = 0 then c else if i = n+2 then 2*X+n*D-c else X+(i-1)*D
  let y : ℕ → ℝ := fun i => if Even i then g i else H-g i
  have hu' : ∀ i, C i^2+S i^2 = 1 := by
    intro i; simp only [C, S]
    by_cases h0 : i = 0
    · simp [h0, hu]
    by_cases h1 : i = n+2
    · by_cases he : Even n <;> simp [h1, he, hu]
    · simp [h0, h1]
  have bx : ∀ i a b, P √3 (C i) (S i) a b → |a| ≤ C i ∧ |b| ≤ g i := by
    intro i a b h
    have ht : √3 * |S i| ≤ C i := by
      simp only [C, S]
      by_cases h0 : i = 0
      · simp [h0, hsa]
      by_cases h1 : i = n+2
      · by_cases he : Even n <;> simp [h1, he, hsa]
      · simp [h0, h1]
    obtain ⟨p, q⟩ := P_box (hu' i) ht h
    refine ⟨p, q.trans (le_of_eq ?_)⟩
    simp only [C, S, g]
    by_cases h0 : i = 0
    · simp [h0, abs_of_nonneg hs]
    by_cases h1 : i = n+2
    · by_cases he : Even n <;> simp [h1, he, abs_of_nonneg hs]
    · simp [h0, h1]
  choose F hF using fun i : ℕ => place (hu' i) ⟨x i, y i⟩
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have nD := mul_nonneg n0 (by linarith : 0 ≤ D)
  have g01 : ∀ i, 0 ≤ g i ∧ 2*g i ≤ H := by
    intro i; simp only [g]; split_ifs <;> constructor <;> linarith
  -- the row
  have x0 : x 0 = c := by simp [x]
  have xl : x (n+2) = 2*X+n*D-c := by simp [x]
  have xm : ∀ i, i ≠ 0 → i ≠ n+2 → x i = X+(i-1)*D := fun i h0 h1 => by simp [x, h0, h1]
  have C0 : C 0 = c := by simp [C]
  have Cl : C (n+2) = c := by simp [C]
  have Cm : ∀ i, i ≠ 0 → i ≠ n+2 → C i = 1 := fun i h0 h1 => by simp [C, h0, h1]
  have inside : ∀ i, i ≤ n+2 → C i ≤ x i ∧ x i + C i ≤ L := by
    intro i hi
    by_cases h0 : i = 0
    · subst h0; rw [x0, C0]; constructor <;> linarith
    by_cases h1 : i = n+2
    · subst h1; rw [xl, Cl]; constructor <;> linarith
    rw [xm i h0 h1, Cm i h0 h1]
    have i1 : (1:ℝ) ≤ i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
    have i2 : (i:ℝ) ≤ n+1 := by exact_mod_cast (by omega : i ≤ n+1)
    have := mul_nonneg (by linarith : (0:ℝ) ≤ i-1) (by linarith : 0 ≤ D)
    have := mul_le_mul_of_nonneg_right (by linarith : (i:ℝ)-1 ≤ n) (by linarith : 0 ≤ D)
    constructor <;> linarith
  have wide : ∀ i j, i+2 ≤ j → j ≤ n+2 → x i + C i ≤ x j - C j := by
    intro i j hij hj
    have hi1 : i ≠ n+2 := by omega
    have hj0 : j ≠ 0 := by omega
    have ij : (i:ℝ)+2 ≤ j := by exact_mod_cast hij
    by_cases h0 : i = 0
    · subst h0
      rw [x0, C0]
      by_cases h1 : j = n+2
      · subst h1; rw [xl, Cl]; linarith
      · rw [xm j hj0 h1, Cm j hj0 h1]
        have := mul_le_mul_of_nonneg_right (by push_cast at ij; linarith : (1:ℝ) ≤ j-1) (by linarith : 0 ≤ D)
        linarith
    · rw [xm i h0 hi1, Cm i h0 hi1]
      by_cases h1 : j = n+2
      · subst h1; rw [xl, Cl]
        have := mul_le_mul_of_nonneg_right (by push_cast at ij; linarith : (i:ℝ)-1 ≤ n-1) (by linarith : 0 ≤ D)
        linarith
      · rw [xm j hj0 h1, Cm j hj0 h1]
        have := mul_le_mul_of_nonneg_right (by linarith : (2:ℝ) ≤ j-i) (by linarith : 0 ≤ D)
        linarith
  -- how far a flat hexagon reaches in the direction of the sloping side of a turned one
  have flat : ∀ a b, P √3 1 0 a b → |(√3*c-s)*a+(c+√3*s)*b| ≤ √3*c+s := by
    intro a b h
    obtain ⟨-, k1⟩ := P_box (C := 1) (S := 0) (by norm_num) (by simp) h
    obtain ⟨-, k2, -⟩ := h
    rw [abs_zero, add_zero, mul_one] at k1
    rw [mul_one, sub_zero, mul_zero, add_zero, one_mul] at k2
    rw [abs_le] at k1 k2 ⊢
    have a0 : 0 ≤ √3*c-s := by nlinarith
    have p1 := mul_le_mul_of_nonneg_left k2.1 a0; have p2 := mul_le_mul_of_nonneg_left k2.2 a0
    have q1 := mul_le_mul_of_nonneg_left k1.1 hs; have q2 := mul_le_mul_of_nonneg_left k1.2 hs
    have e : √3*((√3*c-s)*a+(c+√3*s)*b) = (√3*c-s)*(√3*a+b) + 4*(s*b) := by linear_combination (s*b)*hr
    have e2 : √3*(√3*c+s) = (√3*c-s)*√3 + 4*(s*(√3/2)) := by ring
    constructor
    · exact le_of_mul_le_mul_left (by linarith : √3*(-(√3*c+s)) ≤ √3*((√3*c-s)*a+(c+√3*s)*b)) r0
    · exact le_of_mul_le_mul_left (by linarith : √3*((√3*c-s)*a+(c+√3*s)*b) ≤ √3*(√3*c+s)) r0
  have a0 : 0 < √3*c-s := by nlinarith
  have next : ∀ i, i+1 ≤ n+2 → Disjoint (interior (F i '' hexagon)) (interior (F (i+1) '' hexagon)) := by
    have S0 : S 0 = s := by simp [S]
    have Sm : ∀ i, i ≠ 0 → i ≠ n+2 → S i = 0 := fun i h0 h1 => by simp [S, h0, h1]
    have g0 : g 0 = (√3*c+s)/2 := by simp [g]
    have gl : g (n+2) = (√3*c+s)/2 := by simp [g]
    have gm : ∀ i, i ≠ 0 → i ≠ n+2 → g i = √3/2 := fun i h0 h1 => by simp [g, h0, h1]
    have ye : ∀ i, Even i → y i = g i := fun i h => by simp [y, h]
    have yo : ∀ i, ¬ Even i → y i = H-g i := fun i h => by simp [y, h]
    have Se : Even n → S (n+2) = -s := fun h => by simp [S, h]
    have So : ¬ Even n → S (n+2) = s := fun h => by simp [S, h]
    clear_value C S g x y
    intro i hi
    by_cases h0 : i = 0
    · -- the first two
      subst h0
      have x1 := xm 1 (by omega) (by omega)
      have y1 := yo 1 (by simp)
      rw [gm 1 (by omega) (by omega)] at y1
      have y0 := ye 0 (by simp)
      rw [g0] at y0
      push_cast at x1
      refine apart (a := √3*c-s) (b := c+√3*s) (m := (√3*c-s)*c+(c+√3*s)*((√3*c+s)/2)+√3) (Or.inl a0.ne') (fun z hz => ?_) (fun z hz => ?_)
      · have h := (hF 0 z).1 hz
        rw [C0, S0] at h; simp only [x0, y0] at h
        have := (abs_le.1 h.2.1).2; linarith
      · have h := (hF 1 z).1 hz
        rw [Cm 1 (by omega) (by omega), Sm 1 (by omega) (by omega)] at h; simp only [x1, y1] at h
        have := (abs_le.1 (flat _ _ h)).1; linarith
    by_cases h1 : i = n+1
    · -- the last two
      subst h1
      have x1 := xm (n+1) h0 (by omega)
      have g1' := gm (n+1) h0 (by omega)
      have c1' := Cm (n+1) h0 (by omega)
      have s1' := Sm (n+1) h0 (by omega)
      push_cast at x1
      by_cases he : Even n
      · have y1 := yo (n+1) (by simp [Nat.even_add_one, he])
        have y2 := ye (n+2) (by simp [Nat.even_add, he])
        rw [g1'] at y1; rw [gl] at y2
        refine apart (a := √3*c-s) (b := -(c+√3*s)) (m := (√3*c-s)*(X+n*D)-(c+√3*s)*(H-√3/2)+(√3*c+s)) (Or.inl a0.ne') (fun z hz => ?_) (fun z hz => ?_)
        · have h := (hF (n+1) z).1 hz
          rw [c1', s1'] at h; simp only [x1, y1] at h
          have h' := P_flip h; rw [neg_zero] at h'
          have := (abs_le.1 (flat _ _ h')).2; linarith
        · have h := (hF (n+2) z).1 hz
          rw [Cl, Se he] at h; simp only [xl, y2] at h
          have := (abs_le.1 h.2.2).1; linarith
      · have y1 := ye (n+1) (by simp [Nat.even_add_one, he])
        have y2 := yo (n+2) (by simp [Nat.even_add, he])
        rw [g1'] at y1; rw [gl] at y2
        refine apart (a := √3*c-s) (b := c+√3*s) (m := (√3*c-s)*(X+n*D)+(c+√3*s)*(√3/2)+(√3*c+s)) (Or.inl a0.ne') (fun z hz => ?_) (fun z hz => ?_)
        · have h := (hF (n+1) z).1 hz
          rw [c1', s1'] at h; simp only [x1, y1] at h
          have := (abs_le.1 (flat _ _ h)).2; linarith
        · have h := (hF (n+2) z).1 hz
          rw [Cl, So he] at h; simp only [xl, y2] at h
          have := (abs_le.1 h.2.1).1; linarith
    · -- two flat ones
      have x1 := xm i h0 (by omega)
      have x2 := xm (i+1) (by omega) (by omega)
      have g1' := gm i h0 (by omega)
      have g2' := gm (i+1) (by omega) (by omega)
      have q1 := Cm i h0 (by omega); have q2 := Cm (i+1) (by omega) (by omega)
      have q3 := Sm i h0 (by omega); have q4 := Sm (i+1) (by omega) (by omega)
      push_cast at x2
      by_cases he : Even i
      · have y1 := ye i he
        have y2 := yo (i+1) (by simp [Nat.even_add_one, he])
        rw [g1'] at y1; rw [g2'] at y2
        refine apart (a := √3) (b := 1) (m := √3*(X+(i-1)*D)+√3/2+√3) (Or.inl r0.ne') (fun z hz => ?_) (fun z hz => ?_)
        · have h := (hF i z).1 hz
          rw [q1, q3] at h; simp only [x1, y1] at h
          have := (abs_le.1 h.2.1).2; linarith
        · have h := (hF (i+1) z).1 hz
          rw [q2, q4] at h; simp only [x2, y2] at h
          have := (abs_le.1 h.2.1).1; linarith
      · have y1 := yo i he
        have y2 := ye (i+1) (by simp [Nat.even_add_one, he])
        rw [g1'] at y1; rw [g2'] at y2
        refine apart (a := √3) (b := -1) (m := √3*(X+(i-1)*D)-(H-√3/2)+√3) (Or.inl r0.ne') (fun z hz => ?_) (fun z hz => ?_)
        · have h := (hF i z).1 hz
          rw [q1, q3] at h; simp only [x1, y1] at h
          have := (abs_le.1 h.2.2).2; linarith
        · have h := (hF (i+1) z).1 hz
          rw [q2, q4] at h; simp only [x2, y2] at h
          have := (abs_le.1 h.2.2).1; linarith
  refine ⟨fun i => F i, fun i => ?_, ?_⟩
  · intro z hz
    obtain ⟨a, b⟩ := bx i _ _ ((hF i z).1 hz)
    obtain ⟨i1, i2⟩ := inside i (Nat.lt_succ_iff.1 i.2)
    obtain ⟨j1, j2⟩ := g01 i
    rw [abs_le] at a b
    simp only at a b
    refine ⟨by linarith, by linarith, ?_, ?_⟩ <;> simp only [y] at b <;> split_ifs at b <;> linarith
  · have main : ∀ i j : ℕ, i < j → j ≤ n+2 → Disjoint (interior (F i '' hexagon)) (interior (F j '' hexagon)) := by
      intro i j hij hj
      rcases Nat.lt_or_ge (i+1) j with h | h
      · have := wide i j h hj
        refine apart (a := 1) (b := 0) (m := x i + C i) (by simp) (fun z hz => ?_) (fun z hz => ?_)
        · have := (abs_le.1 (bx i _ _ ((hF i z).1 hz)).1).2; simp only at this; linarith
        · have := (abs_le.1 (bx j _ _ ((hF j z).1 hz)).1).1; simp only at this; linarith
      · obtain rfl : j = i+1 := by omega
        exact next i hj
    intro i j hij
    rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h) : (i:ℕ) ≠ j) with h | h
    · exact main _ _ h (Nat.lt_succ_iff.1 j.2)
    · exact (main _ _ h (Nat.lt_succ_iff.1 i.2)).symm

/-! ## The exact width -/

/-- How far from the wall the centre of the second hexagon can stand when the first one is turned by θ: the first touches the wall and the floor, the second lies flat at the ceiling with a corner on the line through the upper right side of the first. This line separates the two. They need not touch: see H = 7√3/4 and θ = 30°. -/
noncomputable def tip (H θ : ℝ) : ℝ := cos θ + (√3+(√3*cos θ+sin θ)-(H-√3/2-(√3*cos θ+sin θ)/2)*(cos θ+√3*sin θ))/(√3*cos θ-sin θ)

theorem angle {θ : ℝ} (h : θ ∈ Icc 0 (π/6)) : 0 ≤ sin θ ∧ √3*sin θ ≤ cos θ ∧ 1 ≤ √3*cos θ-sin θ ∧ cos θ^2+sin θ^2 = 1 := by
  obtain ⟨hr, r1, r2⟩ := three
  have pi := Real.pi_pos
  have s0 : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi h.1 (by linarith [h.2])
  have s1 : sin θ ≤ 1/2 := by rw [← sin_pi_div_six]; exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [h.1]) (by linarith) h.2
  have c1 : √3/2 ≤ cos θ := by rw [← cos_pi_div_six]; exact cos_le_cos_of_nonneg_of_le_pi h.1 (by linarith) h.2
  have hu : cos θ^2+sin θ^2 = 1 := cos_sq_add_sin_sq θ
  have hc : √3*sin θ ≤ cos θ := by linarith [mul_le_mul_of_nonneg_left s1 (by linarith : 0 ≤ √3)]
  obtain ⟨-, -, -, -, -, -, a1, -⟩ := arc' hr r1 r2 hu s0 hc
  exact ⟨s0, hc, a1, hu⟩

theorem unangle {c s : ℝ} (hu : c^2+s^2 = 1) (hs : 0 ≤ s) (hc : √3*s ≤ c) : ∃ θ ∈ Icc 0 (π/6), cos θ = c ∧ sin θ = s := by
  obtain ⟨hr, r1, r2⟩ := three
  obtain ⟨s1, c1, c2, -⟩ := arc hr r1 r2 hu hs hc
  refine ⟨arcsin s, ⟨arcsin_nonneg.2 hs, ?_⟩, ?_, sin_arcsin (by linarith) (by linarith)⟩
  · have e : arcsin (1/2) = π/6 := by rw [← sin_pi_div_six]; exact arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    rw [← e]; exact monotone_arcsin s1
  · rw [cos_arcsin, show 1-s^2 = c^2 by linarith]; exact sqrt_sq (by linarith)

theorem tip_mul {H θ : ℝ} (h : θ ∈ Icc 0 (π/6)) : tip H θ*(√3*cos θ-sin θ) = cos θ*(√3*cos θ-sin θ) + √3+(√3*cos θ+sin θ)-(H-√3/2-(√3*cos θ+sin θ)/2)*(cos θ+√3*sin θ) := by
  obtain ⟨-, -, a1, -⟩ := angle h
  rw [tip, add_mul, div_mul_cancel₀ _ (ne_of_gt (by linarith) : √3*cos θ-sin θ ≠ 0)]; ring

theorem tip_zero {D : ℝ} : tip (√3*(3-D)) 0 = 1+D := by
  obtain ⟨hr, r1, r2⟩ := three
  have := tip_mul (H := √3*(3-D)) (θ := 0) ⟨le_rfl, by linarith [Real.pi_pos]⟩
  rw [cos_zero, sin_zero] at this
  refine mul_right_cancel₀ (b := √3) (by linarith) ?_
  linarith

theorem tip_all {H M : ℝ} (h : ∀ θ ∈ Icc 0 (π/6), M ≤ tip H θ) : Tip √3 H M := by
  intro c s hu hs hc
  obtain ⟨θ, hθ, rfl, rfl⟩ := unangle hu hs hc
  obtain ⟨-, -, a1, -⟩ := angle hθ
  have := mul_le_mul_of_nonneg_right (h θ hθ) (by linarith : 0 ≤ √3*cos θ-sin θ)
  rw [tip_mul hθ] at this
  linarith

theorem tip_continuous (H : ℝ) : ContinuousOn (tip H) (Icc 0 (π/6)) := by
  have n : Continuous fun θ : ℝ => √3+(√3*cos θ+sin θ)-(H-√3/2-(√3*cos θ+sin θ)/2)*(cos θ+√3*sin θ) := by fun_prop
  have d : Continuous fun θ : ℝ => √3*cos θ-sin θ := by fun_prop
  exact continuous_cos.continuousOn.add (n.continuousOn.div d.continuousOn fun θ hθ => ne_of_gt (by linarith [(angle hθ).2.2.1]))

/-- Turning gains little. -/
theorem tip_low {D θ : ℝ} (D1 : 1.1235 ≤ D) (h : θ ∈ Icc 0 (π/6)) : 1+D-0.006 ≤ tip (√3*(3-D)) θ := by
  obtain ⟨hr, r1, r2⟩ := three
  obtain ⟨hs, hc, a1, hu⟩ := angle h
  have e := tip_mul (H := √3*(3-D)) h
  generalize cos θ = c at *; generalize sin θ = s at *
  obtain ⟨s1, c1, c2, c3, g1, g2, -, c4⟩ := arc' hr r1 r2 hu hs hc
  have w1 : s^2/2 ≤ 1-c := by nlinarith only [hu, c2, c1, r1]
  have w2 := mul_le_mul_of_nonneg_left w1 (by linarith : 0 ≤ √3)
  have w3 := mul_le_mul_of_nonneg_left c4 hs
  have w4 := mul_le_mul_of_nonneg_right r1.le (sq_nonneg s)
  have w5 := mul_nonneg hs (sub_nonneg.2 D1)
  have i : c*(√3*c-s) + √3+(√3*c+s)-(√3*(3-D)-√3/2-(√3*c+s)/2)*(c+√3*s) - (1+D)*(√3*c-s) = 4*(D*s) - 11/2*s + s*c - √3*s^2 + 5/2*(√3*(1-c)) := by
    linear_combination (3/2*√3)*hu + (D*s - 5/2*s + s*c/2)*hr
  refine le_of_mul_le_mul_right ?_ (by linarith : 0 < √3*c-s)
  rw [e]; linarith only [i, w2, w3, w4, w5, sq_nonneg s, a1, s1, hs]

theorem range_of {H : ℝ} (h1 : 7*√3/4 ≤ H) (h2 : H ≤ 13/4) : ∃ D, D = 3-H/√3 ∧ H = √3*(3-D) ∧ 1.1235 ≤ D ∧ D ≤ 5/4 := by
  obtain ⟨hr, r1, r2⟩ := three
  have e : H = √3*(3-(3-H/√3)) := by field_simp; ring
  refine ⟨_, rfl, e, ?_, ?_⟩
  · have : H/√3 ≤ 1.8765 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  · have : 7/4 ≤ H/√3 := by rw [le_div_iff₀ (by linarith)]; linarith
    linarith

/-- **Three or more hexagons in a rectangle.** For heights from 7√3/4 to 13/4 the narrowest packing is the zigzag of flat hexagons with only the first and the last one turned. -/
theorem hexagons_tips (n : ℕ) {H L : ℝ} (h1 : 7*√3/4 ≤ H) (h2 : H ≤ 13/4) :
    Fits (n+3) hexagon (rect L H) ↔ ∃ θ ∈ Icc 0 (π/6), 2*tip H θ + n*(3-H/√3) ≤ L := by
  obtain ⟨hr, r1, r2⟩ := three
  obtain ⟨D, hD, hH, D1, D2⟩ := range_of h1 h2
  rw [← hD]
  constructor
  · intro h
    obtain ⟨θ, hθ, hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (by positivity : 0 ≤ π/6)) (tip_continuous H)
    refine ⟨θ, hθ, lower hH D1 D2 h2 ?_ (tip_all fun φ hφ => hm hφ) h⟩
    rw [← tip_zero, ← hH]; exact hm ⟨le_rfl, by positivity⟩
  · rintro ⟨θ, hθ, hL⟩
    obtain ⟨hs, hc, a1, hu⟩ := angle hθ
    have := tip_low D1 hθ
    rw [← hH] at this
    exact pack hu hs hc hH (by linarith) (by linarith) (tip_mul hθ) (by linarith) hL

/-- Up to 15√3/8 nothing is gained by turning, and the formula for flat hexagons holds. -/
theorem hexagons_flat_more (n : ℕ) {H : ℝ} (h1 : 7*√3/4 ≤ H) (h2 : H ≤ 15*√3/8) :
    IsLeast {L : ℝ | Fits (n+3) hexagon (rect L H)} ((n+2)*(3-H/√3) + 2) := by
  obtain ⟨hr, r1, r2⟩ := three
  have h3 : H ≤ 13/4 := by linarith
  obtain ⟨D, hD, hH, D1, D2⟩ := range_of h1 h3
  rw [← hD]
  constructor
  · refine (hexagons_tips n h1 h3).2 ⟨0, ⟨le_rfl, by positivity⟩, ?_⟩
    rw [← hD, hH, tip_zero]; linarith
  · intro L hL
    have := lower hH D1 D2 h3 le_rfl (tip_ge hr r1 r2 hH (by nlinarith)) hL
    linarith

/-! ## Five hexagons in a 2:1 rectangle -/

/-- The height of the 2:1 rectangle that holds five hexagons with the first and the last one turned by θ. -/
noncomputable def five (θ : ℝ) : ℝ :=
  ((cos θ+3)*(√3*cos θ-sin θ) + (√3+√3*cos θ+sin θ)*(1+(cos θ+√3*sin θ)/2)) / ((1+1/√3)*(√3*cos θ-sin θ) + (cos θ+√3*sin θ))

theorem five_pos {θ : ℝ} (h : θ ∈ Icc 0 (π/6)) : 0 < (1+1/√3)*(√3*cos θ-sin θ) + (cos θ+√3*sin θ) := by
  obtain ⟨hs, hc, a1, hu⟩ := angle h
  have r0 : 0 < √3 := by linarith [three.2.1]
  have c0 : 0 ≤ cos θ := (mul_nonneg r0.le hs).trans hc
  have := mul_nonneg r0.le hs
  have : 0 < (1+1/√3)*(√3*cos θ-sin θ) := by positivity
  linarith

theorem five_iff {θ s : ℝ} (h : θ ∈ Icc 0 (π/6)) : five θ ≤ s ↔ 2*tip s θ + 2*(3-s/√3) ≤ 2*s := by
  obtain ⟨-, -, a1, -⟩ := angle h
  have a0 : 0 < √3*cos θ-sin θ := by linarith
  have e := tip_mul (H := s) h
  rw [five, div_le_iff₀ (five_pos h)]
  have k : (s - (tip s θ + (3-s/√3)))*(√3*cos θ-sin θ) = s*((1+1/√3)*(√3*cos θ-sin θ) + (cos θ+√3*sin θ)) - ((cos θ+3)*(√3*cos θ-sin θ) + (√3+√3*cos θ+sin θ)*(1+(cos θ+√3*sin θ)/2)) := by
    linear_combination -e
  constructor
  · intro h1
    have := nonneg_of_mul_nonneg_left (by rw [k]; linarith : 0 ≤ (s - (tip s θ + (3-s/√3)))*(√3*cos θ-sin θ)) a0
    linarith
  · intro h1
    have := mul_nonneg (by linarith : 0 ≤ s - (tip s θ + (3-s/√3))) a0.le
    rw [k] at this; linarith

theorem digits : 1.73205080756 < √3 ∧ √3 < 1.73205080757 := ⟨by rw [lt_sqrt (by norm_num)]; norm_num, by rw [sqrt_lt' (by norm_num)]; norm_num⟩

theorem inv_three : 1/√3 = √3/3 := by
  have h0 : √3 ≠ 0 := ne_of_gt (by linarith [three.2.1])
  rw [div_eq_div_iff h0 (by norm_num)]; linear_combination -three.1

theorem five_low {θ : ℝ} (h : θ ∈ Icc 0 (π/6)) : 3.2487102 < five θ := by
  obtain ⟨hr, -, -⟩ := three
  obtain ⟨r1, r2⟩ := digits
  obtain ⟨hs, hc, a1, hu⟩ := angle h
  rw [five, lt_div_iff₀ (five_pos h), inv_three]
  generalize cos θ = c at *; generalize sin θ = s at *
  obtain ⟨s1, c1, c2, c3, g1, g2, -, c4⟩ := arc' hr (by linarith) (by linarith) hu hs hc
  generalize √3 = r at *
  have w1 : s^2/2 ≤ 1-c := by nlinarith only [hu, c2, c1, r1]
  have w0 : 1-c ≤ 0.536*s^2 := by nlinarith only [hu, c2, c1, r1]
  have w2 := mul_le_mul_of_nonneg_left w1 (by linarith : 0 ≤ r)
  have w3 := mul_le_mul_of_nonneg_left w0 hs
  have w4 := mul_le_mul_of_nonneg_right r1.le (sq_nonneg s)
  have i : (c+3)*(r*c-s) + (r+r*c+s)*(1+(c+r*s)/2) - 3.2487102*((1+r/3)*(r*c-s)+(c+r*s)) =
      (7-3.2487102*(1+2*r/3))*(r*c-s) + s*(4*(3-3.2487102*r/3)-11/2) + s*c - r*s^2 + 5/2*(r*(1-c)) := by
    linear_combination (3/2*r)*hu + (s/2+s*c/2+3.2487102/3*c)*hr
  have e1 : 2.383e-6 ≤ 7-3.2487102*(1+2*r/3) := by linarith
  have e2 : -1.002576 ≤ 4*(3-3.2487102*r/3)-11/2 := by linarith
  have p1 := mul_le_mul_of_nonneg_right e1 (by linarith : 0 ≤ r*c-s)
  have p2 := mul_le_mul_of_nonneg_left e2 hs
  have p3 : 1.73205*(1-0.536*s^2) - s ≤ r*c-s := by nlinarith only [r1, w0, c1, s1, hs]
  have q : 0 < 2.383e-6*(1.73205*(1-0.536*s^2) - s) - 0.002576*s - 0.536*(s*s^2) + 0.43301*s^2 := by
    rcases le_total s 0.01 with h1 | h1
    · have := mul_le_mul_of_nonneg_right h1 (sq_nonneg s)
      nlinarith only [this, sq_nonneg (s-0.003), hs]
    · have := mul_nonneg hs (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 s1))
      nlinarith only [this, h1, s1]
  linarith

theorem five_high : ∃ θ ∈ Icc 0 (π/6), five θ < 3.2487103 := by
  obtain ⟨hr, -, -⟩ := three
  obtain ⟨r1, r2⟩ := digits
  obtain ⟨θ, hθ, e1, e2⟩ := unangle (c := 39999911791/40000088209) (s := 118800000/40000088209) (by norm_num) (by norm_num) (by linarith)
  refine ⟨θ, hθ, ?_⟩
  have p := five_pos hθ
  rw [five, div_lt_iff₀ p, inv_three, e1, e2]
  generalize √3 = r at *
  nlinarith only [r1, r2, hr]

/-- **Five hexagons in a 2:1 rectangle.** The least height is the least value of `five`, which lies between 3.2487102 and 3.2487103. -/
theorem five_hexagons : ∃ θ ∈ Icc 0 (π/6), (∀ φ ∈ Icc 0 (π/6), five θ ≤ five φ) ∧ IsLeast {s : ℝ | Fits 5 hexagon (rect (2*s) s)} (five θ) ∧ 3.2487102 < five θ ∧ five θ < 3.2487103 := by
  obtain ⟨hr, r1, r2⟩ := three
  have ct : ContinuousOn five (Icc 0 (π/6)) := by
    have n : Continuous fun θ : ℝ => (cos θ+3)*(√3*cos θ-sin θ) + (√3+√3*cos θ+sin θ)*(1+(cos θ+√3*sin θ)/2) := by fun_prop
    have d : Continuous fun θ : ℝ => (1+1/√3)*(√3*cos θ-sin θ) + (cos θ+√3*sin θ) := by fun_prop
    exact n.continuousOn.div d.continuousOn fun θ hθ => (five_pos hθ).ne'
  obtain ⟨θ, hθ, hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (by positivity : 0 ≤ π/6)) ct
  have lo := five_low hθ
  have hi : five θ < 3.2487103 := by
    obtain ⟨φ, h1, h2⟩ := five_high
    exact lt_of_le_of_lt (hm h1) h2
  refine ⟨θ, hθ, fun φ hφ => hm hφ, ⟨?_, ?_⟩, lo, hi⟩
  · exact (hexagons_tips 2 (H := five θ) (L := 2*five θ) (by linarith) (by linarith)).2 ⟨θ, hθ, by have := (five_iff hθ).1 le_rfl; push_cast; exact this⟩
  · intro s hs
    by_contra! hlt
    obtain ⟨t, ht⟩ : ∃ t, t = max s (7*√3/4) := ⟨_, rfl⟩
    have t1 : s ≤ t := ht ▸ le_max_left _ _
    have t2 : 7*√3/4 ≤ t := ht ▸ le_max_right _ _
    have t3 : t < five θ := by rw [ht]; exact max_lt hlt (by linarith)
    obtain ⟨f, hin, hd⟩ := hs
    have : Fits (2+3) hexagon (rect (2*t) t) := ⟨f, fun i z hz => by
      obtain ⟨a, b, c, d⟩ := hin i hz
      exact ⟨a, by linarith, c, by linarith⟩, hd⟩
    obtain ⟨φ, h1, h2⟩ := (hexagons_tips 2 t2 (by linarith)).1 this
    have := (five_iff (s := t) h1).2 (by push_cast at h2; exact h2)
    linarith [show five θ ≤ five φ from hm h1]

/-! ## Where the formula for flat hexagons ends -/

/-- Above 15√3/8 a small turn helps. -/
theorem tip_gain {D : ℝ} (D1 : 1.1235 ≤ D) (D2 : D < 9/8) : ∃ θ ∈ Icc 0 (π/6), tip (√3*(3-D)) θ < 1+D := by
  obtain ⟨hr, r1, r2⟩ := three
  obtain ⟨s, hs⟩ : ∃ s, s = 9/2-4*D := ⟨_, rfl⟩
  have s0 : 0 < s := by linarith
  have s1 : s ≤ 0.006 := by linarith
  have s2 : s^2 ≤ 0.006*s := by nlinarith
  obtain ⟨c, hc⟩ : ∃ c, c = √(1-s^2) := ⟨_, rfl⟩
  have hu : c^2+s^2 = 1 := by rw [hc, sq_sqrt (by linarith)]; ring
  have c0 : 0.99 ≤ c := by rw [hc]; exact le_sqrt_of_sq_le (by linarith)
  have c1 : c ≤ 1 := by nlinarith
  obtain ⟨θ, hθ, e1, e2⟩ := unangle hu s0.le (by nlinarith)
  refine ⟨θ, hθ, ?_⟩
  have e := tip_mul (H := √3*(3-D)) hθ
  obtain ⟨-, -, a1, -⟩ := angle hθ
  rw [e1, e2] at e a1
  have w : √3*(1-c) ≤ 0.9*s^2 := by nlinarith
  have i : c*(√3*c-s) + √3+(√3*c+s)-(√3*(3-D)-√3/2-(√3*c+s)/2)*(c+√3*s) - (1+D)*(√3*c-s) = 4*(D*s) - 11/2*s + s*c - √3*s^2 + 5/2*(√3*(1-c)) := by
    linear_combination (3/2*√3)*hu + (D*s - 5/2*s + s*c/2)*hr
  refine lt_of_mul_lt_mul_right ?_ (by linarith : 0 ≤ √3*c-s)
  rw [e]
  have k : 4*(D*s) = 9/2*s - s^2 := by rw [show D = (9/2-s)/4 by linarith]; ring
  have := mul_le_mul_of_nonneg_left c1 s0.le
  have := mul_le_mul_of_nonneg_right r1.le (sq_nonneg s)
  have := pow_pos s0 2
  linarith

/-- For three or more hexagons 15√3/8 is the exact end of the formula for flat ones. -/
theorem hexagons_flat_iff (n : ℕ) {H : ℝ} (h1 : 5*√3-6 ≤ H) (h2 : H ≤ 13/4) :
    IsLeast {L : ℝ | Fits (n+3) hexagon (rect L H)} ((n+2)*(3-H/√3) + 2) ↔ H ≤ 15*√3/8 := by
  constructor
  · intro h
    by_contra! h3
    have h4 : 7*√3/4 ≤ H := by linarith [three.2.1]
    obtain ⟨D, hD, hH, D1, D2⟩ := range_of h4 h2
    obtain ⟨θ, hθ, ht⟩ := tip_gain D1 (by nlinarith [three.2.1] : D < 9/8)
    rw [← hH] at ht
    have := h.2 ((hexagons_tips n h4 h2).2 ⟨θ, hθ, le_rfl⟩)
    rw [← hD] at this
    linarith
  · intro h3
    rcases le_total H (7*√3/4) with h4 | h4
    · have := hexagons_flat (n+1) h1 h4
      push_cast at this
      rwa [show (n:ℝ)+1+1 = n+2 by ring] at this
    · exact hexagons_flat_more n h4 h3
end Rows.Tips
