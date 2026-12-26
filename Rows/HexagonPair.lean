import Rows.Hexagon
/-!
# Two neighbouring hexagons in a strip: the key lemma for `Rows/HexagonTips.lean`

A piece in the rectangle meets the line at half height in a segment. The key lemma `near` picks in it a part of length `D = 3-H/√3` whose middle is at least as far from the wall as the centre of a
flat second piece behind the best turned first piece. The choice depends only on the place of the piece itself.
`r` is √3, `(c,s)` and `(C,S)` are the cosine and the sine of the turns of the first and the second piece.
-/
open Real Packing Set
namespace Rows.Tips

/-! ## The hexagon about 0 and its sides -/

section
variable {r c s C S D H M o x y X Y q v : ℝ}

/-- The hexagon about 0 with a corner in the direction (c,s). -/
def P (r c s x y : ℝ) : Prop := |c*y-s*x| ≤ r/2 ∧ |(r*c-s)*x+(c+r*s)*y| ≤ r ∧ |(r*c+s)*x-(c-r*s)*y| ≤ r

theorem P_neg (h : P r c s x y) : P r c s (-x) (-y) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [show c*(-y)-s*(-x) = -(c*y-s*x) by ring, abs_neg]; exact h1
  · rw [show (r*c-s)*(-x)+(c+r*s)*(-y) = -((r*c-s)*x+(c+r*s)*y) by ring, abs_neg]; exact h2
  · rw [show (r*c+s)*(-x)-(c-r*s)*(-y) = -((r*c+s)*x-(c-r*s)*y) by ring, abs_neg]; exact h3

theorem P_flip (h : P r c s x y) : P r c (-s) x (-y) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [show c*(-y)-(-s)*x = -(c*y-s*x) by ring, abs_neg]; exact h1
  · rw [show (r*c- -s)*x+(c+r*(-s))*(-y) = (r*c+s)*x-(c-r*s)*y by ring]; exact h3
  · rw [show (r*c+ -s)*x-(c-r*(-s))*(-y) = (r*c-s)*x+(c+r*s)*y by ring]; exact h2

theorem P_mirror (h : P r c s x y) : P r c (-s) (-x) y := by
  have := P_neg (P_flip h); rwa [neg_neg] at this

theorem P_mix {t : ℝ} (h : P r c s x y) (h' : P r c s X Y) (t0 : 0 ≤ t) (t1 : t ≤ 1) : P r c s (t*x+(1-t)*X) (t*y+(1-t)*Y) := by
  have mix : ∀ {p q m : ℝ}, |p| ≤ m → |q| ≤ m → |t*p+(1-t)*q| ≤ m := by
    intro p q m hp hq
    rw [abs_le] at hp hq ⊢
    have u0 : 0 ≤ 1-t := by linarith
    have a1 := mul_le_mul_of_nonneg_left hp.1 t0
    have a2 := mul_le_mul_of_nonneg_left hp.2 t0
    have b1 := mul_le_mul_of_nonneg_left hq.1 u0
    have b2 := mul_le_mul_of_nonneg_left hq.2 u0
    constructor <;> linarith
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨g1, g2, g3⟩ := h'
  refine ⟨?_, ?_, ?_⟩
  · have := mix h1 g1; rwa [show t*(c*y-s*x)+(1-t)*(c*Y-s*X) = c*(t*y+(1-t)*Y)-s*(t*x+(1-t)*X) by ring] at this
  · have := mix h2 g2; rwa [show t*((r*c-s)*x+(c+r*s)*y)+(1-t)*((r*c-s)*X+(c+r*s)*Y) = (r*c-s)*(t*x+(1-t)*X)+(c+r*s)*(t*y+(1-t)*Y) by ring] at this
  · have := mix h3 g3; rwa [show t*((r*c+s)*x-(c-r*s)*y)+(1-t)*((r*c+s)*X-(c-r*s)*Y) = (r*c+s)*(t*x+(1-t)*X)-(c-r*s)*(t*y+(1-t)*Y) by ring] at this

/-- the disc inside -/
theorem P_disc (hr : r^2 = 3) (r0 : 0 < r) (hu : c^2+s^2 = 1) (h : x^2+y^2 ≤ 3/4) : P r c s x y := by
  have cs : ∀ {a b m : ℝ}, 0 ≤ m → (a^2+b^2)*(3/4) ≤ m^2 → |a*x+b*y| ≤ m := by
    intro a b m m0 hm
    refine abs_le_of_sq_le_sq ?_ m0
    have := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ a^2+b^2)
    linarith [sq_nonneg (a*y-b*x), (by ring : (a*x+b*y)^2 + (a*y-b*x)^2 = (a^2+b^2)*(x^2+y^2))]
  refine ⟨?_, ?_, ?_⟩
  · have := cs (a := -s) (b := c) (m := r/2) (by linarith) (by nlinarith)
    rwa [show -s*x+c*y = c*y-s*x by ring] at this
  · refine cs r0.le ?_
    rw [show (r*c-s)^2+(c+r*s)^2 = (r^2+1)*(c^2+s^2) by ring, hr, hu]; norm_num
  · have := cs (a := r*c+s) (b := -(c-r*s)) (m := r) r0.le (by
      rw [show (r*c+s)^2+(-(c-r*s))^2 = (r^2+1)*(c^2+s^2) by ring, hr, hu]; norm_num)
    rwa [show (r*c+s)*x+ -(c-r*s)*y = (r*c+s)*x-(c-r*s)*y by ring] at this

/-- the side between the corners at 0° and 60° -/
theorem face1 (hr : r^2 = 3) (r0 : 0 < r) (hu : c^2+s^2 = 1) (ha : 0 < r*c-s) (h : (r*c-s)*x+(c+r*s)*y = r) (y1 : s ≤ y) (y2 : y ≤ (r*c+s)/2) : P r c s x y := by
  obtain ⟨k, hk⟩ : ∃ k, k = ((r*c-s)*y-(c+r*s)*x)/2 := ⟨_, rfl⟩
  have ey : y = r*(c+r*s)/4 + k*(r*c-s)/2 := by rw [hk]; linear_combination ((c+r*s)/4)*h - y/4*(c^2+s^2)*hr - y*hu
  have k1 : -(1/2) ≤ k := by
    have : 0 ≤ (k+1/2)*(r*c-s) := by linarith [(by linear_combination (-s/2)*hr : (k+1/2)*(r*c-s) = 2*((r*(c+r*s)/4 + k*(r*c-s)/2) - s))]
    linarith [nonneg_of_mul_nonneg_left this ha]
  have k2 : k ≤ 1/2 := by
    have : 0 ≤ (1/2-k)*(r*c-s) := by linarith [(by linear_combination (s/2)*hr : (1/2-k)*(r*c-s) = 2*((r*c+s)/2 - (r*(c+r*s)/4 + k*(r*c-s)/2)))]
    linarith [nonneg_of_mul_nonneg_left this ha]
  have p1 := mul_le_mul_of_nonneg_left k1 r0.le
  have p2 := mul_le_mul_of_nonneg_left k2 r0.le
  have e1 : c*y-s*x = r/4+r*k/2 := by rw [hk]; linear_combination (1/4)*h - (c*y/4-s*x/4)*hr
  have e3 : (r*c+s)*x-(c-r*s)*y = r/2-r*k := by rw [hk]; linear_combination (1/2)*h + (c*y/2-s*x/2)*hr
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, abs_le]; constructor <;> linarith
  · rw [h, abs_of_pos r0]
  · rw [e3, abs_le]; constructor <;> linarith

/-- the side between the corners at 0° and -60° -/
theorem face2 (hr : r^2 = 3) (r0 : 0 < r) (hu : c^2+s^2 = 1) (hg : 0 < r*c+s) (h : (r*c+s)*x-(c-r*s)*y = r) (y1 : y ≤ s) (y2 : -((r*c-s)/2) ≤ y) : P r c s x y := by
  have := P_flip (face1 (c := c) (s := -s) (x := x) (y := -y) hr r0 (by rwa [neg_sq]) (by linarith) (by linarith) (by linarith) (by linarith))
  rwa [neg_neg, neg_neg] at this

/-- the side between the corners at 60° and 120° -/
theorem face3 (r0 : 0 < r) (hu : c^2+s^2 = 1) (hs : s < 0) (h : c*y-s*x = r/2) (y1 : (r*c+s)/2 ≤ y) (y2 : y ≤ (r*c-s)/2) : P r c s x y := by
  obtain ⟨k, hk⟩ : ∃ k, k = c*x+s*y := ⟨_, rfl⟩
  have ey : y = r*c/2+s*k := by rw [hk]; linear_combination c*h - y*hu
  have k1 : k ≤ 1/2 := by
    have : 0 ≤ (1/2-k)*(-s) := by linarith
    linarith [nonneg_of_mul_nonneg_left this (by linarith : 0 < -s)]
  have k2 : -(1/2) ≤ k := by
    have : 0 ≤ (k+1/2)*(-s) := by linarith
    linarith [nonneg_of_mul_nonneg_left this (by linarith : 0 < -s)]
  have p1 := mul_le_mul_of_nonneg_left k1 r0.le
  have p2 := mul_le_mul_of_nonneg_left k2 r0.le
  have e2 : (r*c-s)*x+(c+r*s)*y = r/2+r*k := by rw [hk]; linear_combination h
  have e3 : (r*c+s)*x-(c-r*s)*y = r*k-r/2 := by rw [hk]; linear_combination -h
  refine ⟨?_, ?_, ?_⟩
  · rw [h, abs_of_pos (by linarith)]
  · rw [e2, abs_le]; constructor <;> linarith
  · rw [e3, abs_le]; constructor <;> linarith

/-- the corner at 60° -/
theorem corner (r0 : 0 < r) (hu : c^2+s^2 = 1) : P r c s ((c-r*s)/2) ((r*c+s)/2) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show c*((r*c+s)/2)-s*((c-r*s)/2) = r/2 by linear_combination (r/2)*hu, abs_of_pos (by linarith)]
  · rw [show (r*c-s)*((c-r*s)/2)+(c+r*s)*((r*c+s)/2) = r by linear_combination r*hu, abs_of_pos r0]
  · rw [show (r*c+s)*((c-r*s)/2)-(c-r*s)*((r*c+s)/2) = 0 by ring, abs_zero]; exact r0.le

/-- Two hexagons whose centres differ by `q` in height and by less than `v` along the row overlap, or are in the other order. -/
def W (r c s C S q v : ℝ) : Prop := ∃ x y X Y, P r c s x y ∧ P r C S X Y ∧ y-Y = q ∧ v ≤ x-X

theorem W_mix {q' v' t : ℝ} (h : W r c s C S q v) (h' : W r c s C S q' v') (t0 : 0 ≤ t) (t1 : t ≤ 1) : W r c s C S (t*q+(1-t)*q') (t*v+(1-t)*v') := by
  obtain ⟨x, y, X, Y, a1, a2, a3, a4⟩ := h
  obtain ⟨x', y', X', Y', b1, b2, b3, b4⟩ := h'
  refine ⟨_, _, _, _, P_mix a1 b1 t0 t1, P_mix a2 b2 t0 t1, by rw [← a3, ← b3]; ring, ?_⟩
  have := mul_le_mul_of_nonneg_left a4 t0
  have := mul_le_mul_of_nonneg_left b4 (by linarith : 0 ≤ 1-t)
  linarith

/-- between two values -/
theorem W_between {q1 q2 v1 v2 : ℝ} (h1 : W r c s C S q1 v1) (h2 : W r c s C S q2 v2) (a : q1 ≤ q) (b : q ≤ q2) (hv : (q2-q1)*v ≤ (q2-q)*v1+(q-q1)*v2)
    (hq : q1 < q2 ∨ v ≤ v1) : W r c s C S q v := by
  rcases hq with hq | hq
  · have d0 : 0 < q2-q1 := by linarith
    have := W_mix (t := (q2-q)/(q2-q1)) h1 h2 (div_nonneg (by linarith) d0.le) ((div_le_one d0).2 (by linarith))
    obtain ⟨x, y, X, Y, a1, a2, a3, a4⟩ := this
    refine ⟨x, y, X, Y, a1, a2, by rw [a3]; field_simp; ring, le_trans ?_ a4⟩
    rw [show (q2-q)/(q2-q1)*v1+(1-(q2-q)/(q2-q1))*v2 = ((q2-q)*v1+(q-q1)*v2)/(q2-q1) by field_simp; ring, le_div_iff₀ d0]; linarith
  · rcases a.lt_or_eq with h | h
    · have d0 : 0 < q2-q1 := by linarith
      have := W_mix (t := (q2-q)/(q2-q1)) h1 h2 (div_nonneg (by linarith) d0.le) ((div_le_one d0).2 (by linarith))
      obtain ⟨x, y, X, Y, a1, a2, a3, a4⟩ := this
      refine ⟨x, y, X, Y, a1, a2, by rw [a3]; field_simp; ring, le_trans ?_ a4⟩
      rw [show (q2-q)/(q2-q1)*v1+(1-(q2-q)/(q2-q1))*v2 = ((q2-q)*v1+(q-q1)*v2)/(q2-q1) by field_simp; ring, le_div_iff₀ d0]; linarith
    · obtain ⟨x, y, X, Y, a1, a2, a3, a4⟩ := h1
      exact ⟨x, y, X, Y, a1, a2, a3.trans h, hq.trans a4⟩

theorem W_flip (h : W r c s C S q v) : W r c (-s) C (-S) (-q) v := by
  obtain ⟨x, y, X, Y, a1, a2, a3, a4⟩ := h
  exact ⟨x, -y, X, -Y, P_flip a1, P_flip a2, by linarith, a4⟩

theorem W_mono {v' : ℝ} (h : W r c s C S q v) (hv : v' ≤ v) : W r c s C S q v' := by
  obtain ⟨x, y, X, Y, a1, a2, a3, a4⟩ := h
  exact ⟨x, y, X, Y, a1, a2, a3, hv.trans a4⟩

/-- two discs -/
theorem W_disc (hr : r^2 = 3) (r0 : 0 < r) (hu : c^2+s^2 = 1) (hU : C^2+S^2 = 1) (h : v^2+q^2 ≤ 3) : W r c s C S q v := by
  have := P_disc (x := v/2) (y := q/2) hr r0 hu (by linarith)
  have h2 := P_neg (P_disc (x := v/2) (y := q/2) hr r0 hU (by linarith))
  exact ⟨_, _, _, _, this, h2, by ring, by linarith⟩
end

/-! ## Two neighbours, the first at the floor and the second at the ceiling -/

section
variable {r c s C S D H M o x y X Y q v L t : ℝ}

/-- for turns up to 0.17 -/
theorem small (hU : C^2+S^2 = 1) (C0 : 0 < C) (S0 : 0 ≤ S) (S1 : S ≤ 0.17) : C ≤ 1 ∧ 1-C ≤ 0.504*S^2 ∧ S^2 ≤ 0.17*S ∧ 0.985 ≤ C := by
  have h1 : S^2 ≤ 0.17*S := by nlinarith
  have h2 : 0.985 ≤ C := by nlinarith
  have h3 : C ≤ 1 := by nlinarith
  exact ⟨h3, by nlinarith [mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h2)], h1, h2⟩

/-- the middle of the middle chord -/
theorem off (r1 : 1.732 < r) (r2 : r < 1.7321) (hU : C^2+S^2 = 1) (C0 : 0 < C) (S0 : 0 ≤ S) (S1 : S ≤ 0.17) (h1 : 15*r/8 ≤ H) (h2 : H ≤ 13/4)
    (ho : o*(4*C^2-1) = S*(2*(H-(r*C+S))*C-r)) : 0.33*S ≤ o ∧ o ≤ 0.44*S := by
  obtain ⟨a1, a2, a3, a4⟩ := small hU C0 S0 S1
  have k : 4*C^2-1 = 3-4*S^2 := by linarith
  have k0 : 0 < 3-4*S^2 := by linarith
  have e : 2*(H-(r*C+S))*C-r = 2*(H*C) - 3*r + 2*(r*S^2) - 2*(S*C) := by linear_combination (-2*r)*hU
  have n1 : 0.33*(3-4*S^2) ≤ 2*(H*C) - 3*r + 2*(r*S^2) - 2*(S*C) := by
    have p1 := mul_le_mul_of_nonneg_right h1 C0.le
    have p2 := mul_le_mul_of_nonneg_left a1 S0
    have p3 := mul_le_mul_of_nonneg_left (by linarith : 1-0.504*S^2 ≤ C) (by linarith : 0 ≤ r)
    have p4 := mul_nonneg (by linarith : 0 ≤ r) (sq_nonneg S)
    linarith [sq_nonneg (S-0.17)]
  have n2 : 2*(H*C) - 3*r + 2*(r*S^2) - 2*(S*C) ≤ 0.44*(3-4*S^2) := by
    have p1 : H*C ≤ 13/4*1 := mul_le_mul h2 a1 C0.le (by norm_num)
    have p2 := mul_le_mul_of_nonneg_left a4 S0
    have p3 := mul_le_mul_of_nonneg_right r2.le (sq_nonneg S)
    linarith
  rw [k, e] at ho
  constructor
  · refine le_of_mul_le_mul_right ?_ k0
    rw [ho]; linarith [mul_le_mul_of_nonneg_left n1 S0]
  · refine le_of_mul_le_mul_right ?_ k0
    rw [ho]; linarith [mul_le_mul_of_nonneg_left n2 S0]

theorem gainA (r1 : 1.732 < r) (hU : C^2+S^2 = 1) (C0 : 0 < C) (S0 : 0 ≤ S) (S1 : S ≤ 0.17) (ho : o ≤ 0.44*S) :
    3.001*(1-C) ≤ (C+r*S)/2-1/2-o := by
  obtain ⟨a1, a2, a3, a4⟩ := small hU C0 S0 S1
  have := mul_le_mul_of_nonneg_right r1.le S0
  linarith

theorem gainB (r1 : 1.732 < r) (r2 : r < 1.7321) (hU : C^2+S^2 = 1) (C0 : 0 < C) (S0 : 0 ≤ S) (S1 : S ≤ 0.17) (ho : 0.33*S ≤ o) (ht : r/3+4*S/3 ≤ t) :
    0 ≤ r*C+S-r ∧ 0 ≤ (C-r*S)/2-1/2+o+(r*C+S-r)*t := by
  obtain ⟨a1, a2, a3, a4⟩ := small hU C0 S0 S1
  have g : S - 0.8731*S^2 ≤ r*C+S-r := by
    have := mul_le_mul r2.le a2 (by linarith) (by norm_num)
    linarith
  have g0 : 0 ≤ S - 0.8731*S^2 := by linarith
  refine ⟨g0.trans g, ?_⟩
  have p1 := mul_le_mul g ht (by linarith) (g0.trans g)
  have p2 := mul_le_mul_of_nonneg_right r2.le S0
  have p3 := mul_le_mul_of_nonneg_left (by linarith : 1.732/3 ≤ r/3) g0
  have p4 := mul_le_mul_of_nonneg_left a3 S0
  linarith

/-- the turn of the first piece, up to 30° -/
theorem arc' (hr : r^2 = 3) (r1 : 1.732 < r) (r2 : r < 1.7321) (hu : c^2+s^2 = 1) (hs : 0 ≤ s) (hC : r*s ≤ c) :
    s ≤ 1/2 ∧ r/2 ≤ c ∧ c ≤ 1 ∧ r*(c-r/2) ≤ 1/2-s ∧ r ≤ r*c+s ∧ r*c+s ≤ 2 ∧ 1 ≤ r*c-s ∧ 1-c ≤ 0.268*s := by
  obtain ⟨h1, h2, h3, h4⟩ := Hexagon.arc hr r1 r2 hu hs hC
  have h5 : 1-c ≤ 0.268*s := by nlinarith [mul_nonneg (sub_nonneg.2 h3) (by linarith : 0 ≤ c-0.866)]
  refine ⟨h1, h2, h3, h4, ?_, ?_, ?_, h5⟩
  · nlinarith
  · nlinarith [sq_nonneg (r*c+s), sq_nonneg (c-r*s)]
  · nlinarith

/-- θ₁ ≥ 0, θ₂ ≤ 0 -/
theorem case1 (hr : r^2 = 3) (r1 : 1.732 < r) (r2 : r < 1.7321) (hu : c^2+s^2 = 1) (hs : 0 ≤ s) (hc : r*s ≤ c) (hU : C^2+S^2 = 1) (C0 : 0 < C) (S0 : 0 ≤ S) (S1 : S ≤ 0.17)
    (h1 : 15*r/8 ≤ H) (h2 : H ≤ 13/4) (ho : o ≤ 0.44*S)
    (hM : (M-c)*(r*c-s) ≤ r+(r*c+s)-(H-r/2-(r*c+s)/2)*(c+r*s)) : W r c s C (-S) (H-(r*c+s)/2-(r*C+S)/2) (M-c+o) := by
  obtain ⟨s1, c1, c2, c3, g1, g2, a1, -⟩ := arc' hr r1 r2 hu hs hc
  obtain ⟨b1, b2, b3, b4⟩ := small hU C0 S0 S1
  have k := gainA r1 hU C0 S0 S1 ho
  have rC : r*C ≤ r := by nlinarith
  have rC' : 1.706 ≤ r*C := by nlinarith
  have a0 : 0 < r*c-s := by linarith
  obtain ⟨y, hy⟩ : ∃ y, y = H-(r*c+s)/2-r*C := ⟨_, rfl⟩
  have rs : r*s ≤ 0.86605 := by nlinarith
  have y1 : s ≤ y := by
    have : (r*c+s)/2+s ≤ 1.5 := by nlinarith
    linarith
  have hx : (r*c-s)*((r-y*(c+r*s))/(r*c-s))+(c+r*s)*y = r := by field_simp; ring
  refine ⟨(r-y*(c+r*s))/(r*c-s), y, -((C- r*(-S))/2), -((r*C+ -S)/2), face1 hr (by linarith) hu a0 hx y1 (by linarith),
    P_neg (corner (by linarith) (by rwa [neg_sq])), by rw [hy]; ring, ?_⟩
  rw [← sub_nonneg]
  refine nonneg_of_mul_nonneg_left ?_ a0
  have e : ((r-y*(c+r*s))/(r*c-s) - -((C-r*(-S))/2) - (M-c+o))*(r*c-s) = (r-y*(c+r*s)) + ((C+r*S)/2-o)*(r*c-s) - (M-c)*(r*c-s) := by field_simp; ring
  rw [e, hy]
  have p1 := mul_le_mul_of_nonneg_right k a0.le
  have b0 : c+r*s ≤ r*(r*c-s) := by linarith [(by linear_combination c*hr : r*(r*c-s) = 3*c-r*s)]
  have p2 := mul_le_mul_of_nonneg_left b0 (mul_nonneg (by linarith : 0 ≤ r) (sub_nonneg.2 b1))
  have p3 : r*(1-C)*(r*(r*c-s)) = 3*((1-C)*(r*c-s)) := by linear_combination ((1-C)*(r*c-s))*hr
  have p4 := mul_nonneg (sub_nonneg.2 b1) a0.le
  have i : r/2*(c+r*s)-(r*c+s) = -(r*c-s)/2 := by linear_combination (s/2)*hr
  linarith

/-- θ₁ ≥ θ₂ ≥ 0 -/
theorem case2 (hr : r^2 = 3) (r1 : 1.732 < r) (r2 : r < 1.7321) (hu : c^2+s^2 = 1) (hs : 0 ≤ s) (hc : r*s ≤ c) (hU : C^2+S^2 = 1) (C0 : 0 < C) (S0 : 0 ≤ S) (S1 : S ≤ 0.17)
    (hsS : S ≤ s) (h1 : 15*r/8 ≤ H) (h2 : H ≤ 13/4) (ho : 0.33*S ≤ o) (M1 : M ≤ 2.125)
    (hM : (M-c)*(r*c-s) ≤ r+(r*c+s)-(H-r/2-(r*c+s)/2)*(c+r*s)) : W r c s C S (H-(r*c+s)/2-(r*C+S)/2) (M-c-o) := by
  obtain ⟨s1, c1, c2, c3, g1, g2, a1, -⟩ := arc' hr r1 r2 hu hs hc
  obtain ⟨b1, b2, b3, b4⟩ := small hU C0 S0 S1
  have rC : r*C ≤ r := by nlinarith
  have rC' : 1.706 ≤ r*C := by nlinarith
  have a0 : 0 < r*c-s := by linarith
  have A0 : 0 < r*C-S := by linarith
  -- the slopes
  have sl : (r/3+4*S/3) ≤ (c+r*s)/(r*c-s) := by
    rw [le_div_iff₀ a0]
    have q1 : (C+r*S)*(r*c-s) ≤ (c+r*s)*(r*C-S) := by
      have cC : c ≤ C := (sq_le_sq₀ (by linarith) C0.le).1 (by linarith only [hu, hU, mul_self_le_mul_self S0 hsS])
      have : 0 ≤ s*C - S*c := by linarith only [mul_le_mul_of_nonneg_right hsS C0.le, mul_le_mul_of_nonneg_left cC S0]
      linarith only [this, (by linear_combination (s*C-S*c)*hr : (c+r*s)*(r*C-S) - (C+r*S)*(r*c-s) = 4*(s*C-S*c))]
    have q2 : (r/3+4*S/3)*(r*C-S) ≤ C+r*S := by
      have : 0 ≤ S*(4*r/3*(1-C)+4*S/3) := mul_nonneg S0 (add_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
      linarith [(by linear_combination (-(C/3))*hr : C+r*S-(r/3+4*S/3)*(r*C-S) = S*(4*r/3*(1-C)+4*S/3))]
    have q3 := mul_le_mul_of_nonneg_right q2 a0.le
    refine le_of_mul_le_mul_right ?_ A0
    linarith only [q1, q3]
  obtain ⟨k0, k⟩ := gainB r1 r2 hU C0 S0 S1 ho sl
  obtain ⟨y, hy⟩ : ∃ y, y = H-(r*c+s)/2-(r*C+S) := ⟨_, rfl⟩
  have wS := P_neg (corner (c := C) (s := S) (by linarith : 0 < r) hU)
  rcases le_total s y with y1 | y1
  · have hx : (r*c-s)*((r-y*(c+r*s))/(r*c-s))+(c+r*s)*y = r := by field_simp; ring
    refine ⟨(r-y*(c+r*s))/(r*c-s), y, _, _, face1 hr (by linarith) hu a0 hx y1 (by linarith), wS, by rw [hy]; ring, ?_⟩
    rw [← sub_nonneg]
    refine nonneg_of_mul_nonneg_left ?_ a0
    have e : ((r-y*(c+r*s))/(r*c-s) - -((C-r*S)/2) - (M-c-o))*(r*c-s) = (r-y*(c+r*s)) + ((C-r*S)/2+o)*(r*c-s) - (M-c)*(r*c-s) := by field_simp; ring
    rw [e, hy]
    have p1 := mul_nonneg k a0.le
    have p2 : ((C-r*S)/2-1/2+o+(r*C+S-r)*((c+r*s)/(r*c-s)))*(r*c-s) = ((C-r*S)/2-1/2+o)*(r*c-s)+(r*C+S-r)*(c+r*s) := by field_simp
    have i : r/2*(c+r*s)-(r*c+s) = -(r*c-s)/2 := by linear_combination (s/2)*hr
    linarith
  · have g0 : 0 < r*c+s := by linarith
    have hx : (r*c+s)*((r+y*(c-r*s))/(r*c+s))-(c-r*s)*y = r := by field_simp; ring
    have y0 : 0 ≤ y := by linarith
    refine ⟨(r+y*(c-r*s))/(r*c+s), y, _, _, face2 hr (by linarith) hu g0 hx y1 (by linarith), wS, by rw [hy]; ring, ?_⟩
    have p1 : r/2 ≤ (r+y*(c-r*s))/(r*c+s) := by
      rw [le_div_iff₀ g0]
      have := mul_nonneg y0 (sub_nonneg.2 hc)
      have := mul_le_mul_of_nonneg_left g2 (by linarith : 0 ≤ r/2)
      linarith
    have p2 := mul_le_mul_of_nonneg_right r2.le S0
    linarith
end

/-! ## The same, for the other signs of the turns -/

section
variable {r c s C S D H M o x y X Y q v L t : ℝ}

theorem face3_x (hs : 0 < s) (y : ℝ) : c*y - (-s)*((r/2-c*y)/s) = r/2 := by field_simp; ring

/-- θ₁ ≤ 0, θ₂ ≤ 0 -/
theorem case3 (hr : r^2 = 3) (r1 : 1.732 < r) (r2 : r < 1.7321) (hu : c^2+s^2 = 1) (hs : 0 ≤ s) (hc : r*s ≤ c) (hU : C^2+S^2 = 1) (C0 : 0 < C) (S0 : 0 ≤ S) (S1 : S ≤ 0.17)
    (hH : H = r*(3-D)) (h1 : 15*r/8 ≤ H) (h2 : H ≤ 13/4) (ho : o ≤ 0.44*S) (M1 : M ≤ 1+D) : W r c (-s) C (-S) (H-(r*c+s)/2-(r*C+S)/2) (M-c+o) := by
  obtain ⟨s1, c1, c2, c3, g1, g2, a1, -⟩ := arc' hr r1 r2 hu hs hc
  obtain ⟨b1, b2, b3, b4⟩ := small hU C0 S0 S1
  have k := gainA r1 hU C0 S0 S1 ho
  have rC : r*C ≤ r := by nlinarith only [b1, r1]
  have rC' : 1.706 ≤ r*C := by nlinarith only [b4, r1]
  have g0 : 0 < r*c+s := by linarith only [g1, r1]
  have D1 : D ≤ 9/8 := by nlinarith only [hH, h1, r1]
  obtain ⟨y, hy⟩ : ∃ y, y = H-(r*c+s)/2-r*C := ⟨_, rfl⟩
  have wS := P_neg (corner (c := C) (s := -S) (by linarith : 0 < r) (by rwa [neg_sq]))
  have hu' : c^2+(-s)^2 = 1 := by rwa [neg_sq]
  rcases le_total y ((r*c-s)/2) with y1 | y1
  · have hx : (r*c- -s)*((r-y*(c-r*s))/(r*c+s))+(c+r*(-s))*y = r := by field_simp; ring
    refine ⟨(r-y*(c-r*s))/(r*c+s), y, _, _, face1 hr (by linarith) hu' (by linarith) hx (by linarith) (by linarith), wS, by rw [hy]; ring, ?_⟩
    rw [← sub_nonneg]
    refine nonneg_of_mul_nonneg_left ?_ g0
    have e : ((r-y*(c-r*s))/(r*c+s) - -((C-r*(-S))/2) - (M-c+o))*(r*c+s) = (r-y*(c-r*s)) + ((C+r*S)/2-1/2-o)*(r*c+s) + (1/2+c-M)*(r*c+s) := by field_simp; ring
    rw [e, hy, hH]
    have p1 := mul_le_mul_of_nonneg_right k g0.le
    have p2 := mul_le_mul_of_nonneg_right M1 g0.le
    have p3 := mul_le_mul_of_nonneg_left (by linarith [(by linear_combination (-s)*hr : r*(c-r*s) = r*c-3*s)] : r*(c-r*s) ≤ r*c+s) (sub_nonneg.2 b1)
    have p4 := mul_nonneg (sub_nonneg.2 b1) g0.le
    have p5 := mul_nonneg hs (by linarith : 0 ≤ 9/8-D)
    have p6 : 0 ≤ s - 2*(r*s^2) + 5/2*(r*(1-c)) := by
      have w1 : s^2/2 ≤ 1-c := by nlinarith only [hu, c2, c1, r1]
      have w2 := mul_le_mul_of_nonneg_left w1 (by linarith : 0 ≤ r)
      have w3 : s^2 ≤ s/2 := by nlinarith only [hs, s1]
      have w4 := mul_le_mul_of_nonneg_left w3 (by linarith : 0 ≤ r)
      have w5 := mul_le_mul_of_nonneg_right r2.le hs
      linarith
    have i : (r-(r*(3-D)-(r*c+s)/2-r*C)*(c-r*s)) + (1/2+c-(1+D))*(r*c+s) = s*(11/2-4*D) - 2*(r*s^2) + 5/2*(r*(1-c)) - r*(1-C)*(c-r*s) := by
      linear_combination (3/2*r)*hu + ((2-D)*s-s*c/2)*hr
    linarith
  · have cc : r*c ≤ H-r*C := by linarith
    have s2 : 0.45 ≤ s := by nlinarith only [cc, h2, rC', r1, hu, hs, c1, s1]
    have s0 : 0 < s := by linarith
    refine ⟨(r/2-c*y)/s, y, _, _, face3 (by linarith) hu' (by linarith) (face3_x s0 y) (by linarith) (by linarith), wS, by rw [hy]; ring, ?_⟩
    rw [← sub_nonneg]
    refine nonneg_of_mul_nonneg_left ?_ s0
    have e : ((r/2-c*y)/s - -((C-r*(-S))/2) - (M-c+o))*s = r/2-c*y + ((C+r*S)/2-o)*s + (c-M)*s := by field_simp; ring
    rw [e, hy]
    have p1 := mul_le_mul_of_nonneg_right (by linarith [mul_nonneg (by linarith : 0 ≤ r-0.88) S0] : 0.4925 ≤ (C+r*S)/2-o) hs
    have p2 := mul_le_mul_of_nonneg_right (by linarith : M ≤ 2.125) hs
    have p3 := mul_le_mul_of_nonneg_left (by linarith : H-(r*c+s)/2-r*C ≤ 13/4-1.706-(r*c+s)/2) (by linarith : 0 ≤ c)
    have rc2 : r*c^2 = r - r*s^2 := by linear_combination r*hu
    have q : 0 ≤ r/2 - 1.544*c + r/2 - r*s^2/2 + 3/2*(s*c) - 1.6325*s := by
      nlinarith only [mul_nonneg (by linarith : 0 ≤ 1/2-s) (by linarith : 0 ≤ s-0.45), mul_nonneg (by linarith : 0 ≤ 1/2-s) (by linarith : 0 ≤ c-r/2), c3, r1, r2, s1, s2, c1, hr,
        mul_nonneg (by linarith : 0 ≤ r-1.732) (by linarith : 0 ≤ 1/2-s)]
    linarith

/-- θ₁ ≤ 0 ≤ θ₂ -/
theorem case4 (hr : r^2 = 3) (r1 : 1.732 < r) (r2 : r < 1.7321) (hu : c^2+s^2 = 1) (hs : 0 ≤ s) (hc : r*s ≤ c) (hU : C^2+S^2 = 1) (C0 : 0 < C) (S0 : 0 ≤ S) (S1 : S ≤ 0.17)
    (hH : H = r*(3-D)) (h1 : 15*r/8 ≤ H) (h2 : H ≤ 13/4) (ho : 0.33*S ≤ o) (M1 : M ≤ 1+D) : W r c (-s) C S (H-(r*c+s)/2-(r*C+S)/2) (M-c-o) := by
  obtain ⟨s1, c1, c2, c3, g1, g2, a1, c4⟩ := arc' hr r1 r2 hu hs hc
  obtain ⟨b1, b2, b3, b4⟩ := small hU C0 S0 S1
  have rC : r*C ≤ r := by nlinarith only [b1, r1]
  have rC' : 1.706 ≤ r*C := by nlinarith only [b4, r1]
  have g0 : 0 < r*c+s := by linarith only [g1, r1]
  have A0 : 1.5 ≤ r*C-S := by linarith only [rC', S1]
  have D1 : D ≤ 9/8 := by nlinarith only [hH, h1, r1]
  have D2 : 1.1235 ≤ D := by nlinarith only [hH, h2, r1, r2]
  have hu' : c^2+(-s)^2 = 1 := by rwa [neg_sq]
  obtain ⟨y, hy⟩ : ∃ y, y = H-(r*C+S)/2-r*c := ⟨_, rfl⟩
  rcases le_total y ((r*C+S)/2) with y1 | y1
  · have hx : (r*C-S)*((r-y*(C+r*S))/(r*C-S))+(C+r*S)*y = r := by field_simp; ring
    have rc : r*c ≤ r := by nlinarith only [c2, r1]
    refine ⟨_, _, _, _, corner (by linarith) hu', P_neg (face1 hr (by linarith) hU (by linarith) hx (by linarith) y1), by rw [hy]; ring, ?_⟩
    rw [← sub_nonneg]
    refine nonneg_of_mul_nonneg_left ?_ (by linarith : 0 < r*C-S)
    have e : ((c-r*(-s))/2 - -((r-y*(C+r*S))/(r*C-S)) - (M-c-o))*(r*C-S) = (3/2*c+r/2*s-M+o)*(r*C-S) + (r-y*(C+r*S)) := by field_simp; ring
    rw [e, hy, hH]
    have p1 := mul_le_mul_of_nonneg_right M1 (by linarith : 0 ≤ r*C-S)
    -- the first piece
    have BA : C+r*S ≤ 0.84*(r*C-S) := by nlinarith only [r1, r2, S1, S0, b1, b4]
    have p2 : 0 ≤ (r/2*s - 3/2*(1-c))*(r*C-S) - r*(1-c)*(C+r*S) := by
      have w1 := mul_le_mul_of_nonneg_left BA (mul_nonneg (by linarith : 0 ≤ r) (sub_nonneg.2 c2))
      have w2 : 0 ≤ (r/2*s - 3/2*(1-c) - 0.84*(r*(1-c)))*(r*C-S) := by
        refine mul_nonneg ?_ (by linarith)
        have := mul_le_mul_of_nonneg_right r2.le (sub_nonneg.2 c2)
        have := mul_le_mul_of_nonneg_right r1.le hs
        linarith
      linarith
    -- the second piece
    have p3 := mul_le_mul_of_nonneg_left A0 (by linarith : 0 ≤ o)
    have p4 := mul_nonneg S0 (by linarith : 0 ≤ D-1.1235)
    have p5 := mul_nonneg S0 (by linarith : 0 ≤ C-0.985)
    have p6 := mul_nonneg (by linarith : 0 ≤ r) (sub_nonneg.2 b1)
    have i : (1/2-D+o)*(r*C-S)+(r-(r*(3-D)-(r*C+S)/2-r)*(C+r*S)) = 4*(D*S) - 13/2*S + 2*(S*C) + 3/2*(r*(1-C)) + o*(r*C-S) := by
      linear_combination (r/2)*hU + (S*C/2-(2-D)*S)*hr
    linarith
  · have cc : r*c ≤ H-(r*C+S) := by linarith
    have rc : 1.499 ≤ r*c := by nlinarith only [c1, r1]
    have S2 : S ≤ 0.03 := by nlinarith only [cc, rc, h2, b2, b3, r1, r2, S0]
    have s2 : 0.45 ≤ s := by nlinarith only [cc, h2, rC', S0, r1, hu, hs, c1, s1]
    have s0 : 0 < s := by linarith
    have Cn : r - 0.03*S ≤ r*C := by nlinarith only [b2, r1, r2, S0, S2, b1]
    refine ⟨(r/2-c*(H-(r*c+s)/2-(r*C+S)))/s, H-(r*c+s)/2-(r*C+S), _, _, face3 (by linarith) hu' (by linarith) (face3_x s0 _) (by linarith) (by linarith), P_neg (corner (by linarith) hU), by ring, ?_⟩
    rw [← sub_nonneg]
    refine nonneg_of_mul_nonneg_left ?_ s0
    have e : ((r/2-c*(H-(r*c+s)/2-(r*C+S)))/s - -((C-r*S)/2) - (M-c-o))*s = r/2-c*(H-(r*c+s)/2-(r*C+S)) + ((C-r*S)/2+o)*s + (c-M)*s := by field_simp; ring
    rw [e]
    have p1 := mul_le_mul_of_nonneg_right (by linarith [mul_nonneg (by linarith : 0 ≤ 1.7321-r) S0] : 0.4755 ≤ (C-r*S)/2+o) hs
    have p2 := mul_le_mul_of_nonneg_right (by linarith : M ≤ 2.125) hs
    have p3 := mul_le_mul_of_nonneg_left (by linarith : H-(r*c+s)/2-(r*C+S) ≤ 13/4-1.732-(r*c+s)/2) (by linarith : 0 ≤ c)
    have rc2 : r*c^2 = r - r*s^2 := by linear_combination r*hu
    have q : 0 ≤ r/2 - 1.518*c + r/2 - r*s^2/2 + 3/2*(s*c) - 1.6495*s := by
      nlinarith only [mul_nonneg (by linarith : 0 ≤ 1/2-s) (by linarith : 0 ≤ s-0.45), mul_nonneg (by linarith : 0 ≤ 1/2-s) (by linarith : 0 ≤ c-r/2), c3, r1, r2, s1, s2, c1, hr,
        mul_nonneg (by linarith : 0 ≤ r-1.732) (by linarith : 0 ≤ 1/2-s)]
    linarith

/-- 0 ≤ θ₁ ≤ θ₂ -/
theorem case5 (hr : r^2 = 3) (r1 : 1.732 < r) (r2 : r < 1.7321) (hu : c^2+s^2 = 1) (hs : 0 ≤ s) (hc : r*s ≤ c) (hU : C^2+S^2 = 1) (C0 : 0 < C) (S0 : 0 ≤ S) (S1 : S ≤ 0.17)
    (hsS : s ≤ S) (hH : H = r*(3-D)) (h1 : 15*r/8 ≤ H) (h2 : H ≤ 13/4) (ho : 0.33*S ≤ o) (M1 : M ≤ 1+D)
    (hM : (M-C)*(r*C-S) ≤ r+(r*C+S)-(H-r/2-(r*C+S)/2)*(C+r*S)) : W r c s C S (H-(r*c+s)/2-(r*C+S)/2) (M-c-o) := by
  obtain ⟨s1, c1, c2, c3, g1, g2, a1, c4⟩ := arc' hr r1 r2 hu hs hc
  obtain ⟨b1, b2, b3, b4⟩ := small hU C0 S0 S1
  have rC : r*C ≤ r := by nlinarith only [b1, r1]
  have rC' : 1.706 ≤ r*C := by nlinarith only [b4, r1]
  have A0 : 1.5 ≤ r*C-S := by linarith only [rC', S1]
  have D2 : 1.1235 ≤ D := by nlinarith only [hH, h2, r1, r2]
  have rc : r*c ≤ r := by nlinarith only [c2, r1]
  obtain ⟨y, hy⟩ : ∃ y, y = H-(r*C+S)/2-(r*c+s) := ⟨_, rfl⟩
  have hx : (r*C-S)*((r-y*(C+r*S))/(r*C-S))+(C+r*S)*y = r := by field_simp; ring
  refine ⟨_, _, _, _, corner (by linarith) hu, P_neg (face1 hr (by linarith) hU (by linarith) hx (by linarith) (by linarith)), by rw [hy]; ring, ?_⟩
  rw [← sub_nonneg]
  refine nonneg_of_mul_nonneg_left ?_ (by linarith : 0 < r*C-S)
  have e : ((c-r*s)/2 - -((r-y*(C+r*S))/(r*C-S)) - (M-c-o))*(r*C-S) = (3/2*c-r/2*s-M+o)*(r*C-S) + (r-y*(C+r*S)) := by field_simp; ring
  rw [e, hy]
  -- upright
  have F0 : 0 ≤ (3/2-M+o)*(r*C-S) + (r-(H-(r*C+S)/2-r)*(C+r*S)) := by
    have p1 := mul_le_mul_of_nonneg_right M1 (by linarith : 0 ≤ r*C-S)
    have p3 := mul_le_mul_of_nonneg_left A0 (by linarith : 0 ≤ o)
    have p4 := mul_nonneg S0 (by linarith : 0 ≤ D-1.1235)
    have p5 := mul_nonneg S0 (by linarith : 0 ≤ C-0.985)
    have p6 := mul_nonneg (by linarith : 0 ≤ r) (sub_nonneg.2 b1)
    have i : (1/2-D+o)*(r*C-S)+(r-(r*(3-D)-(r*C+S)/2-r)*(C+r*S)) = 4*(D*S) - 13/2*S + 2*(S*C) + 3/2*(r*(1-C)) + o*(r*C-S) := by
      linear_combination (r/2)*hU + (S*C/2-(2-D)*S)*hr
    rw [hH]; linarith
  -- both turned by the same angle
  have F1 : 0 ≤ (3/2*C-r/2*S-M+o)*(r*C-S) + (r-(H-(r*C+S)/2-(r*C+S))*(C+r*S)) := by
    have sl : (r/3+4*S/3) ≤ (C+r*S)/(r*C-S) := by
      rw [le_div_iff₀ (by linarith)]
      have : 0 ≤ S*(4*r/3*(1-C)+4*S/3) := mul_nonneg S0 (add_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
      linarith only [this, (by linear_combination (-(C/3))*hr : C+r*S-(r/3+4*S/3)*(r*C-S) = S*(4*r/3*(1-C)+4*S/3))]
    obtain ⟨k0, k⟩ := gainB r1 r2 hU C0 S0 S1 ho sl
    have p1 := mul_nonneg k (by linarith : 0 ≤ r*C-S)
    have p2 : ((C-r*S)/2-1/2+o+(r*C+S-r)*((C+r*S)/(r*C-S)))*(r*C-S) = ((C-r*S)/2-1/2+o)*(r*C-S)+(r*C+S-r)*(C+r*S) := by
      have h := div_mul_cancel₀ (C+r*S) (by linarith : r*C-S ≠ 0)
      linear_combination (r*C+S-r)*h
    have i : r/2*(C+r*S)-(r*C+S) = -(r*C-S)/2 := by linear_combination (S/2)*hr
    linarith only [p1, p2, i, hM]
  rcases S0.lt_or_eq with S3 | S3
  · -- between the two
    have ch : S*(1-c) ≤ s*(1-C) := by
      rcases hs.lt_or_eq with s0 | s0
      · have cC : C ≤ c := (sq_le_sq₀ C0.le (by linarith)).1 (by linarith only [hu, hU, mul_self_le_mul_self hs hsS])
        have w : s*(1+C) ≤ S*(1+c) := mul_le_mul hsS (by linarith) (by linarith) S0
        have w1 := mul_le_mul_of_nonneg_right w (mul_nonneg (sub_nonneg.2 c2) (sub_nonneg.2 b1))
        have w2 : s*(1+C)*((1-c)*(1-C)) = (s*S)*(S*(1-c)) := by linear_combination (-(s*(1-c)))*hU
        have w3 : S*(1+c)*((1-c)*(1-C)) = (s*S)*(s*(1-C)) := by linear_combination (-(S*(1-C)))*hu
        rw [w2, w3] at w1
        exact le_of_mul_le_mul_left w1 (mul_pos s0 S3)
      · rw [← s0] at hu ⊢
        have : c = 1 := by nlinarith only [hu, c1, r1]
        rw [this]; linarith
    have K0 : 0 ≤ 3/2*(r*C-S) + r*(C+r*S) := by
      have := mul_nonneg (by linarith : 0 ≤ r) (add_nonneg C0.le (mul_nonneg (by linarith : 0 ≤ r) S0))
      linarith only [this, A0]
    have q1 := mul_nonneg (sub_nonneg.2 hsS) F0
    have q2 := mul_nonneg hs F1
    have q3 := mul_le_mul_of_nonneg_right ch K0
    have key : S*((3/2*c-r/2*s-M+o)*(r*C-S) + (r-(H-(r*C+S)/2-(r*c+s))*(C+r*S))) =
        (S-s)*((3/2-M+o)*(r*C-S) + (r-(H-(r*C+S)/2-r)*(C+r*S))) + s*((3/2*C-r/2*S-M+o)*(r*C-S) + (r-(H-(r*C+S)/2-(r*C+S))*(C+r*S)))
        + (s*(1-C)*(3/2*(r*C-S) + r*(C+r*S)) - S*(1-c)*(3/2*(r*C-S) + r*(C+r*S))) := by ring
    refine le_of_mul_le_mul_left ?_ S3
    rw [mul_zero, key]
    linarith only [q1, q2, q3]
  · have s0 : s = 0 := by linarith
    have : c = 1 := by rw [s0] at hu; nlinarith only [hu, c1, r1]
    rw [s0, this]; linarith only [F0]
end

/-! ## The reach of the first piece at half height -/

section
variable {r c s C S D H M o x y X Y q v L t z : ℝ}

/-- How far the first piece reaches at half height when it is on the floor or at the ceiling. -/
theorem loss_up (hr : r^2 = 3) (r1 : 1.732 < r) (r2 : r < 1.7321) (hu : c^2+s^2 = 1) (hs : 0 ≤ s) (hc : r*s ≤ c)
    (hH : H = r*(3-D)) (D1 : 1.1235 ≤ D) (D2 : D ≤ 5/4) (hL : L = 0.384*(5/4-D)) :
    ∃ x, P r c s x ((H-(r*c+s))/2) ∧ 1+D/2-L ≤ c+x := by
  obtain ⟨s1, c1, c2, c3, g1, g2, a1, -⟩ := arc' hr r1 r2 hu hs hc
  have a0 : 0 < r*c-s := by linarith
  obtain ⟨y, hy⟩ : ∃ y, y = (H-(r*c+s))/2 := ⟨_, rfl⟩
  have H1 : 1.75*r ≤ H := by rw [hH]; nlinarith only [D2, r1]
  have H2 : H ≤ 1.8765*r := by rw [hH]; nlinarith only [D1, r1]
  have hx : (r*c-s)*((r-y*(c+r*s))/(r*c-s))+(c+r*s)*y = r := by field_simp; ring
  rw [← hy]
  refine ⟨(r-y*(c+r*s))/(r*c-s), face1 hr (by linarith) hu a0 hx (by linarith) (by linarith), ?_⟩
  rw [← sub_nonneg]
  refine nonneg_of_mul_nonneg_left ?_ a0
  have e : (c+(r-y*(c+r*s))/(r*c-s) - (1+D/2-L))*(r*c-s) = (c-1-D/2+L)*(r*c-s) + (r-y*(c+r*s)) := by
    linear_combination div_mul_cancel₀ (r-y*(c+r*s)) a0.ne'
  rw [e, hy, hH]
  have i : (c-1-D/2+L)*(r*c-s) + (r-(r*(3-D)-(r*c+s))/2*(c+r*s)) = -(r*c*(5-2*L)-5*r+2*(r*s^2)-2*(s*c)+s*(7+2*L-4*D))/2 := by
    linear_combination (3/2*r)*hu + (s*c/2-(3-D)*s/2)*hr
  rw [i]
  -- two ends of the range of `D`
  have A : r*c*5-5*r+2*(r*s^2)-2*(s*c)+s*2 ≤ 0 := by
    have w1 : s^2/2 ≤ 1-c := by nlinarith only [hu, c2, c1, r1]
    have w2 := mul_le_mul_of_nonneg_left w1 (by linarith : 0 ≤ r)
    have w3 := mul_le_mul_of_nonneg_left (by nlinarith only [hu, c2, c1, r1, hs] : 1-c ≤ 0.54*s^2) hs
    have w4 := mul_le_mul_of_nonneg_right s1 (sq_nonneg s)
    have w5 := mul_le_mul_of_nonneg_right r1.le (sq_nonneg s)
    linarith only [w2, w3, w4, w5, sq_nonneg s]
  have B : r*c*4.902848-5*r+2*(r*s^2)-2*(s*c)+s*2.603152 ≤ 0 := by
    obtain ⟨u, hu'⟩ : ∃ u, u = c-r/2 := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w, w = 1/2-s := ⟨_, rfl⟩
    have ec : c = r/2+u := by linarith
    have es : s = 1/2-w := by linarith
    have q : r*u = w-u^2-w^2 := by rw [ec, es] at hu; linear_combination hu - hr/4
    have u0 : 0 ≤ u := by linarith
    have w0 : 0 ≤ w := by linarith
    have rw' := mul_le_mul_of_nonneg_right r1.le w0
    have rw2 := mul_le_mul_of_nonneg_right r2.le (sq_nonneg w)
    have u2 := mul_nonneg u0 w0
    rw [ec, es]
    have : r*(r/2+u)*4.902848-5*r+2*(r*(1/2-w)^2)-2*((1/2-w)*(r/2+u))+(1/2-w)*2.603152 =
      (7.354272+1.301576-5*r) + 4.902848*(r*u) - r*w + 2*(r*w^2) - u + 2*(u*w) - 2.603152*w := by linear_combination 2.451424*hr
    have rw3 : w-u^2-w^2 ≤ 1.7321*u := q ▸ mul_le_mul_of_nonneg_right r2.le u0
    rw [this, q]
    linarith only [rw', rw2, rw3, sq_nonneg (w-1.16*u), sq_nonneg u, sq_nonneg w, u0, w0, r1]
  have p1 := mul_le_mul_of_nonneg_left A (by linarith : 0 ≤ D-1.1235)
  have p2 := mul_le_mul_of_nonneg_left B (by linarith : 0 ≤ 5/4-D)
  rw [hL]
  linarith only [p1, p2]

theorem loss_down (hr : r^2 = 3) (r1 : 1.732 < r) (r2 : r < 1.7321) (hu : c^2+s^2 = 1) (hs : 0 ≤ s) (hc : r*s ≤ c)
    (hH : H = r*(3-D)) (D1 : 1.1235 ≤ D) (D2 : D ≤ 5/4) (hL : L = 0.384*(5/4-D)) :
    ∃ x, P r c (-s) x ((H-(r*c+s))/2) ∧ 1+D/2-L ≤ c+x := by
  obtain ⟨s1, c1, c2, c3, g1, g2, a1, -⟩ := arc' hr r1 r2 hu hs hc
  have g0 : 0 < r*c+s := by linarith
  obtain ⟨y, hy⟩ : ∃ y, y = (H-(r*c+s))/2 := ⟨_, rfl⟩
  have H1 : 1.75*r ≤ H := by rw [hH]; nlinarith only [D2, r1]
  have H2 : H ≤ 1.8765*r := by rw [hH]; nlinarith only [D1, r1]
  have hu' : c^2+(-s)^2 = 1 := by rwa [neg_sq]
  have L0 : 0 ≤ L := by rw [hL]; linarith
  rw [← hy]
  rcases le_total y ((r*c-s)/2) with y1 | y1
  · have hx : (r*c- -s)*((r-y*(c-r*s))/(r*c+s))+(c+r*(-s))*y = r := by field_simp; ring
    refine ⟨(r-y*(c-r*s))/(r*c+s), face1 hr (by linarith) hu' (by linarith) hx (by linarith) (by linarith), ?_⟩
    rw [← sub_nonneg]
    refine nonneg_of_mul_nonneg_left ?_ g0
    have e : (c+(r-y*(c-r*s))/(r*c+s) - (1+D/2-L))*(r*c+s) = (c-1-D/2+L)*(r*c+s) + (r-y*(c-r*s)) := by
      linear_combination div_mul_cancel₀ (r-y*(c-r*s)) g0.ne'
    rw [e, hy, hH]
    have i : (c-1-D/2+L)*(r*c+s) + (r-(r*(3-D)-(r*c+s))/2*(c-r*s)) = L*(r*c+s) + (5/2*(r*(1-c)) - 2*(r*s^2) + s*(7-4*D)/2) := by
      linear_combination (3/2*r)*hu + ((3-D)*s/2-s*c/2)*hr
    rw [i]
    have w1 : s^2/2 ≤ 1-c := by nlinarith only [hu, c2, c1, r1]
    have w2 := mul_le_mul_of_nonneg_left w1 (by linarith : 0 ≤ r)
    have w3 := mul_le_mul_of_nonneg_left s1 hs
    have w4 := mul_le_mul_of_nonneg_right r2.le (sq_nonneg s)
    have w5 := mul_nonneg hs (by linarith : 0 ≤ 5/4-D)
    have w6 := mul_nonneg L0 g0.le
    linarith only [w2, w3, w4, w5, w6, sq_nonneg s, hs]
  · have cc : c ≤ 0.93825 := le_of_mul_le_mul_left (by linarith : r*c ≤ r*0.93825) (by linarith)
    have s2 : 0.3 ≤ s := by nlinarith only [cc, hu, hs, c1, r1]
    have s0 : 0 < s := by linarith
    refine ⟨(r/2-c*y)/s, face3 (by linarith) hu' (by linarith) (by field_simp; ring) (by linarith) (by linarith), ?_⟩
    rw [← sub_nonneg]
    refine nonneg_of_mul_nonneg_left ?_ s0
    have e : (c+(r/2-c*y)/s - (1+D/2-L))*s = (c-1-D/2+L)*s + (r/2-c*y) := by
      linear_combination div_mul_cancel₀ (r/2-c*y) s0.ne'
    rw [e, hy, hH]
    have i : (c-1-D/2+L)*s + (r/2-c*((r*(3-D)-(r*c+s))/2)) = (3*(s*c)+2*r-r*s^2-3*(r*c)+D*(r*c)-2*s-D*s+2*L*s)/2 := by
      linear_combination (r/2)*hu
    rw [i]
    obtain ⟨u, hu1⟩ : ∃ u, u = c-r/2 := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w, w = 1/2-s := ⟨_, rfl⟩
    have ec : c = r/2+u := by linarith
    have es : s = 1/2-w := by linarith
    have q : r*u = w-u^2-w^2 := by rw [ec, es] at hu; linear_combination hu - hr/4
    have u0 : 0 ≤ u := by linarith
    have w0 : 0 ≤ w := by linarith
    have w9 : w ≤ 0.2 := by linarith
    have uw : u ≤ 0.578*w := by nlinarith only [q, u0, w0, r1, sq_nonneg u, sq_nonneg w]
    have k1 := mul_le_mul_of_nonneg_right r2.le w0
    have k5 : w-u^2-w^2 ≤ 1.7321*u := q ▸ mul_le_mul_of_nonneg_right r2.le u0
    have k6 := mul_le_mul_of_nonneg_left uw u0
    have k2 := mul_le_mul_of_nonneg_right r2.le (sq_nonneg w)
    have k3 := mul_le_mul_of_nonneg_left uw w0
    have k4 := mul_le_mul_of_nonneg_left w9 w0
    have A : 0 ≤ 3*(s*c)+2*r-r*s^2-1.75*(r*c)-3.25*s := by
      rw [ec, es]
      have : 3*((1/2-w)*(r/2+u))+2*r-r*(1/2-w)^2-1.75*(r*(r/2+u))-3.25*(1/2-w) = (5/2*r-2.625-1.625) + 3/2*u - r*w/2 - 3*(u*w) - r*w^2 - 1.75*(r*u) + 3.25*w := by
        linear_combination (-0.875)*hr
      rw [this, q]; linarith only [k1, k2, k3, k4, k5, k6, u0, w0, r1, r2, sq_nonneg u, sq_nonneg w, mul_nonneg u0 w0, uw]
    have B : 0 ≤ 3*(s*c)+2*r-r*s^2-1.8765*(r*c)-3.026348*s := by
      rw [ec, es]
      have : 3*((1/2-w)*(r/2+u))+2*r-r*(1/2-w)^2-1.8765*(r*(r/2+u))-3.026348*(1/2-w) = (5/2*r-2.81475-1.513174) + 3/2*u - r*w/2 - 3*(u*w) - r*w^2 - 1.8765*(r*u) + 3.026348*w := by
        linear_combination (-0.93825)*hr
      rw [this, q]; linarith only [k1, k2, k3, k4, k5, k6, u0, w0, r1, r2, sq_nonneg u, sq_nonneg w, mul_nonneg u0 w0, uw]
    have p1 := mul_nonneg (by linarith : 0 ≤ D-1.1235) A
    have p2 := mul_nonneg (by linarith : 0 ≤ 5/4-D) B
    rw [hL]
    linarith only [p1, p2]

/-- at every height -/
theorem loss (hr : r^2 = 3) (r1 : 1.732 < r) (r2 : r < 1.7321) (hu : c^2+s^2 = 1) (hc : r * |s| ≤ c)
    (hH : H = r*(3-D)) (D1 : 1.1235 ≤ D) (D2 : D ≤ 5/4) (hL : L = 0.384*(5/4-D)) (hy : |y| ≤ (H-(r*c+|s|))/2) :
    ∃ x, P r c s x y ∧ 1+D/2-L ≤ c+x := by
  have hu' : c^2+|s|^2 = 1 := by rwa [sq_abs]
  obtain ⟨s1, c1, c2, c3, g1, g2, a1, -⟩ := arc' hr r1 r2 hu' (abs_nonneg s) hc
  have H1 : 1.75*r ≤ H := by rw [hH]; nlinarith only [D2, r1]
  have L0 : 0 ≤ L := by rw [hL]; linarith
  -- from the end to the middle
  have mid : ∀ s' y' : ℝ, c^2+s'^2 = 1 → 0 ≤ y' → y' ≤ (H-(r*c+|s|))/2 → (∃ x, P r c s' x ((H-(r*c+|s|))/2) ∧ 1+D/2-L ≤ c+x) → ∃ x, P r c s' x y' ∧ 1+D/2-L ≤ c+x := by
    intro s' y' hs' y0 y1 ⟨x, h1, h2⟩
    have Z0 : 0 < (H-(r*c+|s|))/2 := by linarith
    have p := P_mix (t := y'/((H-(r*c+|s|))/2)) h1 (P_disc (x := r/2) (y := 0) hr (by linarith) hs' (by nlinarith only [hr])) (div_nonneg y0 Z0.le) ((div_le_one Z0).2 y1)
    refine ⟨_, by convert p using 1; rw [mul_zero, add_zero, div_mul_cancel₀ _ Z0.ne'], ?_⟩
    have t0 : 0 ≤ y'/((H-(r*c+|s|))/2) := div_nonneg y0 Z0.le
    have t1 : y'/((H-(r*c+|s|))/2) ≤ 1 := (div_le_one Z0).2 y1
    have q1 := mul_le_mul_of_nonneg_left h2 t0
    have q2 := mul_le_mul_of_nonneg_left (by linarith : 1+D/2-L ≤ c+r/2) (sub_nonneg.2 t1)
    linarith
  -- the two signs of the turn
  have both : ∀ s' y' : ℝ, |s'| = |s| → c^2+s'^2 = 1 → 0 ≤ y' → y' ≤ (H-(r*c+|s|))/2 → ∃ x, P r c s' x y' ∧ 1+D/2-L ≤ c+x := by
    intro s' y' hs' hu2 y0 y1
    refine mid s' y' hu2 y0 y1 ?_
    rcases abs_cases s' with ⟨e, _⟩ | ⟨e, _⟩
    · have : s' = |s| := by rw [← hs', e]
      rw [this]; exact loss_up hr r1 r2 hu' (abs_nonneg s) hc hH D1 D2 hL
    · have : s' = -|s| := by rw [← hs', e, neg_neg]
      rw [this]; exact loss_down hr r1 r2 hu' (abs_nonneg s) hc hH D1 D2 hL
  rcases abs_cases y with ⟨e, h⟩ | ⟨e, h⟩
  · exact both s y rfl hu h (e ▸ hy)
  · obtain ⟨x, h1, h2⟩ := both (-s) (-y) (abs_neg s) (by rwa [neg_sq]) (by linarith) (e ▸ hy)
    have := P_flip h1
    rw [neg_neg, neg_neg] at this
    exact ⟨x, this, h2⟩
end

/-! ## The segment of the second piece -/

section
variable {r c s C S D H M o x y X Y q v L t z m : ℝ}

/-- turns from 0.17 on: a long segment near the wall at which the piece lies -/
theorem seg_big (hr : r^2 = 3) (r1 : 1.732 < r) (r2 : r < 1.7321) (hU : C^2+S^2 = 1) (S1 : 0.17 ≤ S) (hC : r*S ≤ C)
    (hH : H = r*(3-D)) (D1 : 1.1235 ≤ D) (D2 : D ≤ 5/4) (hL : L = 0.384*(5/4-D)) (z0 : 0 ≤ z) (hz : z ≤ (H-(r*C+S))/2) :
    ∃ e1 e2, P r C S e1 (-z) ∧ P r C S e2 (-z) ∧ e2 = e1+(D+2*L) ∧ e1 < 0 ∧ 0 < e2 := by
  obtain ⟨s1, c1, c2, c3, g1, g2, a1, -⟩ := arc' hr r1 r2 hU (by linarith) hC
  have l1 : D+2*L ≤ 1.25 := by rw [hL]; linarith
  have l2 : 1.2 ≤ D+2*L := by rw [hL]; linarith
  rcases le_total z (1/2) with h | h
  · have hd : ((D+2*L)/2)^2+(-z)^2 ≤ 3/4 := by nlinarith only [l1, l2, h, z0]
    exact ⟨-((D+2*L)/2), (D+2*L)/2, P_disc hr (by linarith) hU (by rwa [neg_sq]), P_disc hr (by linarith) hU hd, by ring, by linarith, by linarith⟩
  have A0 : 0 < r*C-S := by linarith
  have H2 : H ≤ 1.8765*r := by rw [hH]; nlinarith only [D1, r1]
  obtain ⟨e, he⟩ : ∃ e, e = -((r-z*(C+r*S))/(r*C-S)) := ⟨_, rfl⟩
  have hx : (r*C-S)*((r-z*(C+r*S))/(r*C-S))+(C+r*S)*z = r := by field_simp; ring
  have hx' : (r*C-S)*e = z*(C+r*S)-r := by rw [he]; linarith
  have p1 : P r C S e (-z) := he ▸ P_neg (face1 hr (by linarith) hU A0 hx (by linarith) (by linarith))
  have B2 : C+r*S ≤ 2 := by nlinarith only [hU, hr, sq_nonneg (r*C-S), sq_nonneg (C+r*S)]
  have B0 : 0 ≤ C+r*S := by nlinarith only [c1, r1, S1]
  have e0 : e < 0 := by
    have : (r*C-S)*e < 0 := by nlinarith only [hx', B2, B0, hz, H2, g1, r1, r2, z0]
    exact neg_of_mul_neg_right this A0.le
  have rS := mul_le_mul_of_nonneg_left S1 (by linarith : 0 ≤ r)
  -- the two sides at the other end
  have key1 : (r*C+S)*(e+(D+2*L)) + (C-r*S)*z ≤ r := by
    refine le_of_mul_le_mul_left ?_ A0
    have i : (r*C-S)*((r*C+S)*(e+(D+2*L)) + (C-r*S)*z) - (r*C-S)*r = (D+2*L)*(3-4*S^2) - 6*C + 2*r*z := by
      linear_combination (r*C+S)*hx' + ((D+2*L)*C^2 - 2*C)*hr + (3*(D+2*L) + 2*r*z)*hU
    have w1 : 2*r*z ≤ 9-3*D-3*C-r*S := by
      have := mul_le_mul_of_nonneg_left hz (by linarith : 0 ≤ 2*r)
      rw [hH] at this
      linarith [(by linear_combination (3-D-C)*hr : 2*r*((r*(3-D)-(r*C+S))/2) = 9-3*D-3*C-r*S)]
    have w2 : 9*(1-C) ≤ 4.824*S^2 := by nlinarith only [hU, c1, c2, r1, sq_nonneg S]
    have w3 : 0 ≤ (4*(D+2*L)-4.8)*S^2 := mul_nonneg (by linarith) (sq_nonneg S)
    have w4 : 6*L ≤ 0.29146 := by rw [hL]; linarith
    have w5 := mul_le_mul_of_nonneg_right r1.le (by linarith : 0 ≤ S)
    have w6 : S^2 ≤ S/2 := by nlinarith only [S1, s1]
    linarith only [i, w1, w2, w3, w4, w5, w6, S1]
  have key2 : S*(e+(D+2*L)) + C*z ≤ r/2 := by
    refine le_of_mul_le_mul_left ?_ A0
    have i : (r*C-S)*(S*(e+(D+2*L)) + C*z) - (r*C-S)*(r/2) = (D+2*L)*(S*(r*C-S)) - r*S/2 + r*z - 3/2*C := by
      linear_combination S*hx' + (-C/2)*hr + (r*z)*hU
    have w1 : r*z ≤ (9-3*D-3*C-r*S)/2 := by
      have := mul_le_mul_of_nonneg_left hz (by linarith : 0 ≤ r)
      rw [hH] at this
      linarith [(by linear_combination ((3-D-C)/2)*hr : r*((r*(3-D)-(r*C+S))/2) = (9-3*D-3*C-r*S)/2)]
    have T : ∀ a b : ℝ, (a = 1.2206520 ∧ b = 1.1235) ∨ (a = 5/4 ∧ b = 5/4) → a*(S*(r*C-S)) - r*S + 9/2 - 3/2*b - 3*C ≤ 0 := by
      obtain ⟨u, hu'⟩ : ∃ u, u = C-r/2 := ⟨_, rfl⟩
      obtain ⟨w, hw⟩ : ∃ w, w = 1/2-S := ⟨_, rfl⟩
      have ec : C = r/2+u := by linarith
      have es : S = 1/2-w := by linarith
      have q : r*u = w-u^2-w^2 := by rw [ec, es] at hU; linear_combination hU - hr/4
      have u0 : 0 ≤ u := by linarith
      have w0 : 0 ≤ w := by linarith
      have uw : u ≤ 0.578*w := by nlinarith only [q, u0, w0, r1, sq_nonneg u, sq_nonneg w]
      have lo : w-w^2-0.3341*w^2 ≤ r*u := by rw [q]; nlinarith only [uw, u0, w0]
      have ul : 0.57732*w - 0.7703*w^2 ≤ u := by
        have := mul_le_mul_of_nonneg_right r2.le u0
        linarith
      have e1 : S*(r*C-S) = 1/2 + (r*u)/2 - 3/2*w - w*(r*u) + w - w^2 := by rw [ec, es]; linear_combination (1/4-w/2)*hr
      have rS' : r*S = r/2 - r*w := by rw [es]; ring
      have k1 := mul_le_mul_of_nonneg_right r2.le w0
      have w8 : w ≤ 0.33 := by linarith
      have up : S*(r*C-S) ≤ 1/2 - 2.17*w^2 := by
        have a1 := mul_nonneg (sq_nonneg u) (by linarith : 0 ≤ 1/2-w)
        have a2 := mul_nonneg (sq_nonneg w) (by linarith : 0 ≤ 0.33-w)
        rw [e1, q]; linarith only [a1, a2]
      have k2 := mul_le_mul_of_nonneg_left w8 w0
      rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · linarith only [up, k1, k2, ul, r1, rS', ec, sq_nonneg w, w8, w0]
      · linarith only [up, k1, k2, ul, r1, rS', ec, sq_nonneg w, w8, w0]
    have T1 := mul_le_mul_of_nonneg_left (T _ _ (Or.inl ⟨rfl, rfl⟩)) (by linarith : 0 ≤ 5/4-D)
    have T2 := mul_le_mul_of_nonneg_left (T _ _ (Or.inr ⟨rfl, rfl⟩)) (by linarith : 0 ≤ D-1.1235)
    have T3 : (D+2*L)*(S*(r*C-S)) - r*S + 9/2 - 3/2*D - 3*C ≤ 0 := by rw [hL]; linarith only [T1, T2]
    linarith only [i, w1, T3]
  obtain ⟨h1, h2, h3⟩ := p1
  rw [abs_le] at h1 h2 h3
  have m1 : 0 ≤ S*(D+2*L) := by positivity
  have m2 : 0 ≤ (r*C+S)*(D+2*L) := mul_nonneg (by linarith) (by linarith)
  have m3 : 0 ≤ (r*C-S)*(D+2*L) := mul_nonneg A0.le (by linarith)
  have m4 : (r*C-S)*(D+2*L) ≤ r*2 := mul_le_mul (by nlinarith only [c2, r1, S1]) (by linarith) (by linarith) (by linarith)
  refine ⟨e, e+(D+2*L), ⟨abs_le.2 h1, abs_le.2 h2, abs_le.2 h3⟩, ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩, rfl, e0, ?_⟩
  have : 0 < (r*C-S)*(e+(D+2*L)) := by
    have k1 := mul_le_mul_of_nonneg_right h B0
    have k2 := mul_le_mul_of_nonneg_left l2 A0.le
    have k3 := mul_le_mul_of_nonneg_left c1 (by linarith : 0 ≤ r)
    linarith
  exact (mul_pos_iff_of_pos_left A0).1 this

/-- turns up to 0.17: the whole middle chord, for a piece well above the middle -/
theorem seg_small (hr : r^2 = 3) (r1 : 1.732 < r) (r2 : r < 1.7321) (hU : C^2+S^2 = 1) (C0 : 0 < C) (S0 : 0 ≤ S) (S1 : S ≤ 0.17)
    (hH : H = r*(3-D)) (D1 : 1.1235 ≤ D) (_D2 : D ≤ 5/4) (z0 : 0.17 ≤ z) (hz : z ≤ (H-(r*C+S))/2) (hm : m*(4*C^2-1) = S*(4*z*C-r)) :
    |m| ≤ 0.08 ∧ ∃ e1 e2, P r C S e1 (-z) ∧ P r C S e2 (-z) ∧ e1 ≤ m-D/2 ∧ m+D/2 ≤ e2 := by
  obtain ⟨b1, b2, b3, b4⟩ := small hU C0 S0 S1
  have rC' : 1.706 ≤ r*C := by nlinarith only [b4, r1]
  have rC : r - 0.8731*S^2 ≤ r*C := by nlinarith only [b2, b1, r1, r2, sq_nonneg S]
  have rC2 : r*C ≤ r := by nlinarith only [b1, r1]
  have A0 : 0 < r*C-S := by linarith
  have G0 : 0 < r*C+S := by linarith
  have H2 : H ≤ 1.8765*r := by rw [hH]; nlinarith only [D1, r1]
  have K : 2.88 ≤ 4*C^2-1 := by nlinarith only [b4]
  have G1 : r ≤ r*C+S := by linarith
  have z1 : z ≤ 0.76 := by linarith
  have mb : |m| ≤ 0.08 := by
    have w : |S*(4*z*C-r)| ≤ 0.17*1.35 := by
      rw [abs_mul, abs_of_nonneg S0]
      refine mul_le_mul S1 (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg _) (by norm_num)
      · nlinarith only [z0, b4, r2]
      · nlinarith only [z1, b1, r1, C0, z0]
    rw [← hm, abs_mul, abs_of_pos (by linarith : 0 < 4*C^2-1)] at w
    nlinarith only [w, K, abs_nonneg m]
  have hx : (r*C-S)*((r-z*(C+r*S))/(r*C-S))+(C+r*S)*z = r := by field_simp; ring
  have hy : (r*C+S)*((r-z*(C-r*S))/(r*C+S))-(C-r*S)*(-z) = r := by field_simp; ring
  have ch : (4*C^2-1)*(D/2) ≤ 3*C-r*z := by
    have w1 : r*z ≤ (9-3*D-3*C-r*S)/2 := by
      have := mul_le_mul_of_nonneg_left hz (by linarith : 0 ≤ r)
      rw [hH] at this
      linarith [(by linear_combination ((3-D-C)/2)*hr : r*((r*(3-D)-(r*C+S))/2) = (9-3*D-3*C-r*S)/2)]
    have w2 := mul_nonneg (sq_nonneg S) (by linarith : 0 ≤ D-1.1235)
    have w3 := mul_le_mul_of_nonneg_right r1.le S0
    linarith [(by linear_combination (4*D/2)*hU : (4*C^2-1)*(D/2) = (3-4*S^2)*(D/2))]
  refine ⟨mb, -((r-z*(C+r*S))/(r*C-S)), (r-z*(C-r*S))/(r*C+S), P_neg (face1 hr (by linarith) hU A0 hx (by linarith) (by linarith)),
    face2 hr (by linarith) hU G0 hy (by linarith) (by linarith), ?_, ?_⟩
  · rw [← sub_nonneg]
    refine nonneg_of_mul_nonneg_left (b := (4*C^2-1)) ?_ (by linarith)
    have e : (m-D/2- -((r-z*(C+r*S))/(r*C-S)))*(4*C^2-1) = m*(4*C^2-1) - (4*C^2-1)*(D/2) + (r-z*(C+r*S))*(r*C+S) := by
      have h := div_mul_cancel₀ (r-z*(C+r*S)) A0.ne'
      linear_combination (r*C+S)*h + ((r-z*(C+r*S))/(r*C-S))*(hU - C^2*hr)
    have i : S*(4*z*C-r) + (r-z*(C+r*S))*(r*C+S) = 3*C-r*z := by linear_combination (C-z*S*C)*hr - (r*z)*hU
    rw [e, hm]; linarith
  · rw [← sub_nonneg]
    refine nonneg_of_mul_nonneg_left (b := (4*C^2-1)) ?_ (by linarith)
    have e : ((r-z*(C-r*S))/(r*C+S)-(m+D/2))*(4*C^2-1) = (r-z*(C-r*S))*(r*C-S) - m*(4*C^2-1) - (4*C^2-1)*(D/2) := by
      have h := div_mul_cancel₀ (r-z*(C-r*S)) G0.ne'
      linear_combination (r*C-S)*h + ((r-z*(C-r*S))/(r*C+S))*(hU - C^2*hr)
    have i : (r-z*(C-r*S))*(r*C-S) - S*(4*z*C-r) = 3*C-r*z := by linear_combination (C+z*S*C)*hr - (r*z)*hU
    rw [e, hm]; linarith
end

/-! ## The key lemma -/

section
variable {r c s C S D H M o x y X Y q v L t z m κ : ℝ}

/-- `M` is at most the distance from the wall at which the second piece can stand behind a first piece turned by θ, cos θ = c, sin θ = s. -/
def Tip (r H M : ℝ) : Prop := ∀ c s : ℝ, c^2+s^2 = 1 → 0 ≤ s → r*s ≤ c → (M-c)*(r*c-s) ≤ r+(r*c+s)-(H-r/2-(r*c+s)/2)*(c+r*s)

/-- Up to 15√3/8 turning the first piece does not help. -/
theorem tip_ge (hr : r^2 = 3) (r1 : 1.732 < r) (r2 : r < 1.7321) (hH : H = r*(3-D)) (hD : 9/8 ≤ D) : Tip r H (1+D) := by
  intro c s hu hs hc
  obtain ⟨s1, c1, c2, c3, g1, g2, a1, c4⟩ := arc' hr r1 r2 hu hs hc
  have w1 : s^2/2 ≤ 1-c := by nlinarith only [hu, c2, c1, r1]
  have w2 := mul_le_mul_of_nonneg_left w1 (by linarith : 0 ≤ r)
  have w3 := mul_le_mul_of_nonneg_left c4 hs
  have w4 := mul_le_mul_of_nonneg_right r1.le (sq_nonneg s)
  have w5 := mul_nonneg hs (sub_nonneg.2 hD)
  have i : r+(r*c+s)-(r*(3-D)-r/2-(r*c+s)/2)*(c+r*s) - (1+D-c)*(r*c-s) = 4*(D*s) - 11/2*s + s*c - r*s^2 + 5/2*(r*(1-c)) := by
    linear_combination (3/2*r)*hu + (D*s - 5/2*s + s*c/2)*hr
  rw [hH]; linarith only [i, w2, w3, w4, w5, sq_nonneg s]

/-- first piece on the floor, second at the ceiling -/
theorem corner_pose (hr : r^2 = 3) (r1 : 1.732 < r) (r2 : r < 1.7321) (hu : c^2+s^2 = 1) (hc : r * |s| ≤ c) (hU : C^2+S^2 = 1) (C0 : 0 < C) (S0 : 0 ≤ S) (S1 : S ≤ 0.17)
    (hH : H = r*(3-D)) (h1 : 15*r/8 ≤ H) (h2 : H ≤ 13/4) (hm : m*(4*C^2-1) = S*(2*(H-(r*C+S))*C-r)) (M1 : M ≤ 1+D) (hM : Tip r H M) :
    W r c s C S (H-(r*c+|s|)/2-(r*C+S)/2) (M-c-m) ∧ W r c s C (-S) (H-(r*c+|s|)/2-(r*C+S)/2) (M-c+m) := by
  obtain ⟨o1, o2⟩ := off r1 r2 hU C0 S0 S1 h1 h2 hm
  have D1 : D ≤ 9/8 := by nlinarith only [hH, h1, r1]
  rcases abs_cases s with ⟨e, h⟩ | ⟨e, h⟩
  · rw [e] at hc ⊢
    refine ⟨?_, case1 hr r1 r2 hu h hc hU C0 S0 S1 h1 h2 o2 (hM c s hu h hc)⟩
    rcases le_total S s with k | k
    · exact case2 hr r1 r2 hu h hc hU C0 S0 S1 k h1 h2 o1 (by linarith) (hM c s hu h hc)
    · refine case5 hr r1 r2 hu h hc hU C0 S0 S1 k hH h1 h2 o1 M1 (hM C S hU S0 ?_)
      obtain ⟨b1, b2, b3, b4⟩ := small hU C0 S0 S1
      nlinarith only [r2, S1, S0, b4, r1]
  · rw [e] at hc ⊢
    have hu' : c^2+(-s)^2 = 1 := by rwa [neg_sq]
    have a := case4 hr r1 r2 hu' (by linarith) hc hU C0 S0 S1 hH h1 h2 o1 M1
    have b := case3 hr r1 r2 hu' (by linarith) hc hU C0 S0 S1 hH h1 h2 o2 M1
    rw [neg_neg] at a b
    exact ⟨a, b⟩

/-- what the segment and the reach of the first piece give together -/
theorem join {e1 e2 l : ℝ} (hx : P r c s x y) (hl : 1+D-l ≤ c+x) (p1 : P r C S e1 Y) (p2 : P r C S e2 Y) (h1 : e1 ≤ m-l) (h2 : m+l ≤ e2) :
    W r c s C S (y-Y) (1+D-c-m) ∧ W r c s C (-S) (y-Y) (1+D-c+m) :=
  ⟨⟨x, y, e1, Y, hx, p1, rfl, by linarith⟩, ⟨x, y, -e2, Y, hx, P_mirror p2, rfl, by linarith⟩⟩

/-- the same for all heights up to 13/4 -/
theorem corner_pose' (hr : r^2 = 3) (r1 : 1.732 < r) (r2 : r < 1.7321) (hu : c^2+s^2 = 1) (hc : r * |s| ≤ c) (hU : C^2+S^2 = 1) (C0 : 0 < C) (S0 : 0 ≤ S) (S1 : S ≤ 0.17)
    (hH : H = r*(3-D)) (D2 : D ≤ 5/4) (h2 : H ≤ 13/4) (hκ : κ*(4*C^2-1) = S) (M1 : M ≤ 1+D) (hM : Tip r H M) :
    W r c s C S (H-(r*c+|s|)/2-(r*C+S)/2) (M-c-κ*(2*(H-(r*C+S))*C-r)) ∧ W r c s C (-S) (H-(r*c+|s|)/2-(r*C+S)/2) (M-c+κ*(2*(H-(r*C+S))*C-r)) := by
  have om : ∀ H, κ*(2*(H-(r*C+S))*C-r)*(4*C^2-1) = S*(2*(H-(r*C+S))*C-r) := fun H => by rw [← hκ]; ring
  rcases le_total (15*r/8) H with h1 | h1
  · exact corner_pose hr r1 r2 hu hc hU C0 S0 S1 hH h1 h2 (om H) M1 hM
  -- between 7√3/4 and 15√3/8
  obtain ⟨u1, u2⟩ := corner_pose (H := 15*r/8) (D := 9/8) (M := 1+9/8) hr r1 r2 hu hc hU C0 S0 S1 (by ring) le_rfl (by linarith) (om _) le_rfl (tip_ge hr r1 r2 (by ring) le_rfl)
  obtain ⟨b1, b2, b3, b4⟩ := small hU C0 S0 S1
  have rC : r - 0.8731*S^2 ≤ r*C := by nlinarith only [b2, b1, r1, r2, sq_nonneg S]
  have rC2 : r*C ≤ r := by nlinarith only [b1, r1]
  obtain ⟨-, e1, e2, p1, p2, q1, q2⟩ := seg_small (H := 7*r/4) (D := 5/4) (z := (7*r/4-(r*C+S))/2) (m := κ*(2*(7*r/4-(r*C+S))*C-r)) hr r1 r2 hU C0 S0 S1 (by ring) (by norm_num) le_rfl
    (by linarith) le_rfl (by rw [om]; ring)
  have hu' : c^2+|s|^2 = 1 := by rwa [sq_abs]
  obtain ⟨-, c1, c2, -, g1, g2, -, -⟩ := arc' hr r1 r2 hu' (abs_nonneg s) hc
  obtain ⟨x, k1, k2⟩ := loss (H := 7*r/4) (D := 5/4) (L := 0) (y := (7*r/4-(r*c+|s|))/2) hr r1 r2 hu hc (by ring) (by norm_num) le_rfl (by norm_num)
    (by rw [abs_of_nonneg (by linarith)])
  obtain ⟨v1, v2⟩ := join (D := 5/4) (l := 5/4/2) k1 (by linarith) p1 p2 q1 q2
  have hD : r*D = 3*r-H := by linarith
  have HD : r*(H-7*r/4) = 3*(5/4-D) := by rw [hH]; linear_combination (5/4-D)*hr
  have ha : 7*r/4 ≤ H := by rw [hH]; nlinarith only [D2, r1]
  constructor
  · refine W_mono (W_between (v := 1+D-c-κ*(2*(H-(r*C+S))*C-r)) v1 u1 (by linarith) (by linarith) ?_ (Or.inl (by linarith))) (by linarith)
    refine le_of_eq ?_
    rw [hH]; linear_combination (0:ℝ)*hr
  · refine W_mono (W_between (v := 1+D-c+κ*(2*(H-(r*C+S))*C-r)) v2 u2 (by linarith) (by linarith) ?_ (Or.inl (by linarith))) (by linarith)
    refine le_of_eq ?_
    rw [hH]; linear_combination (0:ℝ)*hr

theorem crude (hr : r^2 = 3) (r1 : 1.732 < r) (r2 : r < 1.7321) (hu : c^2+s^2 = 1) (hU : C^2+S^2 = 1) (D1 : 1.1235 ≤ D) (D2 : D ≤ 5/4) (hq : |q| ≤ r*(1-D/2)+0.17) :
    W r c s C S q (1+D-r/2+0.08) := by
  refine W_disc hr (by linarith) hu hU ?_
  have q0 := abs_nonneg q
  have a : |q| ≤ 1.7321*(1-D/2)+0.17 := by nlinarith only [hq, r2, D2]
  have b : q^2 ≤ (1.7321*(1-D/2)+0.17)^2 := by rw [← sq_abs]; gcongr
  have e : (1+D-r/2+0.08)^2 ≤ (D+0.214)^2 := by
    refine pow_le_pow_left₀ (by linarith) (by linarith) 2
  nlinarith only [b, e, mul_nonneg (by linarith : 0 ≤ D-1.1235) (by linarith : 0 ≤ 5/4-D)]

/-- What is used of the second piece: `m` is the middle of its segment of length `D` at half height, seen from its centre, which lies `z` above that line. -/
def Near (r H D M C S z m : ℝ) : Prop := (∃ e1 e2, P r C S e1 (-z) ∧ P r C S e2 (-z) ∧ e1 ≤ m-D/2 ∧ m+D/2 ≤ e2 ∧ e1 < 0 ∧ 0 < e2) ∧
  ∀ c s y1 : ℝ, c^2+s^2 = 1 → r * |s| ≤ c → (r*c+|s|)/2 ≤ y1 → y1 ≤ H-(r*c+|s|)/2 → W r c s C S (H/2+z-y1) (M-c-m) ∧ W r c s C (-S) (H/2+z-y1) (M-c+m)

theorem near_pos (hr : r^2 = 3) (r1 : 1.732 < r) (r2 : r < 1.7321) (hU : C^2+S^2 = 1) (S0 : 0 ≤ S) (hC : r*S ≤ C)
    (hH : H = r*(3-D)) (D1 : 1.1235 ≤ D) (D2 : D ≤ 5/4) (h2 : H ≤ 13/4) (M1 : M ≤ 1+D) (hM : Tip r H M) (z0 : 0 ≤ z) (hz : z ≤ (H-(r*C+S))/2) : ∃ m, Near r H D M C S z m := by
  obtain ⟨t1, C1, C2, -, G1, G2, -, -⟩ := arc' hr r1 r2 hU S0 hC
  have C0 : 0 < C := by linarith
  have hh : ∀ c s : ℝ, c^2+s^2 = 1 → r * |s| ≤ c → r/2 ≤ c ∧ c ≤ 1 ∧ r ≤ r*c+|s| ∧ r*c+|s| ≤ 2 := by
    intro c s hu hc
    obtain ⟨-, c1, c2, -, g1, g2, -, -⟩ := arc' hr r1 r2 (by rwa [sq_abs] : c^2+|s|^2 = 1) (abs_nonneg s) hc
    exact ⟨c1, c2, g1, g2⟩
  have H1 : 1.75*r ≤ H := by rw [hH]; nlinarith only [D2, r1]
  have hH2 : H/2 = r*(1-D/2) + r/2 := by rw [hH]; ring
  rcases le_total S 0.17 with S1 | S1
  · rcases le_total z 0.17 with z1 | z1
    · -- near the middle line
      have hd : ∀ e : ℝ, e^2 = (D/2)^2 → P r C S e (-z) := fun e he => P_disc hr (by linarith) hU (by rw [he]; nlinarith only [D1, D2, z0, z1])
      refine ⟨0, ⟨-(D/2), D/2, hd _ (by ring), hd _ rfl, by linarith, by linarith, by linarith, by linarith⟩, fun c s y1 hu hc y2 y3 => ?_⟩
      obtain ⟨c1, c2, g1, g2⟩ := hh c s hu hc
      have hq : |H/2+z-y1| ≤ r*(1-D/2)+0.17 := abs_le.2 ⟨by linarith, by linarith⟩
      exact ⟨W_mono (crude hr r1 r2 hu hU D1 D2 hq) (by linarith), W_mono (crude hr r1 r2 hu (by rwa [neg_sq]) D1 D2 hq) (by linarith)⟩
    · have K : 0 < 4*C^2-1 := by nlinarith only [C1, r1]
      obtain ⟨κ, hκ⟩ : ∃ κ, κ*(4*C^2-1) = S := ⟨S/(4*C^2-1), div_mul_cancel₀ _ K.ne'⟩
      have sg := fun z a b => seg_small (z := z) (m := κ*(4*z*C-r)) hr r1 r2 hU C0 S0 S1 hH D1 D2 a b (by rw [← hκ]; ring)
      obtain ⟨m1, e1, e2, p1, p2, q1, q2⟩ := sg z z1 hz
      obtain ⟨m2, -⟩ := sg 0.17 le_rfl (z1.trans hz)
      rw [abs_le] at m1 m2
      refine ⟨κ*(4*z*C-r), ⟨e1, e2, p1, p2, q1, q2, by linarith, by linarith⟩, fun c s y1 hu hc y2 y3 => ?_⟩
      obtain ⟨c1, c2, g1, g2⟩ := hh c s hu hc
      have hU' : C^2+(-S)^2 = 1 := by rwa [neg_sq]
      obtain ⟨w1, w2⟩ := corner_pose' hr r1 r2 hu hc hU C0 S0 S1 hH D2 h2 hκ M1 hM
      have hq1 : |H/2+0.17-(r*c+|s|)/2| ≤ r*(1-D/2)+0.17 := abs_le.2 ⟨by linarith, by linarith⟩
      have hq2 : |z-H/2+(r*c+|s|)/2| ≤ r*(1-D/2)+0.17 := abs_le.2 ⟨by linarith, by linarith⟩
      constructor
      · -- first piece on the floor
        have a : W r c s C S (H/2+z-(r*c+|s|)/2) (M-c-κ*(4*z*C-r)) := by
          refine W_between (W_mono (v' := M-c-κ*(4*0.17*C-r)) (crude hr r1 r2 hu hU D1 D2 hq1) (by linarith)) w1 (by linarith) (by linarith) (le_of_eq (by ring)) ?_
          rcases hz.lt_or_eq with h | h
          · left; linarith
          · rcases z1.lt_or_eq with h' | h'
            · left; linarith
            · right; rw [← h']
        exact W_between (W_mono (v' := M-c-κ*(4*z*C-r)) (crude hr r1 r2 hu hU D1 D2 hq2) (by linarith)) a (by linarith) (by linarith) (le_of_eq (by ring)) (Or.inr le_rfl)
      · have a : W r c s C (-S) (H/2+z-(r*c+|s|)/2) (M-c+κ*(4*z*C-r)) := by
          refine W_between (W_mono (v' := M-c+κ*(4*0.17*C-r)) (crude hr r1 r2 hu hU' D1 D2 hq1) (by linarith)) w2 (by linarith) (by linarith) (le_of_eq (by ring)) ?_
          rcases hz.lt_or_eq with h | h
          · left; linarith
          · rcases z1.lt_or_eq with h' | h'
            · left; linarith
            · right; rw [← h']
        exact W_between (W_mono (v' := M-c+κ*(4*z*C-r)) (crude hr r1 r2 hu hU' D1 D2 hq2) (by linarith)) a (by linarith) (by linarith) (le_of_eq (by ring)) (Or.inr le_rfl)
  · -- turned by more
    obtain ⟨L, hL⟩ : ∃ L, L = 0.384*(5/4-D) := ⟨_, rfl⟩
    have L0 : 0 ≤ L := by rw [hL]; linarith
    obtain ⟨e1, e2, p1, p2, h, n1, n2⟩ := seg_big hr r1 r2 hU S1 hC hH D1 D2 hL z0 hz
    refine ⟨e1+(D/2+L), ⟨e1, e2, p1, p2, by linarith, by linarith, n1, n2⟩, fun c s y1 hu hc y2 y3 => ?_⟩
    obtain ⟨x, k1, k2⟩ := loss (y := H/2-y1) hr r1 r2 hu hc hH D1 D2 hL (abs_le.2 ⟨by linarith, by linarith⟩)
    obtain ⟨w1, w2⟩ := join (D := D) (l := D/2+L) (m := e1+(D/2+L)) k1 (by linarith) p1 p2 (by linarith) (by linarith)
    rw [show H/2-y1- -z = H/2+z-y1 by ring] at w1 w2
    exact ⟨W_mono w1 (by linarith), W_mono w2 (by linarith)⟩

/-- **The key lemma.** -/
theorem near (hr : r^2 = 3) (r1 : 1.732 < r) (r2 : r < 1.7321) (hU : C^2+S^2 = 1) (hC : r * |S| ≤ C)
    (hH : H = r*(3-D)) (D1 : 1.1235 ≤ D) (D2 : D ≤ 5/4) (h2 : H ≤ 13/4) (M1 : M ≤ 1+D) (hM : Tip r H M) (hz : |z| ≤ (H-(r*C+|S|))/2) : ∃ m, Near r H D M C S z m := by
  have swap : ∀ {S z m}, Near r H D M C S z m → Near r H D M C (-S) z (-m) := by
    rintro S z m ⟨⟨e1, e2, a1, a2, a3, a4, a5, a6⟩, h⟩
    refine ⟨⟨-e2, -e1, P_mirror a2, P_mirror a1, by linarith, by linarith, by linarith, by linarith⟩, fun c s y1 h1 h2 h3 h4 => ?_⟩
    obtain ⟨u, v⟩ := h c s y1 h1 h2 h3 h4
    rw [neg_neg, sub_neg_eq_add, ← sub_eq_add_neg]; exact ⟨v, u⟩
  have turn : ∀ {S z m}, Near r H D M C S z m → Near r H D M C (-S) (-z) m := by
    rintro S z m ⟨⟨e1, e2, a1, a2, a3, a4, a5, a6⟩, h⟩
    refine ⟨⟨e1, e2, P_flip a1, P_flip a2, a3, a4, a5, a6⟩, fun c s y1 h1 h2 h3 h4 => ?_⟩
    obtain ⟨u, v⟩ := h c (-s) (H-y1) (by rwa [neg_sq]) (by rwa [abs_neg]) (by rw [abs_neg]; linarith) (by rw [abs_neg]; linarith)
    have u' := W_flip u
    have v' := W_flip v
    rw [neg_neg, show -(H/2+z-(H-y1)) = H/2+ -z-y1 by ring] at u' v'
    exact ⟨u', v'⟩
  have hU' : C^2+|S|^2 = 1 := by rwa [sq_abs]
  obtain ⟨m, hm⟩ := near_pos hr r1 r2 hU' (abs_nonneg S) hC hH D1 D2 h2 M1 hM (abs_nonneg z) hz
  rcases abs_cases S with ⟨e, _⟩ | ⟨e, _⟩ <;> rcases abs_cases z with ⟨e', _⟩ | ⟨e', _⟩ <;> rw [e, e'] at hm
  · exact ⟨m, hm⟩
  · have := turn (swap hm); rw [neg_neg, neg_neg] at this; exact ⟨-m, this⟩
  · have := swap hm; rw [neg_neg] at this; exact ⟨-m, this⟩
  · have := turn hm; rw [neg_neg, neg_neg] at this; exact ⟨m, this⟩
end
end Rows.Tips
