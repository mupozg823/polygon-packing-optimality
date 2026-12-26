import Rows
/-!
# Regular hexagons in a rectangle, for every number of them

There are two zigzags. In low rectangles the hexagons lie flat, in higher ones they stand on a corner.
In the inequalities `C` and `s` are the cosine and the sine of the turn from the upright position, `r` is `√3`.
-/
open Real Packing Set
namespace Rows.Hexagon

/-! ## The inequalities -/

section
variable {r C s d k A B u v : ℝ}

/-- Up to 30°: how far sine and cosine are from 1/2 and √3/2. -/
theorem arc (hr : r^2 = 3) (r1 : 1.732 < r) (r2 : r < 1.7321) (hu : C^2+s^2 = 1) (hs : 0 ≤ s) (hC : r*s ≤ C) :
    s ≤ 1/2 ∧ r/2 ≤ C ∧ C ≤ 1 ∧ r*(C-r/2) ≤ 1/2-s := by
  have C0 : 0 ≤ C := le_trans (mul_nonneg (by linarith : (0:ℝ) ≤ r) hs) hC
  have s1 : s ≤ 1/2 := by
    have h := mul_self_le_mul_self (mul_nonneg (by linarith : (0:ℝ) ≤ r) hs) hC
    have e : r*s*(r*s) = 3*s^2 := by linear_combination s^2*hr
    nlinarith
  have C1 : r/2 ≤ C := by nlinarith
  exact ⟨s1, C1, by nlinarith, by nlinarith [sq_nonneg (C-r/2), sq_nonneg (1/2-s)]⟩

theorem flat1 (hr : r^2 = 3) (r1 : 1.732 < r) (r2 : r < 1.7321) (hu : C^2+s^2 = 1) (hs : 0 ≤ s) (hC : r*s ≤ C)
    (d1 : 5/4 ≤ d) (hA : A ≤ d+2-2*C) (hB : B ≤ r*(3-d) - r*C - s) : s*A + C*B < r := by
  obtain ⟨s1, C1, C2, -⟩ := arc hr r1 r2 hu hs hC
  have a1 := mul_le_mul_of_nonneg_left hA hs
  have a2 := mul_le_mul_of_nonneg_left hB (by linarith : 0 ≤ C)
  have a3 := mul_nonneg (sub_nonneg.2 d1) (by nlinarith : 0 ≤ r*C-s)
  have a4 : C*(7/4-C) ≤ 49/64 := by nlinarith [sq_nonneg (C-7/8)]
  have a5 : r*(C*(7/4-C)) ≤ r*(49/64) := mul_le_mul_of_nonneg_left a4 (by linarith)
  have a6 : s*(13/4-3*C) ≤ s*0.652 := mul_le_mul_of_nonneg_left (by linarith) hs
  have e : s*(d+2-2*C) + C*(r*(3-d)-r*C-s) = r*(C*(7/4-C)) + s*(13/4-3*C) - (d-5/4)*(r*C-s) := by ring
  linarith

theorem flat2 (hr : r^2 = 3) (r1 : 1.732 < r) (r2 : r < 1.7321) (hu : C^2+s^2 = 1) (hs : 0 ≤ s) (hC : r*s ≤ C)
    (d2 : d ≤ 2*r-2) (hA : A < d+2-2*C) (hB : B ≤ r*(3-d) - r*C - s) : (r*C+s)*A + (C-r*s)*B < 2*r := by
  obtain ⟨s1, C1, C2, v⟩ := arc hr r1 r2 hu hs hC
  have a1 := mul_lt_mul_of_pos_left hA (by nlinarith : 0 < r*C+s)
  have a2 := mul_le_mul_of_nonneg_left hB (by linarith : 0 ≤ C-r*s)
  have a3 := mul_nonneg hs (by linarith : 0 ≤ 2*r-2-d)
  have key : r*(1-C)*(4*C-1) ≤ s*(15-8*r) := by
    have h : r*s*(4*C-1) ≤ (15-8*r)*(1+C) := by
      have uv := mul_nonneg (by linarith : 0 ≤ r) (mul_nonneg (by linarith : 0 ≤ 1/2-s) (by linarith : 0 ≤ C-r/2))
      have p1 := mul_nonneg (by linarith : 0 ≤ 4-r) (by linarith : 0 ≤ 1/2-s)
      have p2 := mul_nonneg (by linarith : 0 ≤ 15-8*r) (by linarith : 0 ≤ C-r/2)
      have e : (15-8*r)*(1+C) - r*s*(4*C-1) = 2*((1/2-s) - r*(C-r/2)) + (4-r)*(1/2-s) + 4*(r*((1/2-s)*(C-r/2))) + (15-8*r)*(C-r/2) := by
        linear_combination (-(4+2*s))*hr
      linarith
    have h2 : (1-C)*(1+C) = s*s := by linarith
    have h3 : r*(1-C)*(4*C-1)*(1+C) ≤ s*(15-8*r)*(1+C) := by
      calc r*(1-C)*(4*C-1)*(1+C) = s*(r*s*(4*C-1)) := by linear_combination r*(4*C-1)*h2
        _ ≤ s*((15-8*r)*(1+C)) := mul_le_mul_of_nonneg_left h hs
        _ = _ := by ring
    exact le_of_mul_le_mul_right h3 (by linarith)
  have e : (r*C+s)*(d+2-2*C) + (C-r*s)*(r*(3-d)-r*C-s) = 2*r + r*(1-C)*(4*C-1) - s*(15-8*r) - 4*(s*(2*r-2-d)) := by
    linear_combination (-(s*(3-d-C)))*hr + r*hu
  linarith

theorem flat3 (hr : r^2 = 3) (r1 : 1.732 < r) (r2 : r < 1.7321) (hu : C^2+s^2 = 1) (hs : 0 ≤ s) (hC : r*s ≤ C)
    (d1 : 5/4 ≤ d) (hA : A < d+2-2*C) (hB : B ≤ r*(3-d) - r*C - s) : (r*C-s)*A + (C+r*s)*B < 2*r := by
  obtain ⟨s1, C1, C2, -⟩ := arc hr r1 r2 hu hs hC
  have a1 := mul_lt_mul_of_pos_left hA (by nlinarith : 0 < r*C-s)
  have a2 := mul_le_mul_of_nonneg_left hB (by nlinarith : 0 ≤ C+r*s)
  have a3 := mul_nonneg hs (sub_nonneg.2 d1)
  have a4 : 0 ≤ (1-C)*(r*(3-2*C)-2*s) := mul_nonneg (by linarith) (by nlinarith)
  have e : (r*C-s)*(d+2-2*C) + (C+r*s)*(r*(3-d)-r*C-s) = 2*r - (1-C)*(r*(3-2*C)-2*s) - 4*(s*(d-5/4)) := by
    linear_combination (s*(3-d-C))*hr - r*hu
  linarith

/-! Pointed hexagons. The segment is moved by `m = k*(s*(C-r*s)*(1+s))`, with `d = r*(k+1)/2`. -/

theorem shift (hr : r^2 = 3) (r1 : 1.732 < r) (r2 : r < 1.7321) (hu : C^2+s^2 = 1) (hs : 0 ≤ s) (hC : r*s ≤ C) :
    0 ≤ C-r*s ∧ C-r*s ≤ 1 ∧ (C-r*s)*(1+s) ≤ 1 ∧ (C-r*s)^2*(1+s) ≤ 1-2*s ∧ r*(C-r*s) ≤ 4*(1/2-s) := by
  obtain ⟨s1, C1, C2, v⟩ := arc hr r1 r2 hu hs hC
  have y0 : 0 ≤ C-r*s := by linarith
  have y1 : C-r*s ≤ 1-r*s := by linarith
  have rs : 0 ≤ r*s := mul_nonneg (by linarith) hs
  have y4 : r*(C-r*s) ≤ 4*(1/2-s) := by
    have e : r*(C-r*s) = r*(C-r/2) + 3*(1/2-s) := by linear_combination (1/2-s)*hr
    linarith
  refine ⟨y0, by linarith, ?_, ?_, y4⟩
  · have p := mul_le_mul_of_nonneg_right y1 (by linarith : 0 ≤ 1+s)
    have q := mul_nonneg hs (by linarith : 0 ≤ r-1)
    have q' := mul_nonneg rs hs
    linarith
  · rcases le_total s (1/4) with h | h
    · have p : (C-r*s)^2 ≤ (1-r*s)^2 := by gcongr
      have q := mul_le_mul_of_nonneg_right p (by linarith : 0 ≤ 1+s)
      have e : (1-r*s)^2*(1+s) = 1-2*s - s*((2*r-3) + (2*r-3)*s - 3*s^2) := by linear_combination s^2*(1+s)*hr
      have : 0 ≤ s*((2*r-3) + (2*r-3)*s - 3*s^2) := mul_nonneg hs (by nlinarith)
      linarith
    · have p : (r*(C-r*s))^2 ≤ (4*(1/2-s))^2 := by gcongr
      rw [mul_pow, hr] at p
      have q : (C-r*s)^2 ≤ 16/3*(1/2-s)^2 := by linarith
      have q' := mul_le_mul_of_nonneg_right q (by linarith : 0 ≤ 1+s)
      have z : (1/2-s)*(1+s) ≤ 1/4*(3/2) := mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
      have z' := mul_le_mul_of_nonneg_left z (by linarith : 0 ≤ 1/2-s)
      have e : 16/3*(1/2-s)^2*(1+s) = 16/3*((1/2-s)*((1/2-s)*(1+s))) := by ring
      linarith

/-- right-hand face -/
theorem high1 (hr : r^2 = 3) (r1 : 1.732 < r) (r2 : r < 1.7321) (hu : C^2+s^2 = 1) (hs : 0 ≤ s) (hC : r*s ≤ C)
    (k1 : 7-4*r < k) (hA : A < r*(k+1)/2 + 2*(k*(s*(C-r*s)*(1+s)))) (hB : B ≤ 4-(k+1)/2-2*C) : (C-r*s)*A + (s+r*C)*B < 2*r := by
  obtain ⟨s1, C1, C2, v⟩ := arc hr r1 r2 hu hs hC
  obtain ⟨y0, y1, y2, y3, y4⟩ := shift hr r1 r2 hu hs hC
  have a2 := mul_le_mul_of_nonneg_left hB (by nlinarith : 0 ≤ s+r*C)
  have e : (C-r*s)*(r*(k+1)/2 + 2*(k*(s*(C-r*s)*(1+s)))) + (s+r*C)*(4-(k+1)/2-2*C) =
      2*r - 2*(r*(1-C)^2 + s*(k*(1-(C-r*s)^2*(1+s)) - (1-C))) := by linear_combination (-(s*(k+1)/2))*hr
  have k2 : 2*(7-4*r)*s ≤ k*(1-(C-r*s)^2*(1+s)) := by
    have := mul_le_mul_of_nonneg_left (by linarith : 2*s ≤ 1-(C-r*s)^2*(1+s)) (by linarith : 0 ≤ k)
    have := mul_le_mul_of_nonneg_right k1.le hs
    linarith
  have k3 : 0 ≤ r*(1-C)^2 + s*(2*(7-4*r)*s - (1-C)) := by
    have h2 : (1-C)*(1+C) = s*s := by linarith
    have w : 0 ≤ 2*(7-4*r)*(1+C) - s + r*(1-C) := by
      have := mul_nonneg (by linarith : 0 ≤ 7-4*r) (by linarith : 0 ≤ C-r/2)
      have e : 2*(7-4*r)*(1+C) - s + r*(1-C) = 2*((7-4*r)*(C-r/2)) + (1/2-s - r*(C-r/2)) := by linear_combination (-(9/2))*hr
      linarith
    have : (r*(1-C)^2 + s*(2*(7-4*r)*s - (1-C))) = (1-C)*(2*(7-4*r)*(1+C) - s + r*(1-C)) := by linear_combination (-(2*(7-4*r)))*h2
    rw [this]; exact mul_nonneg (by linarith) w
  have k4 := mul_le_mul_of_nonneg_left k2 hs
  rcases y0.lt_or_eq with h | h
  · have a1 := mul_lt_mul_of_pos_left hA h
    linarith
  · rw [← h]
    have s2 : 1/2 ≤ s := le_of_mul_le_mul_left (by linarith : r*(1/2) ≤ r*s) (by linarith)
    have s3 : s = 1/2 := le_antisymm s1 s2
    have C3 : C = r/2 := by rw [s3] at h; linarith
    have c : s+r*C = 2 := by rw [s3, C3]; linear_combination hr/2
    rw [c]; linarith

/-- left-hand face -/
theorem high2 (hr : r^2 = 3) (r1 : 1.732 < r) (r2 : r < 1.7321) (hu : C^2+s^2 = 1) (hs : 0 ≤ s) (hC : r*s ≤ C)
    (k1 : 7-4*r < k) (k2 : k ≤ 3*r-5) (hA : A < r*(k+1)/2 - 2*(k*(s*(C-r*s)*(1+s)))) (hB : B ≤ 4-(k+1)/2-2*C) : (C+r*s)*A + (r*C-s)*B < 2*r := by
  obtain ⟨s1, C1, C2, v⟩ := arc hr r1 r2 hu hs hC
  have a1 := mul_lt_mul_of_pos_left hA (by nlinarith : 0 < C+r*s)
  have a2 := mul_le_mul_of_nonneg_left hB (by nlinarith : 0 ≤ r*C-s)
  have e : (C+r*s)*(r*(k+1)/2 - 2*(k*(s*(C-r*s)*(1+s)))) + (r*C-s)*(4-(k+1)/2-2*C) =
      2*r - 2*(r*(1-C)^2 + s*(1-C) - k*(s^2*(4*s^2+4*s-1))) := by
    linear_combination (s*(k+1)/2 + 2*k*s^3*(1+s))*hr - 2*k*s*(1+s)*hu
  have h2 : (1-C)*(1+C) = s*s := by linarith
  have w : k*(4*s^2+4*s-1)*(1+C) ≤ r*(1-C)+s := by
    rcases le_total s (1/4) with h | h
    · have q1 : 4*s^2+4*s-1 ≤ s := by nlinarith [mul_nonneg hs (by linarith : 0 ≤ 1/4-s)]
      have q2 := mul_le_mul_of_nonneg_left q1 (mul_nonneg (by linarith) (by linarith) : 0 ≤ k*(1+C))
      have q3 : k*(1+C) ≤ 0.2*2 := mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
      have q4 := mul_le_mul_of_nonneg_right q3 hs
      have q5 := mul_nonneg (by linarith : 0 ≤ r) (by linarith : 0 ≤ 1-C)
      linarith
    · have q0 : 0 ≤ (4*s^2+4*s-1)*(1+C) := mul_nonneg (by nlinarith) (by linarith)
      have q1 := mul_le_mul_of_nonneg_right k2 q0
      have q2 : (3*r-5)*((4*s^2+4*s-1)*(1+C)) ≤ r*(1-C)+s := by
        have u0 : 0 ≤ 1/2-s := by linarith
        have p1 : (1/2-s)*7 ≤ (1/2-s)*(4*s+6) := mul_le_mul_of_nonneg_left (by linarith) u0
        have p2 : 4*s^2+4*s-1 ≤ 2 - 7*(1/2-s) := by linarith [(by ring : (1/2-s)*(4*s+6) = 2 - (4*s^2+4*s-1))]
        have p3 := mul_le_mul_of_nonneg_left p2 (mul_nonneg (by linarith : 0 ≤ 3*r-5) (by linarith : 0 ≤ 1+C))
        have p4 : 0 ≤ (3*r-5)*((1/2-s)*(C-r/2)) := mul_nonneg (by linarith) (mul_nonneg u0 (by linarith))
        have p5 : 0 ≤ (1/2-s)*(7/2*(r-1)-2.2466) := mul_nonneg u0 (by linarith)
        have p6 : (3*r-5)*(C-r/2) ≤ 0.1963*(C-r/2) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        have p7 : C-r/2 ≤ 0.578*(1/2-s) := by linarith [mul_le_mul_of_nonneg_right r1.le (by linarith : 0 ≤ C-r/2)]
        have e2 : (3*r-5)*(1+C)*(2-7*(1/2-s)) = (r-1) - 7/2*(r-1)*(1/2-s) + 2*((3*r-5)*(C-r/2)) - 7*((3*r-5)*((1/2-s)*(C-r/2))) := by
          linear_combination (3-21/2*(1/2-s))*hr
        have e3 : r*(1-C)+s = (r-1) - r*(C-r/2) - (1/2-s) := by linear_combination (-(1/2))*hr
        linarith
      linarith
  have w2 : k*(s^2*(4*s^2+4*s-1)) ≤ r*(1-C)^2+s*(1-C) := by
    have := mul_le_mul_of_nonneg_left w (by linarith : 0 ≤ 1-C)
    have e4 : (1-C)*(k*(4*s^2+4*s-1)*(1+C)) = k*(s^2*(4*s^2+4*s-1)) := by linear_combination k*(4*s^2+4*s-1)*h2
    linarith
  linarith

/-- the steep face -/
theorem high3 (hr : r^2 = 3) (r1 : 1.732 < r) (r2 : r < 1.7321) (hu : C^2+s^2 = 1) (hs : 0 ≤ s) (hC : r*s ≤ C)
    (k1 : 7-4*r < k) (k2 : k ≤ 3*r-5) (hA : A < r*(k+1)/2 + 2*(k*(s*(C-r*s)*(1+s)))) (hB : B ≤ 4-(k+1)/2-2*C) : C*A + s*B < r := by
  obtain ⟨s1, C1, C2, v⟩ := arc hr r1 r2 hu hs hC
  obtain ⟨y0, y1, y2, y3, y4⟩ := shift hr r1 r2 hu hs hC
  have a1 := mul_lt_mul_of_pos_left hA (by linarith : 0 < C)
  have a2 := mul_le_mul_of_nonneg_left hB hs
  have u0 : 0 ≤ 1/2-s := by linarith
  have m1 : s*(C-r*s)*(1+s) ≤ 1.7322*(1/2-s) := by
    have : s*(1+s) ≤ 1/2*(3/2) := mul_le_mul s1 (by linarith) (by linarith) (by norm_num)
    have t := mul_le_mul_of_nonneg_right this y0
    have t' := mul_le_mul_of_nonneg_right r1.le y0
    linarith
  have m0 : 0 ≤ s*(C-r*s)*(1+s) := mul_nonneg (mul_nonneg hs y0) (by linarith)
  have m2 : C*(k*(s*(C-r*s)*(1+s))) ≤ 0.1963*(1.7322*(1/2-s)) := by
    have t1 : k*(s*(C-r*s)*(1+s)) ≤ 0.1963*(1.7322*(1/2-s)) := mul_le_mul (by linarith) m1 m0 (by norm_num)
    have t0 : 0 ≤ k*(s*(C-r*s)*(1+s)) := mul_nonneg (by linarith) m0
    have := mul_le_mul_of_nonneg_right C2 t0
    linarith
  have k3 := mul_nonneg (sub_nonneg.2 k2) (by nlinarith : 0 ≤ r*C-s)
  have p7 : C-r/2 ≤ 0.578*(1/2-s) := by linarith [mul_le_mul_of_nonneg_right r1.le (by linarith : 0 ≤ C-r/2)]
  have uv : (1/2-s)*(C-r/2) ≤ (1/2-s)*0.135 := mul_le_mul_of_nonneg_left (by linarith) u0
  have e : C*(r*(k+1)/2) + s*(4-(k+1)/2-2*C) = r - (3*r-5-k)*(r*C-s)/2 + (7/2-2*r)*(C-r/2) - (6-5/2*r)*(1/2-s) + 2*((1/2-s)*(C-r/2)) := by
    linear_combination (3/2*C-1)*hr
  have p8 : (7/2-2*r)*(C-r/2) ≤ 0.036*(C-r/2) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have p9 : 1.669*(1/2-s) ≤ (6-5/2*r)*(1/2-s) := mul_le_mul_of_nonneg_right (by linarith) u0
  linarith

/-- the ends -/
theorem high4 (hr : r^2 = 3) (r1 : 1.732 < r) (r2 : r < 1.7321) (hu : C^2+s^2 = 1) (hs : 0 ≤ s) (hC : r*s ≤ C)
    (_k1 : 0 ≤ k) (k2 : k ≤ 3*r-5) : r + 2*(k*(s*(C-r*s)*(1+s))) ≤ r*C+s := by
  obtain ⟨s1, C1, C2, v⟩ := arc hr r1 r2 hu hs hC
  obtain ⟨y0, y1, y2, y3, y4⟩ := shift hr r1 r2 hu hs hC
  have m0 : 0 ≤ (C-r*s)*(1+s) := mul_nonneg y0 (by linarith)
  have t1 : k*((C-r*s)*(1+s)) ≤ 0.2*1 := mul_le_mul (by linarith) y2 m0 (by norm_num)
  have t2 := mul_le_mul_of_nonneg_left t1 hs
  have h2 : 1-C ≤ s/3 := by
    have a := mul_le_mul_of_nonneg_left (by linarith : 1.8 ≤ 1+C) (by linarith : 0 ≤ 1-C)
    have b := mul_le_mul_of_nonneg_left s1 hs
    linarith [(by linarith : (1-C)*(1+C) = s*s)]
  have h3 := mul_le_mul_of_nonneg_right r2.le (by linarith : 0 ≤ 1-C)
  linarith
end
/-! ## Hexagons in coordinates -/

/-- The hexagon about 0 whose sides have the normals (c,s) and its turns by 60° both ways. -/
def Q (c s a b : ℝ) : Prop := |c*a+s*b| ≤ √3/2 ∧ |(c-√3*s)*a+(s+√3*c)*b| ≤ √3 ∧ |(c+√3*s)*a+(s-√3*c)*b| ≤ √3
/-- The same without its boundary. -/
def Qo (c s a b : ℝ) : Prop := |c*a+s*b| < √3/2 ∧ |(c-√3*s)*a+(s+√3*c)*b| < √3 ∧ |(c+√3*s)*a+(s-√3*c)*b| < √3

theorem three : √3^2 = 3 ∧ 1.732 < √3 ∧ √3 < 1.7321 :=
  ⟨sq_sqrt (by norm_num), by rw [lt_sqrt (by norm_num)]; norm_num, by rw [sqrt_lt' (by norm_num)]; norm_num⟩

theorem Q_neg (c s a b : ℝ) : Q (-c) (-s) a b ↔ Q c s a b := by
  have e1 : -c*a+ -s*b = -(c*a+s*b) := by ring
  have e2 : (-c-√3*(-s))*a+(-s+√3*(-c))*b = -((c-√3*s)*a+(s+√3*c)*b) := by ring
  have e3 : (-c+√3*(-s))*a+(-s-√3*(-c))*b = -((c+√3*s)*a+(s-√3*c)*b) := by ring
  rw [Q, Q, e1, e2, e3, abs_neg, abs_neg, abs_neg]

theorem Q_turn (c s a b : ℝ) : Q ((c-√3*s)/2) ((s+√3*c)/2) a b ↔ Q c s a b := by
  have hr := three.1
  have e1 : (c-√3*s)/2*a+(s+√3*c)/2*b = ((c-√3*s)*a+(s+√3*c)*b)/2 := by ring
  have e2 : ((c-√3*s)/2-√3*((s+√3*c)/2))*a+((s+√3*c)/2+√3*((c-√3*s)/2))*b = -((c+√3*s)*a+(s-√3*c)*b) := by linear_combination (-(c*a)/2-s*b/2)*hr
  have e3 : ((c-√3*s)/2+√3*((s+√3*c)/2))*a+((s+√3*c)/2-√3*((c-√3*s)/2))*b = 2*(c*a+s*b) := by linear_combination (c*a/2+s*b/2)*hr
  rw [Q, Q, e1, e2, e3, abs_neg, abs_div, abs_mul, abs_two]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨by linarith, by linarith, h2⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨by linarith, h3, by linarith⟩

/-- One of the six normals is within 30° of the horizontal. -/
theorem sector {c s : ℝ} (hu : c^2+s^2 = 1) : ∃ c' s' : ℝ, c'^2+s'^2 = 1 ∧ √3 * |s'| ≤ c' ∧ ∀ a b, Q c' s' a b ↔ Q c s a b := by
  obtain ⟨hr, r1, r2⟩ := three
  have up : ∀ c s : ℝ, c^2+s^2 = 1 → 0 ≤ s → ∃ c' s' : ℝ, c'^2+s'^2 = 1 ∧ √3 * |s'| ≤ c' ∧ ∀ a b, Q c' s' a b ↔ Q c s a b := by
    intro c s hu hs
    have rs : 0 ≤ √3*s := mul_nonneg (by linarith) hs
    rcases le_total (√3*s) c with h | h
    · exact ⟨c, s, hu, by rwa [abs_of_nonneg hs], fun _ _ => Iff.rfl⟩
    rcases le_total (√3*s) (-c) with h' | h'
    · exact ⟨-c, -s, by linarith, by rwa [abs_neg, abs_of_nonneg hs], fun _ _ => Q_neg _ _ _ _⟩
    rcases le_total 0 c with h0 | h0
    · -- turn by -60°, that is by 120° and a change of sign
      refine ⟨(c+√3*s)/2, (s-√3*c)/2, by linear_combination (c^2/4+s^2/4)*hr + hu, ?_, fun a b => ?_⟩
      · rcases abs_cases ((s-√3*c)/2) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> nlinarith
      · rw [← Q_turn c s, ← Q_turn ((c-√3*s)/2), ← Q_neg]
        rw [show -((c+√3*s)/2) = ((c-√3*s)/2-√3*((s+√3*c)/2))/2 by linear_combination (c/4)*hr, show -((s-√3*c)/2) = ((s+√3*c)/2+√3*((c-√3*s)/2))/2 by linear_combination (s/4)*hr]
    · refine ⟨-((c-√3*s)/2), -((s+√3*c)/2), by linear_combination (c^2/4+s^2/4)*hr + hu, ?_, fun a b => by rw [Q_neg, Q_turn]⟩
      rw [abs_neg]
      rcases abs_cases ((s+√3*c)/2) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> nlinarith
  rcases le_total 0 s with h | h
  · exact up c s hu h
  · obtain ⟨c', s', h1, h2, h3⟩ := up (-c) (-s) (by linarith) (by linarith)
    exact ⟨c', s', h1, h2, fun a b => (h3 a b).trans (Q_neg _ _ _ _)⟩

/-- A placed hexagon in coordinates. -/
theorem placed (f : ℂ ≃ᵢ ℂ) : ∃ c s : ℝ, ∃ o : ℂ, c^2+s^2 = 1 ∧ √3 * |s| ≤ c ∧ ∀ z, z ∈ f '' hexagon ↔ Q c s (z.re-o.re) (z.im-o.im) := by
  obtain ⟨b, t, o, h⟩ := iso_move f
  obtain ⟨c, s, hu, hs, hQ⟩ := sector (c := -sin t) (s := cos t) (by linarith [sin_sq_add_cos_sq t])
  refine ⟨c, s, ⟨o.1, o.2⟩, hu, hs, fun z => (Iff.trans ?_ (hQ _ _).symm)⟩
  have ht := sin_sq_add_cos_sq t
  have co : ∀ w, z = f w → z.re - o.1 = cos t*(if b then -w.re else w.re) - sin t*w.im ∧ z.im - o.2 = sin t*(if b then -w.re else w.re) + cos t*w.im := by
    rintro w rfl
    have := h w
    simp only [xy_apply, Oct4.move, Prod.mk.injEq] at this
    constructor <;> linarith [this.1, this.2]
  have key : ∀ w, z = f w → (Q (-sin t) (cos t) (z.re-o.1) (z.im-o.2) ↔ w ∈ hexagon) := by
    intro w hw
    obtain ⟨e1, e2⟩ := co w hw
    rw [e1, e2]
    change (|_| ≤ _ ∧ |_| ≤ _ ∧ |_| ≤ _) ↔ (|w.im| ≤ √3/2 ∧ |√3*w.re + w.im| ≤ √3 ∧ |√3*w.re - w.im| ≤ √3)
    generalize hX : (if b then -w.re else w.re) = X
    have q1 : -sin t*(cos t*X - sin t*w.im) + cos t*(sin t*X + cos t*w.im) = w.im := by linear_combination w.im*ht
    have q2 : (-sin t-√3*cos t)*(cos t*X - sin t*w.im) + (cos t+√3*(-sin t))*(sin t*X + cos t*w.im) = -(√3*X - w.im) := by linear_combination (w.im-√3*X)*ht
    have q3 : (-sin t+√3*cos t)*(cos t*X - sin t*w.im) + (cos t-√3*(-sin t))*(sin t*X + cos t*w.im) = √3*X + w.im := by linear_combination (w.im+√3*X)*ht
    rw [q1, q2, q3, abs_neg]
    cases b
    · simp only [Bool.false_eq_true, ite_false] at hX; subst hX; tauto
    · simp only [ite_true] at hX; subst hX
      rw [show √3*(-w.re)-w.im = -(√3*w.re+w.im) by ring, show √3*(-w.re)+w.im = -(√3*w.re-w.im) by ring, abs_neg, abs_neg]
  constructor
  · rintro ⟨w, hw, rfl⟩; exact (key w rfl).2 hw
  · intro hz; exact ⟨f.symm z, (key _ (by simp)).1 hz, by simp⟩

theorem in_interior {f : ℂ ≃ᵢ ℂ} {c s : ℝ} {o : ℂ} (h : ∀ z, z ∈ f '' hexagon ↔ Q c s (z.re-o.re) (z.im-o.im)) {z : ℂ}
    (hz : Qo c s (z.re-o.re) (z.im-o.im)) : z ∈ interior (f '' hexagon) := by
  refine mem_interior.2 ⟨{z | Qo c s (z.re-o.re) (z.im-o.im)}, fun w hw => (h w).2 ⟨hw.1.le, hw.2.1.le, hw.2.2.le⟩, ?_, hz⟩
  have op : ∀ (g : ℂ → ℝ) (m : ℝ), Continuous g → IsOpen {z | |g z| < m} := fun g m hg => isOpen_lt hg.abs continuous_const
  have cr := Complex.continuous_re; have ci := Complex.continuous_im
  exact (op (fun z => c*(z.re-o.re)+s*(z.im-o.im)) _ (by fun_prop)).inter ((op (fun z => (c-√3*s)*(z.re-o.re)+(s+√3*c)*(z.im-o.im)) _ (by fun_prop)).inter
    (op (fun z => (c+√3*s)*(z.re-o.re)+(s-√3*c)*(z.im-o.im)) _ (by fun_prop)))

/-- How far a hexagon in the rectangle stays from the four walls. -/
theorem room {f : ℂ ≃ᵢ ℂ} {c s L H : ℝ} {o : ℂ} (hu : c^2+s^2 = 1) (h : ∀ z, z ∈ f '' hexagon ↔ Q c s (z.re-o.re) (z.im-o.im))
    (hin : f '' hexagon ⊆ rect L H) : (√3*c+|s|)/2 ≤ o.re ∧ o.re ≤ L-(√3*c+|s|)/2 ∧ c ≤ o.im ∧ o.im ≤ H-c := by
  obtain ⟨hr, r1, r2⟩ := three
  have pt : ∀ a b : ℝ, Q c s a b → (0 ≤ o.re + a ∧ o.re + a ≤ L ∧ 0 ≤ o.im + b ∧ o.im + b ≤ H) ∧ (0 ≤ o.re - a ∧ o.re - a ≤ L ∧ 0 ≤ o.im - b ∧ o.im - b ≤ H) := by
    intro a b hq
    constructor
    · exact hin ((h ⟨o.re+a, o.im+b⟩).2 (by simpa using hq))
    · refine hin ((h ⟨o.re-a, o.im-b⟩).2 ?_)
      have e : ∀ x y : ℝ, x*(-a)+y*(-b) = -(x*a+y*b) := fun x y => by ring
      simp only [sub_sub_cancel_left]
      rw [Q, e, e, e, abs_neg, abs_neg, abs_neg]; exact hq
  have a0 : |(0:ℝ)| ≤ √3 := by rw [abs_zero]; linarith
  have a3 : |√3| ≤ √3 := by rw [abs_of_pos (by linarith)]
  have v1 := pt (-s) c (by
    refine ⟨?_, ?_, ?_⟩
    · rw [show c*(-s)+s*c = 0 by ring, abs_zero]; linarith
    · rw [show (c-√3*s)*(-s)+(s+√3*c)*c = √3 by linear_combination √3*hu]; exact a3
    · rw [show (c+√3*s)*(-s)+(s-√3*c)*c = -√3 by linear_combination (-√3)*hu, abs_neg]; exact a3)
  have half : |√3/2| ≤ √3/2 := by rw [abs_of_pos (by linarith)]
  have v2 := pt (√3/2*c-s/2) (√3/2*s+c/2) (by
    refine ⟨?_, ?_, ?_⟩
    · rw [show c*(√3/2*c-s/2)+s*(√3/2*s+c/2) = √3/2 by linear_combination √3/2*hu]; exact half
    · rw [show (c-√3*s)*(√3/2*c-s/2)+(s+√3*c)*(√3/2*s+c/2) = √3 by linear_combination √3*hu]; exact a3
    · rw [show (c+√3*s)*(√3/2*c-s/2)+(s-√3*c)*(√3/2*s+c/2) = 0 by ring]; exact a0)
  have v3 := pt (√3/2*c+s/2) (√3/2*s-c/2) (by
    refine ⟨?_, ?_, ?_⟩
    · rw [show c*(√3/2*c+s/2)+s*(√3/2*s-c/2) = √3/2 by linear_combination √3/2*hu]; exact half
    · rw [show (c-√3*s)*(√3/2*c+s/2)+(s+√3*c)*(√3/2*s-c/2) = 0 by ring]; exact a0
    · rw [show (c+√3*s)*(√3/2*c+s/2)+(s-√3*c)*(√3/2*s-c/2) = √3 by linear_combination √3*hu]; exact a3)
  obtain ⟨⟨a1, a2, a4, a5⟩, b1, b2, b4, b5⟩ := v1
  obtain ⟨⟨c1, c2, -, -⟩, d1, d2, -, -⟩ := v2
  obtain ⟨⟨e1, e2, -, -⟩, f1, f2, -, -⟩ := v3
  rcases abs_cases s with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem half_width {c s : ℝ} (hu : c^2+s^2 = 1) (hs : √3 * |s| ≤ c) : √3 ≤ √3*c+|s| ∧ √3*c+|s| ≤ 2 := by
  obtain ⟨hr, r1, r2⟩ := three
  have hu' : c^2+|s|^2 = 1 := by rwa [sq_abs]
  obtain ⟨s1, c1, c2, v⟩ := arc hr r1 r2 hu' (abs_nonneg s) hs
  constructor
  · nlinarith [abs_nonneg s]
  · nlinarith [sq_nonneg (√3*c+|s|), sq_nonneg (c-√3 * |s|)]

/-- `Qo` from bounds on the sizes, for `s ≥ 0`. -/
theorem flat_cover {c s d a b : ℝ} (hu : c^2+s^2 = 1) (hs : √3 * |s| ≤ c) (d1 : 5/4 ≤ d) (d2 : d ≤ 2*√3-2)
    (ha : 2 * |a| < d+2-(√3*c+|s|)) (hb : 2 * |b| ≤ √3*(3-d)-2*c) : Qo c s a b := by
  obtain ⟨hr, r1, r2⟩ := three
  have hu' : c^2+|s|^2 = 1 := by rwa [sq_abs]
  set t := |s| with ht
  have t0 : 0 ≤ t := abs_nonneg s
  -- the angle from the flat position
  obtain ⟨C, hC⟩ : ∃ C, C = (√3*c+t)/2 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = (c-√3*t)/2 := ⟨_, rfl⟩
  have u : C^2+S^2 = 1 := by rw [hC, hS]; linear_combination (c^2/4+t^2/4)*hr + hu'
  have S0 : 0 ≤ S := by linarith
  have SC : √3*S ≤ C := by rw [hC, hS]; nlinarith
  have i1 : √3*C+S = 2*c := by rw [hC, hS]; linear_combination (c/2)*hr
  have i2 : C-√3*S = 2*t := by rw [hC, hS]; linear_combination (t/2)*hr
  have i3 : √3*C-S = c+√3*t := by rw [hC, hS]; linear_combination (c/2)*hr
  have i4 : C+√3*S = √3*c-t := by rw [hC, hS]; linear_combination (-(t/2))*hr
  have A : 2 * |a| < d+2-2*C := by linarith
  have B : 2 * |b| ≤ √3*(3-d)-√3*C-S := by linarith
  have q1 := flat1 hr r1 r2 u S0 SC d1 A.le B
  have q2 := flat2 hr r1 r2 u S0 SC d2 A B
  have q3 := flat3 hr r1 r2 u S0 SC d1 A B
  rw [i1, i2] at q2
  rw [i3, i4] at q3
  have j1 : 2*S = c-√3*t := by linarith
  have j2 : 2*C = √3*c+t := by linarith
  have q1' : (c-√3*t) * |a| + (√3*c+t) * |b| < √3 := by rw [← j1, ← j2]; linarith
  have tri : ∀ x y : ℝ, |x*a+y*b| ≤ |x| * |a| + |y| * |b| := fun x y => by rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
  have t1 := tri c s
  have t2 := tri (c-√3*s) (s+√3*c)
  have t3 := tri (c+√3*s) (s-√3*c)
  have c0 : 0 ≤ c := (mul_nonneg (by linarith) t0).trans hs
  have rt : 0 ≤ √3*t := mul_nonneg (by linarith) t0
  have tc : t ≤ √3*c := by nlinarith
  rw [abs_of_nonneg c0] at t1
  rcases abs_cases s with ⟨e, _⟩ | ⟨e, _⟩
  · have e' : t = s := by rw [ht, e]
    rw [e'] at q1' q2 q3 hs tc rt
    rw [abs_of_nonneg (by linarith : 0 ≤ c-√3*s), abs_of_nonneg (by linarith : 0 ≤ s+√3*c)] at t2
    rw [abs_of_nonneg (by linarith : 0 ≤ c+√3*s), abs_of_nonpos (by linarith : s-√3*c ≤ 0)] at t3
    rw [e] at t1
    exact ⟨by linarith, by linarith, by linarith⟩
  · have e' : s = -t := by rw [ht, e]; ring
    rw [e', show c-√3*(-t) = c+√3*t by ring, show -t+√3*c = √3*c-t by ring, abs_of_nonneg (by linarith : 0 ≤ c+√3*t), abs_of_nonneg (by linarith : 0 ≤ √3*c-t)] at t2
    rw [e', show c+√3*(-t) = c-√3*t by ring, show -t-√3*c = -(√3*c+t) by ring, abs_neg, abs_of_nonneg (by linarith : 0 ≤ c-√3*t), abs_of_nonneg (by linarith : 0 ≤ √3*c+t)] at t3
    rw [e', abs_neg, abs_of_nonneg t0] at t1
    refine ⟨?_, ?_, ?_⟩ <;> rw [e'] <;> [skip; rw [show c-√3*(-t) = c+√3*t by ring, show -t+√3*c = √3*c-t by ring]; rw [show c+√3*(-t) = c-√3*t by ring, show -t-√3*c = -(√3*c+t) by ring]] <;> linarith

/-- **Hexagons lying flat.** -/
theorem hexagons_flat (n : ℕ) {H : ℝ} (h1 : 5*√3-6 ≤ H) (h2 : H ≤ 7*√3/4) :
    IsLeast {L : ℝ | Fits (n+2) hexagon (rect L H)} ((n+1)*(3-H/√3) + 2) := by
  obtain ⟨hr, r1, r2⟩ := three
  obtain ⟨d, hd⟩ : ∃ d, d = 3-H/√3 := ⟨_, rfl⟩
  have hd' : √3*d = 3*√3-H := by rw [hd]; field_simp
  have d1 : 5/4 ≤ d := by nlinarith
  have d2 : d ≤ 2*√3-2 := by nlinarith
  rw [← hd]
  constructor
  · have := zigzag (K := hexagon) (p := 1) (q := √3/2) (α := √3) (β := 1) (γ := √3) (d := d) (H := H) (n+1) (by linarith) (fun z hz => ?_) (fun z hz => ?_)
      (by linarith) (by linarith) (by linarith) (by linarith)
    · push_cast at this; rwa [mul_one] at this
    · obtain ⟨a, b, c⟩ := hz
      refine ⟨?_, a⟩
      rw [abs_le] at b c ⊢
      constructor <;> nlinarith
    · obtain ⟨a, b, c⟩ := hz
      rw [one_mul]; exact ⟨b, c⟩
  · intro L hL
    have := row_bound (y := H/2) (δ := d) (e := 1+d/2) (by linarith) (n := n) ?_ hL
    · linarith
    intro f hin
    obtain ⟨c, s, o, hu, hs, hf⟩ := placed f
    obtain ⟨a1, a2, a3, a4⟩ := room hu hf hin
    obtain ⟨w1, w2⟩ := half_width hu hs
    refine ⟨o.re-(d+2-(√3*c+|s|))/2, o.re+(d+2-(√3*c+|s|))/2, by linarith, by linarith, by linarith, fun t t1 t2 => in_interior hf (flat_cover hu hs d1 d2 ?_ ?_)⟩
    · have : |t - o.re| < (d+2-(√3*c+|s|))/2 := abs_lt.2 ⟨by linarith, by linarith⟩
      change 2*|t - o.re| < _; linarith
    · have : |H/2 - o.im| ≤ H/2 - c := abs_le.2 ⟨by linarith, by linarith⟩
      change 2*|H/2 - o.im| ≤ _; linarith

/-! Pointed hexagons -/

theorem high_cover0 {c s k a b : ℝ} (hu : c^2+s^2 = 1) (hs0 : 0 ≤ s) (hs : √3*s ≤ c) (k1 : 7-4*√3 < k) (k2 : k ≤ 3*√3-5)
    (b0 : 0 ≤ b) (hb : 2*b ≤ 4-(k+1)/2-2*c)
    (ha : 2*a < √3*(k+1)/2 + 2*(k*(s*(c-√3*s)*(1+s)))) (ha' : -(2*a) < √3*(k+1)/2 - 2*(k*(s*(c-√3*s)*(1+s)))) : Qo c s a b := by
  obtain ⟨hr, r1, r2⟩ := three
  have q1 := high1 hr r1 r2 hu hs0 hs k1 ha hb
  have q2 := high2 hr r1 r2 hu hs0 hs k1 k2 ha' hb
  have q3 := high3 hr r1 r2 hu hs0 hs k1 k2 ha hb
  obtain ⟨s1, c1, c2, -⟩ := arc hr r1 r2 hu hs0 hs
  obtain ⟨y0, y1, y2, -, -⟩ := shift hr r1 r2 hu hs0 hs
  have m0 : 0 ≤ s*(c-√3*s)*(1+s) := mul_nonneg (mul_nonneg hs0 y0) (by linarith)
  have m1 : s*(c-√3*s)*(1+s) ≤ 1/2 := by
    have := mul_le_mul_of_nonneg_left y2 hs0
    linarith
  have m2 : 0 ≤ k*(s*(c-√3*s)*(1+s)) := mul_nonneg (by linarith) m0
  have m3 : k*(s*(c-√3*s)*(1+s)) ≤ 0.1963*(1/2) := mul_le_mul (by linarith) m1 m0 (by norm_num)
  have d1 : √3*(k+1)/2 ≤ 1.0361 := by
    have := mul_le_mul_of_nonneg_left (by linarith only [k2] : k+1 ≤ 3*√3-4) (by linarith only [r1] : 0 ≤ √3)
    have e : √3*(3*√3-4) = 9-4*√3 := by linear_combination 3*hr
    linarith only [this, e, r1]
  have lo : -a ≤ 0.519 := by linarith only [ha', d1, m2]
  have hi : a ≤ 0.617 := by linarith only [ha, d1, m3]
  have rs : 0 ≤ √3*s := mul_nonneg (by linarith only [r1]) hs0
  have rc : √3*(1/2) ≤ √3*c := mul_le_mul_of_nonneg_left (by linarith only [c1, r1]) (by linarith only [r1])
  have sb : 0 ≤ s*b := mul_nonneg hs0 b0
  have f1 := mul_le_mul_of_nonneg_left lo (by linarith only [c1, r1] : 0 ≤ c)
  have f2 := mul_le_mul_of_nonneg_left lo y0
  have f3 := mul_le_mul_of_nonneg_left hi (by linarith only [c1, r1, rs] : 0 ≤ c+√3*s)
  have g1 : 0 ≤ (s+√3*c)*b := mul_nonneg (by linarith only [hs0, rc, r1]) b0
  have g2 : 0 ≤ (√3*c-s)*b := mul_nonneg (by linarith only [s1, rc, r1]) b0
  refine ⟨abs_lt.2 ⟨?_, ?_⟩, abs_lt.2 ⟨?_, ?_⟩, abs_lt.2 ⟨?_, ?_⟩⟩
  · linarith only [f1, sb, c2, r1]
  · linarith only [q3]
  · linarith only [f2, g1, y1, r1]
  · linarith only [q1]
  · linarith only [q2]
  · linarith only [f3, g2, hs, c2, r1]

theorem Qo_neg {c s a b : ℝ} (h : Qo c s (-a) (-b)) : Qo c s a b := by
  have e : ∀ x y : ℝ, x*(-a)+y*(-b) = -(x*a+y*b) := fun x y => by ring
  rw [Qo, e, e, e, abs_neg, abs_neg, abs_neg] at h; exact h
theorem Qo_mirror {c s a b : ℝ} (h : Qo c (-s) a (-b)) : Qo c s a b := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rwa [show c*a+-s*-b = c*a+s*b by ring] at h1
  · rwa [show (c+√3*-s)*a+(-s-√3*c)*-b = (c-√3*s)*a+(s+√3*c)*b by ring] at h3
  · rwa [show (c-√3*-s)*a+(-s+√3*c)*-b = (c+√3*s)*a+(s-√3*c)*b by ring] at h2

/-- For each angle and height a place for the segment, near the centre. -/
theorem high_cover {c s k b : ℝ} (hu : c^2+s^2 = 1) (hs : √3 * |s| ≤ c) (k1 : 7-4*√3 < k) (k2 : k ≤ 3*√3-5) (hb : 2 * |b| ≤ 4-(k+1)/2-2*c) :
    ∃ m, 2 * |m| ≤ √3*c+|s|-√3 ∧ ∀ a, 2 * |a-m| < √3*(k+1)/2 → Qo c s a b := by
  obtain ⟨hr, r1, r2⟩ := three
  have hu' : c^2+|s|^2 = 1 := by rwa [sq_abs]
  have t0 := abs_nonneg s
  have w := high4 hr r1 r2 hu' t0 hs (by linarith) k2
  have core := fun a b => high_cover0 (a := a) (b := b) hu' t0 hs k1 k2
  obtain ⟨y0, -, -, -, -⟩ := shift hr r1 r2 hu' t0 hs
  have m0 : 0 ≤ k*(|s| * (c-√3 * |s|)*(1+|s|)) := mul_nonneg (by linarith) (mul_nonneg (mul_nonneg t0 y0) (by linarith))
  set m := k*(|s| * (c-√3 * |s|)*(1+|s|)) with hm
  -- by symmetry `s ≥ 0` and `b ≥ 0`
  have pos : ∀ b, 2 * |b| ≤ 4-(k+1)/2-2*c → ∃ μ, 2 * |μ| ≤ √3*c+|s|-√3 ∧ ∀ a, 2 * |a-μ| < √3*(k+1)/2 → Qo c (|s|) a b := by
    intro b hb
    rcases le_total 0 b with h | h
    · refine ⟨m, by rw [abs_of_nonneg m0]; linarith, fun a ha => ?_⟩
      have := abs_lt.1 (by linarith : |a-m| < √3*(k+1)/4)
      rw [abs_of_nonneg h] at hb
      exact core a b h hb (by linarith) (by linarith)
    · refine ⟨-m, by rw [abs_neg, abs_of_nonneg m0]; linarith, fun a ha => Qo_neg ?_⟩
      have := abs_lt.1 (by linarith : |a- -m| < √3*(k+1)/4)
      rw [abs_of_nonpos h] at hb
      exact core (-a) (-b) (by linarith) hb (by linarith) (by linarith)
  rcases abs_cases s with ⟨e, _⟩ | ⟨e, _⟩
  · have := pos b hb; rw [e] at this ⊢; exact this
  · obtain ⟨μ, h1, h2⟩ := pos (-b) (by rwa [abs_neg])
    refine ⟨μ, h1, fun a ha => Qo_mirror ?_⟩
    have := h2 a ha; rwa [e] at this

theorem fits_turn {K B : Set ℂ} (g : ℂ ≃ᵢ ℂ) {n : ℕ} (h : Fits n (g '' K) B) : Fits n K B := by
  obtain ⟨f, h1, h2⟩ := h
  have e : ∀ i, (g.trans (f i)) '' K = f i '' (g '' K) := fun i => by rw [← Set.image_comp]; rfl
  exact ⟨fun i => g.trans (f i), fun i => by rw [e]; exact h1 i, fun i j hij => by rw [e, e]; exact h2 i j hij⟩

/-- **Hexagons on a corner.** -/
theorem hexagons_high (n : ℕ) {H : ℝ} (h1 : (12-3*√3)/2 ≤ H) (h2 : H < 2*√3) :
    IsLeast {L : ℝ | Fits (n+1) hexagon (rect L H)} (√3*(n*(4-H)+1)) := by
  obtain ⟨hr, r1, r2⟩ := three
  have d1 : √3/2 ≤ √3*(4-H) := by nlinarith
  constructor
  · obtain ⟨g, hg⟩ := move_iso false (π/2) (0, 0)
    have hg' : ∀ w : ℂ, (g w).re = -w.im ∧ (g w).im = w.re := fun w => by
      have := hg w
      simp only [xy_apply, Oct4.move, cos_pi_div_two, sin_pi_div_two, Prod.mk.injEq] at this
      constructor <;> simp [this.1, this.2]
    refine fits_turn g ?_
    have := zigzag (K := g '' hexagon) (p := √3/2) (q := 1) (α := 1) (β := √3) (γ := √3) (d := √3*(4-H)) (H := H) n (by norm_num) ?_ ?_
      (by linarith) d1 (by linarith) (by nlinarith)
    · rwa [show (n:ℝ)*(√3*(4-H)) + 2*(√3/2) = √3*(n*(4-H)+1) by ring] at this
    · rintro _ ⟨w, ⟨a, b, c⟩, rfl⟩
      rw [(hg' w).1, (hg' w).2, abs_neg]
      refine ⟨a, ?_⟩
      rw [abs_le] at b c ⊢
      constructor <;> nlinarith
    · rintro _ ⟨w, ⟨a, b, c⟩, rfl⟩
      rw [(hg' w).1, (hg' w).2, show 1 * -w.im + √3*w.re = √3*w.re - w.im by ring, show 1 * -w.im - √3*w.re = -(√3*w.re + w.im) by ring, abs_neg]
      exact ⟨c, b⟩
  · intro L hL
    rcases n with _ | n
    · obtain ⟨f, hin, -⟩ := hL
      obtain ⟨c, s, o, hu, hs, hf⟩ := placed (f 0)
      obtain ⟨a, b, -, -⟩ := room hu hf (hin 0)
      obtain ⟨w, -⟩ := half_width hu hs
      push_cast; linarith
    · have := row_bound (y := H/2) (δ := √3*(4-H)) (e := (√3+√3*(4-H))/2) (by linarith) (n := n) ?_ hL
      · push_cast; linarith
      intro f hin
      obtain ⟨c, s, o, hu, hs, hf⟩ := placed f
      obtain ⟨a1, a2, a3, a4⟩ := room hu hf hin
      have hb : |H/2 - o.im| ≤ H/2 - c := abs_le.2 ⟨by linarith, by linarith⟩
      obtain ⟨m, hm, hc⟩ := high_cover (b := H/2 - o.im) (k := 7-2*H) hu hs (by linarith) (by linarith) (by linarith)
      have m1 := abs_le.1 (by linarith : |m| ≤ (√3*c+|s|-√3)/2)
      refine ⟨o.re+m-√3*(4-H)/2, o.re+m+√3*(4-H)/2, by linarith, by linarith, by linarith, fun t t1 t2 => in_interior hf (hc _ ?_)⟩
      have : |t - o.re - m| < √3*(4-H)/2 := abs_lt.2 ⟨by linarith, by linarith⟩
      change 2*|t - o.re - m| < _; linarith

/-- Hexagons lying flat in containers of one shape. -/
theorem flat_ratio (n : ℕ) {q s : ℝ} (hq : 0 < q) (hs : s*(q + (n+1)/√3) = 3*(n+1) + 2) (h1 : 5*√3-6 ≤ s) (h2 : s ≤ 7*√3/4) :
    IsLeast {s : ℝ | Fits (n+2) hexagon (rect (q*s) s)} s := by
  have main := hexagons_flat n h1 h2
  rw [show ((n:ℝ)+1)*(3-s/√3) + 2 = q*s by linear_combination -hs] at main
  exact ratio hq main

/-- Hexagons on a corner in containers of one shape. -/
theorem high_ratio (n : ℕ) {q s : ℝ} (hq : 0 < q) (hs : s*(q + n*√3) = √3*(4*n+1)) (h1 : (12-3*√3)/2 ≤ s) (h2 : s < 2*√3) :
    IsLeast {s : ℝ | Fits (n+1) hexagon (rect (q*s) s)} s := by
  have main := hexagons_high n h1 h2
  rw [show √3*((n:ℝ)*(4-s)+1) = q*s by linear_combination -hs] at main
  exact ratio hq main
end Rows.Hexagon
