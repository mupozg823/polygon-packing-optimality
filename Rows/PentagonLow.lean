import Rows.PentagonReach
import Rows.PentagonMiddle
import Rows.HexagonTips
/-!
# Three or more regular pentagons in a rectangle of height at least 2.26

The packing is the chain of `Rows/Pentagon.lean`. Below the range proved there one piece at a time is not enough: a piece with a side flat against
the wall no longer reaches `(D+φ)/2` far at half height. The next piece makes up for it. In every piece we choose a segment of length `D` on the middle line, and we show that its middle is at least `D + φ/2` away from a wall behind another piece (`key`).
The segments do not overlap, so the count in `Rows/HexagonTips.lean` gives the bound.
-/
open Real Packing Set
namespace Rows.Pentagon.Low
open Rows.Pentagon Rows.Tips

section
variable {f a c s s₀ s₁ u v H X Y : ℝ}

/-! ## Convexity -/

theorem Q_mix {x y x' y' t : ℝ} (h : Q f a c s x y) (h' : Q f a c s x' y') (t0 : 0 ≤ t) (t1 : t ≤ 1) : Q f a c s (t*x+(1-t)*x') (t*y+(1-t)*y') := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  obtain ⟨k0, k1, k2, k3, k4⟩ := h'
  have mix : ∀ {p q w : ℝ}, p ≤ w → q ≤ w → t*p + (1-t)*q ≤ w := fun hp hq => by
    linarith only [mul_le_mul_of_nonneg_left hp t0, mul_le_mul_of_nonneg_left hq (sub_nonneg.2 t1)]
  exact ⟨by linarith only [mix h0 k0], by linarith only [mix h1 k1], by linarith only [mix h2 k2], by linarith only [mix h3 k3], by linarith only [mix h4 k4]⟩

/-- A property that is kept between two values. -/
theorem between {P : ℝ → Prop} (mix : ∀ {x x' t : ℝ}, P x → P x' → 0 ≤ t → t ≤ 1 → P (t*x+(1-t)*x')) {x1 x2 x : ℝ} (h1 : P x1) (h2 : P x2) (a : x1 ≤ x) (b : x ≤ x2) : P x := by
  rcases a.eq_or_lt with rfl | lt
  · exact h1
  have d : 0 < x2-x1 := by linarith
  have := mix (t := (x2-x)/(x2-x1)) h1 h2 (div_nonneg (by linarith) d.le) ((div_le_one d).2 (by linarith))
  rwa [show (x2-x)/(x2-x1)*x1+(1-(x2-x)/(x2-x1))*x2 = x by field_simp; ring] at this

/-- The same along a segment in the plane. -/
theorem on_line {P : ℝ → ℝ → Prop} (mix : ∀ {x y x' y' t : ℝ}, P x y → P x' y' → 0 ≤ t → t ≤ 1 → P (t*x+(1-t)*x') (t*y+(1-t)*y')) {x1 x2 x y1 y2 y : ℝ} (h1 : P x1 y1) (h2 : P x2 y2)
    (lt : x1 < x2) (a : x1 ≤ x) (b : x ≤ x2) (e : (x2-x1)*y = (x2-x)*y1+(x-x1)*y2) : P x y := by
  have d : 0 < x2-x1 := by linarith
  have := mix (t := (x2-x)/(x2-x1)) h1 h2 (div_nonneg (by linarith) d.le) ((div_le_one d).2 (by linarith))
  rwa [show (x2-x)/(x2-x1)*x1+(1-(x2-x)/(x2-x1))*x2 = x by field_simp; ring,
    show (x2-x)/(x2-x1)*y1+(1-(x2-x)/(x2-x1))*y2 = y by field_simp; linear_combination -e] at this

/-- upwards -/
theorem up {P : ℝ → ℝ → Prop} (mix : ∀ {x y x' y' t : ℝ}, P x y → P x' y' → 0 ≤ t → t ≤ 1 → P (t*x+(1-t)*x') (t*y+(1-t)*y')) {x y1 y2 y : ℝ} (h1 : P x y1) (h2 : P x y2)
    (a : y1 ≤ y) (b : y ≤ y2) : P x y :=
  between (P := P x) (fun {x' x'' t} p q t0 t1 => by have := mix p q t0 t1; rwa [show t*x+(1-t)*x = x by ring] at this) h1 h2 a b

/-! ## One piece -/

/-- A turn between 0° and 18°. -/
structure Turn (f a c s : ℝ) : Prop where
  hf : f^2 = f+1
  f1 : 1.618 < f
  f2 : f < 1.6181
  ha : 4*a^2 = 3-f
  a0 : 0 < a
  hu : c^2+s^2 = 1
  hs : 0 ≤ s
  hC : 0 < c
  h18 : 0 ≤ (f-1)/2*c - f*a*s

theorem Turn.part (h : Turn f a c s) (lo : s₀ ≤ s) (hi : s ≤ s₁) : Arc f a c s s₀ s₁ := Arc.mk' h.hf h.f1 h.f2 h.ha h.a0 h.hu h.hs h.hC h.h18 lo hi

theorem Turn.all (h : Turn f a c s) : Arc f a c s 0 (15451/50000) := by
  have k := h.part (s₁ := s) h.hs le_rfl
  exact h.part h.hs (by linarith only [k.S, k.fU])

theorem K_le (h : Turn f a c s) : (7*f+4)*a - 5*(f+1)/2 ≤ a*(2*f+1) := by linarith only [h.all.fL, h.all.aU, h.all.gU]

/-- the step and the room for the middle line at the least height there -/
theorem start (h : Turn f a c s) : 0 < D f a 0 ∧ bb f a c 0 ≤ bt f a c s 0 := by
  have k := h.all
  constructor
  · have e : D f a 0 = 7*(f*a) - 7/2*f + 4*a - 5/2 := by
      simp only [D, K]; linear_combination ((21/10)*f + 3*a - 23/10)*k.hf + (-(21/10)*f^2 - 19/10*f - 2/5)*k.ha
    linarith only [e, k.fU, k.aL, k.gL]
  · have e : bt f a c s 0 - bb f a c 0 = -(f*a*c) + 7*(f*a) - 5/2*f - a*c + 4*a - s/2 - 5/2 := by simp only [bt, bb, K]; ring
    linarith only [e, k.fU, k.aL, k.gL, k.ch, k.hi, mul_nonneg k.hi k.hi, mul_nonneg k.aL k.q, mul_nonneg k.gL k.q]

theorem E_zero : E f a 0 = D f a 0/2 + f/2 := by simp only [D, E]; ring

theorem wide (h : Turn f a c s) : f/2*c - a*(2*f-1)/5*s - E f a 0 < E f a 0 - (f/2*c + a*(2*f-1)/5*s) := by
  rw [E_zero]; linarith only [(start h).1, mul_nonneg h.all.f0 h.all.q]

/-- `Rows.Pentagon.cover` for the least height there, with the ends. -/
theorem cover0 (h : Turn f a c s) {x b : ℝ} (b1 : b ≤ bt f a c s 0) (b2 : bb f a c 0 ≤ b) (x1 : f/2*c - a*(2*f-1)/5*s - E f a 0 ≤ x) (x2 : x ≤ E f a 0 - (f/2*c + a*(2*f-1)/5*s)) : Q f a c s x b := by
  have lt := wide h
  have cl : IsClosed {x | Q f a c s x b} := by
    have op : ∀ p q : ℝ, IsClosed {x : ℝ | p*x + q*b ≤ a*(3*f+1)/5} := fun p q => isClosed_le (by fun_prop) continuous_const
    exact (op _ _).inter ((op _ _).inter ((op _ _).inter ((op _ _).inter (op _ _))))
  refine closure_minimal (s := Ioo _ _) (fun x hx => ?_) cl (by rw [closure_Ioo lt.ne]; exact ⟨x1, x2⟩ : x ∈ closure (Ioo _ _))
  have := cover h.hf h.f1 h.f2 h.ha h.a0 h.hu h.hs h.hC h.h18 le_rfl (K_le h) (b := b) (x := x) (by simp only [bt, K] at b1; linarith only [b1]) (by simp only [bb, K] at b2; linarith only [b2])
    (by have := hx.1; simp only [E, K] at this; linarith only [this]) (by have := hx.2; simp only [E, K] at this; linarith only [this])
  exact ⟨this.1.le, this.2.1.le, this.2.2.1.le, this.2.2.2.1.le, this.2.2.2.2.le⟩

/-- A segment of length `W` on the middle line, for a piece at height `v` above the floor. -/
def Seg (f a c s u v : ℝ) : Prop := ∃ l, Q f a c s l (bt f a c s u - v) ∧ Q f a c s (l + W f a u) (bt f a c s u - v)

theorem Seg_mix {u v u' v' t : ℝ} (h : Seg f a c s u v) (h' : Seg f a c s u' v') (t0 : 0 ≤ t) (t1 : t ≤ 1) : Seg f a c s (t*u+(1-t)*u') (t*v+(1-t)*v') := by
  obtain ⟨l, p, q⟩ := h
  obtain ⟨l', p', q'⟩ := h'
  have e : bt f a c s (t*u+(1-t)*u') - (t*v+(1-t)*v') = t*(bt f a c s u - v) + (1-t)*(bt f a c s u' - v') := by simp only [bt]; ring
  have w : t*l+(1-t)*l' + W f a (t*u+(1-t)*u') = t*(l + W f a u) + (1-t)*(l' + W f a u') := by simp only [W, D]; ring
  exact ⟨t*l+(1-t)*l', by rw [e]; exact Q_mix p p' t0 t1, by rw [e, w]; exact Q_mix q q' t0 t1⟩

theorem Seg_zero (h : Turn f a c s) : Seg f a c s 0 0 := by
  have q0 := mul_nonneg h.all.f0 h.all.q
  obtain ⟨D0, b⟩ := start h
  have e : W f a 0 = D f a 0 := by simp only [W]; ring
  refine ⟨-(D f a 0/2) - a*(2*f-1)/5*s, ?_, ?_⟩ <;> rw [sub_zero]
  · exact cover0 h le_rfl b (by rw [E_zero]; linarith only [q0]) (by rw [E_zero]; linarith only [q0, D0])
  · exact cover0 h le_rfl b (by rw [E_zero, e]; linarith only [q0, D0]) (by rw [E_zero, e]; linarith only [q0])

theorem seg (h : Turn f a c s) (u0 : 0 ≤ u) (u1 : u ≤ U f a) (v0 : 0 ≤ v) (v1 : v ≤ bt f a c s u - bb f a c u) (far : 3/5*u ≤ s ∨ 3/10*u - s/2 ≤ v) : Seg f a c s u v := by
  have k := h.all
  obtain ⟨U1, U2, -, -⟩ := U_bounds k
  have zero := Seg_zero h
  have c0 : Seg f a c s 0 (bt f a c s 0 - bb f a c 0) := ⟨_, by rw [sub_sub_cancel]; exact ceil0l k, by rw [sub_sub_cancel]; exact ceil0r k⟩
  have c1 : Seg f a c s (U f a) (bt f a c s (U f a) - bb f a c (U f a)) := ⟨_, by rw [sub_sub_cancel]; exact ceil1l k, by rw [sub_sub_cancel]; exact ceil1r k⟩
  have bot : Seg f a c s u (bt f a c s u - bb f a c u) := on_line (P := Seg f a c s) Seg_mix c0 c1 (by linarith) u0 u1 (by simp only [bt, bb]; ring)
  rcases le_total (3/5*U f a) s with hs | hs
  · have k' := h.part (s₀ := 61/500) (s₁ := 15451/50000) (by linarith) (by linarith only [k.hi])
    have t2 : Seg f a c s (U f a) 0 := ⟨_, by rw [sub_zero]; exact far2l k', by rw [sub_zero]; exact far2r k'⟩
    exact up (P := Seg f a c s) Seg_mix (on_line (P := Seg f a c s) Seg_mix zero t2 (by linarith) u0 u1 (by ring)) bot v0 v1
  · have k' := h.part (s₁ := 1221/10000) h.hs (by linarith)
    have t1 : Seg f a c s (5*s/3) 0 := ⟨_, by rw [sub_zero]; exact far1l k', by rw [sub_zero]; exact far1r k'⟩
    have t3 : Seg f a c s (U f a) (3/10*U f a - s/2) := ⟨_, far3l k', far3r k'⟩
    rcases le_total (3/5*u) s with hu | hu
    · refine up (P := Seg f a c s) Seg_mix ?_ bot v0 v1
      rcases h.hs.eq_or_lt with s0 | s0
      · obtain rfl : u = 0 := by linarith
        exact zero
      · exact on_line (P := Seg f a c s) Seg_mix zero t1 (by linarith) u0 (by linarith) (by ring)
    · have hv : 3/10*u - s/2 ≤ v := by rcases far with h | h <;> linarith
      refine up (P := Seg f a c s) Seg_mix ?_ bot hv v1
      rcases hs.eq_or_lt with e | lt
      · obtain rfl : u = 5*s/3 := by linarith
        rwa [show 3/10*(5*s/3) - s/2 = 0 by ring]
      · exact on_line (P := Seg f a c s) Seg_mix t1 t3 (by linarith) (by linarith) u1 (by ring)

/-- A segment of length `D` with its middle at `s/2`. -/
def Near (f a c s u v : ℝ) : Prop := Q f a c s (s/2 - D f a u/2) (bt f a c s u - v) ∧ Q f a c s (s/2 + D f a u/2) (bt f a c s u - v)

theorem Near_mix {u v u' v' t : ℝ} (h : Near f a c s u v) (h' : Near f a c s u' v') (t0 : 0 ≤ t) (t1 : t ≤ 1) : Near f a c s (t*u+(1-t)*u') (t*v+(1-t)*v') := by
  have e : bt f a c s (t*u+(1-t)*u') - (t*v+(1-t)*v') = t*(bt f a c s u - v) + (1-t)*(bt f a c s u' - v') := by simp only [bt]; ring
  have w : s/2 - D f a (t*u+(1-t)*u')/2 = t*(s/2 - D f a u/2) + (1-t)*(s/2 - D f a u'/2) := by simp only [D]; ring
  have w' : s/2 + D f a (t*u+(1-t)*u')/2 = t*(s/2 + D f a u/2) + (1-t)*(s/2 + D f a u'/2) := by simp only [D]; ring
  exact ⟨by rw [e, w]; exact Q_mix h.1 h'.1 t0 t1, by rw [e, w']; exact Q_mix h.2 h'.2 t0 t1⟩

theorem near (h : Turn f a c s) (u1 : u ≤ U f a) (v0 : 0 ≤ v) (h1 : s ≤ 3/5*u) (h2 : v ≤ 3/10*u - s/2) : Near f a c s u v := by
  obtain ⟨U1, U2, -, -⟩ := U_bounds h.all
  have k := h.part (s₁ := 1221/10000) h.hs (by linarith)
  have n1 : Near f a c s (5*s/3) 0 := ⟨by rw [sub_zero]; exact near1l k, by rw [sub_zero]; exact near1r k⟩
  have n2 : Near f a c s (U f a) 0 := ⟨by rw [sub_zero]; exact near2l k, by rw [sub_zero]; exact near2r k⟩
  have n3 : Near f a c s (U f a) (3/10*U f a - s/2) := ⟨near3l k, near3r k⟩
  have hu : 5*s/3 ≤ u := by linarith
  rcases hu.eq_or_lt with rfl | lt
  · obtain rfl : v = 0 := by linarith
    exact n1
  · exact up (P := Near f a c s) Near_mix
      (on_line (P := Near f a c s) Near_mix n1 n2 (lt.trans_le u1) hu u1 (by ring)) (on_line (P := Near f a c s) Near_mix n1 n3 (lt.trans_le u1) hu u1 (by ring)) v0 h2

/-- A piece at the wall reaches at least to `E` at half height. -/
theorem mid (h : Turn f a c s) {b : ℝ} (u0 : 0 ≤ u) (u1 : u ≤ U f a) (b1 : b ≤ bt f a c s u) (b2 : bb f a c u ≤ b) :
    Q f a c s (E f a u - (f/2*c + a*(2*f-1)/5*s)) b ∧ Q f a c s (f/2*c - a*(2*f-1)/5*s - E f a u) b := by
  have k := h.all
  obtain ⟨U1, U2, -, -⟩ := U_bounds k
  let P : ℝ → ℝ → Prop := fun u b => Q f a c s (E f a u - (f/2*c + a*(2*f-1)/5*s)) b ∧ Q f a c s (f/2*c - a*(2*f-1)/5*s - E f a u) b
  have mix : ∀ {x y x' y' t : ℝ}, P x y → P x' y' → 0 ≤ t → t ≤ 1 → P (t*x+(1-t)*x') (t*y+(1-t)*y') := fun {x y x' y' t} p q t0 t1 => by
    have e : E f a (t*x+(1-t)*x') = t*E f a x + (1-t)*E f a x' := by simp only [E]; ring
    refine ⟨?_, ?_⟩
    · have := Q_mix p.1 q.1 t0 t1; convert this using 1; rw [e]; ring
    · have := Q_mix p.2 q.2 t0 t1; convert this using 1; rw [e]; ring
  have wide := (wide h).le
  have b0 := (start h).2
  have p1 : P 0 (bt f a c s 0) := ⟨cover0 h le_rfl b0 wide le_rfl, cover0 h le_rfl b0 le_rfl wide⟩
  have p2 : P 0 (bb f a c 0) := ⟨cover0 h b0 le_rfl wide le_rfl, cover0 h b0 le_rfl le_rfl wide⟩
  have p3 : P (U f a) (bt f a c s (U f a)) := ⟨midRt k, midLt k h.f1 h.f2 h.a0 h.hC (K_le h)⟩
  have p4 : P (U f a) (bb f a c (U f a)) := ⟨midRb k, midLb k h.f1 h.a0⟩
  exact up (P := P) mix
    (on_line (P := P) mix p2 p4 (by linarith) u0 u1 (by simp only [bb]; ring)) (on_line (P := P) mix p1 p3 (by linarith) u0 u1 (by simp only [bt]; ring)) b2 b1

/-! ## The first piece -/

/-- Every piece that touches the left wall of a rectangle of height `H` contains the point at distance `X` from the wall and `Y` from the floor. -/
def Reach (f a H X Y : ℝ) : Prop := ∀ c s ε δ y : ℝ, Turn f a c s → (ε = 1 ∨ ε = -1) → (δ = 1 ∨ δ = -1) → 0 ≤ y + δ*(-(s/2) - a*(3*f+1)/5*c) → y + δ*(-(s/2) - a*(3*f+1)/5*c) ≤ H →
  0 ≤ y + δ*(2*a*(2+f)/5*c) → y + δ*(2*a*(2+f)/5*c) ≤ H → Q f a c s (ε*(X - (f/2*c + ε*(a*(2*f-1)/5*s)))) (δ*(Y-y))

theorem Reach.flip (h : Reach f a H X Y) : Reach f a H X (H-Y) := fun c s ε δ y t hε hδ h1 h2 h3 h4 => by
  have := h c s ε (-δ) (H-y) t hε (by rcases hδ with rfl | rfl <;> simp) (by linarith) (by linarith) (by linarith) (by linarith)
  rwa [show -δ*(Y-(H-y)) = δ*(H-Y-y) by ring] at this

theorem reach_mid (u0 : 0 ≤ u) (u1 : u ≤ U f a) : Reach f a (K f a - u) (E f a u) ((K f a - u)/2) := fun c s ε δ y t hε hδ h1 h2 h3 h4 => by
  have m := mid t (b := δ*((K f a - u)/2 - y)) u0 u1 (by simp only [bt]; rcases hδ with rfl | rfl <;> linarith) (by simp only [bb]; rcases hδ with rfl | rfl <;> linarith)
  rcases hε with rfl | rfl
  · convert m.1 using 1; ring
  · convert m.2 using 1; ring

theorem reach_side {ξ η : ℝ} (h1 : Floor (ξ + 2*(a*(3*f+1)/5)*u) η) (h2 : Ceil f a (ξ + 2*(a*(3*f+1)/5)*u) (η+u)) : Reach f a (K f a - u) (D f a u + ξ) (f*a+η) := fun c s ε δ y t hε hδ p1 p2 p3 p4 => by
  have k := t.all
  have e : D f a u + ξ = D f a 0 + (ξ + 2*(a*(3*f+1)/5)*u) := by simp only [D]; ring
  have mix : ∀ {x x' t : ℝ}, Q f a c s (ε*(D f a u + ξ - (f/2*c + ε*(a*(2*f-1)/5*s)))) (δ*(f*a+η-x)) → Q f a c s (ε*(D f a u + ξ - (f/2*c + ε*(a*(2*f-1)/5*s)))) (δ*(f*a+η-x')) → 0 ≤ t → t ≤ 1 →
      Q f a c s (ε*(D f a u + ξ - (f/2*c + ε*(a*(2*f-1)/5*s)))) (δ*(f*a+η-(t*x+(1-t)*x'))) := fun {x x' t} p q t0 t1 => by
    have := Q_mix p q t0 t1; convert this using 1 <;> ring
  rw [e] at mix ⊢
  rcases hδ with rfl | rfl
  · refine between (P := fun y => Q f a c s (ε*(D f a 0 + (ξ + 2*(a*(3*f+1)/5)*u) - (f/2*c + ε*(a*(2*f-1)/5*s)))) (1*(f*a+η-y))) (x1 := a*(3*f+1)/5*c + s/2) (x2 := K f a - u - 2*a*(2+f)/5*c) mix ?_ ?_ (by linarith) (by linarith) <;> rcases hε with rfl | rfl
    · convert floorRU k h1 using 1 <;> ring
    · convert floorLU k h1 using 1 <;> ring
    · convert ceilRU k h2 using 1 <;> ring
    · convert ceilLU k h2 using 1 <;> ring
  · refine between (P := fun y => Q f a c s (ε*(D f a 0 + (ξ + 2*(a*(3*f+1)/5)*u) - (f/2*c + ε*(a*(2*f-1)/5*s)))) (-1*(f*a+η-y))) (x1 := 2*a*(2+f)/5*c) (x2 := K f a - u - (a*(3*f+1)/5*c + s/2)) mix ?_ ?_ (by linarith) (by linarith) <;> rcases hε with rfl | rfl
    · convert floorRD k h1 using 1 <;> ring
    · convert floorLD k h1 using 1 <;> ring
    · convert ceilRD k h2 using 1 <;> ring
    · convert ceilLD k h2 using 1 <;> ring

/-- The conditions of `reach_side` for the two corners at the side of the second piece. -/
theorem fit {ξ η : ℝ} (hU : 0.2034 ≤ U f a ∧ U f a ≤ 0.2035 ∧ 0.688 ≤ a*(3*f+1)/5 ∧ a*(3*f+1)/5 ≤ 0.6883) (u0 : 0 ≤ u) (u1 : u ≤ U f a) (s0 : 0 ≤ s) (v0 : 0 ≤ v) (h1 : s ≤ 3/5*u) (h2 : v ≤ 3/10*u - s/2)
    (h : (-0.764*s ≤ ξ ∧ ξ ≤ -0.7*s ∧ v-0.369*s ≤ η ∧ η ≤ v-0.309*s) ∨ (0 ≤ ξ ∧ ξ ≤ 0.814*s ∧ v+1.249*s ≤ η ∧ η ≤ v+1.3092*s)) :
    Floor (ξ + 2*(a*(3*f+1)/5)*u) η ∧ Ceil f a (ξ + 2*(a*(3*f+1)/5)*u) (η+u) := by
  obtain ⟨U1, U2, r1, r2⟩ := hU
  have key : ξ ≤ 2*(a*(3*f+1)/5)*η ∧ (3553/10000 - U f a)*ξ ≤ (397/1000 - 2*(a*(3*f+1)/5)*U f a)*η := by
    generalize a*(3*f+1)/5 = r at *
    generalize U f a = V at *
    have B1 : 0.1168 ≤ 397/1000 - 2*r*V := by
      have : r*V ≤ 0.6883*0.2035 := mul_le_mul r2 U2 (by linarith) (by norm_num)
      linarith
    have B2 : 397/1000 - 2*r*V ≤ 0.1172 := by
      have : 0.688*0.2034 ≤ r*V := mul_le_mul r1 U1 (by norm_num) (by linarith)
      linarith
    generalize 397/1000 - 2*r*V = B at *
    rcases h with ⟨-, a2, a3, -⟩ | ⟨-, a2, a3, -⟩
    · constructor
      · have k1 := mul_nonneg (by linarith : 0 ≤ 2*r) (by linarith : 0 ≤ η+0.369*s)
        have k2 := mul_nonneg (by linarith : 0 ≤ 0.6883-r) s0
        linarith only [k1, k2, a2, s0]
      · have k1 := mul_nonneg (by linarith : 0 ≤ B) (by linarith : 0 ≤ η+0.369*s)
        have k2 := mul_nonneg (by linarith : 0 ≤ 0.1172-B) s0
        have k3 := mul_nonneg (by linarith : 0 ≤ 3553/10000-V) (by linarith : 0 ≤ -0.7*s-ξ)
        have k4 := mul_nonneg (by linarith : 0 ≤ 3553/10000-V-0.15) s0
        linarith only [k1, k2, k3, k4, s0]
    · constructor
      · have k1 := mul_nonneg (by linarith : 0 ≤ 2*r) (by linarith : 0 ≤ η-1.249*s)
        have k2 := mul_nonneg (by linarith : 0 ≤ r-0.688) s0
        linarith only [k1, k2, a2, s0]
      · have k1 := mul_nonneg (by linarith : 0 ≤ B) (by linarith : 0 ≤ η-1.249*s)
        have k2 := mul_nonneg (by linarith : 0 ≤ B-0.1168) s0
        have k3 := mul_nonneg (by linarith : 0 ≤ 3553/10000-V) (by linarith : 0 ≤ 0.814*s-ξ)
        have k4 := mul_nonneg (by linarith : 0 ≤ 0.152-(3553/10000-V)) s0
        linarith only [k1, k2, k3, k4, s0]
  have ru1 := mul_nonneg (sub_nonneg.2 r1) u0
  have ru2 := mul_nonneg (sub_nonneg.2 r2) u0
  have rd := mul_nonneg (mul_nonneg (by linarith : 0 ≤ 3553/10000 - U f a) (by linarith : 0 ≤ a*(3*f+1)/5 - 0.688)) (sub_nonneg.2 u1)
  have rd' := mul_nonneg (by linarith : 0 ≤ 3553/10000 - U f a - 0.15) (sub_nonneg.2 u1)
  have rd2 := mul_nonneg (mul_nonneg (by linarith : 0 ≤ a*(3*f+1)/5 - 0.688) (by linarith : 0 ≤ U f a)) (sub_nonneg.2 u1)
  have rd3 := mul_nonneg (sub_nonneg.2 U1) (sub_nonneg.2 u1)
  obtain ⟨q1, q2⟩ := key
  constructor
  · constructor <;> rcases h with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ <;> linarith
  · constructor
    · rcases h with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ <;> linarith
    · rcases h with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ <;> linarith
    · rcases h with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ <;> linarith
    · rcases h with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ <;> linarith
    · linarith
    · linarith only [q2, rd, rd', rd2, rd3, u1]

/-- **Two pieces.** The second piece has its lowest point `v` above the floor. `m` is the middle of a segment of length `D` in it at half height, seen from its centre. If the first piece is to the left of
the second, this middle is at least `D + f/2` away from the wall. The sign `σ` is for the mirror image. -/
theorem key (t : Turn f a c s) (u0 : 0 ≤ u) (u1 : u ≤ U f a) (v0 : 0 ≤ v) (v1 : v ≤ bt f a c s u - bb f a c u) :
    ∃ m, (∃ e1 e2, Q f a c s e1 (bt f a c s u - v) ∧ Q f a c s e2 (bt f a c s u - v) ∧ e1 ≤ m - D f a u/2 ∧ m + D f a u/2 ≤ e2) ∧
      ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∃ X Y x y, Reach f a (K f a - u) X Y ∧ Q f a c s x y ∧ Y = a*(3*f+1)/5*c + s/2 + v + y ∧ D f a u + f/2 ≤ X - σ*(x - m) := by
  have k := t.all
  by_cases far : 3/5*u ≤ s ∨ 3/10*u - s/2 ≤ v
  · obtain ⟨l, p, q⟩ := seg t u0 u1 v0 v1 far
    have w : 0 ≤ a*(6-2*f)/5*u := mul_nonneg (div_nonneg (mul_nonneg k.a0 (by linarith only [t.f2])) (by norm_num)) u0
    refine ⟨l + W f a u/2, ⟨l, l + W f a u, p, q, by simp only [W]; linarith only [w], by simp only [W]; linarith only [w]⟩, fun σ hσ => ?_⟩
    have e : D f a u + f/2 = E f a u + W f a u/2 := by simp only [D, E, W]; ring
    have hy : (K f a - u)/2 = a*(3*f+1)/5*c + s/2 + v + (bt f a c s u - v) := by simp only [bt]; ring
    rcases hσ with rfl | rfl
    · exact ⟨_, _, l, _, reach_mid u0 u1, p, hy, by linarith only [e]⟩
    · exact ⟨_, _, l + W f a u, _, reach_mid u0 u1, q, hy, by linarith only [e]⟩
  · push Not at far
    obtain ⟨h1, h2⟩ := far
    have n := near t u1 v0 h1.le h2.le
    refine ⟨s/2, ⟨_, _, n.1, n.2, le_rfl, le_rfl⟩, fun σ hσ => ?_⟩
    have hU := U_bounds k
    have s1 : s ≤ 0.1221 := by linarith only [h1, u1, hU.2.1]
    have q1 : 1-c ≤ 0.0626*s := by
      have := mul_nonneg t.hs (sub_nonneg.2 s1)
      linarith only [this, k.cl, t.hs]
    have fq0 := mul_nonneg k.f0 k.q
    have fq1 := mul_nonneg k.f0 (sub_nonneg.2 q1)
    have aq0 := mul_nonneg (mul_nonneg k.f0 k.a0) k.q
    have aq1 := mul_nonneg (mul_nonneg k.f0 k.a0) (sub_nonneg.2 q1)
    have b1 := mul_nonneg k.fL k.s0; have b2 := mul_nonneg k.fU k.s0; have b3 := mul_nonneg k.aL k.s0; have b4 := mul_nonneg k.aU k.s0; have b5 := mul_nonneg k.gL k.s0; have b6 := mul_nonneg k.gU k.s0
    rcases hσ with rfl | rfl
    · obtain ⟨p, q⟩ := fit (ξ := f/2 - s/2 - (f/2*c + a*(2*f-1)/5*s)) (η := a*(3*f+1)/5*c + s/2 + v + (a*(2*f-1)/5*c - f/2*s) - f*a) hU u0 u1 t.hs v0 h1.le h2.le
        (Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩)
      exact ⟨_, _, _, _, reach_side p q, left t.hf t.f1 t.ha t.hu t.a0, by ring, by linarith⟩
    · obtain ⟨p, q⟩ := fit (ξ := f/2 + s/2 - (f/2*c - a*(2*f-1)/5*s)) (η := a*(3*f+1)/5*c + s/2 + v + (a*(2*f-1)/5*c + f/2*s) - f*a) hU u0 u1 t.hs v0 h1.le h2.le
        (Or.inr ⟨by linarith, by linarith, by linarith, by linarith⟩)
      exact ⟨_, _, _, _, reach_side p q, right t.hf t.f1 t.ha t.hu t.a0, by ring, by linarith⟩

end

/-! ## Pentagons in the rectangle -/

local notation "φ" => goldenRatio
local notation "α" => sin (π/5)

/-- A pentagon in the rectangle: centre `o`, a turn between 0° and 18°, mirrored by the signs `ε` and `δ`. -/
structure Piece (A : Set ℂ) (L H c s ε δ : ℝ) (o : ℂ) : Prop where
  turn : Turn φ α c s
  hε : ε = 1 ∨ ε = -1
  hδ : δ = 1 ∨ δ = -1
  mem : ∀ z, z ∈ A ↔ Q φ α c s (ε*(z.re-o.re)) (δ*(z.im-o.im))
  left : φ/2*c + ε*(α*(2*φ-1)/5*s) ≤ o.re
  right : o.re ≤ L - (φ/2*c - ε*(α*(2*φ-1)/5*s))
  low : 0 ≤ o.im + δ*(-(s/2) - α*(3*φ+1)/5*c) ∧ o.im + δ*(-(s/2) - α*(3*φ+1)/5*c) ≤ H
  high : 0 ≤ o.im + δ*(2*α*(2+φ)/5*c) ∧ o.im + δ*(2*α*(2+φ)/5*c) ≤ H

variable {A B : Set ℂ} {L H c s ε δ c' s' ε' δ' u : ℝ} {o o' : ℂ}

theorem Piece.pt (h : Piece A L H c s ε δ o) {x y : ℝ} (hq : Q φ α c s x y) : (⟨o.re+ε*x, o.im+δ*y⟩ : ℂ) ∈ A :=
  (h.mem _).2 (by rcases h.hε with e | e <;> rcases h.hδ with d | d <;> rw [e, d] <;> simpa using hq)

theorem piece {f : ℂ ≃ᵢ ℂ} (hin : f '' pentagon ⊆ rect L H) : ∃ c s ε δ : ℝ, ∃ o : ℂ, Piece (f '' pentagon) L H c s ε δ o := by
  obtain ⟨hf, f1, f2, ha, a0⟩ := golden
  obtain ⟨c, s, ε, δ, o, hu, hs, hC, h18, hε, hδ, hP⟩ := placed f
  have pt : ∀ x y, Q φ α c s x y → (0 ≤ o.re + ε*x ∧ o.re + ε*x ≤ L) ∧ 0 ≤ o.im + δ*y ∧ o.im + δ*y ≤ H := by
    intro x y hq
    have : (⟨o.re+ε*x, o.im+δ*y⟩ : ℂ) ∈ f '' pentagon := (hP _).2 (by
      rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> simpa using hq)
    obtain ⟨p1, p2, p3, p4⟩ := hin this
    exact ⟨⟨p1, p2⟩, p3, p4⟩
  obtain ⟨⟨l1, l2⟩, -⟩ := pt _ _ (left hf f1 ha hu a0)
  obtain ⟨⟨r1, r2⟩, -⟩ := pt _ _ (right hf f1 ha hu a0)
  exact ⟨c, s, ε, δ, o, ⟨hf, f1, f2, ha, a0, hu, hs, hC, h18⟩, hε, hδ, hP, by rcases hε with rfl | rfl <;> linarith, by rcases hε with rfl | rfl <;> linarith,
    (pt _ _ (low hf f1 ha hu a0)).2, (pt _ _ (top hf f1 ha hu a0)).2⟩

/-- What a neighbour reaches, seen from the left wall and from the right wall. -/
theorem Piece.reach (h : Piece A L H c s ε δ o) {X Y : ℝ} (hr : Reach φ α H X Y) : (∃ x, X ≤ x ∧ (⟨x, Y⟩ : ℂ) ∈ A) ∧ ∃ x, x ≤ L-X ∧ (⟨x, Y⟩ : ℂ) ∈ A := by
  have hl := h.left; have hr' := h.right
  have q1 := h.pt (hr c s ε δ o.im h.turn h.hε h.hδ h.low.1 h.low.2 h.high.1 h.high.2)
  have q2 := h.pt (hr c s (-ε) δ o.im h.turn (by rcases h.hε with e | e <;> simp [e]) h.hδ h.low.1 h.low.2 h.high.1 h.high.2)
  have e : δ*(δ*(Y-o.im)) = Y-o.im := by rcases h.hδ with d | d <;> rw [d] <;> ring
  rw [e, add_sub_cancel] at q1 q2
  refine ⟨⟨_, ?_, q1⟩, ⟨_, ?_, q2⟩⟩ <;> rcases h.hε with e | e <;> rw [e] at hl hr' ⊢ <;> linarith

/-- The middle of the segment, and how far it is from a wall behind a neighbour. -/
theorem Piece.middle (h : Piece A L (K φ α - u) c s ε δ o) (u0 : 0 ≤ u) (u1 : u ≤ U φ α) : ∃ μ, (∃ p q, (⟨p, (K φ α - u)/2⟩ : ℂ) ∈ A ∧ (⟨q, (K φ α - u)/2⟩ : ℂ) ∈ A ∧ p ≤ μ - D φ α u/2 ∧ μ + D φ α u/2 ≤ q) ∧
    ∀ (B : Set ℂ) (c' s' ε' δ' : ℝ) (o' : ℂ), Piece B L (K φ α - u) c' s' ε' δ' o' → (Left B A → D φ α u + φ/2 ≤ μ) ∧ (Left A B → μ ≤ L - (D φ α u + φ/2)) := by
  obtain ⟨l1, l2⟩ := h.low
  obtain ⟨l3, l4⟩ := h.high
  obtain ⟨m, ⟨e1, e2, q1, q2, w1, w2⟩, hm⟩ := key h.turn (v := bt φ α c s u - δ*((K φ α - u)/2 - o.im)) u0 u1
    (by simp only [bt]; rcases h.hδ with d | d <;> rw [d] at l1 l2 ⊢ <;> linarith) (by simp only [bb]; rcases h.hδ with d | d <;> rw [d] at l3 l4 ⊢ <;> linarith)
  rw [sub_sub_cancel] at q1 q2
  have e : o.im + δ*(δ*((K φ α - u)/2 - o.im)) = (K φ α - u)/2 := by rcases h.hδ with d | d <;> rw [d] <;> ring
  have p1 := h.pt q1; have p2 := h.pt q2
  rw [e] at p1 p2
  -- a point of a neighbour and a point of this piece at the same height
  have side : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∃ X Y x y, Reach φ α (K φ α - u) X Y ∧ Q φ α c s x y ∧ Y = o.im + δ*y ∧ D φ α u + φ/2 ≤ X - σ*(x - m) := fun σ hσ => by
    obtain ⟨X, Y, x, y, r, q, hy, hx⟩ := hm σ hσ
    have b : α*(3*φ+1)/5*c + s/2 + (bt φ α c s u - δ*((K φ α - u)/2 - o.im)) + y = (K φ α - u)/2 - δ*((K φ α - u)/2 - o.im) + y := by simp only [bt]; ring
    rw [b] at hy
    rcases h.hδ with d | d <;> rw [d] at hy ⊢
    · exact ⟨X, Y, x, y, r, q, by linarith, hx⟩
    · exact ⟨X, _, x, y, r.flip, q, by linarith, hx⟩
  refine ⟨o.re + ε*m, ?_, fun B c' s' ε' δ' o' hB => ⟨fun hl => ?_, fun hl => ?_⟩⟩
  · rcases h.hε with d | d <;> rw [d] at p1 p2 ⊢
    · exact ⟨_, _, p1, p2, by linarith, by linarith⟩
    · exact ⟨_, _, p2, p1, by linarith, by linarith⟩
  · obtain ⟨X, Y, x, y, r, q, hy, hx⟩ := side ε h.hε
    obtain ⟨x', hx', hb⟩ := (hB.reach r).1
    have := hl _ hb _ (h.pt q) hy
    simp only at this; linarith
  · obtain ⟨X, Y, x, y, r, q, hy, hx⟩ := side (-ε) (by rcases h.hε with d | d <;> simp [d])
    obtain ⟨x', hx', hb⟩ := (hB.reach r).2
    have := hl _ (h.pt q) _ hb hy.symm
    simp only at this; linarith

theorem image_convex {f : ℂ ≃ᵢ ℂ} (h : Piece (f '' pentagon) L H c s ε δ o) : Convex ℝ (f '' pentagon) := fun a ha b hb p q hp hq hpq => by
  rw [h.mem] at ha hb ⊢
  obtain rfl : q = 1-p := by linarith
  have := Q_mix ha hb hp (by linarith)
  convert this using 1 <;> simp <;> ring

/-- **The lower bound.** -/
theorem lower {n : ℕ} (u0 : 0 ≤ u) (u1 : u ≤ U φ α) (h : Fits (n+3) pentagon (rect L (K φ α - u))) : (n+2)*D φ α u + φ ≤ L := by
  obtain ⟨hf, f1, f2, ha, a0⟩ := golden
  obtain ⟨f, hin, hd⟩ := h
  choose c s ε δ o hp using fun i => piece (hin i)
  choose μ hμ hn using fun i => (hp i).middle u0 u1
  have ne : ∀ i, (interior (f i '' pentagon)).Nonempty := fun i => by
    refine ⟨o i, in_interior (hp i).mem ?_⟩
    have ρ0 : 0 < α*(3*φ+1)/5 := by have := mul_pos a0 (by linarith : 0 < 3*φ+1); linarith
    rw [Qo]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simpa using ρ0
  have ord : ∀ i j, i ≠ j → Left (f i '' pentagon) (f j '' pentagon) ∨ Left (f j '' pentagon) (f i '' pentagon) := fun i j hij => by
    obtain ⟨p, q, a1, -⟩ := hμ i
    obtain ⟨p', q', a1', -⟩ := hμ j
    have t := (hp i).turn
    have k := t.all
    have m1 := (hp i).pt (low hf f1 ha t.hu a0)
    have m2 := (hp i).pt (top hf f1 ha t.hu a0)
    have l := (hp i).low; have l' := (hp i).high
    -- a piece is higher than half the rectangle
    have tall : (K φ α - u)/2 < 2*α*(2+φ)/5*c i + s i/2 + α*(3*φ+1)/5*c i := by
      have := mul_nonneg k.a0 (by linarith only [k.C, k.gL] : 0 ≤ c i - 0.95)
      have := mul_nonneg (mul_nonneg k.f0 k.a0) (by linarith only [k.C, k.gL] : 0 ≤ c i - 0.95)
      simp only [K]
      linarith [k.s0, k.aL, k.gL, k.aU, k.gU, k.fL]
    rcases (hp i).hδ with d | d <;> rw [d] at m1 m2 l l'
    · exact order (image_convex (hp i)) (image_convex (hp j)) (ne i) (ne j) (hd i j hij) a1 a1' m1 m2 (by linarith) (by linarith)
    · exact order (image_convex (hp i)) (image_convex (hp j)) (ne i) (ne j) (hd i j hij) a1 a1' m2 m1 (by linarith) (by linarith)
  have D0 : 0 < D φ α u := by
    have r := mul_nonneg (by linarith only [(U_bounds (hp 0).turn.all).2.2.1] : 0 ≤ α*(3*φ+1)/5) u0
    have e : D φ α u = D φ α 0 + 2*(α*(3*φ+1)/5*u) := by simp only [D]; ring
    linarith only [e, r, (start (hp 0).turn).1]
  have := count D0 ord hμ (fun i j h => (hn i _ _ _ _ _ _ (hp j)).1 h) (fun i j h => (hn i _ _ _ _ _ _ (hp j)).2 h)
  linarith

/-- **Three or more pentagons in a lower rectangle.** From 2.26 up to the height at which `Rows.Pentagon.pentagons` begins the chain is still the narrowest packing. -/
theorem pentagons_low (n : ℕ) {H : ℝ} (h1 : 2.26 ≤ H) (h2 : H ≤ √5*φ^2/(1+Real.tan (3*π/10))) :
    IsLeast {L : ℝ | Fits (n+3) pentagon (rect L H)} ((n+2)*(φ^3 - H*Real.tan (3*π/10)) + φ) := by
  obtain ⟨hf, f1, f2, ha, a0⟩ := golden
  rw [ends.1] at h2
  have e : φ^3 - H*Real.tan (3*π/10) = 2*φ+1 - 2*(α*(3*φ+1)/5)*H := by rw [tan54]; linear_combination (φ+1)*hf
  have hK : K φ α = (7*φ+4)*α - 5*(φ+1)/2 := rfl
  obtain ⟨a1, a2⟩ := consts hf f1 f2 ha a0
  have H2 : H ≤ α*(2*φ+1) := by nlinarith
  rw [e]
  constructor
  · have := pack (n+1) h1 H2
    push_cast at this; rwa [show (n:ℝ)+1+1 = n+2 by ring] at this
  · intro L hL
    have := lower (n := n) (L := L) (u := K φ α - H) (by linarith) (by simp only [U]; linarith) (by rw [sub_sub_cancel]; exact hL)
    simp only [D] at this; rwa [sub_sub_cancel] at this

/-- **Three or more pentagons in a rectangle**, for all heights together. -/
theorem pentagons_all (n : ℕ) {H : ℝ} (h1 : 2.26 ≤ H) (h2 : H ≤ φ^3*α) :
    IsLeast {L : ℝ | Fits (n+3) pentagon (rect L H)} ((n+2)*(φ^3 - H*Real.tan (3*π/10)) + φ) := by
  rcases le_total H (√5*φ^2/(1+Real.tan (3*π/10))) with h | h
  · exact pentagons_low n h1 h
  · have := pentagons (n+1) h h2
    push_cast at this; rwa [show (n:ℝ)+1+1 = n+2 by ring] at this

/-- Pentagons in containers of one shape. -/
theorem ratio_low (n : ℕ) {q s : ℝ} (hq : 0 < q) (hs : s*(q + (n+2)*Real.tan (3*π/10)) = (n+2)*φ^3 + φ) (h1 : 2.26 ≤ s) (h2 : s ≤ φ^3*α) :
    IsLeast {s : ℝ | Fits (n+3) pentagon (rect (q*s) s)} s := by
  have main := pentagons_all n h1 h2
  rw [show ((n:ℝ)+2)*(φ^3 - s*Real.tan (3*π/10)) + φ = q*s by linear_combination -hs] at main
  exact Rows.ratio hq main

end Rows.Pentagon.Low
