import Rows.Chain
import Rows.Hexagon
import Pack2.K5
import Mathlib.NumberTheory.Real.GoldenRatio
/-!
# Regular pentagons in a rectangle, for every number of them

The packing is the chain of `Rows/Chain.lean`: a pentagon on the floor, the next one upside down at the ceiling, and so on. In the inequalities `f` is the
golden ratio, `a` is sin 36° and `c`, `s` are the cosine and the sine of a turn between 0° and 18°. Then cos 36° = `f/2`, sin 72° = `f*a` and cos 72° = `(f-1)/2`.
The centre is at distance `a*(3*f+1)/5` from the sides and `2*a*(2+f)/5` from the corners.
-/
open Real Packing Set
namespace Rows.Pentagon

/-! ## The inequalities -/

section
variable {f a c s H b x y : ℝ}

theorem consts (hf : f^2 = f+1) (f1 : 1.618 < f) (f2 : f < 1.6181) (ha : 4*a^2 = 3-f) (a0 : 0 < a) : 0.5877 < a ∧ a < 0.5879 := by
  constructor <;> nlinarith

/-- from 0° to 18° -/
theorem arc (hf : f^2 = f+1) (f1 : 1.618 < f) (f2 : f < 1.6181) (ha : 4*a^2 = 3-f) (hu : c^2+s^2 = 1) (hs : 0 ≤ s) (a0 : 0 < a) (hC : 0 < c)
    (h18 : 0 ≤ (f-1)/2*c - f*a*s) : s ≤ (f-1)/2 ∧ f*a ≤ c ∧ c ≤ 1 ∧ (f*a)^2 = 1-((f-1)/2)^2 := by
  have e : (f*a)^2 = 1-((f-1)/2)^2 := by linear_combination (3/4-f/4)*hf + f^2/4*ha
  have fa : 0 < f*a := by positivity
  have k : (f*a*s)^2 ≤ ((f-1)/2*c)^2 := by
    have : 0 ≤ f*a*s := by positivity
    exact pow_le_pow_left₀ this (by linarith) 2
  have s2 : s^2 ≤ ((f-1)/2)^2 := by
    have : ((f-1)/2*c)^2 - (f*a*s)^2 = ((f-1)/2)^2 - s^2 := by linear_combination ((f-1)/2)^2*hu - s^2*e
    linarith
  have s1 := (sq_le_sq₀ hs (by linarith)).1 s2
  exact ⟨s1, (sq_le_sq₀ fa.le hC.le).1 (by linarith), by nlinarith, e⟩

/-- the left end of the segment under the upper left side: zero at 0°, and at 18° for the least height -/
theorem core2 (hf : f^2 = f+1) (f1 : 1.618 < f) (f2 : f < 1.6181) (ha : 4*a^2 = 3-f) (a0 : 0 < a) (hu : c^2+s^2 = 1) (hs : 0 ≤ s) (hC : 0 < c)
    (h18 : 0 ≤ (f-1)/2*c - f*a*s) (h : (7*f+4)*a - 5*(f+1)/2 ≤ H) :
    0 ≤ s*(f*((f-1)/2*c - f*a*s) - (3*f+1)/2*(f/2) + 2*a*(2+f)/5*H) + (3*f+1)/2*a*(1-c) := by
  obtain ⟨a1, a2⟩ := consts hf f1 f2 ha a0
  obtain ⟨s1, c1, c2, e⟩ := arc hf f1 f2 ha hu hs a0 hC h18
  obtain ⟨X, hX⟩ : ∃ X, X = (f-1)/2*c - f*a*s := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = (1-f*a)*(2*f) := ⟨_, rfl⟩ -- tan 9°
  have rh : (3*f+1)/2*(f/2) - (3*f+1)/2*a*t ≤ 2*a*(2+f)/5*H := by
    have k := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*a*(2+f)/5)
    have : 2*a*(2+f)/5*((7*f+4)*a - 5*(f+1)/2) = (3*f+1)/2*(f/2) - (3*f+1)/2*a*t := by
      rw [ht]; linear_combination (3/4*f^2 - 39/20*f + 2*a - 12/5)*hf + (-3/4*f^3 + 9/20*f^2 + 9/5*f + 4/5)*ha
    linarith
  have x0 : 0 ≤ X := hX ▸ h18
  -- (1+c)·t - s ≤ 2X·(…)
  have q : (1+f*a)*((1+c)*t - s) ≤ 2*X := by
    have e1 : (1+f*a)*((1+c)*t - s) = X + (f-1)/2 - s := by rw [ht, hX]; linear_combination (f^2*c/2 + f^2/2 - f*c - f - c/2 - 1/2)*hf + (-(f^3*c)/2 - f^3/2)*ha
    have e2 : 0 ≤ s*((1-f*a)*(1+c) - (f-1)/2*s) := by
      refine mul_nonneg hs ?_
      nlinarith [mul_nonneg (by nlinarith : 0 ≤ 1-f*a) (sub_nonneg.2 c1), mul_nonneg (by linarith : 0 ≤ (f-1)/2) (sub_nonneg.2 s1)]
    have e3 : (X - ((f-1)/2 - s))*(1+c) = s*((1-f*a)*(1+c) - (f-1)/2*s) := by rw [hX]; linear_combination (f-1)/2*hu
    have : 0 ≤ X - ((f-1)/2 - s) := nonneg_of_mul_nonneg_left (e3 ▸ e2) (by linarith)
    linarith
  have w : 0 ≤ (1+c)*(f*X - (3*f+1)/2*a*t) + (3*f+1)/2*a*s := by
    have p1 := mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ (3*f+1)/2*a)
    have fa : 0.95 < f*a := by nlinarith
    have p2 : (3*f+1)/2*a*2 ≤ (1+f*a)*(1+c)*f := by
      have : 1.9*1.9 ≤ (1+f*a)*(1+c) := by nlinarith
      nlinarith
    have p3 := mul_le_mul_of_nonneg_right p2 x0
    have : 0 ≤ (1+f*a)*((1+c)*(f*X - (3*f+1)/2*a*t) + (3*f+1)/2*a*s) := by linarith
    exact nonneg_of_mul_nonneg_right this (by linarith)
  have z := mul_nonneg hs w
  rw [← hX]
  have : 0 ≤ (1+c)*(s*(f*X - (3*f+1)/2*(f/2) + 2*a*(2+f)/5*H) + (3*f+1)/2*a*(1-c)) := by
    have := mul_le_mul_of_nonneg_left rh (mul_nonneg hs (by linarith : 0 ≤ 1+c))
    have h2 : (1-c)*(1+c) = s*s := by linarith
    have e4 : (1+c)*((3*f+1)/2*a*(1-c)) = (3*f+1)/2*a*(s*s) := by rw [← h2]; ring
    linarith
  exact nonneg_of_mul_nonneg_right this (by linarith)

/-- The five sides, turned by the angle of `c` and `s`, about the centre 0. -/
def Q (f a c s x y : ℝ) : Prop := s*x + -c*y ≤ a*(3*f+1)/5 ∧ (f*a*c+(f-1)/2*s)*x + (f*a*s-(f-1)/2*c)*y ≤ a*(3*f+1)/5 ∧
  (a*c-f/2*s)*x + (f/2*c+a*s)*y ≤ a*(3*f+1)/5 ∧ (-(a*c)-f/2*s)*x + (f/2*c-a*s)*y ≤ a*(3*f+1)/5 ∧
  ((f-1)/2*s-f*a*c)*x + (-((f-1)/2*c)-f*a*s)*y ≤ a*(3*f+1)/5
/-- The same without its boundary. -/
def Qo (f a c s x y : ℝ) : Prop := s*x + -c*y < a*(3*f+1)/5 ∧ (f*a*c+(f-1)/2*s)*x + (f*a*s-(f-1)/2*c)*y < a*(3*f+1)/5 ∧
  (a*c-f/2*s)*x + (f/2*c+a*s)*y < a*(3*f+1)/5 ∧ (-(a*c)-f/2*s)*x + (f/2*c-a*s)*y < a*(3*f+1)/5 ∧
  ((f-1)/2*s-f*a*c)*x + (-((f-1)/2*c)-f*a*s)*y < a*(3*f+1)/5

/-! Four corners: the leftmost, the rightmost, the lowest and the highest. -/

theorem left (hf : f^2 = f+1) (f1 : 1.618 < f) (ha : 4*a^2 = 3-f) (hu : c^2+s^2 = 1) (a0 : 0 < a) : Q f a c s (-(f/2*c) - a*(2*f-1)/5*s) (a*(2*f-1)/5*c - f/2*s) := by
  have af : 0 < a*(f-1.618) := mul_pos a0 (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have e : (s)*(-(f/2*c) - a*(2*f-1)/5*s) + (-c)*(a*(2*f-1)/5*c - f/2*s) = -(a*(2*f-1)/5) := by linear_combination (0)*hf + (0)*ha + ((-2/5)*f*a + (1/5)*a)*hu
    linarith
  · have e : (f*a*c+(f-1)/2*s)*(-(f/2*c) - a*(2*f-1)/5*s) + (f*a*s-(f-1)/2*c)*(a*(2*f-1)/5*c - f/2*s) = -(2*a*(2+f)/5) := by linear_combination ((-7/10)*a)*hf + (0)*ha + ((-7/10)*f^2*a + (3/10)*f*a + (-1/10)*a)*hu
    linarith
  · have e : (a*c-f/2*s)*(-(f/2*c) - a*(2*f-1)/5*s) + (f/2*c+a*s)*(a*(2*f-1)/5*c - f/2*s) = -(a*(2*f-1)/5) := by linear_combination ((1/5)*a)*hf + (0)*ha + ((1/5)*f^2*a + (-3/5)*f*a)*hu
    linarith
  · have e : (-(a*c)-f/2*s)*(-(f/2*c) - a*(2*f-1)/5*s) + (f/2*c-a*s)*(a*(2*f-1)/5*c - f/2*s) = a*(3*f+1)/5 := by linear_combination ((1/5)*a)*hf + (0)*ha + ((1/5)*f^2*a + (2/5)*f*a)*hu
    linarith
  · have e : ((f-1)/2*s-f*a*c)*(-(f/2*c) - a*(2*f-1)/5*s) + (-((f-1)/2*c)-f*a*s)*(a*(2*f-1)/5*c - f/2*s) = a*(3*f+1)/5 := by linear_combination ((3/10)*a)*hf + (0)*ha + ((3/10)*f^2*a + (3/10)*f*a + (-1/10)*a)*hu
    linarith

theorem right (hf : f^2 = f+1) (f1 : 1.618 < f) (ha : 4*a^2 = 3-f) (hu : c^2+s^2 = 1) (a0 : 0 < a) : Q f a c s (f/2*c - a*(2*f-1)/5*s) (a*(2*f-1)/5*c + f/2*s) := by
  have af : 0 < a*(f-1.618) := mul_pos a0 (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have e : (s)*(f/2*c - a*(2*f-1)/5*s) + (-c)*(a*(2*f-1)/5*c + f/2*s) = -(a*(2*f-1)/5) := by linear_combination (0)*hf + (0)*ha + ((-2/5)*f*a + (1/5)*a)*hu
    linarith
  · have e : (f*a*c+(f-1)/2*s)*(f/2*c - a*(2*f-1)/5*s) + (f*a*s-(f-1)/2*c)*(a*(2*f-1)/5*c + f/2*s) = a*(3*f+1)/5 := by linear_combination ((3/10)*a)*hf + (0)*ha + ((3/10)*f^2*a + (3/10)*f*a + (-1/10)*a)*hu
    linarith
  · have e : (a*c-f/2*s)*(f/2*c - a*(2*f-1)/5*s) + (f/2*c+a*s)*(a*(2*f-1)/5*c + f/2*s) = a*(3*f+1)/5 := by linear_combination ((1/5)*a)*hf + (0)*ha + ((1/5)*f^2*a + (2/5)*f*a)*hu
    linarith
  · have e : (-(a*c)-f/2*s)*(f/2*c - a*(2*f-1)/5*s) + (f/2*c-a*s)*(a*(2*f-1)/5*c + f/2*s) = -(a*(2*f-1)/5) := by linear_combination ((1/5)*a)*hf + (0)*ha + ((1/5)*f^2*a + (-3/5)*f*a)*hu
    linarith
  · have e : ((f-1)/2*s-f*a*c)*(f/2*c - a*(2*f-1)/5*s) + (-((f-1)/2*c)-f*a*s)*(a*(2*f-1)/5*c + f/2*s) = -(2*a*(2+f)/5) := by linear_combination ((-7/10)*a)*hf + (0)*ha + ((-7/10)*f^2*a + (3/10)*f*a + (-1/10)*a)*hu
    linarith

theorem low (hf : f^2 = f+1) (f1 : 1.618 < f) (ha : 4*a^2 = 3-f) (hu : c^2+s^2 = 1) (a0 : 0 < a) : Q f a c s (a*(3*f+1)/5*s - c/2) (-(s/2) - a*(3*f+1)/5*c) := by
  have af : 0 < a*(f-1.618) := mul_pos a0 (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have e : (s)*(a*(3*f+1)/5*s - c/2) + (-c)*(-(s/2) - a*(3*f+1)/5*c) = a*(3*f+1)/5 := by linear_combination (0)*hf + (0)*ha + ((3/5)*f*a + (1/5)*a)*hu
    linarith
  · have e : (f*a*c+(f-1)/2*s)*(a*(3*f+1)/5*s - c/2) + (f*a*s-(f-1)/2*c)*(-(s/2) - a*(3*f+1)/5*c) = -(a*(2*f-1)/5) := by linear_combination ((3/10)*a)*hf + (0)*ha + ((3/10)*f^2*a + (-7/10)*f*a + (-1/10)*a)*hu
    linarith
  · have e : (a*c-f/2*s)*(a*(3*f+1)/5*s - c/2) + (f/2*c+a*s)*(-(s/2) - a*(3*f+1)/5*c) = -(2*a*(2+f)/5) := by linear_combination ((-3/10)*a)*hf + (0)*ha + ((-3/10)*f^2*a + (-1/10)*f*a + (-1/2)*a)*hu
    linarith
  · have e : (-(a*c)-f/2*s)*(a*(3*f+1)/5*s - c/2) + (f/2*c-a*s)*(-(s/2) - a*(3*f+1)/5*c) = -(a*(2*f-1)/5) := by linear_combination ((-3/10)*a)*hf + (0)*ha + ((-3/10)*f^2*a + (-1/10)*f*a + (1/2)*a)*hu
    linarith
  · have e : ((f-1)/2*s-f*a*c)*(a*(3*f+1)/5*s - c/2) + (-((f-1)/2*c)-f*a*s)*(-(s/2) - a*(3*f+1)/5*c) = a*(3*f+1)/5 := by linear_combination ((3/10)*a)*hf + (0)*ha + ((3/10)*f^2*a + (3/10)*f*a + (-1/10)*a)*hu
    linarith

theorem top (hf : f^2 = f+1) (f1 : 1.618 < f) (ha : 4*a^2 = 3-f) (hu : c^2+s^2 = 1) (a0 : 0 < a) : Q f a c s (-(2*a*(2+f)/5*s)) (2*a*(2+f)/5*c) := by
  have af : 0 < a*(f-1.618) := mul_pos a0 (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have e : (s)*(-(2*a*(2+f)/5*s)) + (-c)*(2*a*(2+f)/5*c) = -(2*a*(2+f)/5) := by linear_combination (0)*hf + (0)*ha + ((-2/5)*f*a + (-4/5)*a)*hu
    linarith
  · have e : (f*a*c+(f-1)/2*s)*(-(2*a*(2+f)/5*s)) + (f*a*s-(f-1)/2*c)*(2*a*(2+f)/5*c) = -(a*(2*f-1)/5) := by linear_combination ((-1/5)*a)*hf + (0)*ha + ((-1/5)*f^2*a + (-1/5)*f*a + (2/5)*a)*hu
    linarith
  · have e : (a*c-f/2*s)*(-(2*a*(2+f)/5*s)) + (f/2*c+a*s)*(2*a*(2+f)/5*c) = a*(3*f+1)/5 := by linear_combination ((1/5)*a)*hf + (0)*ha + ((1/5)*f^2*a + (2/5)*f*a)*hu
    linarith
  · have e : (-(a*c)-f/2*s)*(-(2*a*(2+f)/5*s)) + (f/2*c-a*s)*(2*a*(2+f)/5*c) = a*(3*f+1)/5 := by linear_combination ((1/5)*a)*hf + (0)*ha + ((1/5)*f^2*a + (2/5)*f*a)*hu
    linarith
  · have e : ((f-1)/2*s-f*a*c)*(-(2*a*(2+f)/5*s)) + (-((f-1)/2*c)-f*a*s)*(2*a*(2+f)/5*c) = -(a*(2*f-1)/5) := by linear_combination ((-1/5)*a)*hf + (0)*ha + ((-1/5)*f^2*a + (-1/5)*f*a + (2/5)*a)*hu
    linarith

/-- The sizes of everything that occurs. -/
theorem sizes (hf : f^2 = f+1) (f1 : 1.618 < f) (f2 : f < 1.6181) (ha : 4*a^2 = 3-f) (a0 : 0 < a) (hu : c^2+s^2 = 1) (hs : 0 ≤ s) (hC : 0 < c)
    (h18 : 0 ≤ (f-1)/2*c - f*a*s) (h : (7*f+4)*a - 5*(f+1)/2 ≤ H) (h' : H ≤ a*(2*f+1)) :
    (0.5877 < a ∧ a < 0.5879 ∧ 0.9508 < f*a ∧ 0.9508 < c ∧ c ≤ 1 ∧ s ≤ 0.3091) ∧ (2.4617 ≤ H ∧ H ≤ 2.4905 ∧ 0.688 ≤ a*(3*f+1)/5 ∧ 1.6936 ≤ a*(3*f+1)/5*H) ∧
    0.769 ≤ f/2*c ∧ a*s ≤ 0.1818 ∧ 0 ≤ a*s := by
  obtain ⟨a1, a2⟩ := consts hf f1 f2 ha a0
  obtain ⟨s1, c1, c2, -⟩ := arc hf f1 f2 ha hu hs a0 hC h18
  have fa : 0.9508 < f*a := by
    have : 1.618*0.5877 ≤ f*a := mul_le_mul f1.le a1.le (by norm_num) (by linarith only [f1])
    linarith only [this]
  have c0 := fa.trans_le c1
  have s2 : s ≤ 0.3091 := by linarith only [s1, f2]
  have H1 : 2.4617 ≤ H := by
    have : 15.326*0.5877 ≤ (7*f+4)*a := mul_le_mul (by linarith only [f1]) a1.le (by norm_num) (by linarith only [f1])
    linarith only [this, h, f2]
  have H2 : H ≤ 2.4905 := by
    have : a*(2*f+1) ≤ 0.5879*4.2362 := mul_le_mul a2.le (by linarith only [f2]) (by linarith only [f1]) (by norm_num)
    linarith only [this, h']
  have ρ1 : 0.688 ≤ a*(3*f+1)/5 := by
    have : 0.5877*5.854 ≤ a*(3*f+1) := mul_le_mul a1.le (by linarith only [f1]) (by norm_num) a0.le
    linarith only [this]
  refine ⟨⟨a1, a2, fa, c0, c2, s2⟩, ⟨H1, H2, ρ1, ?_⟩, ?_, ?_, mul_nonneg a0.le hs⟩
  · have : 0.688*2.4617 ≤ a*(3*f+1)/5*H := mul_le_mul ρ1 H1 (by norm_num) (by linarith only [ρ1])
    linarith only [this]
  · have : 0.809*0.9508 ≤ f/2*c := mul_le_mul (by linarith only [f1]) c0.le (by norm_num) (by linarith only [f1])
    linarith only [this]
  · have : a*s ≤ 0.5879*0.3091 := mul_le_mul a2.le s2 hs (by norm_num)
    linarith only [this]

/-- the sides underneath and at the lower right -/
theorem side01 (hf : f^2 = f+1) (f1 : 1.618 < f) (f2 : f < 1.6181) (ha : 4*a^2 = 3-f) (a0 : 0 < a) (hu : c^2+s^2 = 1) (hs : 0 ≤ s) (hC : 0 < c)
    (h18 : 0 ≤ (f-1)/2*c - f*a*s) (h : (7*f+4)*a - 5*(f+1)/2 ≤ H) (h' : H ≤ a*(2*f+1))
    (b2 : 2*a*(2+f)/5*c - H/2 ≤ b) : s*((3*f+1)/2 - a*(3*f+1)/5*H - (f/2*c + a*(2*f-1)/5*s)) + -c*b < a*(3*f+1)/5 ∧
      (f*a*c+(f-1)/2*s)*((3*f+1)/2 - a*(3*f+1)/5*H - (f/2*c + a*(2*f-1)/5*s)) + (f*a*s-(f-1)/2*c)*b ≤ a*(3*f+1)/5 := by
  obtain ⟨⟨a1, a2, fa, c0, c2, s2⟩, ⟨H1, H2, ρ1, ρH⟩, fc, as1, as0⟩ := sizes hf f1 f2 ha a0 hu hs hC h18 h h'
  have p1 : ((3*f+1)/2 - a*(3*f+1)/5*H - (f/2*c + a*(2*f-1)/5*s)) ≤ 0.465 := by
    have : 0 ≤ a*(2*f-1)/5*s := mul_nonneg (div_nonneg (mul_nonneg a0.le (by linarith only [f1])) (by norm_num)) hs
    linarith only [this, fc, ρH, f2]
  have t1 : H/2 - 2*a*(2+f)/5*c ≤ 0.4367 := by
    have r1 : 0.5877*3.618 ≤ a*(2+f) := mul_le_mul a1.le (by linarith only [f1]) (by norm_num) a0.le
    have : 0.8505*0.9508 ≤ 2*a*(2+f)/5*c := mul_le_mul (by linarith only [r1]) c0.le (by norm_num) (by linarith only [r1])
    linarith only [this, H2]
  generalize ((3*f+1)/2 - a*(3*f+1)/5*H - (f/2*c + a*(2*f-1)/5*s)) = p at p1 ⊢
  constructor
  · have u1 := mul_le_mul_of_nonneg_left p1 hs
    have u2 := mul_le_mul_of_nonneg_left b2 hC.le
    have u3 := mul_le_mul_of_nonneg_left t1 hC.le
    linarith only [u1, u2, u3, ρ1, c2, s2]
  · have e18 : (f*a)^2 + ((f-1)/2)^2 = 1 := by linear_combination (3/4-f/4)*hf + f^2/4*ha
    have Y1 : f*a*c+(f-1)/2*s ≤ 1 := by linarith only [sq_nonneg (c-f*a), sq_nonneg (s-(f-1)/2), hu, e18]
    have Y0 : 0 ≤ f*a*c+(f-1)/2*s := add_nonneg (mul_nonneg (by linarith only [fa]) hC.le) (mul_nonneg (by linarith only [f1]) hs)
    have X1 : (f-1)/2*c - f*a*s ≤ 0.3091 := by
      have := mul_nonneg (by linarith only [fa] : 0 ≤ f*a) hs
      have := mul_le_mul_of_nonneg_left c2 (by linarith only [f1] : 0 ≤ (f-1)/2)
      linarith only [this, ‹0 ≤ f*a*s›, f2]
    have u1 := mul_le_mul_of_nonneg_left p1 Y0
    have u2 := mul_le_mul_of_nonneg_left b2 h18
    have u3 := mul_le_mul_of_nonneg_left t1 h18
    linarith only [u1, u2, u3, ρ1, Y1, X1]

/-- the side at the upper right -/
theorem side2 (hf : f^2 = f+1) (f1 : 1.618 < f) (f2 : f < 1.6181) (ha : 4*a^2 = 3-f) (a0 : 0 < a) (hu : c^2+s^2 = 1) (hs : 0 ≤ s) (hC : 0 < c)
    (h18 : 0 ≤ (f-1)/2*c - f*a*s) (h : (7*f+4)*a - 5*(f+1)/2 ≤ H) (h' : H ≤ a*(2*f+1))
    (b1 : b ≤ H/2 - a*(3*f+1)/5*c - s/2) : (a*c-f/2*s)*((3*f+1)/2 - a*(3*f+1)/5*H - (f/2*c + a*(2*f-1)/5*s)) + (f/2*c+a*s)*b ≤ a*(3*f+1)/5 := by
  obtain ⟨⟨a1, a2, fa, c0, c2, s2⟩, ⟨H1, H2, ρ1, ρH⟩, fc, as1, as0⟩ := sizes hf f1 f2 ha a0 hu hs hC h18 h h'
  have e : a*(3*f+1)/5 - ((a*c-f/2*s)*((3*f+1)/2 - a*(3*f+1)/5*H - (f/2*c + a*(2*f-1)/5*s)) + (f/2*c+a*s)*(H/2 - a*(3*f+1)/5*c - s/2)) =
      s*((f-1)/2*c - f*a*s + (3*f+1)/2*(f/2) - 2*a*(2+f)/5*H) + (3*f+1)/2*a*(1-c) := by linear_combination ((-1/2)*a*s^2 + (-3/10)*a*s*H + (3/10)*a + (-1/2)*c*s + (-3/20)*c*H)*hf + ((1/4)*f*c*s + (3/20)*f*c*H + (1/20)*c*H)*ha + ((3/10)*f^2*a + (3/5)*f*a)*hu
  have u1 : 2*a*(2+f)/5*H ≤ (3*f+1)/2*(f/2) := by
    have k := mul_le_mul_of_nonneg_left h' (div_nonneg (mul_nonneg (mul_nonneg two_pos.le a0.le) (by linarith only [f1])) (by norm_num) : 0 ≤ 2*a*(2+f)/5)
    have e1 : 2*a*(2+f)/5*(a*(2*f+1)) = (2*f+1)/2 := by linear_combination ((-1/5)*f + (-1/10))*hf + ((1/5)*f^2 + (1/2)*f + (1/5))*ha + (0)*hu
    have e2 : (3*f+1)/2*(f/2) = f+3/4 := by linear_combination 3/4*hf
    linarith only [k, e1, e2, f1]
  have u2 := mul_nonneg hs (by linarith only [h18, u1] : 0 ≤ (f-1)/2*c - f*a*s + (3*f+1)/2*(f/2) - 2*a*(2+f)/5*H)
  have u3 : 0 ≤ (3*f+1)/2*a*(1-c) := mul_nonneg (mul_nonneg (by linarith only [f1]) a0.le) (by linarith only [c2])
  have u4 := mul_le_mul_of_nonneg_left b1 (by linarith only [fc, as0] : 0 ≤ f/2*c+a*s)
  linarith only [e, u2, u3, u4]

/-- the side at the upper left -/
theorem side3 (hf : f^2 = f+1) (f1 : 1.618 < f) (f2 : f < 1.6181) (ha : 4*a^2 = 3-f) (a0 : 0 < a) (hu : c^2+s^2 = 1) (hs : 0 ≤ s) (hC : 0 < c)
    (h18 : 0 ≤ (f-1)/2*c - f*a*s) (h : (7*f+4)*a - 5*(f+1)/2 ≤ H) (h' : H ≤ a*(2*f+1))
    (b1 : b ≤ H/2 - a*(3*f+1)/5*c - s/2) : (-(a*c)-f/2*s)*(f/2*c - a*(2*f-1)/5*s - ((3*f+1)/2 - a*(3*f+1)/5*H)) + (f/2*c-a*s)*b ≤ a*(3*f+1)/5 := by
  obtain ⟨-, -, fc, as1, as0⟩ := sizes hf f1 f2 ha a0 hu hs hC h18 h h'
  have k := core2 hf f1 f2 ha a0 hu hs hC h18 h
  have e : a*(3*f+1)/5 - ((-(a*c)-f/2*s)*(f/2*c - a*(2*f-1)/5*s - ((3*f+1)/2 - a*(3*f+1)/5*H)) + (f/2*c-a*s)*(H/2 - a*(3*f+1)/5*c - s/2)) =
      s*(f*((f-1)/2*c - f*a*s) - (3*f+1)/2*(f/2) + 2*a*(2+f)/5*H) + (3*f+1)/2*a*(1-c) := by linear_combination ((1/2)*a*s^2 + (3/10)*a*s*H + (3/10)*a + (-3/20)*c*H)*hf + ((-1/4)*f*c*s + (3/20)*f*c*H + (1/20)*c*H)*ha + ((3/10)*f^2*a + (3/5)*f*a)*hu
  have u4 := mul_le_mul_of_nonneg_left b1 (by linarith only [as1, fc] : 0 ≤ f/2*c-a*s)
  linarith only [e, k, u4]

/-- the side at the lower left -/
theorem side4 (hf : f^2 = f+1) (f1 : 1.618 < f) (f2 : f < 1.6181) (ha : 4*a^2 = 3-f) (a0 : 0 < a) (hu : c^2+s^2 = 1) (hs : 0 ≤ s) (hC : 0 < c)
    (h18 : 0 ≤ (f-1)/2*c - f*a*s) (h : (7*f+4)*a - 5*(f+1)/2 ≤ H) (h' : H ≤ a*(2*f+1))
    (b2 : 2*a*(2+f)/5*c - H/2 ≤ b) : ((f-1)/2*s-f*a*c)*(f/2*c - a*(2*f-1)/5*s - ((3*f+1)/2 - a*(3*f+1)/5*H)) + (-((f-1)/2*c)-f*a*s)*b ≤ a*(3*f+1)/5 := by
  obtain ⟨⟨a1, a2, fa, c0, c2, s2⟩, ⟨H1, H2, ρ1, ρH⟩, fc, as1, as0⟩ := sizes hf f1 f2 ha a0 hu hs hC h18 h h'
  have e : a*(3*f+1)/5 - (((f-1)/2*s-f*a*c)*(f/2*c - a*(2*f-1)/5*s - ((3*f+1)/2 - a*(3*f+1)/5*H)) + (-((f-1)/2*c)-f*a*s)*(2*a*(2+f)/5*c - H/2)) =
      ((f-1)/2*c - f*a*s)*(s - (3*f+1)/2*a + f/2*H) + (1-(f*a*c+(f-1)/2*s))*((3*f+1)/2*(f/2) - a*(2*f-1)/5*H) + a*(2*f-1)/5*(H-((7*f+4)*a - 5*(f+1)/2)) := by
    linear_combination ((3/4)*f*a*c + (-1/20)*f*c*H + (3/4)*f*s + (-7/10)*f + (1/4)*a*c + (-1/2)*a*s^2 + (-3/10)*a + (-1/2)*c*s + (-1/4)*c*H + (1/4)*s + (3/5))*hf + ((1/20)*f^2*c*H + (-3/8)*f^2*s + (7/10)*f^2 + (1/4)*f*c*s + (1/10)*f*c*H + (-1/8)*f*s + (1/20)*f + (-1/5))*ha + ((7/10)*f^2*a + (1/5)*f*a + (-2/5)*a)*hu
  have e18 : (f*a)^2 + ((f-1)/2)^2 = 1 := by linear_combination (3/4-f/4)*hf + f^2/4*ha
  have Y1 : f*a*c+(f-1)/2*s ≤ 1 := by linarith only [sq_nonneg (c-f*a), sq_nonneg (s-(f-1)/2), hu, e18]
  have u1 : (3*f+1)/2*a ≤ 2.92715*0.5879 := mul_le_mul (by linarith only [f2]) a2.le a0.le (by norm_num)
  have u2 : 0.809*2.4617 ≤ f/2*H := mul_le_mul (by linarith only [f1]) H1 (by norm_num) (by linarith only [f1])
  have g0 : 0 ≤ a*(2*f-1)/5 := div_nonneg (mul_nonneg a0.le (by linarith only [f1])) (by norm_num)
  have g1 : a*(2*f-1) ≤ 0.5879*2.2362 := mul_le_mul a2.le (by linarith only [f2]) (by linarith only [f1]) (by norm_num)
  have u3 : a*(2*f-1)/5*H ≤ 0.263*2.4905 := mul_le_mul (by linarith only [g1]) H2 (by linarith only [H1]) (by norm_num)
  have e2 : (3*f+1)/2*(f/2) = f+3/4 := by linear_combination 3/4*hf
  have v1 := mul_nonneg h18 (by linarith only [u1, u2, hs] : 0 ≤ s - (3*f+1)/2*a + f/2*H)
  have v2 := mul_nonneg (by linarith only [Y1] : 0 ≤ 1-(f*a*c+(f-1)/2*s)) (by linarith only [e2, u3, f1] : 0 ≤ (3*f+1)/2*(f/2) - a*(2*f-1)/5*H)
  have v3 := mul_nonneg g0 (sub_nonneg.2 h)
  have u4 := mul_le_mul_of_nonpos_left b2 (by linarith only [mul_nonneg (by linarith only [f1] : 0 ≤ (f-1)/2) hC.le, mul_nonneg (by linarith only [fa] : 0 ≤ f*a) hs] : -((f-1)/2*c)-f*a*s ≤ 0)
  linarith only [e, v1, v2, v3, u4]

/-- **The segment.** It runs from `e` left of the right end of the piece to `e` right of its left end, where `e = (3*f+1)/2 - a*(3*f+1)/5*H`. -/
theorem cover (hf : f^2 = f+1) (f1 : 1.618 < f) (f2 : f < 1.6181) (ha : 4*a^2 = 3-f) (a0 : 0 < a) (hu : c^2+s^2 = 1) (hs : 0 ≤ s) (hC : 0 < c)
    (h18 : 0 ≤ (f-1)/2*c - f*a*s) (h : (7*f+4)*a - 5*(f+1)/2 ≤ H) (h' : H ≤ a*(2*f+1))
    (b1 : b ≤ H/2 - a*(3*f+1)/5*c - s/2) (b2 : 2*a*(2+f)/5*c - H/2 ≤ b)
    (x1 : f/2*c - a*(2*f-1)/5*s - ((3*f+1)/2 - a*(3*f+1)/5*H) < x) (x2 : x < (3*f+1)/2 - a*(3*f+1)/5*H - (f/2*c + a*(2*f-1)/5*s)) : Qo f a c s x b := by
  obtain ⟨⟨a1, a2, fa, c0, c2, s2⟩, -, fc, as1, as0⟩ := sizes hf f1 f2 ha a0 hu hs hC h18 h h'
  obtain ⟨q0, q1⟩ := side01 hf f1 f2 ha a0 hu hs hC h18 h h' b2
  have q2 := side2 hf f1 f2 ha a0 hu hs hC h18 h h' b1
  have q3 := side3 hf f1 f2 ha a0 hu hs hC h18 h h' b1
  have q4 := side4 hf f1 f2 ha a0 hu hs hC h18 h h' b2
  have ac : 0.5877*0.9508 ≤ a*c := mul_le_mul a1.le c0.le (by norm_num) a0.le
  have fs : f/2*s ≤ 0.80905*0.3091 := mul_le_mul (by linarith only [f2]) s2 hs (by norm_num)
  have fs0 : 0 ≤ f/2*s := mul_nonneg (by linarith only [f1]) hs
  have ss : (f-1)/2*s ≤ 0.31*0.3091 := mul_le_mul (by linarith only [f2]) s2 hs (by norm_num)
  have ss0 : 0 ≤ (f-1)/2*s := mul_nonneg (by linarith only [f1]) hs
  have cc : 0.9508*0.9508 ≤ f*a*c := mul_le_mul fa.le c0.le (by norm_num) (by linarith only [fa])
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linarith only [mul_le_mul_of_nonneg_left x2.le hs, q0]
  · linarith only [mul_lt_mul_of_pos_left x2 (by linarith only [cc, ss0] : 0 < f*a*c+(f-1)/2*s), q1]
  · linarith only [mul_lt_mul_of_pos_left x2 (by linarith only [ac, fs] : 0 < a*c-f/2*s), q2]
  · linarith only [mul_lt_mul_of_neg_left x1 (by linarith only [ac, fs0] : -(a*c)-f/2*s < 0), q3]
  · linarith only [mul_lt_mul_of_neg_left x1 (by linarith only [cc, ss] : (f-1)/2*s-f*a*c < 0), q4]
end

/-! ## Pentagons in coordinates -/

local notation "φ" => goldenRatio
/-- sin 36° -/
local notation "α" => sin (π/5)

theorem golden : φ^2 = φ+1 ∧ 1.618 < φ ∧ φ < 1.6181 ∧ 4*α^2 = 3-φ ∧ 0 < α := by
  have h5 : √5^2 = 5 := sq_sqrt (by norm_num)
  have g1 : 2.236 < √5 := by rw [lt_sqrt (by norm_num)]; norm_num
  have g2 : √5 < 2.2361 := by rw [sqrt_lt' (by norm_num)]; norm_num
  have e : φ = (1+√5)/2 := rfl
  have hc := cos_pi_div_five
  have hu := sin_sq_add_cos_sq (π/5)
  refine ⟨by rw [e]; linear_combination h5/4, by linarith, by linarith, ?_, sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])⟩
  rw [hc] at hu; rw [e]; linear_combination 4*hu - h5/4

theorem cos36 : cos (π/5) = φ/2 := by rw [cos_pi_div_five]; change _ = (1+√5)/2/2; ring

/-- The five sides after a turn by `t`, with an index that runs over all integers. -/
def E (t x y : ℝ) : Prop := ∀ k : ℤ, x*sin (k*(2*π/5)+t) - y*cos (k*(2*π/5)+t) ≤ α*(3*φ+1)/5

theorem fifths : (cos (2*π/5) = (φ-1)/2 ∧ sin (2*π/5) = φ*α) ∧ (cos (2*(2*π/5)) = -(φ/2) ∧ sin (2*(2*π/5)) = α) ∧
    (cos (3*(2*π/5)) = -(φ/2) ∧ sin (3*(2*π/5)) = -α) ∧ (cos (4*(2*π/5)) = (φ-1)/2 ∧ sin (4*(2*π/5)) = -(φ*α)) := by
  obtain ⟨hf, -, -, -, -⟩ := golden
  have c1 : cos (2*π/5) = (φ-1)/2 := by rw [show 2*π/5 = 2*(π/5) by ring, cos_two_mul, cos36]; linear_combination hf/2
  have s1 : sin (2*π/5) = φ*α := by rw [show 2*π/5 = 2*(π/5) by ring, sin_two_mul, cos36]; ring
  refine ⟨⟨c1, s1⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [show 2*(2*π/5) = π-π/5 by ring, cos_pi_sub, cos36]
  · rw [show 2*(2*π/5) = π-π/5 by ring, sin_pi_sub]
  · rw [show 3*(2*π/5) = π/5+π by ring, cos_add_pi, cos36]
  · rw [show 3*(2*π/5) = π/5+π by ring, sin_add_pi]
  · rw [show 4*(2*π/5) = 2*π-2*π/5 by ring, cos_two_pi_sub, c1]
  · rw [show 4*(2*π/5) = 2*π-2*π/5 by ring, sin_two_pi_sub, s1]

theorem E_iff (t x y : ℝ) : E t x y ↔ Q φ α (cos t) (sin t) x y := by
  obtain ⟨⟨c1, s1⟩, ⟨c2, s2⟩, ⟨c3, s3⟩, c4, s4⟩ := fifths
  have v : ∀ κ, x*sin (κ+t) - y*cos (κ+t) = (sin κ*cos t+cos κ*sin t)*x + (sin κ*sin t-cos κ*cos t)*y := fun κ => by rw [sin_add, cos_add]; ring
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
    rw [v] at h0 h1 h2 h3 h4
    push_cast at h0 h1 h2 h3 h4
    rw [zero_mul, sin_zero, cos_zero] at h0
    rw [one_mul, s1, c1] at h1
    rw [s2, c2] at h2; rw [s3, c3] at h3; rw [s4, c4] at h4
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩ k
    have e : (k:ℝ)*(2*π/5)+t = ((k%5 : ℤ):ℝ)*(2*π/5)+t + ((k/5 : ℤ):ℝ)*(2*π) := by
      have : (k:ℝ) = 5*((k/5 : ℤ):ℝ) + ((k%5 : ℤ):ℝ) := by exact_mod_cast (Int.mul_ediv_add_emod k 5).symm
      conv_lhs => rw [this]
      ring
    rw [e, sin_add_int_mul_two_pi, cos_add_int_mul_two_pi, v]
    have r0 := Int.emod_nonneg k (by norm_num : (5:ℤ) ≠ 0)
    have r5 := Int.emod_lt_of_pos k (by norm_num : (0:ℤ) < 5)
    generalize k%5 = r at r0 r5 ⊢
    interval_cases r <;> push_cast
    · rw [zero_mul, sin_zero, cos_zero]; linarith
    · rw [one_mul, s1, c1]; linarith
    · rw [s2, c2]; linarith
    · rw [s3, c3]; linarith
    · rw [s4, c4]; linarith

theorem mem (z : ℂ) : z ∈ pentagon ↔ Q φ α 1 0 z.re z.im := by
  obtain ⟨⟨c1, s1⟩, ⟨c2, s2⟩, ⟨c3, s3⟩, c4, s4⟩ := fifths
  obtain ⟨hf, f1, f2, ha, a0⟩ := golden
  have ht : 1/(2*Real.tan (π/5)) = α*(3*φ+1)/5 := by
    rw [tan_eq_sin_div_cos, cos36, show 2*(α/(φ/2)) = 4*α/φ by rw [div_div_eq_mul_div]; ring, one_div_div, div_eq_iff (by linarith)]
    linear_combination 3/5*hf - (3*φ+1)/5*ha
  have e : z ∈ pentagon ↔ ∀ k : Fin 5, z.re*sin ((k:ℕ)*(2*π/5)) - z.im*cos ((k:ℕ)*(2*π/5)) ≤ α*(3*φ+1)/5 := by
    simp only [pentagon, Set.mem_ofPred_eq, ht, cos_sub_pi_div_two, sin_sub_pi_div_two]
    refine forall_congr' fun k => ?_
    rw [show 2*π*(k:ℕ)/5 = (k:ℕ)*(2*π/5) by ring]; constructor <;> intro h <;> linarith
  rw [e]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3:Fin 5):ℕ) = 3 from rfl, show ((4:Fin 5):ℕ) = 4 from rfl] at h0 h1 h2 h3 h4
    push_cast at h0 h1 h2 h3 h4
    rw [zero_mul, sin_zero, cos_zero] at h0
    rw [one_mul, s1, c1] at h1
    rw [s2, c2] at h2; rw [s3, c3] at h3; rw [s4, c4] at h4
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩ k
    fin_cases k <;> push_cast
    · rw [zero_mul, sin_zero, cos_zero]; linarith
    · rw [one_mul, s1, c1]; linarith
    · rw [s2, c2]; linarith
    · rw [s3, c3]; linarith
    · rw [s4, c4]; linarith

theorem E_mirror (t x y : ℝ) : E (-t) x y ↔ E t (-x) y := by
  have main : ∀ t x y, E t x y → E (-t) (-x) y := fun t x y h k => by
    have := h (-k)
    rw [show (k:ℝ)*(2*π/5)+-t = -(((-k:ℤ):ℝ)*(2*π/5)+t) by push_cast; ring, sin_neg, cos_neg]; linarith
  constructor <;> intro h
  · have := main _ _ _ h; rwa [neg_neg] at this
  · have := main _ _ _ h; rwa [neg_neg] at this

/-- Every turn is a turn by at most 18° after a reflection from left to right, from top to bottom, or both. -/
theorem sector (t : ℝ) : ∃ θ ε δ : ℝ, 0 ≤ θ ∧ θ ≤ π/10 ∧ (ε = 1 ∨ ε = -1) ∧ (δ = 1 ∨ δ = -1) ∧ ∀ x y, E t x y ↔ E θ (ε*x) (δ*y) := by
  have p := pi_pos
  -- to at most 18° on either side
  obtain ⟨u, σ, hu, hσ, h⟩ : ∃ u σ : ℝ, |u| ≤ π/10 ∧ (σ = 1 ∨ σ = -1) ∧ ∀ x y, E t x y ↔ E u (σ*x) (σ*y) := by
    have near := abs_sub_round (t/(π/5))
    have hu : |t - round (t/(π/5))*(π/5)| ≤ π/10 := by
      have : t - round (t/(π/5))*(π/5) = (t/(π/5) - round (t/(π/5)))*(π/5) := by field_simp
      rw [this, abs_mul, abs_of_pos (by positivity : 0 < π/5)]
      nlinarith
    generalize round (t/(π/5)) = m at hu
    rcases Int.even_or_odd' m with ⟨j, hj | hj⟩
    · refine ⟨_, 1, hu, Or.inl rfl, fun x y => ?_⟩
      rw [one_mul, one_mul, hj]
      have e : ∀ k : ℤ, ((k:ℤ):ℝ)*(2*π/5) + (t - ((2*j:ℤ):ℝ)*(π/5)) = ((k-j:ℤ):ℝ)*(2*π/5) + t := fun k => by push_cast; ring
      constructor <;> intro h k
      · rw [e]; exact h _
      · have := h (k+j); rw [e] at this; rwa [show k+j-j = k by ring] at this
    · refine ⟨_, -1, hu, Or.inr rfl, fun x y => ?_⟩
      rw [hj]
      have e : ∀ k : ℤ, ((k:ℤ):ℝ)*(2*π/5) + (t - ((2*j+1:ℤ):ℝ)*(π/5)) = ((k-j+2:ℤ):ℝ)*(2*π/5) + t - π := fun k => by push_cast; ring
      constructor <;> intro h k
      · rw [e, sin_sub_pi, cos_sub_pi]; linarith [h (k-j+2)]
      · have := h (k+j-2); rw [e, sin_sub_pi, cos_sub_pi, show k+j-2-j+2 = k by ring] at this; linarith
  rcases le_total 0 u with h0 | h0
  · exact ⟨u, σ, σ, h0, (le_abs_self u).trans hu, hσ, hσ, h⟩
  · refine ⟨-u, -σ, σ, by linarith, (neg_le_abs u).trans hu, by rcases hσ with rfl | rfl <;> simp, hσ, fun x y => ?_⟩
    rw [h, neg_mul, ← E_mirror, neg_neg]

/-- A placed pentagon in coordinates. -/
theorem placed (f : ℂ ≃ᵢ ℂ) : ∃ c s ε δ : ℝ, ∃ o : ℂ, c^2+s^2 = 1 ∧ 0 ≤ s ∧ 0 < c ∧ 0 ≤ (φ-1)/2*c - φ*α*s ∧ (ε = 1 ∨ ε = -1) ∧ (δ = 1 ∨ δ = -1) ∧
    ∀ z, z ∈ f '' pentagon ↔ Q φ α c s (ε*(z.re-o.re)) (δ*(z.im-o.im)) := by
  have p := pi_pos
  obtain ⟨b, t, o, h⟩ := iso_move f
  obtain ⟨θ, ε, δ, t0, t1, hε, hδ, hE⟩ := sector t
  refine ⟨cos θ, sin θ, ε, δ, ⟨o.1, o.2⟩, by linarith [sin_sq_add_cos_sq θ], sin_nonneg_of_nonneg_of_le_pi t0 (by linarith), cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩, ?_, hε, hδ, fun z => ?_⟩
  · obtain ⟨⟨c1, s1⟩, -⟩ := fifths
    rw [← c1, ← s1, ← cos_add]
    exact cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  rw [← E_iff]
  change _ ↔ E θ (ε*(z.re-o.1)) (δ*(z.im-o.2))
  rw [← hE]
  have ht := sin_sq_add_cos_sq t
  have key : ∀ w, z = f w → (E t (z.re-o.1) (z.im-o.2) ↔ w ∈ pentagon) := by
    rintro w rfl
    have hw := h w
    simp only [xy_apply, Oct4.move, Prod.mk.injEq] at hw
    rw [show (f w).re - o.1 = cos t*(if b then -w.re else w.re) - sin t*w.im by linarith [hw.1], show (f w).im - o.2 = sin t*(if b then -w.re else w.re) + cos t*w.im by linarith [hw.2]]
    generalize hX : (if b then -w.re else w.re) = X
    have e : E t (cos t*X - sin t*w.im) (sin t*X + cos t*w.im) ↔ E 0 X w.im := by
      refine forall_congr' fun k => ?_
      rw [add_zero, show (cos t*X - sin t*w.im)*sin (k*(2*π/5)+t) - (sin t*X + cos t*w.im)*cos (k*(2*π/5)+t) = X*sin (k*(2*π/5)) - w.im*cos (k*(2*π/5)) by
        rw [sin_add, cos_add]; linear_combination (X*sin (k*(2*π/5)) - w.im*cos (k*(2*π/5)))*ht]
    rw [e, mem]
    have e0 := E_iff 0 w.re w.im
    rw [cos_zero, sin_zero] at e0
    rw [← e0]
    cases b
    · simp only [Bool.false_eq_true, ite_false] at hX; rw [hX]
    · simp only [ite_true] at hX; rw [← hX, ← E_mirror, neg_zero]
  constructor
  · rintro ⟨w, hw, rfl⟩; exact (key w rfl).2 hw
  · intro hz; exact ⟨f.symm z, (key _ (by simp)).1 hz, by simp⟩

theorem in_interior {A : Set ℂ} {f a c s ε δ : ℝ} {o : ℂ} (h : ∀ z, z ∈ A ↔ Q f a c s (ε*(z.re-o.re)) (δ*(z.im-o.im))) {z : ℂ}
    (hz : Qo f a c s (ε*(z.re-o.re)) (δ*(z.im-o.im))) : z ∈ interior A := by
  refine mem_interior.2 ⟨{z | Qo f a c s (ε*(z.re-o.re)) (δ*(z.im-o.im))}, fun w hw => (h w).2 ⟨hw.1.le, hw.2.1.le, hw.2.2.1.le, hw.2.2.2.1.le, hw.2.2.2.2.le⟩, ?_, hz⟩
  have cr := Complex.continuous_re; have ci := Complex.continuous_im
  have op : ∀ p q : ℝ, IsOpen {z : ℂ | p*(ε*(z.re-o.re)) + q*(δ*(z.im-o.im)) < a*(3*f+1)/5} := fun p q => isOpen_lt (by fun_prop) continuous_const
  exact (op _ _).inter ((op _ _).inter ((op _ _).inter ((op _ _).inter (op _ _))))

/-- **The middle chord.** Every pentagon in the rectangle has a segment as `row_bound` asks for it. -/
theorem chord {L H : ℝ} (h : (7*φ+4)*α - 5*(φ+1)/2 ≤ H) (h' : H ≤ α*(2*φ+1)) (f : ℂ ≃ᵢ ℂ) (hin : f '' pentagon ⊆ rect L H) :
    ∃ x x', x + (2*φ+1 - 2*(α*(3*φ+1)/5)*H) ≤ x' ∧ (3*φ+1)/2 - α*(3*φ+1)/5*H ≤ x' ∧ x ≤ L - ((3*φ+1)/2 - α*(3*φ+1)/5*H) ∧
      ∀ t, x < t → t < x' → (⟨t, H/2⟩ : ℂ) ∈ interior (f '' pentagon) := by
  obtain ⟨hf, f1, f2, ha, a0⟩ := golden
  obtain ⟨c, s, ε, δ, o, hu, hs, hC, h18, hε, hδ, hP⟩ := placed f
  obtain ⟨-, -, c1, -⟩ := arc hf f1 f2 ha hu hs a0 hC h18
  -- measured from the walls on the other side where the piece is reflected
  have pt : ∀ x y, Q φ α c s x y → (0 ≤ o.re + ε*x ∧ o.re + ε*x ≤ L) ∧ 0 ≤ o.im + δ*y ∧ o.im + δ*y ≤ H := by
    intro x y hq
    have : (⟨o.re+ε*x, o.im+δ*y⟩ : ℂ) ∈ f '' pentagon := (hP _).2 (by
      rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> simpa using hq)
    obtain ⟨p1, p2, p3, p4⟩ := hin this
    exact ⟨⟨p1, p2⟩, p3, p4⟩
  obtain ⟨⟨l1, l2⟩, -⟩ := pt _ _ (left hf f1 ha hu a0)
  obtain ⟨⟨r1, r2⟩, -⟩ := pt _ _ (right hf f1 ha hu a0)
  obtain ⟨-, d1, d2⟩ := pt _ _ (low hf f1 ha hu a0)
  obtain ⟨-, u1, u2⟩ := pt _ _ (top hf f1 ha hu a0)
  have cov := fun x b => cover (b := b) (x := x) hf f1 f2 ha a0 hu hs hC h18 h h'
  have hb1 : δ*(H/2-o.im) ≤ H/2 - α*(3*φ+1)/5*c - s/2 := by rcases hδ with rfl | rfl <;> linarith
  have hb2 : 2*α*(2+φ)/5*c - H/2 ≤ δ*(H/2-o.im) := by rcases hδ with rfl | rfl <;> linarith
  have wide : φ/2*c ≤ φ/2 := by have := mul_le_mul_of_nonneg_left c1 (by linarith : 0 ≤ φ/2); linarith
  rcases hε with rfl | rfl
  · refine ⟨o.re + (φ/2*c - α*(2*φ-1)/5*s - ((3*φ+1)/2 - α*(3*φ+1)/5*H)), o.re + ((3*φ+1)/2 - α*(3*φ+1)/5*H - (φ/2*c + α*(2*φ-1)/5*s)), by linarith, by linarith, by linarith, fun t t1 t2 => ?_⟩
    exact in_interior hP (cov _ _ hb1 hb2 (by change _ < 1*(t-o.re); linarith) (by change 1*(t-o.re) < _; linarith))
  · refine ⟨o.re - ((3*φ+1)/2 - α*(3*φ+1)/5*H - (φ/2*c + α*(2*φ-1)/5*s)), o.re - (φ/2*c - α*(2*φ-1)/5*s - ((3*φ+1)/2 - α*(3*φ+1)/5*H)), by linarith, by linarith, by linarith, fun t t1 t2 => ?_⟩
    exact in_interior hP (cov _ _ hb1 hb2 (by change _ < -1*(t-o.re); linarith) (by change -1*(t-o.re) < _; linarith))

/-! ## The packing -/

section
variable {f a ρ D H : ℝ}

/-- A pentagon that stands on the floor, its centre at height `ρ`. -/
def S (f a ρ : ℝ) : Set ℂ := {z | 0 ≤ z.im ∧ f*a*z.re - (f-1)/2*(z.im-ρ) ≤ ρ ∧ a*z.re + f/2*(z.im-ρ) ≤ ρ ∧ -(a*z.re) + f/2*(z.im-ρ) ≤ ρ ∧ -(f*a*z.re) - (f-1)/2*(z.im-ρ) ≤ ρ}

theorem S_convex : Convex ℝ (S f a ρ) := by
  rintro x ⟨h0, h1, h2, h3, h4⟩ y ⟨k0, k1, k2, k3, k4⟩ p q p0 q0 hpq
  obtain rfl : q = 1-p := by linarith only [hpq]
  have mix : ∀ {u v w : ℝ}, u ≤ w → v ≤ w → p*u + (1-p)*v ≤ w := fun hu hv => by
    linarith only [mul_le_mul_of_nonneg_left hu p0, mul_le_mul_of_nonneg_left hv q0]
  have j0 := mix (neg_nonpos.2 h0) (neg_nonpos.2 k0); have j1 := mix h1 k1; have j2 := mix h2 k2; have j3 := mix h3 k3; have j4 := mix h4 k4
  simp only [S, Set.mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  exact ⟨by linarith only [j0], by linarith only [j1], by linarith only [j2], by linarith only [j3], by linarith only [j4]⟩

/-- It is `f` wide. -/
theorem S_width (hf : f^2 = f+1) (f1 : 1.618 < f) (a0 : 0 < a) (hρ : ρ = a*(3*f+1)/5) : ∀ z ∈ S f a ρ, z.re ≤ f/2 ∧ -(f/2) ≤ z.re := by
  rintro z ⟨-, h1, h2, h3, h4⟩
  have k : 0 < a*f := mul_pos a0 (by linarith only [f1])
  have e : ρ*(f/2+(f-1)/2) = a*f*(f/2) := by rw [hρ]; linear_combination (a/10)*hf
  have k1 := mul_le_mul_of_nonneg_left h1 (by linarith only [f1] : 0 ≤ f/2)
  have k2 := mul_le_mul_of_nonneg_left h2 (by linarith only [f1] : 0 ≤ (f-1)/2)
  have k3 := mul_le_mul_of_nonneg_left h3 (by linarith only [f1] : 0 ≤ (f-1)/2)
  have k4 := mul_le_mul_of_nonneg_left h4 (by linarith only [f1] : 0 ≤ f/2)
  have j : f/2*(f*a*z.re) + (f-1)/2*(a*z.re) = a*f*z.re := by linear_combination (a*z.re/2)*hf
  exact ⟨le_of_mul_le_mul_left (by linarith only [k1, k2, e, j]) k, le_of_mul_le_mul_left (by linarith only [k3, k4, e, j]) k⟩

/-- The two ends of its middle chord. -/
theorem S_ends (f1 : 1.618 < f) (f2 : f < 1.6181) (a2 : a < 0.5879) (a0 : 0 < a) (ρ1 : 0.688 ≤ ρ) (ρ2 : ρ ≤ 0.6884)
    (H1 : 2.4617 ≤ H) (D0 : 0 ≤ D) (D1 : D ≤ 0.85) (mid : a*(D/2) + f/2*(H/2-ρ) = ρ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    (⟨σ*(D/2), H/2⟩ : ℂ) ∈ S f a ρ ∧ (⟨σ*(D/2), H/2⟩ : ℂ) ∉ interior (S f a ρ) := by
  have x0 : 0 ≤ a*(D/2) := mul_nonneg a0.le (by linarith only [D0])
  have x1 : a*(D/2) ≤ 0.5879*0.425 := mul_le_mul a2.le (by linarith only [D1]) (by linarith only [D0]) (by norm_num)
  have x2 : 0 ≤ f*(a*(D/2)) := mul_nonneg (by linarith only [f1]) x0
  have x3 : f*(a*(D/2)) ≤ 1.6181*(0.5879*0.425) := mul_le_mul f2.le x1 x0 (by norm_num)
  have t0 : 0 ≤ (f-1)/2*(H/2-ρ) := mul_nonneg (by linarith only [f1]) (by linarith only [H1, ρ2])
  constructor
  · simp only [S, Set.mem_ofPred_eq]
    rcases hσ with rfl | rfl <;> exact ⟨by linarith only [H1], by linarith only [x2, x3, t0, ρ1], by linarith only [x0, mid], by linarith only [x0, mid], by linarith only [x2, x3, t0, ρ1]⟩
  · intro hz
    have := strict_side (A := S f a ρ) (a := σ*a) (b := f/2) (c := ρ+f/2*ρ) (Or.inr (by linarith only [f1])) (fun z hz => by
      obtain ⟨-, -, h2, h3, -⟩ := hz
      rcases hσ with rfl | rfl
      · linarith only [h2]
      · linarith only [h3]) _ hz
    rcases hσ with rfl | rfl <;> simp only at this <;> linarith only [this, mid]

theorem S_chain (n : ℕ) (hf : f^2 = f+1) (f1 : 1.618 < f) (f2 : f < 1.6181) (ha : 4*a^2 = 3-f) (a0 : 0 < a) (hρ : ρ = a*(3*f+1)/5)
    (h : (7*f+4)*a - 5*(f+1)/2 ≤ H) (h' : H ≤ a*(2*f+1)) (hD : D = 2*f+1 - 2*ρ*H) (ne : (interior (S f a ρ)).Nonempty) :
    Fits (n+2) (S f a ρ) (rect ((n+1)*D + f) H) := by
  obtain ⟨a1, a2⟩ := consts hf f1 f2 ha a0
  have aρ : a*ρ = f/4 := by rw [hρ]; linear_combination (-3/20)*hf + (3/20*f + 1/20)*ha
  have ρ1 : 0.688 ≤ ρ := by
    have : 0.5877*5.854 ≤ a*(3*f+1) := mul_le_mul a1.le (by linarith only [f1]) (by norm_num) a0.le
    rw [hρ]; linarith only [this]
  have ρ2 : ρ ≤ 0.6884 := by
    have : a*(3*f+1) ≤ 0.5879*5.8543 := mul_le_mul a2.le (by linarith only [f2]) (by linarith only [f1]) (by norm_num)
    rw [hρ]; linarith only [this]
  have H1 : 2.4617 ≤ H := by
    have : 15.326*0.5877 ≤ (7*f+4)*a := mul_le_mul (by linarith only [f1]) a1.le (by norm_num) (by linarith only [f1])
    linarith only [this, h, f2]
  have D2 : f ≤ 2*D := by
    have k := mul_le_mul_of_nonneg_left h' (by linarith only [ρ1] : 0 ≤ 2*ρ)
    have e : 2*ρ*(a*(2*f+1)) = f/2*(2*f+1) := by linear_combination (2*(2*f+1))*aρ
    linarith only [k, e, hD, hf]
  have D1 : D ≤ 0.85 := by
    have : 2*0.688*2.4617 ≤ 2*ρ*H := mul_le_mul (by linarith only [ρ1]) H1 (by norm_num) (by linarith only [ρ1])
    linarith only [this, hD, f2]
  have mid : a*(D/2) + f/2*(H/2-ρ) = ρ := by rw [hD, hρ]; linear_combination (-3/10*a + 3/20*H)*hf + (-3/20*f*H - 1/20*H)*ha
  have half := S_width (ρ := ρ) hf f1 a0 hρ
  have m0 := S_ends f1 f2 a2 a0 ρ1 ρ2 H1 (by linarith only [D2, f1]) D1 mid (Or.inr rfl)
  have m1 := S_ends f1 f2 a2 a0 ρ1 ρ2 H1 (by linarith only [D2, f1]) D1 mid (Or.inl rfl)
  have x0 : (⟨-(D/2), H/2⟩ : ℂ) = ⟨-1*(D/2), H/2⟩ := by rw [neg_one_mul]
  have x1 : (⟨-(D/2)+D, H/2⟩ : ℂ) = ⟨1*(D/2), H/2⟩ := by congr 1; ring
  have := chain (P := S f a ρ) (H := H) (l := -(D/2)) (D := D) (m := (f-D)/2) (n+2) S_convex (by linarith only [D2, f1]) (fun z hz => ?_)
    (by rw [x0]; exact m0.1) (by rw [x1]; exact m1.1) (by rw [x0]; exact m0.2) (by rw [x1]; exact m1.2) (fun z hz hz' => ?_) ne
  · push_cast at this; rwa [show ((n:ℝ)+2)*D + 2*((f-D)/2) = (n+1)*D+f by ring] at this
  · obtain ⟨b1, b2⟩ := half z hz
    obtain ⟨h0, -, h2, h3, -⟩ := hz
    refine ⟨by linarith only [b2], by linarith only [b1], h0, ?_⟩
    by_contra! hc
    have := mul_le_mul f1.le (by linarith only [hc, H1, ρ2] : 0.8515 ≤ z.im-ρ) (by norm_num) (by linarith only [f1])
    linarith only [this, h2, h3, ρ2]
  · have k1 := strict_side (A := S f a ρ) (a := -1) (b := 0) (c := f/2) (Or.inl (by norm_num)) (fun w hw => by linarith only [(half w hw).2]) _ hz
    have k2 := strict_side (A := S f a ρ) (a := 1) (b := 0) (c := f/2) (Or.inl (by norm_num)) (fun w hw => by linarith only [(half w hw).1]) _ hz'
    simp only [Complex.add_re, Complex.ofReal_re] at k2
    linarith only [k1, k2, D2]
end

theorem pack (n : ℕ) {H : ℝ} (h : (7*φ+4)*α - 5*(φ+1)/2 ≤ H) (h' : H ≤ α*(2*φ+1)) :
    Fits (n+2) pentagon (rect ((n+1)*(2*φ+1 - 2*(α*(3*φ+1)/5)*H) + φ) H) := by
  obtain ⟨hf, f1, f2, ha, a0⟩ := golden
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = α*(3*φ+1)/5 := ⟨_, rfl⟩
  have ρ0 : 0 < ρ := by rw [hρ]; have := mul_pos a0 (by linarith only [f1] : 0 < 3*φ+1); linarith only [this]
  obtain ⟨g, hg⟩ := move_iso false 0 (0, ρ)
  have hg' : ∀ w : ℂ, (g w).re = w.re ∧ (g w).im = w.im + ρ := fun w => by
    have := hg w
    simp only [xy_apply, Oct4.move, cos_zero, sin_zero, Prod.mk.injEq] at this
    constructor <;> simp [this.1, this.2]; ring
  have hP : ∀ z, z ∈ g '' pentagon ↔ Q φ α 1 0 (1*(z.re-(⟨0, ρ⟩:ℂ).re)) (1*(z.im-(⟨0, ρ⟩:ℂ).im)) := by
    intro z
    have key : ∀ w, z = g w → (Q φ α 1 0 (1*(z.re-0)) (1*(z.im-ρ)) ↔ w ∈ pentagon) := by
      rintro w rfl
      rw [mem, (hg' w).1, (hg' w).2, sub_zero, one_mul, one_mul, add_sub_cancel_right]
    constructor
    · rintro ⟨w, hw, rfl⟩; exact (key w rfl).2 hw
    · intro hz; exact ⟨g.symm z, (key _ (by simp)).1 hz, by simp⟩
  have hS : g '' pentagon = S φ α ρ := by
    ext z
    rw [hP, Q, ← hρ]
    change (0*(1*(z.re-0)) + -1*(1*(z.im-ρ)) ≤ ρ ∧ (φ*α*1+(φ-1)/2*0)*(1*(z.re-0)) + (φ*α*0-(φ-1)/2*1)*(1*(z.im-ρ)) ≤ ρ ∧ (α*1-φ/2*0)*(1*(z.re-0)) + (φ/2*1+α*0)*(1*(z.im-ρ)) ≤ ρ ∧
      (-(α*1)-φ/2*0)*(1*(z.re-0)) + (φ/2*1-α*0)*(1*(z.im-ρ)) ≤ ρ ∧ ((φ-1)/2*0-φ*α*1)*(1*(z.re-0)) + (-((φ-1)/2*1)-φ*α*0)*(1*(z.im-ρ)) ≤ ρ) ↔
      (0 ≤ z.im ∧ φ*α*z.re - (φ-1)/2*(z.im-ρ) ≤ ρ ∧ α*z.re + φ/2*(z.im-ρ) ≤ ρ ∧ -(α*z.re) + φ/2*(z.im-ρ) ≤ ρ ∧ -(φ*α*z.re) - (φ-1)/2*(z.im-ρ) ≤ ρ)
    generalize φ = f; generalize α = a
    constructor <;> rintro ⟨h0, h1, h2, h3, h4⟩ <;> exact ⟨by linarith only [h0], by linarith only [h1], by linarith only [h2], by linarith only [h3], by linarith only [h4]⟩
  refine Hexagon.fits_turn g ?_
  rw [hS, ← hρ]
  refine S_chain n hf f1 f2 ha a0 hρ h h' rfl ⟨⟨0, ρ⟩, ?_⟩
  rw [← hS]
  refine in_interior hP ?_
  rw [Qo, ← hρ]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simpa using ρ0

/-- tan 54° -/
theorem tan54 : Real.tan (3*π/10) = 2*(α*(3*φ+1)/5) := by
  obtain ⟨hf, f1, f2, ha, a0⟩ := golden
  rw [show 3*π/10 = π/2-π/5 by ring, tan_pi_div_two_sub, tan_eq_sin_div_cos, cos36, inv_div, div_eq_iff a0.ne']
  linear_combination (3/10)*hf - (3/10*φ + 1/10)*ha

/-- The two ends of the range of heights. -/
theorem ends : √5*φ^2/(1+Real.tan (3*π/10)) = (7*φ+4)*α - 5*(φ+1)/2 ∧ φ^3*α = α*(2*φ+1) := by
  obtain ⟨hf, f1, f2, ha, a0⟩ := golden
  have e5 : √5 = 2*φ-1 := by change _ = 2*((1+√5)/2)-1; ring
  have : 0 < α*(3*φ+1) := mul_pos a0 (by linarith)
  constructor
  · rw [tan54, e5, div_eq_iff (by linarith)]
    linear_combination ((41/10)*φ + 3*α - 13/10)*hf + (-(21/10)*φ^2 - 19/10*φ - 2/5)*ha
  · linear_combination (α*(φ+1))*hf

/-- **Pentagons in a rectangle.** -/
theorem pentagons (n : ℕ) {H : ℝ} (h1 : √5*φ^2/(1+Real.tan (3*π/10)) ≤ H) (h2 : H ≤ φ^3*α) :
    IsLeast {L : ℝ | Fits (n+2) pentagon (rect L H)} ((n+1)*(φ^3 - H*Real.tan (3*π/10)) + φ) := by
  obtain ⟨hf, f1, f2, ha, a0⟩ := golden
  rw [ends.1] at h1; rw [ends.2] at h2
  have e : φ^3 - H*Real.tan (3*π/10) = 2*φ+1 - 2*(α*(3*φ+1)/5)*H := by rw [tan54]; linear_combination (φ+1)*hf
  rw [e]
  have D0 : 0 < 2*φ+1 - 2*(α*(3*φ+1)/5)*H := by
    have := mul_le_mul_of_nonneg_left h2 (by have := mul_pos a0 (by linarith : 0 < 3*φ+1); linarith : 0 ≤ 2*(α*(3*φ+1)/5))
    have aρ : α*(α*(3*φ+1)/5) = φ/4 := by linear_combination (-3/20)*hf + (3/20*φ + 1/20)*ha
    have e : 2*(α*(3*φ+1)/5)*(α*(2*φ+1)) = φ/2*(2*φ+1) := by linear_combination (2*(2*φ+1))*aρ
    linarith
  refine ⟨pack n h1 h2, fun L hL => ?_⟩
  have := row_bound (y := H/2) D0 (fun f hin => chord h1 h2 f hin) hL
  linarith

/-- Pentagons in containers of one shape. -/
theorem ratio (n : ℕ) {q s : ℝ} (hq : 0 < q) (hs : s*(q + (n+1)*Real.tan (3*π/10)) = (n+1)*φ^3 + φ) (h1 : √5*φ^2/(1+Real.tan (3*π/10)) ≤ s) (h2 : s ≤ φ^3*α) :
    IsLeast {s : ℝ | Fits (n+2) pentagon (rect (q*s) s)} s := by
  have main := pentagons n h1 h2
  rw [show ((n:ℝ)+1)*(φ^3 - s*Real.tan (3*π/10)) + φ = q*s by linear_combination -hs] at main
  exact Rows.ratio hq main
end Rows.Pentagon
