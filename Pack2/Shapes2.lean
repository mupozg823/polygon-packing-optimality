import PackAudit.CertData
import Pack2.Defs
/-! `Defs.lean` 의 그릇과 증서의 벽 목록이 같은 집합임을 보인다. 수는 a+b√d 하나로 된 줄에 쓴다. -/
namespace Packing
open Real
theorem hex_one : hex 1 = hexagon := by simp [hex, hexagon]
theorem oct_one : oct 1 = octagon := by
  have e : (2+√2)/2 = 1+√2/2 := by ring
  rw [octagon_eq]; ext z; simp only [oct, Oct4.O0, Oct4.r2, Set.mem_ofPred_eq, mul_one, e]
end Packing
namespace Packing.Cert
open Real
def domW (q : Int) (S : Z2) : List (Z2 × Z2 × Z2) := [((-q,0),(0,0),(0,0)), ((0,0),(-q,0),(0,0)), ((q,0),(0,0),(2*S.1,2*S.2)), ((0,0),(q,0),S)]
def hexW (q : Int) (S : Z2) : List (Z2 × Z2 × Z2) :=
  let T : Z2 := (3*S.2,S.1); [((0,0),(2*q,0),T), ((0,0),(-2*q,0),T), ((0,q),(q,0),T), ((0,q),(-q,0),T), ((0,-q),(q,0),T), ((0,-q),(-q,0),T)]
def octW (q : Int) (S : Z2) : List (Z2 × Z2 × Z2) :=
  let T : Z2 := (S.1+2*S.2,S.1+S.2); let U : Z2 := (2*S.1+2*S.2,S.1+2*S.2)
  [((2*q,0),(0,0),T), ((-2*q,0),(0,0),T), ((0,0),(2*q,0),T), ((0,0),(-2*q,0),T), ((2*q,0),(2*q,0),U), ((-2*q,0),(-2*q,0),U), ((2*q,0),(-2*q,0),U), ((-2*q,0),(2*q,0),U)]
variable {p : Prob}
theorem C_dom {q : Int} {S : Z2} (hq : 0 < q) (h : p.walls = domW q S) (he : p.ell = false) : dom (val p.d S/q) = Cset p := by
  have q0 : (0:ℝ) < q := by exact_mod_cast hq
  have e2 : ∀ x : ℝ, 2*(x/q) = 2*x/q := fun x => by ring
  ext z; simp only [dom, Cset, h, he, domW, val, Set.mem_ofPred_eq, List.forall_mem_cons, List.not_mem_nil, e2, le_div_iff₀ q0]
  push_cast
  constructor
  · rintro ⟨a, b, c, d⟩
    have a := mul_nonneg q0.le a; have c := mul_nonneg q0.le c
    refine ⟨⟨?_, ?_, ?_, ?_, fun _ h => h.elim⟩, by simp⟩ <;> linarith
  · rintro ⟨⟨a, b, c, d, -⟩, -⟩
    refine ⟨le_of_mul_le_mul_left ?_ q0, ?_, le_of_mul_le_mul_left ?_ q0, ?_⟩ <;> linarith
/-- 띠 |x| ≤ T 를 q 배한 두 부등식 -/
theorem strip {q : ℝ} (q0 : 0 < q) (x T : ℝ) : |x| ≤ T ↔ q*x ≤ q*T ∧ -(q*x) ≤ q*T := by
  rw [abs_le]
  constructor
  · rintro ⟨a, b⟩; have := mul_le_mul_of_nonneg_left a q0.le; have := mul_le_mul_of_nonneg_left b q0.le; constructor <;> linarith
  · rintro ⟨a, b⟩; constructor <;> refine le_of_mul_le_mul_left ?_ q0 <;> linarith
theorem C_hex {q : Int} {S : Z2} (hq : 0 < q) (hd : p.d = 3) (h : p.walls = hexW q S) (he : p.ell = false) : hex (val 3 S/q) = Cset p := by
  have q0 : (0:ℝ) < q := by exact_mod_cast hq
  have s2 : √3*√3 = 3 := mul_self_sqrt (by norm_num)
  ext z; simp only [hex, Cset, h, hd, he, hexW, val, Set.mem_ofPred_eq, List.forall_mem_cons, List.not_mem_nil, strip q0]
  push_cast
  have e1 : (q:ℝ)*(√3/2*(((S.1:ℝ)+S.2*√3)/q)) = (3*S.2+S.1*√3)/2 := by field_simp; linear_combination (S.2:ℝ)*s2
  have e2 : (q:ℝ)*(√3*(((S.1:ℝ)+S.2*√3)/q)) = 3*S.2+S.1*√3 := by field_simp; linear_combination (S.2:ℝ)*s2
  rw [e1, e2]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩, e, f⟩; refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ h => h.elim⟩, by simp⟩ <;> linarith
  · rintro ⟨⟨a, b, c, d, e, f, -⟩, -⟩; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
theorem C_oct {q : Int} {S : Z2} (hq : 0 < q) (hd : p.d = 2) (h : p.walls = octW q S) (he : p.ell = false) : oct (val 2 S/q) = Cset p := by
  have q0 : (0:ℝ) < q := by exact_mod_cast hq
  have s2 : √2*√2 = 2 := mul_self_sqrt (by norm_num)
  ext z; simp only [oct, Cset, h, hd, he, octW, val, Set.mem_ofPred_eq, List.forall_mem_cons, List.not_mem_nil, strip q0]
  push_cast
  have e1 : (q:ℝ)*((1+√2)/2*(((S.1:ℝ)+S.2*√2)/q)) = (S.1+2*S.2+(S.1+S.2)*√2)/2 := by field_simp; linear_combination (S.2:ℝ)*s2
  have e2 : (q:ℝ)*((2+√2)/2*(((S.1:ℝ)+S.2*√2)/q)) = (2*S.1+2*S.2+(S.1+2*S.2)*√2)/2 := by field_simp; linear_combination (S.2:ℝ)*s2
  rw [e1, e2]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩, ⟨e, f⟩, g, i⟩; refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ h => h.elim⟩, by simp⟩ <;> linarith
  · rintro ⟨⟨a, b, c, d, e, f, g, i, -⟩, -⟩; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
theorem g_dom : Grow dom where
  sc l s _ hl z h := by
    obtain ⟨a, b, c, d⟩ := h
    have a := mul_nonneg hl.le a; have b := mul_le_mul_of_nonneg_left b hl.le; have c := mul_nonneg hl.le c; have d := mul_le_mul_of_nonneg_left d hl.le
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul] <;> linarith
  mono s t h z hz := ⟨hz.1, hz.2.1.trans (by linarith), hz.2.2.1, hz.2.2.2.trans h⟩
theorem abs_sc {l x T : ℝ} (hl : 0 < l) (h : |x| ≤ T) : |l*x| ≤ l*T := by rw [abs_mul, abs_of_pos hl]; exact mul_le_mul_of_nonneg_left h hl.le
theorem g_hex : Grow hex where
  sc l s _ hl z h := by
    obtain ⟨a, b, c⟩ := h
    have a := abs_sc hl a; have b := abs_sc hl b; have c := abs_sc hl c
    refine ⟨?_, ?_, ?_⟩ <;> simp only [Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    · convert a using 1; ring
    · convert b using 1 <;> ring_nf
    · convert c using 1 <;> ring_nf
  mono s t h z hz := ⟨hz.1.trans (mul_le_mul_of_nonneg_left h (by positivity)), hz.2.1.trans (mul_le_mul_of_nonneg_left h (by positivity)), hz.2.2.trans (mul_le_mul_of_nonneg_left h (by positivity))⟩
theorem g_oct : Grow oct where
  sc l s _ hl z h := by
    obtain ⟨a, b, c, d⟩ := h
    have a := abs_sc hl a; have b := abs_sc hl b; have c := abs_sc hl c; have d := abs_sc hl d
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    · convert a using 1; ring
    · convert b using 1; ring
    · convert c using 1 <;> ring_nf
    · convert d using 1 <;> ring_nf
  mono s t h z hz := ⟨hz.1.trans (mul_le_mul_of_nonneg_left h (by positivity)), hz.2.1.trans (mul_le_mul_of_nonneg_left h (by positivity)), hz.2.2.1.trans (mul_le_mul_of_nonneg_left h (by positivity)), hz.2.2.2.trans (mul_le_mul_of_nonneg_left h (by positivity))⟩
end Packing.Cert
