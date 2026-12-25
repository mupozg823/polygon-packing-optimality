import PackAudit.Statement2
import PackAudit.Place
/-! `Statement2.lean` 의 도형과 증서의 부등식 목록이 같은 집합임을 보이고, 하계와 상계를 합친다. -/
namespace Packing.Cert
open Real

def squE : List (Z2 × Z2 × Z2) := [((2,0),(0,0),(1,0)), ((0,0),(2,0),(1,0)), ((-2,0),(0,0),(1,0)), ((0,0),(-2,0),(1,0))]
def domE : List (Z2 × Z2 × Z2) := [((1,0),(0,0),(1,0)), ((0,0),(2,0),(1,0)), ((-1,0),(0,0),(1,0)), ((0,0),(-2,0),(1,0))]
def hexE : List (Z2 × Z2 × Z2) := [((0,0),(2,0),(0,1)), ((0,0),(-2,0),(0,1)), ((0,1),(1,0),(0,1)), ((0,1),(-1,0),(0,1)), ((0,-1),(1,0),(0,1)), ((0,-1),(-1,0),(0,1))]
def octE : List (Z2 × Z2 × Z2) := [((2,0),(0,0),(1,1)), ((0,1),(0,1),(1,1)), ((0,0),(2,0),(1,1)), ((0,-1),(0,1),(1,1)), ((-2,0),(0,0),(1,1)), ((0,-1),(0,-1),(1,1)), ((0,0),(-2,0),(1,1)), ((0,1),(0,-1),(1,1))]
def triW (q : Int) (S : Z2) : List (Z2 × Z2 × Z2) := [((0,0),(-q,0),(0,0)), ((0,-q),(q,0),(0,0)), ((0,q),(q,0),(3*S.2,S.1))]
def tanW (q : Int) (S : Z2) : List (Z2 × Z2 × Z2) := [((-q,0),(0,0),(0,0)), ((0,0),(-q,0),(0,0)), ((q,0),(q,0),S)]
def squW (q : Int) (S : Z2) : List (Z2 × Z2 × Z2) := [((-q,0),(0,0),(0,0)), ((0,0),(-q,0),(0,0)), ((q,0),(0,0),S), ((0,0),(q,0),S)]
def ellW (q : Int) (S : Z2) : List (Z2 × Z2 × Z2) := [((q,0),(0,0),S), ((-q,0),(0,0),S), ((0,0),(q,0),S), ((0,0),(-q,0),S)]

variable {p : Prob}
theorem K_squ (h : p.edges = squE) : box 1 1 = Kset p := by
  ext z; simp only [box, Kset, h, squE, val, Set.mem_ofPred_eq, abs_le, List.forall_mem_cons, List.not_mem_nil]
  push_cast
  constructor
  · rintro ⟨⟨a, b⟩, c, d⟩; refine ⟨?_, ?_, ?_, ?_, fun _ h => h.elim⟩ <;> linarith
  · rintro ⟨a, b, c, d, -⟩; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
theorem K_dom (h : p.edges = domE) : box 2 1 = Kset p := by
  ext z; simp only [box, Kset, h, domE, val, Set.mem_ofPred_eq, abs_le, List.forall_mem_cons, List.not_mem_nil]
  push_cast
  constructor
  · rintro ⟨⟨a, b⟩, c, d⟩; refine ⟨?_, ?_, ?_, ?_, fun _ h => h.elim⟩ <;> linarith
  · rintro ⟨a, b, c, d, -⟩; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
theorem K_hex (hd : p.d = 3) (h : p.edges = hexE) : hexagon = Kset p := by
  ext z; simp only [hexagon, Kset, h, hd, hexE, val, Set.mem_ofPred_eq, abs_le, List.forall_mem_cons, List.not_mem_nil]
  push_cast
  constructor
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩, e, f⟩; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ h => h.elim⟩ <;> linarith
  · rintro ⟨a, b, c, d, e, f, -⟩; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
theorem K_oct (hd : p.d = 2) (h : p.edges = octE) : octagon = Kset p := by
  have s0 : (0:ℝ) < √2 := by positivity
  have s2 : √2*√2 = 2 := mul_self_sqrt (by norm_num)
  rw [octagon_eq]
  ext z; simp only [Oct4.O0, Oct4.r2, Kset, h, hd, octE, val, Set.mem_ofPred_eq, abs_le, List.forall_mem_cons, List.not_mem_nil]
  push_cast
  constructor
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩, ⟨e, f⟩, g, i⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ h => h.elim⟩ <;> nlinarith
  · rintro ⟨a, b, c, d, e, f, g, i, -⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

theorem C_tri {q : Int} {S : Z2} (hq : 0 < q) (hd : p.d = 3) (h : p.walls = triW q S) (he : p.ell = false) : tri (val 3 S/q) = Cset p := by
  have q0 : (0:ℝ) < q := by exact_mod_cast hq
  have s2 : √3*√3 = 3 := mul_self_sqrt (by norm_num)
  ext z; simp only [tri, Cset, h, hd, he, triW, val, Set.mem_ofPred_eq, List.forall_mem_cons, List.not_mem_nil]
  push_cast
  have e : (q:ℝ)*(√3*(((S.1:ℝ)+S.2*√3)/q - z.re)) = 3*S.2+S.1*√3 - q*√3*z.re := by field_simp; linear_combination (S.2:ℝ)*s2
  constructor
  · rintro ⟨a, b, c⟩
    have a := mul_nonneg q0.le a; have b := mul_le_mul_of_nonneg_left b q0.le; have c := mul_le_mul_of_nonneg_left c q0.le
    rw [e] at c
    refine ⟨⟨?_, ?_, ?_, fun _ h => h.elim⟩, by simp⟩ <;> linarith
  · rintro ⟨⟨a, b, c, -⟩, -⟩
    refine ⟨?_, ?_, ?_⟩ <;> refine le_of_mul_le_mul_left ?_ q0
    · linarith
    · linarith
    · rw [e]; linarith
theorem C_tan {q : Int} {S : Z2} (hq : 0 < q) (h : p.walls = tanW q S) (he : p.ell = false) : tan (val p.d S/q) = Cset p := by
  have q0 : (0:ℝ) < q := by exact_mod_cast hq
  ext z; simp only [tan, Cset, h, he, tanW, val, Set.mem_ofPred_eq, List.forall_mem_cons, List.not_mem_nil, le_div_iff₀ q0]
  push_cast
  constructor
  · rintro ⟨a, b, c⟩
    have a := mul_nonneg q0.le a; have b := mul_nonneg q0.le b
    refine ⟨⟨?_, ?_, ?_, fun _ h => h.elim⟩, by simp⟩ <;> linarith
  · rintro ⟨⟨a, b, c, -⟩, -⟩
    refine ⟨le_of_mul_le_mul_left ?_ q0, le_of_mul_le_mul_left ?_ q0, ?_⟩ <;> linarith
theorem C_squ {q : Int} {S : Z2} (hq : 0 < q) (h : p.walls = squW q S) (he : p.ell = false) : squ (val p.d S/q) = Cset p := by
  have q0 : (0:ℝ) < q := by exact_mod_cast hq
  ext z; simp only [squ, Cset, h, he, squW, val, Set.mem_ofPred_eq, List.forall_mem_cons, List.not_mem_nil, le_div_iff₀ q0]
  push_cast
  constructor
  · rintro ⟨a, b, c, d⟩
    have a := mul_nonneg q0.le a; have c := mul_nonneg q0.le c
    refine ⟨⟨?_, ?_, ?_, ?_, fun _ h => h.elim⟩, by simp⟩ <;> linarith
  · rintro ⟨⟨a, b, c, d, -⟩, -⟩
    refine ⟨le_of_mul_le_mul_left ?_ q0, ?_, le_of_mul_le_mul_left ?_ q0, ?_⟩ <;> linarith
theorem C_ell {q : Int} {S : Z2} (hq : 0 < q) (h : p.walls = ellW q S) (he : p.ell = true) : ell (val p.d S/q) = Cset p := by
  have q0 : (0:ℝ) < q := by exact_mod_cast hq
  ext z; simp only [ell, Cset, h, he, ellW, val, Set.mem_ofPred_eq, List.forall_mem_cons, List.not_mem_nil, le_div_iff₀ q0]
  have k : ∀ x T : ℝ, |x| * q ≤ T ↔ q*x ≤ T ∧ -q*x ≤ T := fun x T => by
    rw [← abs_of_pos q0, ← abs_mul, abs_le', abs_of_pos q0]; constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
  simp only [k]; push_cast
  constructor
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩, e⟩; refine ⟨⟨?_, ?_, ?_, ?_, fun _ h => h.elim⟩, fun _ => e⟩ <;> linarith
  · rintro ⟨⟨a, b, c, d, -⟩, e⟩; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, e trivial⟩ <;> linarith

/-- 그릇의 닮음과 커짐 -/
structure Grow (B : ℝ → Set ℂ) : Prop where
  sc : ∀ l s, 0 < s → 0 < l → ∀ x ∈ B s, l • x ∈ B (l*s)
  mono : ∀ s t, s ≤ t → B s ⊆ B t
theorem g_tri : Grow tri where
  sc l s _ hl z h := by
    obtain ⟨a, b, c⟩ := h
    have a := mul_nonneg hl.le a; have b := mul_le_mul_of_nonneg_left b hl.le; have c := mul_le_mul_of_nonneg_left c hl.le
    refine ⟨?_, ?_, ?_⟩ <;> simp only [Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul] <;> linarith
  mono s t h z hz := ⟨hz.1, hz.2.1, hz.2.2.trans (mul_le_mul_of_nonneg_left (by linarith) (sqrt_nonneg _))⟩
theorem g_tan : Grow tan where
  sc l s _ hl z h := by
    obtain ⟨a, b, c⟩ := h
    have a := mul_nonneg hl.le a; have b := mul_nonneg hl.le b; have c := mul_le_mul_of_nonneg_left c hl.le
    refine ⟨?_, ?_, ?_⟩ <;> simp only [Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul] <;> linarith
  mono s t h z hz := ⟨hz.1, hz.2.1, hz.2.2.trans h⟩
theorem g_squ : Grow squ where
  sc l s _ hl z h := by
    obtain ⟨a, b, c, d⟩ := h
    have a := mul_nonneg hl.le a; have b := mul_le_mul_of_nonneg_left b hl.le; have c := mul_nonneg hl.le c; have d := mul_le_mul_of_nonneg_left d hl.le
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul] <;> linarith
  mono s t h z hz := ⟨hz.1, hz.2.1.trans h, hz.2.2.1, hz.2.2.2.trans h⟩
theorem g_ell : Grow ell where
  sc l s _ hl z h := by
    obtain ⟨a, b, c⟩ := h
    refine ⟨?_, ?_, ?_⟩ <;> simp only [Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul, abs_mul, abs_of_pos hl]
    · exact mul_le_mul_of_nonneg_left a hl.le
    · exact mul_le_mul_of_nonneg_left b hl.le
    · exact fun ⟨h1, h2⟩ => c ⟨pos_of_mul_pos_right h1 hl.le, pos_of_mul_pos_right h2 hl.le⟩
  mono s t h z hz := ⟨hz.1.trans h, hz.2.1.trans h, hz.2.2⟩

/-- 하계 증서와 배치가 모두 통과하면 σ 가 가장 작은 크기다 -/
theorem least {H : Z2 × Z2} {M n : Nat} {arcs : List ArcC} {D : Nat} {l : List Pose} (hh : headOK p H M n = true)
    (hc : chain p.d ((1,0),(0,0)) H arcs = true) (ha : ∀ a ∈ arcs, arcOK p a = true) (hp : placeOK p D l = true) (hl : l.length = n)
    {K : Set ℂ} (hK : K = Kset p) {B : ℝ → Set ℂ} (g : Grow B) {σ : ℝ} (hB : B σ = Cset p) (σ0 : 0 < σ) :
    IsLeast {s | Fits n K (B s)} σ :=
  ⟨by change Fits n K (B σ); rw [hK, hB, ← hl]; exact upper hp, fun _ h => lower hh hc ha hK hB.le g.sc g.mono σ0 h⟩
end Packing.Cert
