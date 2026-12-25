import PackAudit.CertMain
/-! 배치 검산기: 조각마다 회전 (C,S)/R 과 중심 (c1,c2)/D 를 받아 그릇 안에 들고 서로 속이 겹치지 않는지 확인한다. -/
namespace Packing.Cert
open Real

structure Pose where
  C : Z2
  S : Z2
  R : Z2
  c1 : Z2
  c2 : Z2
def zsub (x y : Z2) : Z2 := zadd x (zneg y)
def dot (d : Nat) (a b x y : Z2) : Z2 := zadd (zmul d a x) (zmul d b y)
/-- 놓인 조각의 모든 점이 N·x ≤ H/D 를 지킨다: 돌린 N 을 두 변의 음 아닌 합으로 적어 본다 -/
def sup (p : Prob) (D : Nat) (P : Pose) (N1 N2 H : Z2) : Bool :=
  let n1 := dot p.d N1 N2 P.C P.S; let n2 := zsub (zmul p.d N2 P.C) (zmul p.d N1 P.S)
  let T := zmul p.d P.R (zsub H (dot p.d N1 N2 P.c1 P.c2))
  p.edges.any fun e => p.edges.any fun e' =>
    let K := crs p.d (e.1, e.2.1) (e'.1, e'.2.1); let a := crs p.d (n1, n2) (e'.1, e'.2.1); let b := crs p.d (e.1, e.2.1) (n1, n2)
    zpos p.d K && znn p.d a && znn p.d b && znn p.d (zsub (zmul p.d K T) (zmul p.d (D,0) (dot p.d a b e.2.2 e'.2.2)))
/-- 변 e 를 놓인 조각에 맞춰 돌린 반평면 (N1,N2,H): N·x ≤ H/D -/
def side (p : Prob) (D : Nat) (P : Pose) (e : Z2 × Z2 × Z2) : Z2 × Z2 × Z2 :=
  let N1 := zsub (zmul p.d e.1 P.C) (zmul p.d e.2.1 P.S); let N2 := dot p.d e.1 e.2.1 P.S P.C
  (N1, N2, zadd (zmul p.d (zmul p.d (D,0) P.R) e.2.2) (dot p.d N1 N2 P.c1 P.c2))
def poseOK (p : Prob) (D : Nat) (P : Pose) : Bool :=
  zpos p.d P.R && zeq (dot p.d P.C P.S P.C P.S) (zmul p.d P.R P.R) &&
  (p.walls.all fun N => sup p D P N.1 N.2.1 (zmul p.d (D,0) N.2.2)) &&
  (!p.ell || sup p D P (1,0) (0,0) (0,0) || sup p D P (0,0) (1,0) (0,0) ||
    p.edges.any fun e => let q := side p D P e; znn p.d q.1 && znn p.d q.2.1 && zpos p.d (zadd q.1 q.2.1) && znn p.d (zneg q.2.2))
def apart (p : Prob) (D : Nat) (P Q : Pose) : Bool :=
  p.edges.any fun e => let q := side p D P e
    zpos p.d (dot p.d q.1 q.2.1 q.1 q.2.1) && sup p D Q (zneg q.1) (zneg q.2.1) (zneg q.2.2)
def pairs (p : Prob) (D : Nat) : List Pose → Bool
  | [] => true
  | P::l => (l.all fun Q => apart p D P Q || apart p D Q P) && pairs p D l
def placeOK (p : Prob) (D : Nat) (l : List Pose) : Bool := Nat.ble 1 D && l.all (poseOK p D) && pairs p D l

/-! ## 뜻 -/
theorem val_sub (d x y) : val d (zsub x y) = val d x - val d y := by rw [zsub, val_add, val_neg]; ring
theorem val_dot (d a b x y) : val d (dot d a b x y) = val d a*val d x + val d b*val d y := by rw [dot, val_add, val_mul, val_mul]
theorem val_crs (d x y) : val d (crs d x y) = val d x.1*val d y.2 - val d x.2*val d y.1 := by rw [crs, val_add, val_neg, val_mul, val_mul]; ring

section
variable (p : Prob) (D : Nat) (P : Pose)
/-- 놓인 점의 좌표 -/
noncomputable def px (z : ℂ) : ℝ := val p.d P.c1/D + (val p.d P.C*z.re - val p.d P.S*z.im)/val p.d P.R
noncomputable def py (z : ℂ) : ℝ := val p.d P.c2/D + (val p.d P.S*z.re + val p.d P.C*z.im)/val p.d P.R
end
variable {p : Prob} {D : Nat} {P : Pose}

theorem sup_ok (hD : 0 < (D:ℝ)) (hR : 0 < val p.d P.R) {N1 N2 H} (h : sup p D P N1 N2 H = true) {z} (hz : z ∈ Kset p) :
    val p.d N1*px p D P z + val p.d N2*py p D P z ≤ val p.d H/D := by
  simp only [sup, List.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨e, he, e', he', ⟨⟨hK, ha⟩, hb⟩, hT⟩ := h
  have hK := zpos_ok hK; have ha := znn_ok ha; have hb := znn_ok hb; have hT := znn_ok hT
  simp only [val_crs, val_sub, val_dot, val_mul, val_int] at hK ha hb hT
  have h1 := mul_le_mul_of_nonneg_left (hz e he) ha
  have h2 := mul_le_mul_of_nonneg_left (hz e' he') hb
  set n1 := val p.d N1*val p.d P.C + val p.d N2*val p.d P.S
  set n2 := val p.d N2*val p.d P.C - val p.d N1*val p.d P.S
  set K := val p.d e.1*val p.d e'.2.1 - val p.d e.2.1*val p.d e'.1
  have key : K*(n1*z.re + n2*z.im) = (n1*val p.d e'.2.1 - n2*val p.d e'.1)*(val p.d e.1*z.re+val p.d e.2.1*z.im)
      + (val p.d e.1*n2 - val p.d e.2.1*n1)*(val p.d e'.1*z.re+val p.d e'.2.1*z.im) := by ring
  have : K*(D*(n1*z.re+n2*z.im)) ≤ K*(val p.d P.R*(val p.d H - (val p.d N1*val p.d P.c1 + val p.d N2*val p.d P.c2))) := by
    have := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hD.le
    push_cast at hT; nlinarith
  have := le_of_mul_le_mul_left this hK
  have e0 : val p.d N1*px p D P z + val p.d N2*py p D P z = (val p.d N1*val p.d P.c1 + val p.d N2*val p.d P.c2)/D + (n1*z.re+n2*z.im)/val p.d P.R := by
    simp only [px, py, n1, n2]; field_simp; ring
  rw [e0, div_add_div _ _ hD.ne' hR.ne', div_le_div_iff₀ (mul_pos hD hR) hD]
  have := mul_le_mul_of_nonneg_left this hD.le
  nlinarith
theorem side_ok (hD : 0 < (D:ℝ)) (hR : 0 < val p.d P.R) (hu : val p.d P.C^2+val p.d P.S^2 = val p.d P.R^2) {e} (he : e ∈ p.edges) {z} (hz : z ∈ Kset p) :
    val p.d (side p D P e).1*px p D P z + val p.d (side p D P e).2.1*py p D P z ≤ val p.d (side p D P e).2.2/D := by
  have h := hz e he
  simp only [side, val_sub, val_dot, val_mul, val_add, val_int]; push_cast
  rw [le_div_iff₀ hD]
  have e0 : ((val p.d e.1*val p.d P.C - val p.d e.2.1*val p.d P.S)*px p D P z + (val p.d e.1*val p.d P.S + val p.d e.2.1*val p.d P.C)*py p D P z)*D =
      (val p.d e.1*val p.d P.C - val p.d e.2.1*val p.d P.S)*val p.d P.c1 + (val p.d e.1*val p.d P.S + val p.d e.2.1*val p.d P.C)*val p.d P.c2
      + D*val p.d P.R*(val p.d e.1*z.re+val p.d e.2.1*z.im) := by
    simp only [px, py]; field_simp
    linear_combination (D:ℝ)*(val p.d e.1*z.re+val p.d e.2.1*z.im)*hu
  rw [e0]
  have := mul_le_mul_of_nonneg_left h (mul_pos hD hR).le
  linarith

/-- 배치를 합동 변환으로 -/
theorem pose_iso (hR : 0 < val p.d P.R) (hu : val p.d P.C^2+val p.d P.S^2 = val p.d P.R^2) :
    ∃ f : ℂ ≃ᵢ ℂ, ∀ z, f z = ⟨px p D P z, py p D P z⟩ := by
  have hn : ‖(⟨val p.d P.C/val p.d P.R, val p.d P.S/val p.d P.R⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_mk]; field_simp; linarith
  obtain ⟨w, hw⟩ : ∃ w : Circle, (w : ℂ) = ⟨val p.d P.C/val p.d P.R, val p.d P.S/val p.d P.R⟩ :=
    ⟨(⟨_, mem_sphere_zero_iff_norm.2 hn⟩ : Metric.sphere (0:ℂ) 1), rfl⟩
  refine ⟨(rotation w).toIsometryEquiv.trans (IsometryEquiv.addRight ⟨val p.d P.c1/D, val p.d P.c2/D⟩), fun z => ?_⟩
  change rotation w z + (⟨val p.d P.c1/D, val p.d P.c2/D⟩ : ℂ) = _
  rw [rotation_apply, hw]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, px]; ring
  · simp only [Complex.add_im, Complex.mul_im, py]; ring

theorem half_int {a b c : ℝ} (h : 0 < a^2+b^2) {S : Set ℂ} (hS : ∀ z ∈ S, a*z.re+b*z.im ≤ c) {z} (hz : z ∈ interior S) : a*z.re+b*z.im < c := by
  obtain ⟨ε, e0, hb⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hz)
  have nn : 0 < ‖(⟨a, b⟩ : ℂ)‖ := norm_pos_iff.2 fun e => by
    have h1 := congrArg Complex.re e; have h2 := congrArg Complex.im e; simp at h1 h2; rw [h1, h2] at h; norm_num at h
  set δ := ε/(2*‖(⟨a, b⟩ : ℂ)‖) with hδ
  have d0 : 0 < δ := by positivity
  have := hS (z + (δ:ℝ) • (⟨a, b⟩ : ℂ)) (hb (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg d0.le, hδ]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith))
  simp at this
  nlinarith

theorem apart_ok {Q : Pose} (hD : 0 < (D:ℝ)) (hR : 0 < val p.d P.R) (hu : val p.d P.C^2+val p.d P.S^2 = val p.d P.R^2) (hR' : 0 < val p.d Q.R)
    (h : apart p D P Q = true) : Disjoint (interior ((fun z => (⟨px p D P z, py p D P z⟩ : ℂ)) '' Kset p)) (interior ((fun z => (⟨px p D Q z, py p D Q z⟩ : ℂ)) '' Kset p)) := by
  simp only [apart, List.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨e, he, h1, h2⟩ := h
  have h1 := zpos_ok h1; rw [val_dot] at h1
  rw [Set.disjoint_left]
  intro z hz hz'
  have a1 := half_int (c := val p.d (side p D P e).2.2/D) (by linarith : 0 < (val p.d (side p D P e).1)^2+(val p.d (side p D P e).2.1)^2)
    (by rintro _ ⟨w, hw, rfl⟩; exact side_ok hD hR hu he hw) hz
  have a2 := interior_subset hz'
  obtain ⟨w, hw, rfl⟩ := a2
  have := sup_ok hD hR' h2 hw
  simp only [val_neg] at this
  rw [neg_div] at this; simp only at a1; linarith

theorem pairs_ok : ∀ {l : List Pose}, pairs p D l = true → ∀ i j : Fin l.length, i < j → apart p D l[i] l[j] = true ∨ apart p D l[j] l[i] = true
  | [], _, i, _, _ => i.elim0
  | P::l, h, i, j, hij => by
    simp only [pairs, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at h
    obtain ⟨j, hj⟩ := j; obtain ⟨i, hi⟩ := i
    cases j with
    | zero => exact absurd hij (Nat.not_lt_zero _)
    | succ j =>
      cases i with
      | zero => exact h.1 _ (List.getElem_mem (by simpa using hj))
      | succ i => exact pairs_ok h.2 ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩ (by simpa [Fin.lt_def] using hij)

/-- 상계 정리: 배치가 통과하면 그만큼 들어간다 -/
theorem upper {l : List Pose} (h : placeOK p D l = true) : Fits l.length (Kset p) (Cset p) := by
  simp only [placeOK, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hD, hP⟩, hpair⟩ := h
  have hD : 0 < (D:ℝ) := by exact_mod_cast Nat.le_of_ble_eq_true hD
  have u : ∀ P ∈ l, 0 < val p.d P.R ∧ val p.d P.C^2+val p.d P.S^2 = val p.d P.R^2 := fun P hp => by
    have := hP P hp; simp only [poseOK, Bool.and_eq_true] at this
    have h2 := zeq_ok (d := p.d) this.1.1.2; rw [val_dot, val_mul] at h2
    exact ⟨zpos_ok this.1.1.1, by linarith⟩
  have key : ∀ i : Fin l.length, ∃ f : ℂ ≃ᵢ ℂ, f '' Kset p = (fun z => (⟨px p D l[i] z, py p D l[i] z⟩ : ℂ)) '' Kset p := fun i => by
    obtain ⟨f, hf⟩ := pose_iso (D := D) (u _ (List.getElem_mem i.2)).1 (u _ (List.getElem_mem i.2)).2
    exact ⟨f, Set.image_congr fun z _ => hf z⟩
  choose f hf using key
  refine ⟨f, fun i => ?_, fun i j hij => ?_⟩
  · rw [hf]; rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hR, hu⟩ := u _ (List.getElem_mem i.2)
    have := hP _ (List.getElem_mem i.2)
    simp only [poseOK, Bool.and_eq_true, List.all_eq_true] at this
    obtain ⟨⟨-, hW⟩, hL⟩ := this
    refine ⟨fun N hN => ?_, fun hell => ?_⟩
    · have := sup_ok hD hR (hW N hN) hz
      rw [val_mul, val_int] at this; push_cast at this; rwa [mul_div_cancel_left₀ _ hD.ne'] at this
    · have v1 : val p.d (1,0) = 1 := by simp [val]
      have v0 : val p.d (0,0) = 0 := by simp [val]
      simp only [hell, Bool.not_true, Bool.false_or, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at hL
      rintro ⟨x0, y0⟩
      have x0 : 0 < px p D l[i.1] z := x0
      have y0 : 0 < py p D l[i.1] z := y0
      rcases hL with (h | h) | ⟨e, he, ⟨⟨a1, a2⟩, a3⟩, a4⟩
      · have := sup_ok hD hR h hz; rw [v1, v0] at this; simp only [zero_div] at this; linarith
      · have := sup_ok hD hR h hz; rw [v1, v0] at this; simp only [zero_div] at this; linarith
      · have b1 := znn_ok a1; have b2 := znn_ok a2; have b3 := zpos_ok a3; have b4 := znn_ok a4
        rw [val_add] at b3; rw [val_neg] at b4
        have := side_ok hD hR hu he hz
        have c : val p.d (side p D l[i.1] e).2.2/D ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hD.le
        have q1 := mul_nonneg b1 x0.le; have q2 := mul_nonneg b2 y0.le
        rcases b1.eq_or_lt with h | h
        · have := mul_pos (by linarith : 0 < val p.d (side p D l[i.1] e).2.1) y0; linarith
        · have := mul_pos h x0; linarith
  · rw [hf, hf]
    obtain ⟨hR, hu⟩ := u _ (List.getElem_mem i.2); obtain ⟨hR', hu'⟩ := u _ (List.getElem_mem j.2)
    rcases lt_or_gt_of_ne hij with h | h
    · rcases pairs_ok hpair i j h with h | h
      · exact apart_ok hD hR hu hR' h
      · exact (apart_ok hD hR' hu' hR h).symm
    · rcases pairs_ok hpair j i h with h | h
      · exact (apart_ok hD hR' hu' hR h).symm
      · exact apart_ok hD hR hu hR' h
end Packing.Cert
