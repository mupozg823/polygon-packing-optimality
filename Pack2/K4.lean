import Pack2.K3
/-! 배치 검산기: 조각마다 회전 (C,S)/R 과 중심 (c1,c2)/D 를 받아 그릇 안에 들고 서로 속이 겹치지 않는지 확인한다. -/
namespace Packing.K
open Packing.Cert (ile small_all quad)
variable {F : Fd}
open Real

structure Pose (F : Fd) where
  C : F.α
  S : F.α
  R : F.α
  c1 : F.α
  c2 : F.α
def zsub (x y : F.α) : F.α := F.add x (F.neg y)
def dot (F : Fd) (a b x y : F.α) : F.α := F.add (F.mul a x) (F.mul b y)
/-- 놓인 조각의 모든 점이 N·x ≤ H/D 를 지킨다: 돌린 N 을 두 변의 음 아닌 합으로 적어 본다 -/
def sup (p : (Prob F)) (D : Nat) (P : (Pose F)) (N1 N2 H : F.α) : Bool :=
  let n1 := dot F N1 N2 P.C P.S; let n2 := zsub (F.mul N2 P.C) (F.mul N1 P.S)
  let T := F.mul P.R (zsub H (dot F N1 N2 P.c1 P.c2))
  p.edges.any fun e => p.edges.any fun e' =>
    let K := crs F (e.1, e.2.1) (e'.1, e'.2.1); let a := crs F (n1, n2) (e'.1, e'.2.1); let b := crs F (e.1, e.2.1) (n1, n2)
    F.pos K && F.nn a && F.nn b && F.nn (zsub (F.mul K T) (F.mul (F.z D) (dot F a b e.2.2 e'.2.2)))
/-- 변 e 를 놓인 조각에 맞춰 돌린 반평면 (N1,N2,H): N·x ≤ H/D -/
def side (p : (Prob F)) (D : Nat) (P : (Pose F)) (e : F.α × F.α × F.α) : F.α × F.α × F.α :=
  let N1 := zsub (F.mul e.1 P.C) (F.mul e.2.1 P.S); let N2 := dot F e.1 e.2.1 P.S P.C
  (N1, N2, F.add (F.mul (F.mul (F.z D) P.R) e.2.2) (dot F N1 N2 P.c1 P.c2))
def poseOK (p : (Prob F)) (D : Nat) (P : (Pose F)) : Bool :=
  F.pos P.R && zeq F (dot F P.C P.S P.C P.S) (F.mul P.R P.R) &&
  (p.walls.all fun N => sup p D P N.1 N.2.1 (F.mul (F.z D) N.2.2)) &&
  (!p.ell || sup p D P (F.z 1) (F.z 0) (F.z 0) || sup p D P (F.z 0) (F.z 1) (F.z 0) ||
    p.edges.any fun e => let q := side p D P e; F.nn q.1 && F.nn q.2.1 && F.pos (F.add q.1 q.2.1) && F.nn (F.neg q.2.2))
def apart (p : (Prob F)) (D : Nat) (P Q : (Pose F)) : Bool :=
  p.edges.any fun e => let q := side p D P e
    F.pos (dot F q.1 q.2.1 q.1 q.2.1) && sup p D Q (F.neg q.1) (F.neg q.2.1) (F.neg q.2.2)
def pairs (p : (Prob F)) (D : Nat) : List (Pose F) → Bool
  | [] => true
  | P::l => (l.all fun Q => apart p D P Q || apart p D Q P) && pairs p D l
def placeOK (p : (Prob F)) (D : Nat) (l : List (Pose F)) : Bool := Nat.ble 1 D && l.all (poseOK p D) && pairs p D l

/-! ## 뜻 -/
theorem val_sub (F : Fd) (x y) : F.v (zsub x y) = F.v x - F.v y := by rw [zsub, F.v_add, F.v_neg]; ring
theorem val_dot (F : Fd) (a b x y) : F.v (dot F a b x y) = F.v a*F.v x + F.v b*F.v y := by rw [dot, F.v_add, F.v_mul, F.v_mul]
theorem val_crs (F : Fd) (x y) : F.v (crs F x y) = F.v x.1*F.v y.2 - F.v x.2*F.v y.1 := by rw [crs, F.v_add, F.v_neg, F.v_mul, F.v_mul]; ring

section
variable (p : (Prob F)) (D : Nat) (P : (Pose F))
/-- 놓인 점의 좌표 -/
noncomputable def px (z : ℂ) : ℝ := F.v P.c1/D + (F.v P.C*z.re - F.v P.S*z.im)/F.v P.R
noncomputable def py (z : ℂ) : ℝ := F.v P.c2/D + (F.v P.S*z.re + F.v P.C*z.im)/F.v P.R
end
variable {p : (Prob F)} {D : Nat} {P : (Pose F)}

theorem sup_ok (hD : 0 < (D:ℝ)) (hR : 0 < F.v P.R) {N1 N2 H} (h : sup p D P N1 N2 H = true) {z} (hz : z ∈ Kset p) :
    F.v N1*px D P z + F.v N2*py D P z ≤ F.v H/D := by
  simp only [sup, List.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨e, he, e', he', ⟨⟨hK, ha⟩, hb⟩, hT⟩ := h
  have hK := F.pos_ok hK; have ha := F.nn_ok ha; have hb := F.nn_ok hb; have hT := F.nn_ok hT
  simp only [val_crs, val_sub, val_dot, F.v_mul, F.v_z] at hK ha hb hT
  have h1 := mul_le_mul_of_nonneg_left (hz e he) ha
  have h2 := mul_le_mul_of_nonneg_left (hz e' he') hb
  set n1 := F.v N1*F.v P.C + F.v N2*F.v P.S
  set n2 := F.v N2*F.v P.C - F.v N1*F.v P.S
  set K := F.v e.1*F.v e'.2.1 - F.v e.2.1*F.v e'.1
  have key : K*(n1*z.re + n2*z.im) = (n1*F.v e'.2.1 - n2*F.v e'.1)*(F.v e.1*z.re+F.v e.2.1*z.im)
      + (F.v e.1*n2 - F.v e.2.1*n1)*(F.v e'.1*z.re+F.v e'.2.1*z.im) := by ring
  have : K*(D*(n1*z.re+n2*z.im)) ≤ K*(F.v P.R*(F.v H - (F.v N1*F.v P.c1 + F.v N2*F.v P.c2))) := by
    have := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hD.le
    push_cast at hT; nlinarith
  have := le_of_mul_le_mul_left this hK
  have e0 : F.v N1*px D P z + F.v N2*py D P z = (F.v N1*F.v P.c1 + F.v N2*F.v P.c2)/D + (n1*z.re+n2*z.im)/F.v P.R := by
    simp only [px, py, n1, n2]; field_simp; ring
  rw [e0, div_add_div _ _ hD.ne' hR.ne', div_le_div_iff₀ (mul_pos hD hR) hD]
  have := mul_le_mul_of_nonneg_left this hD.le
  nlinarith
theorem side_ok (hD : 0 < (D:ℝ)) (hR : 0 < F.v P.R) (hu : F.v P.C^2+F.v P.S^2 = F.v P.R^2) {e} (he : e ∈ p.edges) {z} (hz : z ∈ Kset p) :
    F.v (side p D P e).1*px D P z + F.v (side p D P e).2.1*py D P z ≤ F.v (side p D P e).2.2/D := by
  have h := hz e he
  simp only [side, val_sub, val_dot, F.v_mul, F.v_add, F.v_z]; push_cast
  rw [le_div_iff₀ hD]
  have e0 : ((F.v e.1*F.v P.C - F.v e.2.1*F.v P.S)*px D P z + (F.v e.1*F.v P.S + F.v e.2.1*F.v P.C)*py D P z)*D =
      (F.v e.1*F.v P.C - F.v e.2.1*F.v P.S)*F.v P.c1 + (F.v e.1*F.v P.S + F.v e.2.1*F.v P.C)*F.v P.c2
      + D*F.v P.R*(F.v e.1*z.re+F.v e.2.1*z.im) := by
    simp only [px, py]; field_simp
    linear_combination (D:ℝ)*(F.v e.1*z.re+F.v e.2.1*z.im)*hu
  rw [e0]
  have := mul_le_mul_of_nonneg_left h (mul_pos hD hR).le
  linarith

/-- 배치를 합동 변환으로 -/
theorem pose_iso (hR : 0 < F.v P.R) (hu : F.v P.C^2+F.v P.S^2 = F.v P.R^2) :
    ∃ f : ℂ ≃ᵢ ℂ, ∀ z, f z = ⟨px D P z, py D P z⟩ := by
  have hn : ‖(⟨F.v P.C/F.v P.R, F.v P.S/F.v P.R⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_mk]; field_simp; linarith
  obtain ⟨w, hw⟩ : ∃ w : Circle, (w : ℂ) = ⟨F.v P.C/F.v P.R, F.v P.S/F.v P.R⟩ :=
    ⟨(⟨_, mem_sphere_zero_iff_norm.2 hn⟩ : Metric.sphere (0:ℂ) 1), rfl⟩
  refine ⟨(rotation w).toIsometryEquiv.trans (IsometryEquiv.addRight ⟨F.v P.c1/D, F.v P.c2/D⟩), fun z => ?_⟩
  change rotation w z + (⟨F.v P.c1/D, F.v P.c2/D⟩ : ℂ) = _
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

theorem apart_ok {Q : (Pose F)} (hD : 0 < (D:ℝ)) (hR : 0 < F.v P.R) (hu : F.v P.C^2+F.v P.S^2 = F.v P.R^2) (hR' : 0 < F.v Q.R)
    (h : apart p D P Q = true) : Disjoint (interior ((fun z => (⟨px D P z, py D P z⟩ : ℂ)) '' Kset p)) (interior ((fun z => (⟨px D Q z, py D Q z⟩ : ℂ)) '' Kset p)) := by
  simp only [apart, List.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨e, he, h1, h2⟩ := h
  have h1 := F.pos_ok h1; rw [val_dot] at h1
  rw [Set.disjoint_left]
  intro z hz hz'
  have a1 := half_int (c := F.v (side p D P e).2.2/D) (by linarith : 0 < (F.v (side p D P e).1)^2+(F.v (side p D P e).2.1)^2)
    (by rintro _ ⟨w, hw, rfl⟩; exact side_ok hD hR hu he hw) hz
  have a2 := interior_subset hz'
  obtain ⟨w, hw, rfl⟩ := a2
  have := sup_ok hD hR' h2 hw
  simp only [F.v_neg] at this
  rw [neg_div] at this; simp only at a1; linarith

theorem pairs_ok : ∀ {l : List (Pose F)}, pairs p D l = true → ∀ i j : Fin l.length, i < j → apart p D l[i] l[j] = true ∨ apart p D l[j] l[i] = true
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
theorem upper {l : List (Pose F)} (h : placeOK p D l = true) : Fits l.length (Kset p) (Cset p) := by
  simp only [placeOK, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hD, hP⟩, hpair⟩ := h
  have hD : 0 < (D:ℝ) := by exact_mod_cast Nat.le_of_ble_eq_true hD
  have u : ∀ P ∈ l, 0 < F.v P.R ∧ F.v P.C^2+F.v P.S^2 = F.v P.R^2 := fun P hp => by
    have := hP P hp; simp only [poseOK, Bool.and_eq_true] at this
    have h2 := zeq_ok this.1.1.2; rw [val_dot, F.v_mul] at h2
    exact ⟨F.pos_ok this.1.1.1, by linarith⟩
  have key : ∀ i : Fin l.length, ∃ f : ℂ ≃ᵢ ℂ, f '' Kset p = (fun z => (⟨px D l[i] z, py D l[i] z⟩ : ℂ)) '' Kset p := fun i => by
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
      rw [F.v_mul, F.v_z] at this; push_cast at this; rwa [mul_div_cancel_left₀ _ hD.ne'] at this
    · have v1 : F.v (F.z 1) = 1 := by simp [F.v_z]
      have v0 : F.v (F.z 0) = 0 := by simp [F.v_z]
      simp only [hell, Bool.not_true, Bool.false_or, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at hL
      rintro ⟨x0, y0⟩
      have x0 : 0 < px D l[i.1] z := x0
      have y0 : 0 < py D l[i.1] z := y0
      rcases hL with (h | h) | ⟨e, he, ⟨⟨a1, a2⟩, a3⟩, a4⟩
      · have := sup_ok hD hR h hz; rw [v1, v0] at this; simp only [zero_div] at this; linarith
      · have := sup_ok hD hR h hz; rw [v1, v0] at this; simp only [zero_div] at this; linarith
      · have b1 := F.nn_ok a1; have b2 := F.nn_ok a2; have b3 := F.pos_ok a3; have b4 := F.nn_ok a4
        rw [F.v_add] at b3; rw [F.v_neg] at b4
        have := side_ok hD hR hu he hz
        have c : F.v (side p D l[i.1] e).2.2/D ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hD.le
        have q1 := mul_nonneg b1 x0.le; have q2 := mul_nonneg b2 y0.le
        rcases b1.eq_or_lt with h | h
        · have := mul_pos (by linarith : 0 < F.v (side p D l[i.1] e).2.1) y0; linarith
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
end Packing.K
