import Pack2.J14
/-! 헐거운 조각을 뺀 틀: 조각 몇 개만의 자리에 배치가 없으면 전체의 자리에도 없다 -/
namespace Packing.J
deriving instance DecidableEq for Bx
variable {R : EnvR} {m n k : ℕ} {PL PL' : List (Nat × Nat)}
/-- 작은 묶음의 조각 i 는 전체의 조각 σ i -/
def subOK (n k : Nat) (σ : List Nat) (PL PL' : List (Nat × Nat)) (F F' : Fr) : Bool :=
  decide (F'.1.length ≤ k) && decide (σ.length = k) && decide σ.Nodup && σ.all (fun a => decide (a < n)) &&
  (List.range k).all (fun i => decide (F'.1[i]? = F.1[σ.getD i 0]?)) &&
  F'.2.all (fun e => F.2.any fun g => decide (g.2 = e.2) && decide ((PL'[e.1]?).map (fun ij => (σ.getD ij.1 0, σ.getD ij.2 0)) = PL[g.1]?) && (PL'[e.1]?).isSome)
theorem Cl.sub {F F' : Fr} (σ : List Nat) (h : Cl R m k PL' F') (hs : subOK n k σ PL PL' F F' = true) : Cl R m n PL F := by
  simp only [subOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true, List.mem_range] at hs
  obtain ⟨⟨⟨⟨⟨hl, hk⟩, hd⟩, hn⟩, hb⟩, he⟩ := hs
  intro x y t hF hB hE
  have gd : ∀ i (h : i < σ.length), σ.getD i 0 = σ[i] := fun i h => by simp [List.getD, List.getElem?_eq_getElem h]
  have hg : ∀ i < k, σ.getD i 0 < n := fun i hi => by
    rw [gd i (hk ▸ hi)]; exact hn _ (List.getElem_mem _)
  have hi : ∀ i < k, ∀ j < k, i ≠ j → σ.getD i 0 ≠ σ.getD j 0 := fun i hi j hj hij he => by
    rw [gd i (hk ▸ hi), gd j (hk ▸ hj)] at he
    exact hij ((List.Nodup.getElem_inj_iff hd).1 he)
  refine h (fun i => x (σ.getD i 0)) (fun i => y (σ.getD i 0)) (fun i => t (σ.getD i 0))
    ⟨fun i a => hF.wall _ (hg i a), fun i a => hF.cw _ (hg i a), fun i a j b c => hF.circ _ (hg i a) _ (hg j b) (hi i a j b c)⟩ (fun i b hib => ?_) (fun q l hq => ?_)
  · have ik : i < k := lt_of_lt_of_le (List.getElem?_eq_some_iff.1 hib).1 hl
    rw [hb i ik] at hib
    exact ⟨ik, (hB _ b hib).2⟩
  · obtain ⟨g, g1, ⟨g2, g3⟩, g4⟩ := he (q, l) hq
    obtain ⟨ij, h1, e, h2, h3⟩ := hE g.1 g.2 g1
    obtain ⟨uv, h4⟩ := Option.isSome_iff_exists.1 g4
    rw [h4, h1, Option.map_some, Option.some.injEq] at g3
    refine ⟨uv, h4, e, ?_, ?_⟩
    · rw [g2] at h2; exact h2
    · rw [← g3] at h3; exact h3
#print axioms Cl.sub
end Packing.J
