import QG.Scalar.Scattering.Collision.Generators.Core
import QG.Scalar.Scattering.Products.FieldPhase
import QG.Scalar.Scattering.Clustering.FieldSplitCharge

/-! Occupations above the number of incident groups contain a split block. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Scattering

open ScalarModel

private theorem fieldBlocks_sum_card {n g : ℕ} {p : SignedPhasePartition n}
    (hp : FieldBlocks g p) : (∑ a ∈ p, a.1.card) = n := by
  classical
  have hCover : p.biUnion Prod.fst = Finset.univ := by
    refine Finset.eq_univ_of_forall fun i => ?_
    obtain ⟨a, ha, _⟩ := hp.1.2.1 i
    exact Finset.mem_biUnion.mpr ⟨a, ha.1, ha.2⟩
  have hDisjoint : Set.PairwiseDisjoint (↑p : Set (Finset (Fin n) × Bool)) Prod.fst := by
    intro a ha b hb hab
    refine Finset.disjoint_left.mpr fun i hai hbi => ?_
    obtain ⟨d, _, hd⟩ := hp.1.2.1 i
    exact hab ((hd a ⟨ha, hai⟩).trans (hd b ⟨hb, hbi⟩).symm)
  rw [← Finset.card_biUnion hDisjoint, hCover, Finset.card_univ, Fintype.card_fin]

/-- Each nonempty block uses at least one leg of its occupation. -/
theorem FieldBlocks.le {n g : ℕ} {p : SignedPhasePartition n}
    (hp : FieldBlocks g p) : g ≤ n := by
  calc
    g = ∑ _a ∈ p, 1 := by simp [hp.2.2]
    _ ≤ ∑ a ∈ p, a.1.card := Finset.sum_le_sum fun a ha =>
      Finset.card_pos.mpr (hp.1.1 a ha)
    _ = n := fieldBlocks_sum_card hp

/-- If there are more legs than blocks, some block contains at least two legs. -/
theorem FieldBlocks.split {n g : ℕ} {p : SignedPhasePartition n}
    (hp : FieldBlocks g p) (hn : g < n) : IsSplitPartition p := by
  classical
  refine ⟨hp.1, ?_⟩
  by_contra h
  have hSmall (a) (ha : a ∈ p) : a.1.card ≤ 1 :=
    Nat.le_of_lt_succ (Nat.lt_of_not_ge fun hCard => h ⟨a, ha, hCard⟩)
  have hn' : n ≤ g := calc
    n = ∑ a ∈ p, a.1.card := (fieldBlocks_sum_card hp).symm
    _ ≤ ∑ _a ∈ p, 1 := Finset.sum_le_sum hSmall
    _ = g := by simp [hp.2.2]
  exact (not_lt_of_ge hn') hn

/-- Free inversion of a finite field family supported above its number of
positive groups gives a split output with the same occupation cutoff. -/
theorem fieldPhase_split {c : Constants} (x : Realized c) {g N : ℕ} {u : ℝ → x.H.E}
    (hN : ∀ t, finiteCount x N (u t))
    (hlow : ∀ n ≤ g, ∀ t, x.F.wave n (u t) =ᵐ[volume] 0)
    (h : ∀ n, g < n → FieldPhase c g (fun t => x.F.wave n (u t))) :
    SplitOutput x (fun t => x.F.free (-t) (u t)) := by
  refine splitOutput_of_signed x u N
    (fun n hn t => (finiteCount_iff N (u t)).mp (hN t) n hn) ?_
  intro n
  by_cases hn : g < n
  · obtain ⟨f, hMem, hSupport, hWave⟩ := h n hn
    exact ⟨f, ⟨hMem, fun p hp => hSupport p (fun hBlock => hp (hBlock.split hn))⟩, hWave⟩
  · have hZero (t : ℝ) :
        signedPhaseSector c t (0 : SignedPhasePartition n → Sector n) = 0 := by
      funext k i
      simp [signedPhaseSector]
    exact ⟨0, ⟨fun _ _ => by simp, fun _ _ => rfl⟩,
      fun t => by simpa only [hZero] using hlow n (le_of_not_gt hn) t⟩

end QG.Scalar.Scattering
