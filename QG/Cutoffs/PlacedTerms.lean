import QG.Cutoffs.DerivativeSize
import QG.Cutoffs.SelectedLimits

/-! Estimate at the last eligible stage for every level of the same tested series,
including the entire law. -/

noncomputable section
open Filter
namespace QG.Cutoffs
open ScalarModel
open QG.Approximation hiding Pattern

variable {n : ℕ} {K : Set (Sample n)}

theorem mappedTermsCost {H H' : Hilbert} (U : Unitary H H') (X : Values H) (Y : Values H')
    (L : Terms n) (z : Sample n) {ε : ℝ}
    (h : ∀ t ∈ L, dist (U (X n t.2 z)) (Y n t.2 z) ≤ ε) :
    dist (U (combine X L z)) (combine Y L z) ≤ coefficientSum L * ε := by
  simp only [combine,map_list_sum,List.map_map,Function.comp_def,map_smul]
  exact sumTermsCost (fun w => U (X n w z)) (fun w => Y n w z) L h

theorem compactLists (F : TestLists) (hbar : ℝ) (L : Terms n) (hK : IsCompact K) :
    ∃ N, ∀ j ≥ N, ∀ t ∈ L, K ⊆ F.bounded hbar n t.2 j := by
  induction L with
  | nil => exact ⟨0,by simp⟩
  | cons t L ih =>
    let U := fun j => interior (F.bounded hbar n t.2 j)
    have hU : K ⊆ ⋃ j, U j := by
      intro z _
      obtain ⟨j,hj⟩ := F.covers hbar n t.2 z
      exact Set.mem_iUnion.mpr ⟨j,mem_interior_iff_mem_nhds.mpr hj⟩
    have hu : Monotone U := fun _ _ h => interior_mono (F.grows hbar n t.2 h)
    obtain ⟨m,hm⟩ := hK.elim_directed_cover U (fun _ => isOpen_interior) hU hu.directed_le
    obtain ⟨N,hN⟩ := ih
    refine ⟨max m N,fun j hj u h => ?_⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact hm.trans ((hu (le_of_max_le_left hj)).trans interior_subset)
    · exact hN j (le_of_max_le_right hj) u h

variable {c : Constants} {P : WeightedAxes} {H : Hilbert} {Z : Values H}
    {F : TestLists} {m : ℕ → ℕ} (S : Selected c P Z F)
    (b : TestedSeries c P S.bands S.request m)

theorem placedWord {a : Site} (hj : 0 < eligibleAt S.m (counts a))
    (ha : InBox a (eligibleAt S.m (counts a))) {l : Level}
    (hl : allowedAt b.series.threshold a l) {w : Mixed n} {z : Sample n}
    (hz : z ∈ F.bounded c.hbar n w (eligibleAt S.m (counts a))) :
    dist (S.here a ((testedData b).atLevel a l n w z)) (Z n w z) ≤
      (eligibleAt S.m (counts a) : ℝ)⁻¹ := by
  have hi : eligibleAt S.m (counts a) ≤ (counts a).index := eligible_le ..
  have hw := levelWord b (ha.mono (hi.trans (Nat.le_succ _))) hl hz.2.1 hz.2.2
  rw [← countDemand_add hj]
  refine (dist_triangle _ _ _).trans (add_le_add ?_ (selectedEstimate S hj ha hz))
  exact ((S.here a).isometry.dist_eq _ _).trans_le hw

theorem placedTerms (g s : ℕ) (L : Terms n) (hK : IsCompact K) :
    ∀ᶠ i in Setting.removal g s b.series.threshold,
      let a := site i
      let j := eligibleAt S.m (counts a)
      0 < j ∧ ∀ l, allowedAt b.series.threshold a l → ∀ z ∈ K,
        dist (S.here a (combine ((testedData b).atLevel a l) L z)) (combine Z L z) ≤
          coefficientSum L * (j : ℝ)⁻¹ := by
  obtain ⟨N,hN⟩ := compactLists F c.hbar L hK
  have hj := (eligibleLimit S.m).comp (countsLimit (bg := g) (bs := s) (J := b.series.threshold))
  filter_upwards [hj.eventually (eventually_ge_atTop (max N (max 1 (max g s))))] with i hi
  obtain ⟨hn,hb⟩ := max_le_iff.mp hi
  have hp : 0 < eligibleAt S.m (counts (site i)) := le_of_max_le_left hb
  refine ⟨hp,fun l hl z hz => ?_⟩
  exact mappedTermsCost _ _ _ _ _ fun t ht =>
    placedWord S b hp ((settingBox i).mono hb) hl (hN _ hn t ht hz)

end QG.Cutoffs
