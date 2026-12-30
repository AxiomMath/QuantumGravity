import QG.Cutoffs.BandMatch
import QG.Cutoffs.OrderDemand
import QG.Approximation.Regulators.Ceilings

/-! The last eligible stage exhausts every fixed graph request.
None of the count estimates use a relation between the two counts. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Cutoffs
open ScalarModel QG.Approximation

theorem eligibleLimit (m : ℕ → ℕ) : Tendsto (eligibleAt m) countTail atTop := by
  refine tendsto_atTop.mpr fun k => countEventually.mpr ?_
  obtain ⟨N,h⟩ := eligible_cofinal m k
  exact ⟨N,fun A => h A.g A.s⟩

variable {c : Constants} {P : WeightedAxes} {H : Hilbert} {Z : Values H}
    {F : TestLists} (S : Selected c P Z F)

theorem selectedDemand : ExhaustsGraphs S.request := by
  have hi := eligibleLimit S.m
  have ha := largeDecay hi
  have he := ha.div_const 2
  rw [zero_div] at he
  exact ⟨⟨he,hi,tendsto_natCast_atTop_atTop.comp hi⟩,hi,ha⟩

theorem selectedScale : Tendsto S.bands.δ countTail (𝓝 0) := by
  apply squeeze_zero' (.of_forall fun A => (S.bands.pos A).le) _ (selectedDemand S).tolerance
  filter_upwards [(eligibleLimit S.m).eventually (eventually_gt_atTop 0)] with A ha
  exact (S.test A ha).1

theorem selectedEstimate {a : Site} (hj : 0 < eligibleAt S.m (counts a))
    (ha : InBox a (eligibleAt S.m (counts a))) {n : ℕ} {w : Mixed n} {z : Sample n}
    (hz : z ∈ F.bounded c.hbar n w (eligibleAt S.m (counts a))) :
    dist (S.here a (bandColumns c P S.bands a n w z)) (Z n w z) ≤ (S.request (counts a)).ε := by
  rw [S.here_box ha]
  exact (S.test (counts a) hj).2 (inside a ha) _ (bandModel c P S.bands a).benchmark n w z hz

/-- Preparation already matches the genuine reference laws, before
any choice of the geometric series or of the demanded accuracy. -/
theorem selectedMatch : BandMatch c P S.bands S.here Z := by
  intro j n w K hK
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK,
    tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro z _
  rw [tendsto_uniformity_iff_dist_tendsto_zero]
  obtain ⟨k,hk⟩ := F.covers c.hbar n w z
  have hb : ∀ᶠ y in 𝓝 z, y ∈ F.bounded c.hbar n w k := hk
  have ha := ((eligibleLimit S.m).comp (siteCountsLimit j)).eventually
    (eventually_ge_atTop (max k (max 1 j)))
  have he := (selectedDemand S).tolerance.comp (siteCountsLimit j)
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ (he.comp tendsto_fst)
  filter_upwards [((inSiteBox j).and ha).prod_mk (hb.filter_mono nhdsWithin_le_nhds)]
    with p hp
  obtain ⟨⟨hb,hj⟩,hz⟩ := hp
  obtain ⟨hk,hj⟩ := max_le_iff.mp hj
  rw [dist_comm]
  exact selectedEstimate S (le_of_max_le_left hj) (hb.mono (le_of_max_le_right hj))
    (F.grows c.hbar n w hk hz)

end QG.Cutoffs
