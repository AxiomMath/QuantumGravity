import QG.Scalar.Fields.Flight.Grazing.FlightGrazingStrip

noncomputable section

namespace QG.Scalar.Fields

open Filter Set Metric MeasureTheory ScalarModel ScalarModel.Null Boson Canonical Canonical.Stations
open Canonical.BH.RegularFlow Canonical.StationSources QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Laboratory.PilotGrazingAmbient QG.Scalar.Laboratory.PilotGrazingDatePairs
open QG.Scalar.Measurements.Stations
open scoped ContDiff

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

theorem flight_frame_open_strip {c : Constants} {τ : ℝ} (F : EinsteinFlow c) (hτ : 0 < τ)
    {r : ℝ} (hr : 0 < r) :
    ∃ cap > (0:ℝ), ∀ {x : Realized c} {e : Canonical.Background x}
      {χ : Test} {hχ : Completion χ} {b : ℝ} {center : Param}
      (B : SeedBox e hχ b τ center),
      (∀ β ∈ closedBall center B.r, xNorm 6 (energyData c (B.z β)) < cap) →
      ∃ O : Set Param, IsOpen O ∧ O ⊆ B.V ∩ {θ : Param | 0 < θ.1} ∧
        (∃ ρ > (0:ℝ), cthickening ρ (closedBall center B.r) ⊆ O) ∧
        let y := fun q : Param × ℝ => F.flow (energyData c (seedLabel c χ q.1)) q.2
        let I := O ×ˢ Ioo (-τ) τ
        (∀ q ∈ I, SmoothEnergy (y q) ∧ xNorm 2 (y q) ≤ r) ∧
        ∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ y) I := by
  let T := max τ (F.time / r)
  have hτT : τ ≤ T := le_max_left ..
  have hT : 0 < T := hτ.trans_le hτT
  obtain ⟨d, A, δ, cap, W, hδ, hTime, hcap, hStrip⟩ := pilotGrazingKernelStrip F hT
  have hSize : δ < r := by
    by_contra! h
    have hRatio : F.time / δ ≤ F.time / r := div_le_div_of_nonneg_left F.sizes.2.1.le hr h
    have hMax : F.time / r ≤ T := le_max_right ..
    linarith only [hTime, hRatio, hMax, hT]
  refine ⟨cap, hcap, ?_⟩
  intro x e χ hχ b center B hB
  obtain ⟨O, hO, hCover, hIn, hPos, hKer, hC⟩ := hStrip B hB
  refine ⟨O, hO, fun θ hθ => ⟨hIn hθ, hPos θ hθ⟩,
    (isCompact_closedBall center B.r).exists_cthickening_subset_open hO hCover, ?_, ?_⟩
  · intro q hq
    obtain ⟨hs, hb, hNorm⟩ := hKer q.1 hq.1
    have ht : |q.2| ≤ T := (abs_lt.mpr hq.2).le.trans hτT
    have hWait : |q.2| ≤ F.time / δ := by linarith only [ht, hT, hTime]
    have hSmooth := ((W.interval hδ hs hb).solved.2 q.2 (abs_le.mp hWait)).2.1
    exact ⟨hSmooth, ((lower_X (by decide : 2 ≤ 6) (hSmooth 6)).2.trans (hNorm _ ht)).trans hSize.le⟩
  · intro m
    exact (hC m).mono (Set.prod_mono Subset.rfl (Ioo_subset_Ioo (neg_le_neg hτT) hτT))

end QG.Scalar.Fields
