import QG.Scalar.Measurements.Survey.Rim.PilotGrazingRegisteredOrbit
import QG.Scalar.Fields.Flight.Screen.FlightFrameRegular
import QG.Scalar.Geometry.Flow.AffineBounds

/-! The signed seed orbit on an open neighbourhood of the installed pilot thickening. -/

noncomputable section

open Set Metric QG.ScalarModel QG.ScalarModel.Null QG.Canonical
open QG.Canonical.Stations QG.Canonical.BH.RegularFlow QG.Scalar.Geometry
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory.PilotGrazingAmbient QG.Scalar.Laboratory.PilotGrazingSecantExtension

open private family_xNorm_continuousOn from QG.Scalar.Geometry.Flow.AffineBounds

set_option autoImplicit false

theorem pilotGrazingThickOrbit {c : Constants} (F : EinsteinFlow c) {τ : ℝ} (hτ : 0 < τ)
    {r : ℝ} (hr : 0 < r) :
    ∃ cap > (0:ℝ), ∀ {x : Realized c} {e : Canonical.Background x}
      {χ : Test} {hχ : Completion χ} {b : ℝ} {center : Param}
      (B : SeedBox e hχ b τ center), e.flow = F.flow →
    ∀ {ρ : ℝ}, cthickening ρ (closedBall center B.r) ⊆ B.V ∩ {θ : Param | 0 < θ.1} →
    (∀ β ∈ cthickening ρ (closedBall center B.r),
      xNorm 6 (energyData c (seedLabel c χ β)) < cap) →
    ∃ O : Set Param, IsOpen O ∧ O ⊆ B.V ∩ {θ : Param | 0 < θ.1} ∧
      cthickening ρ (closedBall center B.r) ⊆ O ∧
      let y := fun q : Param × ℝ => F.flow (energyData c (seedLabel c χ q.1)) q.2
      let I := O ×ˢ Ioo (-τ) τ
      (∀ q ∈ I, SmoothEnergy (y q) ∧ xNorm 6 (y q) < r) ∧
        ∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ y) I := by
  let T := max τ (F.time / r)
  have hτT : τ ≤ T := le_max_left _ _
  have hT : 0 < T := hτ.trans_le hτT
  obtain ⟨d, A, δ, cap, _, _, hTime, hCap, hOrbit⟩ := pilotGrazing_orbitCap F hT
  have hδr : δ < r := by
    by_contra! h
    have hRatio : F.time / δ ≤ F.time / r :=
      div_le_div_of_nonneg_left F.sizes.2.1.le hr h
    have hMax : F.time / r ≤ T := le_max_right _ _
    linarith only [hTime, hRatio, hMax, hT]
  refine ⟨cap, hCap, ?_⟩
  intro x e χ hχ b center B hFlow ρ hInside hSmall
  let V := B.V ∩ {θ : Param | 0 < θ.1}
  let seed (β : Param) := energyData c (seedLabel c χ β)
  let O := V ∩ {β | xNorm 6 (seed β) < cap}
  let I := O ×ˢ Ioo (-τ) τ
  let y (q : Param × ℝ) := F.flow (seed q.1) q.2
  have hV : IsOpen V := B.opened.inter (isOpen_lt continuous_const continuous_fst)
  have hSeed := seed_smooth_on c χ V (fun _ hβ => hβ.2)
  have hNorm : ContinuousOn (fun β => xNorm 6 (seed β)) V :=
    family_xNorm_continuousOn hSeed 6
  have hOpen : IsOpen O := hNorm.isOpen_inter_preimage hV isOpen_Iio
  have hSubset : I ⊆ V ×ˢ Ioo (-τ) τ := Set.prod_mono inter_subset_left Subset.rfl
  have hEqual (q : Param × ℝ) (hq : q ∈ I) :
      y q = e.flow (energyData c (B.z q.1)) q.2 := by
    change F.flow (energyData c (seedLabel c χ q.1)) q.2 = _
    rw [hFlow, B.label q.1 (hSubset hq).1.1]
  obtain ⟨hRegular, hCoordinates⟩ := Fields.flight_frame_regular B
  refine ⟨O, hOpen, inter_subset_left, fun β hβ => ⟨hInside hβ, hSmall β hβ⟩, ?_, ?_⟩
  · intro q hq
    have hDate : |q.2| ≤ T := (abs_lt.mpr hq.2).le.trans hτT
    have hBound := (hOrbit (seedLabel c χ q.1) hq.1.2).2.2 q.2 hDate
    refine ⟨?_, hBound.trans_lt hδr⟩
    change SmoothEnergy (y q)
    rw [hEqual q hq]
    exact (hRegular q (hSubset hq)).2
  · intro m
    exact ((hCoordinates m).mono hSubset).congr fun q hq => congrArg (coordinates m) (hEqual q hq)

end QG.Scalar.Measurements.Stations
