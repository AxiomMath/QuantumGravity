import QG.Scalar.Integration.ClockLines.RegisteredLaunchLabels
import QG.Scalar.Integration.ClockLines.RegisteredLineFractionCover
import QG.Scalar.Integration.ClockLines.RegisteredLineFractionEntry
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeInverseEighth

/-! Both launch centres enter the same compact fraction cover. -/

noncomputable section

open Filter MeasureTheory Metric Set

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Boson Canonical.BH.FractionSymbol
open Canonical.BH (FittedPath)
open Canonical.ClockMargins (referencePath)
open QG.Scalar.Fields QG.Scalar.Geometry NativeAntiWickCoherent
open NativeFractionFit (launchCentres nativePlane)
open NativePlaneLocality (amplitude_native)
open private referenceActivationCost_mono from QG.Scalar.Geometry.Radial.Mesh.RadialActivationCost

set_option autoImplicit false
set_option maxHeartbeats 1400000

/-- The paid mesh and scalar mismatch, exterior probe bound and launch
occupation cap put every translate of a small perturbation into the
compact fraction cover. The parameter radius may depend on the centre
and dyad. -/
theorem lineFraction_membership {J : ℝ} {a : Canonical.BH.Pair J} {s : Schedule}
    {P : FittedPath s a} (V : RegisteredFractionInstallation a s)
    (Y : RegisteredFractionLaunch P V) (R₀ : ℝ)
    (hMatch : ∀ i : Bool, ∀ᶠ R in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R),
      lpNorm (fun k => toAmp units (P.z i R t - referencePath a i t) k sc) 2 volume ≤ R⁻¹)
    (hTail : ∀ᶠ R in atTop, ∀ j, active R j → ∀ (i f : Bool),
      ∀ t ∈ Icc 0 (2 * activation s R / R), ∀ u ∉ closedBall (0 : Space3) (s.band j),
      let z := Canonical.BH.native R j (regularHeatScheduledPath (referencePath a) P.z f i R t)
      probePower (V.stage j).probe ((V.stage j).project (DS.translate u z)) ≤ (V.stage j).edge / 2) :
    ∀ n (v : Fin n → Amp), (∀ i, Annular (v i)) →
      ∀ᶠ R in atTop, ∀ y ∈ launchCentres P R, ∀ j, active R j →
        ∃ b > (0 : ℝ), ∀ p ∈ closedBall (0 : Fin n → ℝ) b, ∀ u : Space3,
          let z := DS.translate u (nativePlane R j y v p)
          label (V.stage j).modes z ∈ lineFractionCover a (V.stage j) R₀ (Y.K j + 2) := by
  intro n v hv
  have hMesh := regularHeatScheduledTube_projection_eighth a V.stage
    (V.reference.mono fun _ h => referenceActivationCost_mono h (min_le_right _ _))
    (.of_forall fun j z _ => by rw [V.project j])
  filter_upwards [Y.labelBound n v hv, Y.caps, hMesh,
    regularHeatScheduledTube_mismatch_eighth P hMatch, hTail,
    eventually_ge_atTop R₀, eventually_gt_atTop (0 : ℝ)]
    with R hLabel hCaps hMesh hMismatch hTail hR₀ hR y hy j hj
  obtain ⟨bLabel, hbLabel, hLabel⟩ := hLabel y hy j hj
  have hyAmp : Amplitude (toAmp units y) := (hCaps y hy).2.1
  obtain ⟨i, t, ht, hy⟩ := hy
  obtain ⟨f, rfl⟩ : ∃ f : Bool, y = regularHeatScheduledPath (referencePath a) P.z f i R t := by
    rcases hy with rfl | rfl
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩
  let γ : regularHeatScheduledTubeActivationIndex s R₀ j := ⟨(R, i, t), hR₀, hj, ht⟩
  have hw : Amplitude (regularHeatScheduledTubeReference a γ) :=
    amplitude_native hR j ((a.ref i).evolution.lift _).2.2.1
  obtain ⟨bEntry, hbEntry, hEntry⟩ := lineFraction_entry (V.stage j) hR _
    (regularHeatScheduledTubeReference a γ) hyAmp hw v hv
    (hMismatch j hj i f t ht) (hMesh j hj i t ht) (hTail j hj i f t ht)
  refine ⟨min bLabel bEntry, lt_min hbLabel hbEntry, ?_⟩
  intro p hp u z
  have hpLabel := closedBall_subset_closedBall (min_le_left bLabel bEntry) hp
  have hpEntry := closedBall_subset_closedBall (min_le_right bLabel bEntry) hp
  refine lineFractionCover_mem a (V.stage j) (hLabel p hpLabel u) ?_
  rcases hEntry p hpEntry u with hInactive | hPlaced
  · exact Or.inl hInactive
  · exact Or.inr ⟨γ, hPlaced⟩

end QG.Scalar.Integration.RegisteredClockBlocks
