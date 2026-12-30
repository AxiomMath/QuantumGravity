import QG.Scalar.Fields.Energy.Traces.RegularFittedLaunchRows
import QG.Scalar.Integration.Placement.RegisteredClockLaunch

/-! The common fraction installation consumes the full fitted amplitude
estimate on the same path and stages. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson QG.Canonical.BH QG.Scalar.Integration QG.Scalar.Geometry
open QG.Canonical.ClockMargins (referencePath)
open NativeFractionFit (launchCentres)
open private referenceActivationCost_mono from QG.Scalar.Geometry.Radial.Mesh.RadialActivationCost
open private tubeRatio_subpower_add tubeRatio_subpower_const
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioGrowth

/-- The ordinary amplitude comparison gives the installed fraction and
the common polynomial word tests on the original clock. The comparison
is sufficient irrespective of how the differentiated gate was bounded. -/
theorem regularRegisteredFractionLaunch_of_amplitude {J : ℝ} {a : QG.Canonical.BH.Pair J}
    {s : Schedule} (V : RegisteredFractionInstallation a s) (P : FittedPath s a)
    (hAmplitude : ∀ i : Bool, ∀ᶠ R in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R),
      normAmp (toAmp units (P.z i R t - referencePath a i t)) ≤ R⁻¹ ∧
      lpNorm (fun k => toAmp units (P.z i R t - referencePath a i t) k sc) 2 volume ≤ R⁻¹ ∧
      normAmp (toAmp units (P.z i R t)) ≤ normAmp (toAmp units (referencePath a i t)) + 1) :
    Nonempty (RegisteredFractionLaunch P V) := by
  have hMatch := fun i => (hAmplitude i).mono fun _ h t ht => (h t ht).2.1
  have hNorm := fun i => (hAmplitude i).mono fun _ h t ht => (h t ht).2.2
  obtain ⟨⟨Z⟩, hTube⟩ := V.extend P hMatch hNorm
  obtain ⟨Y, _, hTwo, hSecond⟩ := V.liveExtension Z
  obtain ⟨b, M, K, hb, hM, hSM, hSK, hCaps⟩ := launchCentres_paid_physical_caps P
    (V.reference.mono fun _ hj => referenceActivationCost_mono hj (min_le_left _ _)) hNorm
  have hCount : subpower atTop r (fun j => |K j + 1|) 0 := by
    intro δ hδ
    simpa only [abs_abs] using hSK δ hδ
  refine ⟨⟨Y, hTwo, hSecond, hTube, b, M, (fun j => |K j + 1|), hb, hM, fun _ => abs_nonneg _,
    hSM, tubeRatio_subpower_add hCount (tubeRatio_subpower_const 1), ?_⟩⟩
  filter_upwards [hCaps] with R h y hy
  obtain ⟨ha, hA, hE, hRoom⟩ := h y hy
  refine ⟨ha, hA, hE, fun j hj hRel => ?_⟩
  have hk := hRoom j hj hRel
  exact ⟨hk.1, hk.2.trans ((le_add_of_nonneg_right zero_le_one).trans (le_abs_self _))⟩

end QG.Scalar.Fields
