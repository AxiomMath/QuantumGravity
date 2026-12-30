import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingOnPrior
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingHighPass
import QG.Scalar.Fields.Slices.SliceProbeEnergy

/-! An annular crop after an equivariant normalization preserves the odd launch. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open MeasureTheory Set ScalarModel ScalarModel.Null Boson

set_option autoImplicit false

open private weighted_amp_of_bound normAmp_weighted_le from
  QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude

private theorem grazingLaunchBand_rotationMap (l : ℝ) :
    StationRotationMap (fun f : Amp => {k : Space3 | 1 ≤ ‖k‖ ∧ ‖k‖ ≤ l^4}.indicator f) := by
  let S : Set Space3 := {k | 1 ≤ ‖k‖ ∧ ‖k‖ ≤ l^4}
  have hS : MeasurableSet S :=
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  let ρ := S.indicator (fun _ => (1 : ℝ))
  have hρ : Measurable ρ := measurable_const.indicator hS
  have hρAbs (k : Space3) : |ρ k| ≤ 1 := by
    by_cases hk : k ∈ S <;> simp [ρ, hk]
  have hCut (f : Amp) : S.indicator f = weightedAmp f ρ := by
    funext k
    by_cases hk : k ∈ S <;> simp [ρ, weightedAmp, hk]
  change StationRotationMap (fun f : Amp => S.indicator f)
  simp_rw [hCut]
  refine ⟨⟨1, ?_⟩, ?_⟩
  · intro f hf
    refine ⟨weighted_amp_of_bound hf hρ zero_le_one hρAbs,
      normAmp_weighted_le hf hρ zero_le_one hρAbs, fun g _ a => Filter.EventuallyEq.of_eq ?_⟩
    funext k
    simp only [weightedAmp, Pi.add_apply, Pi.smul_apply, smul_add, smul_comm (ρ k) a]
  · intro U f _
    apply Filter.EventuallyEq.of_eq
    funext k
    have hRadial : ρ (U.symm k) = ρ k := by
      simp only [ρ, indicator, S, mem_ofPred_eq, U.symm.norm_map]
      split_ifs <;> rfl
    simp only [weightedAmp, QG.Scalar.Laboratory.facePastRotateAmp, Matrix.mulVec_smul, hRadial]

theorem pilotGrazingLaunchBand {c : Constants} {T : Amp → Amp} (hT : StationRotationMap T)
    {z : Amp} (hz : Amplitude z)
    (odd : ∀ j : ModeIndex, j.type ≠ .odd → ∀ r : ℝ → ℂ, MemLp r 2 volume →
      pairAmp (BH.mode Barriers.modes j r) z = 0)
    (l : ℝ) (a : ℂ) :
    PilotGrazingOddLaunch c (toEnergy c
      ({k : Space3 | 1 ≤ ‖k‖ ∧ ‖k‖ ≤ l^4}.indicator (T (a • z)))) := by
  let cut (f : Amp) := {k : Space3 | 1 ≤ ‖k‖ ∧ ‖k‖ ≤ l^4}.indicator f
  refine ⟨cut ∘ T, a • z, (grazingLaunchBand_rotationMap l).comp hT, amplitude_smul a hz,
    ?_, (Fields.toAmp_toEnergy c (cut (T (a • z)))).symm⟩
  intro j hj r hr
  rw [pair_smul_right, odd j hj r hr, mul_zero]

end QG.Scalar.Measurements.Stations
