import QG.Scalar.Measurements.Stations.Waves.StationWaveGraphAxes
import QG.Scalar.Measurements.Stations.Ward.StationWardHalf
import QG.Scalar.Measurements.Stations.Ward.StationWardSplit
import QG.Scalar.Geometry.Flow.Composition
import QG.Scalar.Fields.Reconstruction.ReconstructRank

/-! Uniform resolvent-weight bounds from the amplitude and first-order graph estimates. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.Boson QG.Scalar.Geometry

namespace QG.Scalar.Measurements.Stations

open Geometry.DifferenceProof (mapValid normCongr)
open private weighted_amp_of_bound normAmp_weighted_le
  from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude
open private norm_add_le_amp from QG.Scalar.Geometry.Flow.Composition
open private annular_weight_away from QG.Scalar.Fields.Reconstruction.ReconstructRank

set_option autoImplicit false

theorem stationWardResolvent {b R : ℝ} (hb : 0 < b) (hR : 0 < R) :
    ∃ M > (0:ℝ), ∀ T : Tangent, StationWaveFrame b R T →
      StationWaveFrame b R (tangentInv T) → ∀ f, Annular f →
      StationWardDomain (ampLp f) ∧ StationWardDomain (ampLp (T.direct f)) ∧
      ∀ t > (0:ℝ), let w := fun p : Space3 => (1+‖p‖)/(1+‖p‖+t)
      normAmp (weightedAmp (T.direct f) w) ≤ M * normAmp (weightedAmp f w) := by
  let a (p : Space3) := 1 + ‖p‖
  let graphWeight (p : Space3) := 1 + b * ‖p‖
  let K := 1 + b⁻¹
  let J := 1 + b
  have hK : 0 < K := add_pos zero_lt_one (inv_pos.mpr hb)
  have hJ : 0 < J := add_pos zero_lt_one hb
  have hAOne (p : Space3) : 1 ≤ a p := le_add_of_nonneg_right (norm_nonneg p)
  have hAPos (p : Space3) : 0 < a p := zero_lt_one.trans_le (hAOne p)
  have hGraphPos (p : Space3) : 0 < graphWeight p :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hb.le (norm_nonneg p))
  have hAMeas : Measurable a := measurable_const.add measurable_norm
  have hGraphMeas : Measurable graphWeight :=
    measurable_const.add (measurable_const.mul measurable_norm)
  have hAGraph (p : Space3) : a p ≤ K * graphWeight p := by
    change 1 + ‖p‖ ≤ (1 + b⁻¹) * (1 + b * ‖p‖)
    rw [add_mul, one_mul, mul_add, mul_one, ← mul_assoc, inv_mul_cancel₀ hb.ne', one_mul]
    linarith only [inv_nonneg.mpr hb.le, mul_nonneg hb.le (norm_nonneg p)]
  have hGraphA (p : Space3) : graphWeight p ≤ J * a p := by
    change 1 + b * ‖p‖ ≤ (1 + b) * (1 + ‖p‖)
    nlinarith only [hb.le, norm_nonneg p]
  have hDomain {u : Amp} (hu : Amplitude u) (huGraph : Amplitude (weightedAmp u graphWeight)) :
      StationWardDomain (ampLp u) := by
    let q (p : Space3) := Real.sqrt (a p) / graphWeight p
    have hMeas : Measurable q := (Real.continuous_sqrt.measurable.comp hAMeas).div hGraphMeas
    have hBound (p : Space3) : |q p| ≤ K := by
      rw [abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (hGraphPos p).le)]
      apply (div_le_iff₀ (hGraphPos p)).mpr
      exact (Real.sqrt_le_self_iff.mpr (Or.inr (hAOne p))).trans (hAGraph p)
    have hValid := weighted_amp_of_bound huGraph hMeas hK.le hBound
    apply MemLp.ae_eq _ (packFrame_memLp _ hValid)
    filter_upwards [frameRep_ampLp hu] with p hp
    apply PiLp.ext
    intro i
    have hCoord : ampLp u p i = u p i := congrFun hp i
    change (q p • (graphWeight p • u p)) i = Real.sqrt (a p) • (ampLp u p i)
    have hCancel : q p * graphWeight p = Real.sqrt (a p) :=
      div_mul_cancel₀ _ (hGraphPos p).ne'
    rw [smul_smul, hCancel, Pi.smul_apply, hCoord]
  refine ⟨R + K * R * J, add_pos hR (mul_pos (mul_pos hK hR) hJ), ?_⟩
  intro T hT hInverse f hf
  have hGraph {u : Amp} (hu : Amplitude u) (huGraph : Amplitude (weightedAmp u graphWeight)) :
      Amplitude (weightedAmp (T.direct u) graphWeight) ∧
      normAmp (weightedAmp (T.direct u) graphWeight) ≤ R * normAmp (weightedAmp u graphWeight) := by
    have hu' : Amplitude (weightedAmp u fun p => (1+b*‖p‖)^1) := by
      simpa only [pow_one] using huGraph
    simpa only [pow_one, tangentInv] using hInverse.inverse 1 (by decide) (by decide) hu hu'
  have hfGraph : Amplitude (weightedAmp f graphWeight) :=
    (annular_weight_away hf fun _ _ hp =>
      contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_norm ℝ hp))).1
  have hTf := mapValid T.continuous.1 hf.1
  refine ⟨hDomain hf.1 hfGraph, hDomain hTf (hGraph hf.1 hfGraph).1, ?_⟩
  intro t ht
  let w (p : Space3) := a p / (a p + t)
  change normAmp (weightedAmp (T.direct f) w) ≤ (R + K * R * J) * normAmp (weightedAmp f w)
  have hDenom (p : Space3) : 0 < a p + t := add_pos (hAPos p) ht
  have hWNonneg (p : Space3) : 0 ≤ w p := div_nonneg (hAPos p).le (hDenom p).le
  have hWLe (p : Space3) : w p ≤ 1 :=
    (div_le_one (hDenom p)).mpr (le_add_of_nonneg_right ht.le)
  have hWMeas : Measurable w := hAMeas.div (hAMeas.add measurable_const)
  have hWAbs (p : Space3) : |w p| ≤ 1 := (abs_of_nonneg (hWNonneg p)).trans_le (hWLe p)
  let u := weightedAmp f w
  let v := weightedAmp f fun p => 1 - w p
  have hu : Amplitude u := weighted_amp_of_bound hf.1 hWMeas zero_le_one hWAbs
  have hv : Amplitude v := weighted_amp_of_bound hf.1
    (measurable_const.sub hWMeas) zero_le_one fun p =>
      (abs_of_nonneg (sub_nonneg.mpr (hWLe p))).trans_le (sub_le_self _ (hWNonneg p))
  have hSplit : u + v = f := by
    funext p
    change w p • f p + (1 - w p) • f p = f p
    rw [← add_smul, add_sub_cancel, one_smul]
  have hAdd : T.direct f =ᵐ[volume] T.direct u + T.direct v := by
    simpa only [one_smul, hSplit] using (T.continuous.1.choose_spec u hu).2.2 v hv (1 : ℝ)
  have hOutputSplit : weightedAmp (T.direct f) w =ᵐ[volume]
      weightedAmp (T.direct u) w + weightedAmp (T.direct v) w := by
    filter_upwards [hAdd] with p hp
    simp only [weightedAmp, hp, Pi.add_apply, smul_add]
  have hTu := mapValid T.continuous.1 hu
  have hLowOut := weighted_amp_of_bound hTu hWMeas zero_le_one hWAbs
  have hLowNorm : normAmp (weightedAmp (T.direct u) w) ≤ R * normAmp u :=
    ((normAmp_weighted_le hTu hWMeas zero_le_one hWAbs).trans_eq (one_mul _)).trans (hT.direct hu)
  -- The graph norm of the complement is controlled by t times the resolvent norm.
  let inputRatio (p : Space3) := (graphWeight p / a p) * t
  have hInMeas : Measurable inputRatio := (hGraphMeas.div hAMeas).mul measurable_const
  have hInBound (p : Space3) : |inputRatio p| ≤ J * t := by
    have hNonneg : 0 ≤ inputRatio p :=
      mul_nonneg (div_nonneg (hGraphPos p).le (hAPos p).le) ht.le
    rw [abs_of_nonneg hNonneg]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (hAPos p)).mpr (hGraphA p)) ht.le
  have hInEq : weightedAmp v graphWeight = weightedAmp u inputRatio := by
    funext p
    change graphWeight p • ((1 - w p) • f p) = inputRatio p • (w p • f p)
    rw [smul_smul, smul_smul]
    congr 1
    change graphWeight p * (1 - a p / (a p + t)) =
      (graphWeight p / a p * t) * (a p / (a p + t))
    field_simp [(hAPos p).ne', (hDenom p).ne']
    ring
  have hvGraph : Amplitude (weightedAmp v graphWeight) := by
    rw [hInEq]
    exact weighted_amp_of_bound hu hInMeas (mul_nonneg hJ.le ht.le) hInBound
  have hvGraphNorm : normAmp (weightedAmp v graphWeight) ≤ (J * t) * normAmp u := by
    rw [hInEq]
    exact normAmp_weighted_le hu hInMeas (mul_nonneg hJ.le ht.le) hInBound
  obtain ⟨hTvGraph, hTvNorm⟩ := hGraph hv hvGraph
  -- On the output the inverse graph weight contributes the cancelling factor 1/t.
  let outputRatio (p : Space3) := w p / graphWeight p
  have hOutMeas : Measurable outputRatio := hWMeas.div hGraphMeas
  have hOutBound (p : Space3) : |outputRatio p| ≤ K / t := by
    have hNonneg : 0 ≤ outputRatio p := div_nonneg (hWNonneg p) (hGraphPos p).le
    rw [abs_of_nonneg hNonneg]
    apply (div_le_iff₀ (hGraphPos p)).mpr
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ ht).mpr
    refine le_trans ?_ (hAGraph p)
    change a p / (a p + t) * t ≤ a p
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (hDenom p)).mpr
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hAPos p).le) (hAPos p).le
  have hOutEq : weightedAmp (T.direct v) w =
      weightedAmp (weightedAmp (T.direct v) graphWeight) outputRatio := by
    funext p
    change w p • T.direct v p = (w p / graphWeight p) • (graphWeight p • T.direct v p)
    rw [smul_smul, div_mul_cancel₀ _ (hGraphPos p).ne']
  have hOutPrice : 0 ≤ K / t := div_nonneg hK.le ht.le
  have hHighOut : Amplitude (weightedAmp (T.direct v) w) := by
    rw [hOutEq]
    exact weighted_amp_of_bound hTvGraph hOutMeas hOutPrice hOutBound
  have hHighNorm : normAmp (weightedAmp (T.direct v) w) ≤ (K * R * J) * normAmp u := calc
    _ ≤ (K / t) * normAmp (weightedAmp (T.direct v) graphWeight) := by
      rw [hOutEq]
      exact normAmp_weighted_le hTvGraph hOutMeas hOutPrice hOutBound
    _ ≤ (K / t) * (R * ((J * t) * normAmp u)) :=
      mul_le_mul_of_nonneg_left
        (hTvNorm.trans (mul_le_mul_of_nonneg_left hvGraphNorm hR.le)) hOutPrice
    _ = _ := by
      field_simp [ht.ne']
  calc
    _ = normAmp (weightedAmp (T.direct u) w + weightedAmp (T.direct v) w) := normCongr hOutputSplit
    _ ≤ normAmp (weightedAmp (T.direct u) w) + normAmp (weightedAmp (T.direct v) w) :=
      norm_add_le_amp hLowOut hHighOut
    _ ≤ R * normAmp u + (K * R * J) * normAmp u := add_le_add hLowNorm hHighNorm
    _ = _ := (add_mul _ _ _).symm

end QG.Scalar.Measurements.Stations
