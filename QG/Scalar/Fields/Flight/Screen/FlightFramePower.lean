import QG.Scalar.Fields.Flight.Screen.FlightFrameExponential
import QG.Scalar.Fields.Reconstruction.ReconstructRank
import QG.Scalar.Geometry.Normalization.DifferenceCalculus
import QG.Scalar.Geometry.Normalization.EpochProjection
import QG.Scalar.Measurements.NullFaces.Flux.FaceSourceExtensionWeight
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! The exponential of a frame generator preserves each bounded weighted graph. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson NormedSpace
open QG.Scalar.Geometry (amplitudePoint amplitudeSpace)
open QG.Scalar.Measurements.Stations (faceWeight_closed)
open private point_repr from QG.Scalar.Geometry.Normalization.EpochProjection
open private weightedLinear from QG.Scalar.Geometry.Normalization.DifferenceCalculus
open private ampLp_finset_sum ampLp_real_smul from QG.Scalar.Fields.Reconstruction.ReconstructRank

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000

attribute [local instance] flightFrameTopology

theorem flight_frame_power (B : amplitudeSpace →L[ℝ] amplitudeSpace)
    (w : Space3 → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ {f g : Amp} (hf : Amplitude f) (hg : Amplitude g),
      amplitudePoint hg = B (amplitudePoint hf) → Amplitude (weightedAmp f w) →
      Amplitude (weightedAmp g w) ∧ normAmp (weightedAmp g w) ≤ M * normAmp (weightedAmp f w))
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (he : amplitudePoint hg = (NormedSpace.exp B) (amplitudePoint hf))
    (hw : Amplitude (weightedAmp f w)) :
    Amplitude (weightedAmp g w) ∧
      normAmp (weightedAmp g w) ≤ Real.exp M * normAmp (weightedAmp f w) := by
  let x := amplitudePoint hf
  have hPower (n : ℕ) : ∃ u, ∃ hu : Amplitude u,
      amplitudePoint hu = (B ^ n) x ∧ Amplitude (weightedAmp u w) ∧
      normAmp (weightedAmp u w) ≤ M ^ n * normAmp (weightedAmp f w) := by
    induction n with
    | zero =>
      exact ⟨f, hf, by simp [x], hw, by simp⟩
    | succ n ih =>
      obtain ⟨u, hu, hPoint, hWeight, hNorm⟩ := ih
      obtain ⟨v, hv, hNext⟩ := point_repr ((B ^ (n + 1)) x)
      have hStep : amplitudePoint hv = B (amplitudePoint hu) := by
        rw [hNext, hPoint, pow_succ', mul_apply_eq_comp]
      have hBound := h hu hv hStep hWeight
      refine ⟨v, hv, hNext, hBound.1, hBound.2.trans ?_⟩
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left hNorm hM
  choose u hu hPoint hWeight hNorm using hPower
  let coeff (n : ℕ) := (n.factorial : ℝ)⁻¹
  let term (n : ℕ) := coeff n • u n
  let W := (weightedLinear w).restrictScalars ℝ
  let weighted (n : ℕ) := ampLp (weightedAmp (term n) w)
  have hCoeff (n : ℕ) : 0 ≤ coeff n := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hTerm (n : ℕ) : Amplitude (term n) := (ampLp_real_smul (coeff n) (hu n)).1
  have hWeighted (n : ℕ) : Amplitude (weightedAmp (term n) w) := by
    change Amplitude (W (coeff n • u n))
    rw [map_smul]
    exact (ampLp_real_smul (coeff n) (hWeight n)).1
  have hDom (n : ℕ) : ‖weighted n‖ ≤ (coeff n * M ^ n) * normAmp (weightedAmp f w) := by
    change ‖ampLp (W (coeff n • u n))‖ ≤ _
    rw [map_smul]
    change ‖ampLp (coeff n • weightedAmp (u n) w)‖ ≤ _
    rw [(ampLp_real_smul (coeff n) (hWeight n)).2, norm_smul,
      Real.norm_of_nonneg (hCoeff n), ampLp_norm (hWeight n), mul_assoc]
    exact mul_le_mul_of_nonneg_left (hNorm n) (hCoeff n)
  have hExp : HasSum (fun n => coeff n * M ^ n) (Real.exp M) := by
    simpa only [Real.exp_eq_exp_ℝ, smul_eq_mul, coeff] using
      (exp_series_hasSum_exp' (𝕂 := ℝ) M)
  have hMajor := hExp.mul_right (normAmp (weightedAmp f w))
  have hWeightedSum := (Summable.of_norm_bounded hMajor.summable hDom).hasSum
  have hBare : HasSum (fun n => ampLp (term n)) (ampLp g) := by
    have hEval : HasSum (fun n => coeff n • (B ^ n) x) (amplitudePoint hg) := by
      rw [he]
      simpa only [map_smul, ContinuousLinearMap.apply_apply, coeff] using
        (ContinuousLinearMap.apply ℝ amplitudeSpace x).hasSum
          (exp_series_hasSum_exp' (𝕂 := ℝ) B)
    let U := amplitudeSpace.subtypeL.restrictScalars ℝ
    refine (U.hasSum hEval).congr_fun fun n => ?_
    rw [map_smul, (ampLp_real_smul (coeff n) (hu n)).2]
    change coeff n • ampLp (u n) = coeff n • ((B ^ n) x : RealFrameAmbient)
    exact congrArg (fun z : amplitudeSpace => coeff n • (z : RealFrameAmbient)) (hPoint n)
  let S (n : ℕ) := ∑ j ∈ Finset.range n, term j
  have hS (n : ℕ) := ampLp_finset_sum (Finset.range n) term hTerm
  have hWS (n : ℕ) : Amplitude (weightedAmp (S n) w) ∧
      ampLp (weightedAmp (S n) w) = ∑ j ∈ Finset.range n, weighted j := by
    change Amplitude (W (∑ j ∈ Finset.range n, term j)) ∧
      ampLp (W (∑ j ∈ Finset.range n, term j)) = _
    rw [map_sum]
    exact ampLp_finset_sum (Finset.range n) (fun j => weightedAmp (term j) w) hWeighted
  obtain ⟨hValid, hLimit⟩ := faceWeight_closed w (fun n => (hS n).1) hg (fun n => (hWS n).1)
    (hBare.tendsto_sum_nat.congr fun n => (hS n).2.symm)
    (hWeightedSum.tendsto_sum_nat.congr fun n => (hWS n).2.symm)
  refine ⟨hValid, ?_⟩
  rw [← ampLp_norm hValid, hLimit]
  exact hWeightedSum.norm_le_of_bounded hMajor hDom

end QG.Scalar.Fields
