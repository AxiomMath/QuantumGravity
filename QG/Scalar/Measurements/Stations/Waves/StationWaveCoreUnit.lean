import QG.Scalar.Measurements.Stations.Waves.StationWaveCoreBound
import QG.Scalar.Measurements.Stations.Waves.StationWaveApprox
import QG.Scalar.Geometry.Normalization.CalibrationRecenterConfiguration

/-! Normalize annular probe inputs without enlarging their momentum support. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open ScalarModel Boson Fields QG.Scalar.Geometry Set
open scoped InnerProductSpace Topology

set_option autoImplicit false

attribute [local instance] flightFrameTopology

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => FrameOp × FrameOp

open private annular_smul from QG.Scalar.Geometry.Normalization.CalibrationRecenterConfiguration

theorem stationWaveCoreUnit {c : Constants} {T : Tangent} {A : FrameOp} {q : List Factor}
    (hT : ∀ w : Label, (stationWaveTest c T w).val =
      (q.foldr (fun d u => NormedSpace.exp (flightFramePart d) u)
        (NormedSpace.exp A (amplitudePoint (amplitude_valid c.quantum w)))).val)
    {r : Label → ℂ} {U V : QG.Scalar.Laboratory.FaceOneBody} (h : FlightWavePair c T r U V)
    (P : Space3 → Prop) {M : ℝ}
    (core : ∀ z : Amp, ∀ hz : Annular z, normAmp z = 1 → (∀ k ∈ tsupport z, P k) →
      StationWaveApprox c A q r hz.1 M) :
    ∀ z : Amp, ∀ hz : Annular z, (∀ k ∈ tsupport z, P k) →
      |flightWaveProbe c T r (QG.Scalar.Laboratory.faceOneBodyOfAmp z hz.1)| ≤ 2 * (M * normAmp z) := by
  intro z hz hP
  let n := normAmp z
  change |flightWaveProbe c T r (QG.Scalar.Laboratory.faceOneBodyOfAmp z hz.1)| ≤ 2 * (M * n)
  have hn₀ : 0 ≤ n := Real.sqrt_nonneg _
  by_cases hZero : n = 0
  · have hz₀ : QG.Scalar.Laboratory.faceOneBodyOfAmp z hz.1 = 0 := norm_eq_zero.mp (by
      change ‖ampLp z‖ = 0
      rw [ampLp_norm hz.1]
      exact hZero)
    simp [hz₀, h.probe, hZero]
  have hn : 0 < n := lt_of_le_of_ne hn₀ (Ne.symm hZero)
  let u : Amp := ((n⁻¹ : ℝ) : ℂ) • z
  have hu : Annular u := annular_smul _ hz
  have huNorm : normAmp u = 1 := by
    change normAmp (((n⁻¹ : ℝ) : ℂ) • z) = 1
    rw [← ampLp_norm hu.1, ampLp_smul _ hz.1, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hn₀), ampLp_norm hz.1]
    exact inv_mul_cancel₀ hn.ne'
  have huSupport : ∀ k ∈ tsupport u, P k := fun k hk =>
    hP k (tsupport_smul_subset_right (fun _ : Space3 => ((n⁻¹ : ℝ) : ℂ)) z hk)
  have huBound := (stationWaveApprox_iff hT h hu.1 M).mp (core u hu huNorm huSupport)
  rw [huNorm, mul_one] at huBound
  have hScale : QG.Scalar.Laboratory.faceOneBodyOfAmp z hz.1 = (n : ℂ) • QG.Scalar.Laboratory.faceOneBodyOfAmp u hu.1 := by
    apply Subtype.ext
    change ampLp z = (n : ℂ) • ampLp (((n⁻¹ : ℝ) : ℂ) • z)
    rw [ampLp_smul _ hz.1, smul_smul, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hn.ne', Complex.ofReal_one, one_smul]
  have hProbeScale (v : QG.Scalar.Laboratory.FaceOneBody) :
      flightWaveProbe c T r ((n : ℂ) • v) = n * flightWaveProbe c T r v := by
    rw [h.probe, h.probe, inner_smul_left v (U + Complex.I • V) (n : ℂ),
      Complex.conj_ofReal, Complex.im_ofReal_mul]
    ring
  calc
    |flightWaveProbe c T r (QG.Scalar.Laboratory.faceOneBodyOfAmp z hz.1)| =
        n * |flightWaveProbe c T r (QG.Scalar.Laboratory.faceOneBodyOfAmp u hu.1)| := by
      rw [hScale, hProbeScale, abs_mul, abs_of_pos hn]
    _ ≤ n * (2 * M) := mul_le_mul_of_nonneg_left huBound hn₀
    _ = 2 * (M * n) := by ring

end QG.Scalar.Measurements.Stations
