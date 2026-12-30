import QG.Scalar.Measurements.Stations.Waves.StationWaveGraphAxes
import QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude
import QG.Scalar.Geometry.Radial.Mesh.RadialFittedAmplitude

/-! The inverse frame has the reciprocal graph bound by real symplectic
duality. It is applied before removing the low-frequency part of a launch. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry QG.Scalar.Measurements.Stations
open Geometry.DifferenceProof (mapValid inversePairIm)
open private weighted_amp_of_bound weighted_amp_pair from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude

set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem flight_frame_negative {b R : ℝ} (hb : 0 ≤ b) (hR : 0 ≤ R)
    {T : Tangent} (hT : StationWaveFrame b R (tangentInv T))
    {j : ℕ} (hj : 0 < j) (hj' : j ≤ 8) {z : Amp} (hz : Amplitude z) :
    let w := fun k : Space3 => ((1+b*‖k‖)^j)⁻¹
    Amplitude (weightedAmp (T.inverse z) w) ∧
      normAmp (weightedAmp (T.inverse z) w) ≤ R * normAmp (weightedAmp z w) := by
  intro w
  let r := fun k : Space3 => (1+b*‖k‖)^j
  have hr (k) : 1 ≤ r k :=
    one_le_pow₀ (le_add_of_nonneg_right (mul_nonneg hb (norm_nonneg _)))
  have hW {f : Amp} (hf : Amplitude f) : Amplitude (weightedAmp f w) := by
    apply weighted_amp_of_bound hf (by unfold w; fun_prop) zero_le_one
    intro k
    change |(r k)⁻¹| ≤ 1
    rw [abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans (hr k)))]
    exact inv_le_one_of_one_le₀ (hr k)
  have hCancel (f : Amp) : weightedAmp (weightedAmp f w) r = f := by
    funext k
    change r k • ((r k)⁻¹ • f k) = f k
    rw [smul_smul,mul_inv_cancel₀ (zero_lt_one.trans_le (hr k)).ne',one_smul]
  have hOut := hW (mapValid T.continuous.2 hz)
  refine ⟨hOut,normAmp_le_of_annular_im_bound hOut (mul_nonneg hR (Real.sqrt_nonneg _)) ?_⟩
  intro u hu
  have hInput : Amplitude (weightedAmp (weightedAmp u w) r) := by
    rw [hCancel]
    exact hu.1
  obtain ⟨hg,hNorm⟩ := hT.inverse j hj hj' (hW hu.1) hInput
  change normAmp (weightedAmp (T.direct (weightedAmp u w)) r) ≤
    R * normAmp (weightedAmp (weightedAmp u w) r) at hNorm
  rw [hCancel] at hNorm
  rw [weighted_amp_pair,inversePairIm T hz (hW hu.1)]
  have he : pairAmp z (T.direct (weightedAmp u w)) =
      pairAmp (weightedAmp z w) (weightedAmp (T.direct (weightedAmp u w)) r) := by
    rw [← weighted_amp_pair r,hCancel]
  rw [he]
  refine (Complex.abs_im_le_norm _).trans ((pair_bound (hW hz) hg).trans ?_)
  rw [mul_comm R,mul_assoc]
  exact mul_le_mul_of_nonneg_left hNorm (Real.sqrt_nonneg _)

end QG.Scalar.Fields
