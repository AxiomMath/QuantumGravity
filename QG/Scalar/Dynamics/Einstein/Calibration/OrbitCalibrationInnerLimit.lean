import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationCross
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationLocalDual

/-! The localized inner leg and its limit in the real screen Hilbert space. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Scattering.ParticleCalibration
open private calibration_annular_wave_bound orbit_calibration_cut_valid orbit_local_point_congr
  from QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationLocalDual
open private orbitPairWave orbitPairWave_valid from QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationCross
open private weight_eq_weighted weighted_valid
  from QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceNormal

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 4096

private theorem pair_taper_abs_le_one {j : ℕ} (t : Index j) (k : Space3) :
    |pairTaper t k| ≤ 1 :=
  (abs_of_nonneg (pairTaper_bounds t k).1).trans_le (pairTaper_bounds t k).2

/-- Multiplication by the inner pair's annular taper on physical amplitudes. -/
def orbitCalibrationInnerTaper {j : ℕ} (t : Index j) : screenSpace →L[ℝ] screenSpace :=
  normalTraceWeight (pairTaper_measurable t) zero_le_one (pair_taper_abs_le_one t)

private theorem inner_taper_valid {j : ℕ} (t : Index j) {z : Amp} (hz : Amplitude z) :
    Amplitude (weightAmp (pairTaper t) z) :=
  weighted_valid (pairTaper_measurable t) zero_le_one (pair_taper_abs_le_one t) hz

private theorem inner_taper_norm_le {j : ℕ} (t : Index j) (x : screenSpace) :
    ‖orbitCalibrationInnerTaper t x‖ ≤ ‖x‖ :=
  (normalTrace_weight_bound (pairTaper_measurable t) zero_le_one (pair_taper_abs_le_one t) x).trans_eq
    (one_mul _)

private theorem inner_taper_apply {j : ℕ} (t : Index j) {z : Amp} (hz : Amplitude z) :
    orbitCalibrationInnerTaper t (orbitPoint hz) = orbitPoint (inner_taper_valid t hz) := by
  apply Subtype.ext
  apply frameRep_ext
  filter_upwards [normalTrace_weight_rep (pairTaper_measurable t) zero_le_one
    (pair_taper_abs_le_one t) (orbitPoint hz), orbit_point_rep hz,
    orbit_point_rep (inner_taper_valid t hz)] with k hT hZ hW
  change frameRep (orbitCalibrationInnerTaper t (orbitPoint hz)) k = _ at hT
  rw [hT, hW]
  simp only [weightAmp, hZ]

private theorem inner_taper_cut {j : ℕ} (t : Index j) {z : Amp} (hz : Amplitude z) :
    orbitCalibrationInnerTaper t (orbitCalibrationAnnularCut (radius t) (orbitPoint hz)) =
      orbitPoint (inner_taper_valid t hz) := by
  have hw := orbit_calibration_cut_valid (radius t) hz
  rw [orbit_calibration_cut_apply _ hz hw, inner_taper_apply]
  apply orbit_local_point_congr
  refine EventuallyEq.of_eq ?_
  funext k a
  have hMul : pairTaper t k * responseCalibrationChi (radius t) k = pairTaper t k := by
    rw [pairTaper_eq]
    by_cases hk : ‖k‖ ∈ Ico (radius t) (2 * radius t) <;>
      simp [responseCalibrationPairTaper, responseCalibrationChi, hk]
  simp only [weightAmp, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul, hMul]

private theorem inner_taper_localizer {j : ℕ} (t : Index j) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (p : Space3) {z : Amp} (hz : Amplitude z) :
    orbitCalibrationInnerTaper t (orbitCalibrationLocalizer (radius t) ℓ p (orbitPoint hz)) =
      orbitPoint (orbitPairWave_valid t hℓ p hz) := by
  have hw := (calibration_annular_wave_bound (radius t) hℓ p hz).1
  rw [orbit_calibration_localizer_apply _ hℓ p hz hw, inner_taper_apply]
  apply orbit_local_point_congr
  refine EventuallyEq.of_eq ?_
  rw [orbitPairWave, pairTaper_eq t, responseCalibration_localize_pair_eq, ← pairTaper_eq t,
    weight_eq_weighted]

private theorem orbit_point_inner {z v : Amp} (hz : Amplitude z) (hv : Amplitude v) :
    ⟪orbitPoint hz, orbitPoint hv⟫_ℝ = (pairAmp z v).re :=
  congrArg Complex.re (ampLp_inner hz hv)

private theorem orbit_inner_pair_eq_inner {j : ℕ} (t : Index j) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (p : Space3) {z v : Amp} (hz : Amplitude z) (hv : Amplitude v) :
    orbitInnerPair t ℓ z v p =
      ⟪orbitCalibrationInnerTaper t (orbitCalibrationLocalizer (radius t) ℓ p (orbitPoint hz)),
        orbitCalibrationInnerTaper t (orbitCalibrationLocalizer (radius t) ℓ p (orbitPoint hv))⟫_ℝ := by
  rw [inner_taper_localizer t hℓ p hz, inner_taper_localizer t hℓ p hv, orbit_point_inner]
  rfl

private theorem orbit_inner_pair_limit_eq_inner {j : ℕ} (t : Index j)
    {z v : Amp} (hz : Amplitude z) (hv : Amplitude v) :
    (pairAmp (weightAmp (pairTaper t) z) (weightAmp (pairTaper t) v)).re =
      ⟪orbitCalibrationInnerTaper t (orbitCalibrationAnnularCut (radius t) (orbitPoint hz)),
        orbitCalibrationInnerTaper t (orbitCalibrationAnnularCut (radius t) (orbitPoint hv))⟫_ℝ := by
  rw [inner_taper_cut t hz, inner_taper_cut t hv, orbit_point_inner]

/-- At a fixed annulus and centre, the tapered localized leg converges
strongly in the physical real Hilbert norm. -/
theorem orbit_calibration_inner_taper_tendsto {j : ℕ} (t : Index j) (p : Space3)
    (x : screenSpace) :
    Tendsto (fun ℓ : ℝ => orbitCalibrationInnerTaper t
        (orbitCalibrationLocalizer (radius t) ℓ p x)) atTop
      (𝓝 (orbitCalibrationInnerTaper t (orbitCalibrationAnnularCut (radius t) x))) :=
  ((orbitCalibrationInnerTaper t).continuous.tendsto _).comp
    (orbit_calibration_localizer_tendsto (radius_pos t) p x)

end QG.Scalar.Dynamics.Einstein
