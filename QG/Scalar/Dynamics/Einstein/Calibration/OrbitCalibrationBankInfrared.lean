import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationBankTests
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationInfraredTest
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationInfraredHessian

/-! `sp:I:qu:cal-fields`. Summation with the inverse moment needed by the amplitude labels.
Only the derivative of this weighted field uses a constant depending on the finite bank. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open MeasureTheory Recognition Scattering Scattering.ParticleCalibration QG.Spectral
open scoped ComplexConjugate InnerProductSpace Classical ContDiff

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

local notation "E" => (screenSpace : Type)
variable {c : Constants} {j : ℕ} {ℓ : ℝ}

namespace OrbitBank

theorem gradient_infrared (c : Constants) :
    ∃ C ≥ (0:ℝ), ∀ (S : OrbitBank) {x z : Amp} (hx : Amplitude x), X 2 x →
      Amplitude (weightAmp orbitInfraWeight x) → Amplitude z →
      ∀ hv : Amplitude (weightAmp (orbitTestWeight orbitInfraWeight) z),
      |fderiv ℝ (S.energy c) (orbitPoint hx) (orbitPoint hv)| ≤
        C * xNorm 2 x * (xNorm 2 x + normAmp (weightAmp orbitInfraWeight x)) * normAmp z := by
  obtain ⟨K,hK,h⟩ := test_bounds c
  obtain ⟨A,hA,hTest⟩ := orbit_gradient_cost_infrared
  obtain ⟨D,hD,hSum⟩ := orbit_geometric_price_nat_sum
  refine ⟨K*A*D,by positivity,?_⟩
  intro S x z hx hx₂ hi hz hv
  have hZ : 0 ≤ normAmp z := Real.sqrt_nonneg _
  have hX : 0 ≤ xNorm 2 x := Real.sqrt_nonneg _
  have hI : 0 ≤ normAmp (weightAmp orbitInfraWeight x) := Real.sqrt_nonneg _
  refine (h S (orbitPoint hx) 0 (orbitPoint hv)).1.trans
    ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum
      (fun d _ => hTest (S.stage d) (S.ratio_pos d) hx₂ hx hi hz _
        (orbit_test_rep (S.ratio_pos d) hv))) hK).trans ?_)
  rw [← Finset.sum_mul,← Finset.sum_mul,← Finset.sum_mul,← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hSum S.positive S.indices) hA) hZ) hX)
        (add_nonneg hX hI)) hK).trans_eq (by ring)

theorem hessian_infrared (c : Constants) (S : OrbitBank) :
    ∃ C ≥ (0:ℝ), ∀ {x w z : Amp} (hx : Amplitude x) (hw : Amplitude w),
      Amplitude (weightAmp orbitInfraWeight x) → Amplitude (weightAmp orbitInfraWeight w) →
      Amplitude z → ∀ hv : Amplitude (weightAmp (orbitTestWeight orbitInfraWeight) z),
      |fderiv ℝ (fderiv ℝ (S.energy c)) (orbitPoint hx) (orbitPoint hw) (orbitPoint hv)| ≤
        C * (normAmp x + normAmp (weightAmp orbitInfraWeight x)) *
          (normAmp w + normAmp (weightAmp orbitInfraWeight w)) * normAmp z := by
  obtain ⟨K,hK,h⟩ := test_bounds c
  choose A hA hTest using fun d => orbit_hessian_cost_infrared (S.ratio_pos d)
  refine ⟨K*(∑ d ∈ S.indices, A d),mul_nonneg hK (Finset.sum_nonneg fun d _ => hA d),?_⟩
  intro x w z hx hw hi hiw hz hv
  refine (h S (orbitPoint hx) (orbitPoint hw) (orbitPoint hv)).2.trans
    ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun d _ =>
      hTest d (S.stage d) hx hw hz hi hiw _ _ _
        (orbit_dilate_point_rep (S.ratio_pos d) hx)
        (orbit_dilate_point_rep (S.ratio_pos d) hw)
        (orbit_test_rep (S.ratio_pos d) hv))) hK).trans_eq ?_)
  rw [← Finset.sum_mul,← Finset.sum_mul,← Finset.sum_mul]
  ring

end OrbitBank

end QG.Scalar.Dynamics.Einstein
