import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationProjectedFirst
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationDyadBounds
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationGradientSum

/-! One error for the localized first variation against the straight cubic.
Retaining the radial multiplier on the moving variation gives the summable
dyadic price for both pieces. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open MeasureTheory Recognition Scattering Scattering.ParticleCalibration QG.Spectral
open scoped ComplexConjugate InnerProductSpace Classical ContDiff
open private cancel_first_scale from QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationDyadBounds
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

local notation "E" => (screenSpace : Type)

def orbitFirstError (c : Constants) (j : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) (x : E) : E →L[ℝ] ℝ :=
  fderiv ℝ (orbitUnit c j hℓ) x -
    (3:ℝ) • (orbitProjected c j).toContinuousLinearMap (fun _ => x) 2

theorem orbit_first_error_apply (c : Constants) (j : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) (x v : E) :
    orbitFirstError c j hℓ x v =
      fderiv ℝ (orbitUnit c j hℓ) x v - 3 * orbitProjected c j (orbitSlot x 2 v) := rfl

theorem orbit_first_error_bound (c : Constants) :
    ∃ K ≥ (0:ℝ), ∀ (j : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) (x v : E),
      |orbitFirstError c j hℓ x v| ≤ K * orbitGradientCost j x v := by
  obtain ⟨C,hC,h⟩ := orbit_unit_derivative_bounds c
  obtain ⟨D,hD,hP⟩ := orbit_plane_bounds c
  obtain ⟨M,hM,hM'⟩ := orbit_test_costs
  refine ⟨C+3*(D*M),by positivity,?_⟩
  intro j ℓ hℓ x v
  have hQ := (hP j (orbitSlot x 2 v)).1.trans (mul_le_mul_of_nonneg_left
    ((hM' j x x v).2.1 2) hD)
  rw [orbit_first_error_apply]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)]
  exact (add_le_add (h j hℓ x x v).1 (mul_le_mul_of_nonneg_left hQ
    (by norm_num : (0:ℝ) ≤ 3))).trans_eq (by ring)

def orbitDyadError (c : Constants) (j : ℕ) {ℓ B : ℝ} (hℓ : 0 < ℓ) (hB : 0 < B)
    (x v : E) : ℝ :=
  (B⁻¹)^2 * orbitFirstError c j hℓ (Real.sqrt B • orbitDilate hB x)
    (Real.sqrt B • orbitDilate hB v)

theorem orbit_dyad_error_geometric (c : Constants) :
    ∃ K ≥ (0:ℝ), ∀ (j : ℕ) {ℓ B : ℝ} (hℓ : 0 < ℓ) (hB : 0 < B)
      {x z : Amp} (hx : Amplitude x), X 2 x → Amplitude z →
      ∀ (ht : Amplitude (weightAmp (fun k => ‖k‖) z)),
      |orbitDyadError c j hℓ hB (orbitPoint hx) (orbitPoint ht)| ≤
        K * orbitGeometricPrice B * normAmp z * normAmp x * xNorm 2 x := by
  obtain ⟨C,hC,h⟩ := orbit_first_error_bound c
  obtain ⟨A,hA,hG⟩ := orbit_gradient_geometric
  refine ⟨C*A,by positivity,?_⟩
  intro j ℓ B hℓ hB x z hx hx₂ hz ht
  let u := orbitDilate hB (orbitPoint hx)
  let v := orbitTest hB (orbitPoint ht)
  have hv : frameRep v =ᵐ[volume] weightAmp (fun p => ‖p‖) (dilate B z) := by
    have he : orbitTestWeight (fun _ => 1) = fun p => ‖p‖ := by ext; simp [orbitTestWeight]
    have ht' : Amplitude (weightAmp (orbitTestWeight (fun _ => 1)) z) := by rwa [he]
    simpa only [he] using orbit_test_rep hB ht'
  have hg := hG j hB hx₂ hz u v (orbit_dilate_point_rep hB hx) hv
    (fun p => (abs_of_nonneg (norm_nonneg p)).le)
  have hu := h j hℓ (Real.sqrt B • u) v
  rw [orbit_gradient_cost_scale, Real.sq_sqrt hB.le] at hu
  rw [orbitDyadError,orbit_test_scale hB (orbitPoint ht)]
  simp only [map_smul,smul_eq_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_pos hB,abs_of_nonneg (sq_nonneg B⁻¹)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hu hB.le) (Real.sqrt_nonneg _)) (sq_nonneg _)).trans ?_
  rw [cancel_first_scale hB]
  exact (mul_le_mul_of_nonneg_left hg hC).trans_eq (by ring)

end QG.Scalar.Dynamics.Einstein
