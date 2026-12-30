import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationBankInfrared
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationVelocity

/-! `sp:I:qu:cal-classical`. Tame bounds for the actual Hamiltonian field of either finite
colour. The constants are uniform in the bank and in the positive localization widths. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open MeasureTheory Recognition Scattering Scattering.ParticleCalibration QG.Spectral
open scoped ComplexConjugate InnerProductSpace Classical ContDiff
open QG.Scalar.Geometry (lower_X xNorm_nonneg)
open QG.Scalar.Geometry.Dirichlet (xNorm_zero_eq_normAmp amplitude_norm_of_order)
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

local notation "E" => (screenSpace : Type)
variable {c : Constants} {j : ℕ} {ℓ : ℝ}

def orbitOrder (k : ℕ) (p : Space3) : ℝ := bracket p ^ k

theorem orbit_order_measurable (k : ℕ) : Measurable (orbitOrder k) := by
  unfold orbitOrder bracket
  fun_prop

theorem orbit_order_apply (k : ℕ) (x : Amp) : weightAmp (orbitOrder k) x = xWeight k x := by
  funext p
  simp only [orbitOrder,weightAmp,xWeight,weightedAmp,Complex.coe_smul]

theorem orbit_infra_measurable : Measurable orbitInfraWeight := by
  unfold orbitInfraWeight
  fun_prop

namespace OrbitBank

def field (S : OrbitBank) (c : Constants) (x : E) : Amp :=
  orbitVelocity (fderiv ℝ (S.energy c) x)

theorem field_order (c : Constants) (k : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ (S : OrbitBank) {x : Amp} (hx : Amplitude x), X 2 x → X k x →
      X k (S.field c (orbitPoint hx)) ∧
      xNorm k (S.field c (orbitPoint hx)) ≤ C * xNorm 2 x * xNorm k x := by
  obtain ⟨C,hC,h⟩ := gradient_order c k
  refine ⟨C,hC,?_⟩
  intro S x hx hx₂ hxk
  have hb := orbit_weighted_velocity (fderiv ℝ (S.energy c) (orbitPoint hx))
    (orbit_order_measurable k)
    (mul_nonneg (mul_nonneg hC (xNorm_nonneg 2 x)) (xNorm_nonneg k x))
    (fun _ hz hv => h S hx hx₂ hxk hz hv)
  rw [orbit_order_apply] at hb
  exact hb

theorem field_size (c : Constants) :
    ∃ C ≥ (0:ℝ), ∀ (S : OrbitBank) {x : Amp} (hx : Amplitude x), X 2 x →
      Amplitude (S.field c (orbitPoint hx)) ∧
      normAmp (S.field c (orbitPoint hx)) ≤ C * xNorm 2 x * normAmp x := by
  obtain ⟨C,hC,h⟩ := field_order c 0
  refine ⟨C,hC,?_⟩
  intro S x hx hx₂
  obtain ⟨hu,hn⟩ := h S hx hx₂ (lower_X (by decide) hx₂).1
  rw [xNorm_zero_eq_normAmp,xNorm_zero_eq_normAmp] at hn
  exact ⟨(amplitude_norm_of_order hu).1,hn⟩

theorem field_infrared (c : Constants) :
    ∃ C ≥ (0:ℝ), ∀ (S : OrbitBank) {x : Amp} (hx : Amplitude x), X 2 x →
      Amplitude (weightAmp orbitInfraWeight x) →
      Amplitude (weightAmp orbitInfraWeight (S.field c (orbitPoint hx))) ∧
      normAmp (weightAmp orbitInfraWeight (S.field c (orbitPoint hx))) ≤
        C * xNorm 2 x * (xNorm 2 x + normAmp (weightAmp orbitInfraWeight x)) := by
  obtain ⟨C,hC,h⟩ := gradient_infrared c
  refine ⟨C,hC,?_⟩
  intro S x hx hx₂ hi
  exact orbit_weighted_velocity (fderiv ℝ (S.energy c) (orbitPoint hx))
    orbit_infra_measurable (mul_nonneg (mul_nonneg hC (xNorm_nonneg 2 x))
      (add_nonneg (xNorm_nonneg 2 x) (Real.sqrt_nonneg _)))
    (fun _ hz hv => h S hx hx₂ hi hz hv)

end OrbitBank

end QG.Scalar.Dynamics.Einstein
