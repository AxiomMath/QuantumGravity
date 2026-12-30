import QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyMultiplier
import QG.Scalar.Laboratory.Newton.Densities.NewtonScreenLow

/-! Bounded real Fourier multiplication preserves both parts of the test bound. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Laboratory

open ScalarModel Geometry.Dirichlet
open private realMultiplier from QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyMultiplier
open private weakHilbert weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private phaseRealMul phaseRealMul_norm phaseRealMul_commute weakHilbert_eq_deweight
  deweight_measurable deweight_bound from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeightTransport

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- A bounded real Fourier multiplier acts on the weak and scaled norms
with the same pointwise multiplier bound. -/
theorem NewtonTestBound.multiplier {u S A M : ℝ} {z : ↥freeSpace} (h : NewtonTestBound u S A z)
    {f : Space3 → ℝ} (hf : Measurable f) (hM : ∀ k, |f k| ≤ M) :
    NewtonTestBound u S (M * A) (realMultiplier hf hM z) := by
  let T := phaseRealMul hf hM
  let w := realMultiplier hf hM z
  have hStrong : phaseEquiv.symm w.val = T (phaseEquiv.symm z.val) := by
    simp only [T, phaseRealMul, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
    rfl
  have hWeak : weakHilbert w = T (weakHilbert z) := by
    rw [weakHilbert_eq_deweight, hStrong, weakHilbert_eq_deweight]
    exact phaseRealMul_commute deweight_measurable deweight_bound hf hM _
  have hPhase : newtonTestPhase S w = T (newtonTestPhase S z) := by
    simp only [newtonTestPhase, hStrong, hWeak, map_add, map_smul]
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  constructor
  · change ‖weakHilbert w‖ ≤ u / S * (M * A)
    rw [hWeak]
    calc
      ‖T (weakHilbert z)‖ ≤ M * weakNorm z := phaseRealMul_norm hf hM _
      _ ≤ M * (u / S * A) := mul_le_mul_of_nonneg_left h.1 hM₀
      _ = _ := by ring
  · change ‖newtonTestPhase S w‖ ≤ M * A
    rw [hPhase]
    exact (phaseRealMul_norm hf hM _).trans (mul_le_mul_of_nonneg_left h.2 hM₀)

end QG.Scalar.Laboratory
