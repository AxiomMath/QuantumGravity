import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationMiddleProductBasis

/-! The exact oriented coordinate of the Cartesian coefficient. -/

noncomputable section
open Filter MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Removal
open private indexedModeProbe_one_prod wickKernel_one_rep from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationMiddleProductBasis

variable {J : Type*} {I : J → Type*} (e : ∀ j, I j → Amp)
  (he : ∀ j a, Amplitude (e j a)) {k l : ℕ}

/-- The undivided basis coordinate tests the installed kernel with the
outgoing amplitude conjugated and the incoming amplitude linear. This is
the coordinate against which the five divided column integrals are compared. -/
theorem responseCalibration_middleCoordinate_eq_integral
    (P : Fin k → Σ j, I j) (Q : Fin l → Σ j, I j)
    {K : Modes l × Modes k → ℂ} (hK : MemLp K 2 ((dm l).prod (dm k))) :
    ⟪responseCalibrationWickKernel e he 1 P Q, hK.toLp K⟫_ℂ =
      ∫ z : Modes l × Modes k,
        K z *
          (∏ t, conj (e (Q t).1 (Q t).2 (z.1.1 t) (z.1.2 t))) *
          (∏ t, e (P t).1 (P t).2 (z.2.1 t) (z.2.2 t)) ∂(dm l).prod (dm k) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [wickKernel_one_rep e he P Q, hK.coeFn_toLp] with z hz hKz
  simp only [RCLike.inner_apply', hz, hKz, map_mul, RCLike.conj_conj, indexedModeProbe_one_prod,
    map_prod, mul_assoc]
  ring

end QG.Scalar.Fields
