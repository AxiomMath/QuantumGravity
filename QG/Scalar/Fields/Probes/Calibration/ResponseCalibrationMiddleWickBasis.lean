import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationMiddleLocalizedProjection
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationMiddleWickScale

/-! A screened coefficient expansion in the original divided Wick normalization. -/

noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Removal
open private count_raw_memLp from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountContract
open private wickMiddleFunctional from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationMiddleWickExpansion

variable {J : Type*} {I : J → Type*} (e : ∀ j, I j → Amp)
  (he : ∀ j a, Amplitude (e j a)) {k l : ℕ}
  {H : Hilbert} (S : Sectors H) (m : ℕ) (x y : H.E)

private theorem wickCoordinate_mul (r : ℝ) (hr : r ≠ 0)
    (P : Fin k → Σ j, I j) (Q : Fin l → Σ j, I j) (c : ℂ) :
    (c * ((r : ℂ)^(k+l))) * wickMiddleFunctional S m x y (responseCalibrationWickKernel e he r P Q) =
      c * wickMiddleFunctional S m x y (responseCalibrationWickKernel e he 1 P Q) := by
  rw [responseCalibration_wickKernel_scale, map_smul, smul_eq_mul, ← mul_assoc,
    mul_assoc c, Complex.ofReal_inv, inv_pow, mul_inv_cancel₀
      (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr)), mul_one]

/-- On the supported screened product space, the coordinate of the
undivided basis element is multiplied by exactly one radius per leg
when paired with the divided Wick words. -/
theorem responseCalibration_wickMiddleFunctional_hasSum_supported (r : ℝ) (hr : r ≠ 0)
    (P : Fin k → J) (Q : Fin l → J)
    {W : Set (Modes l × Modes k)} (hW : MeasurableSet W)
    {U : Submodule ℂ (Lp ℂ 2 ((dm l).prod (dm k)))} [CompleteSpace U]
    (basis : HilbertBasis ((∀ t, I (Q t)) × (∀ t, I (P t))) ℂ U)
    (hBasis : ∀ w, (basis w : Lp ℂ 2 ((dm l).prod (dm k))) =
      responseCalibrationWickKernel e he 1 (fun t => ⟨P t, w.2 t⟩) (fun t => ⟨Q t, w.1 t⟩))
    (hBasisSupport : ∀ w, ∀ᵐ z ∂(dm l).prod (dm k),
      z ∉ W → (basis w : Lp ℂ 2 ((dm l).prod (dm k))) z = 0)
    (hU : responseCalibration_middleSupportedEndpoint
      (count_raw_memLp (d := l) (n := m) (S.valid (l+m) y))
      (count_raw_memLp (d := k) (n := m) (S.valid (k+m) x)) hW ∈ U)
    {K : Lp ℂ 2 ((dm l).prod (dm k))}
    (hK : ∀ᵐ z ∂(dm l).prod (dm k), z ∉ W → K z = 0) :
    let coeff (w : (∀ t, I (Q t)) × (∀ t, I (P t))) :=
      ⟪(basis w : Lp ℂ 2 ((dm l).prod (dm k))), K⟫_ℂ * (r : ℂ)^(k+l)
    HasSum (responseCalibrationIndexedWickTerm S e he P Q m r coeff x y)
      (wickMiddleFunctional S m x y K) := by
  intro coeff
  have h := responseCalibration_middleFunctional_hasSum_supported
    (count_raw_memLp (d := l) (n := m) (S.valid (l+m) y))
    (count_raw_memLp (d := k) (n := m) (S.valid (k+m) x)) hW basis hU hBasisSupport hK
  refine h.congr_fun fun w => ?_
  symm
  change ⟪(basis w : Lp ℂ 2 ((dm l).prod (dm k))), K⟫_ℂ *
      wickMiddleFunctional (k := k) (l := l) S m x y (basis w : Lp ℂ 2 ((dm l).prod (dm k))) = _
  nth_rw 2 [hBasis w]
  have hScale := wickCoordinate_mul e he S m x y r hr
    (fun t => ⟨P t, w.2 t⟩) (fun t => ⟨Q t, w.1 t⟩)
    ⟪(basis w : Lp ℂ 2 ((dm l).prod (dm k))), K⟫_ℂ
  rw [responseCalibration_wickMiddleFunctional_rankOne] at hScale
  exact hScale.symm

end QG.Scalar.Fields
