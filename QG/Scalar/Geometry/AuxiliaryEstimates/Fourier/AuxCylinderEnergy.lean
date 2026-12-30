import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderGalerkin

/-! Energy cancellation for bounded regularizations of the
modulated derivatives. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Geometry.AuxiliaryPrice

theorem cylinderCutDerivative_skew (Q : ℝ) (n : ℕ) (i : Axis) (v u : CylinderL2) :
    ⟪cylinderCutDerivative Q n i v, u⟫_ℂ = -⟪v, cylinderCutDerivative Q n i u⟫_ℂ := by
  simp only [L2.inner_def, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [cylinderCutDerivative_ae Q n i v, cylinderCutDerivative_ae Q n i u] with p hp hq
  by_cases h : p ∈ cylinderCutSet n
  · rw [hp, hq, indicator_of_mem h, indicator_of_mem h]
    simp only [RCLike.inner_apply, show RCLike.conj = starRingEnd ℂ from rfl,
      auxModeMultiplier, map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  · rw [hp, hq, indicator_of_notMem h, indicator_of_notMem h, inner_zero_left, inner_zero_right,
      neg_zero]

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- With the same self-adjoint regularization on the two outside factors,
the symmetric principal term contributes only a derivative commutator. -/
theorem sandwich_principal_energy (P A D : H →L[ℂ] H)
    (hP : ∀ v w, ⟪P v, w⟫_ℂ = ⟪v, P w⟫_ℂ)
    (hA : ∀ v w, ⟪A v, w⟫_ℂ = ⟪v, A w⟫_ℂ)
    (hD : ∀ v w, ⟪D v, w⟫_ℂ = -⟪v, D w⟫_ℂ) (u : H) :
    2 * (⟪u, P (A (D (P u)))⟫_ℂ).re =
      (⟪P u, (A.comp D - D.comp A) (P u)⟫_ℂ).re := by
  have hswap : (⟪P u, D (A (P u))⟫_ℂ).re = -(⟪P u, A (D (P u))⟫_ℂ).re := by
    calc
      _ = (⟪D (A (P u)), P u⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) (P u) (D (A (P u)))
      _ = -(⟪A (P u), D (P u)⟫_ℂ).re := by rw [hD, Complex.neg_re]
      _ = _ := by rw [hA]
  rw [← hP]
  simp only [sub_apply, ContinuousLinearMap.comp_apply, inner_sub_right,
    Complex.sub_re, hswap]
  ring

/-- The same identity bounds the symmetric contribution using only the
commutator norm and the regularizer norm. -/
theorem abs_sandwich_principal_energy_le (P A D : H →L[ℂ] H)
    (hP : ∀ v w, ⟪P v, w⟫_ℂ = ⟪v, P w⟫_ℂ)
    (hA : ∀ v w, ⟪A v, w⟫_ℂ = ⟪v, A w⟫_ℂ)
    (hD : ∀ v w, ⟪D v, w⟫_ℂ = -⟪v, D w⟫_ℂ)
    (hPc : ‖P‖ ≤ 1) (u : H) :
    |2 * (⟪u, P (A (D (P u)))⟫_ℂ).re| ≤ ‖A.comp D - D.comp A‖ * ‖u‖ ^ 2 := by
  let C := A.comp D - D.comp A
  rw [sandwich_principal_energy P A D hP hA hD]
  change |(⟪P u, C (P u)⟫_ℂ).re| ≤ ‖C‖ * ‖u‖ ^ 2
  have hn : ‖P u‖ ≤ ‖u‖ := (P.le_opNorm u).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hPc (norm_nonneg u))
  calc
    _ ≤ ‖⟪P u, C (P u)⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖P u‖ * ‖C (P u)‖ := norm_inner_le_norm _ _
    _ ≤ ‖u‖ * (‖C‖ * ‖u‖) := mul_le_mul hn
      ((C.le_opNorm (P u)).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg _))) (norm_nonneg _)
      (norm_nonneg _)
    _ = _ := by ring

end

end QG.Scalar.Geometry.AuxiliaryPrice
