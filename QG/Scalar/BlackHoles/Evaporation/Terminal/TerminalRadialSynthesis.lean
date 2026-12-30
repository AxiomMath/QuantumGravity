import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalRadialSpectrum

/-! The inverse used on the common finite radial list is a superposition
of the very same tapered waves over the terminal distance interval. -/

noncomputable section

open MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal InnerProductSpace
open QG.ScalarModel QG.Witness QG.Recognition

namespace QG.Scalar.Evaporation.TerminalRadialWindow

open private rows_aestronglyMeasurable from QG.Scalar.BlackHoles.Binding.Pressure.PressureHardExterior
open private concentration_ray from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalRadialSpectrum

/-- A radial adjoint read is the Bochner integral of its evaluation rows.
Both factors have squared integrable norm on the original Lebesgue space. -/
theorem adjoint_read_eq_integral (C : Taper) {s : Set ℝ} (hs : MeasurableSet s)
    (hf : volume s < ∞) (a : Radial) :
    (read C s hs).adjoint a = ∫ d, a d • row C s d := by
  have ha := (Lp.memLp a).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hrow := (integral_row_norm_sq C hs hf).1
  have hmeas := rows_aestronglyMeasurable (H := radialHilbert)
    (read C s hs) (row C s) (read_row C s hs)
  have hInt : Integrable (fun d => a d • row C s d) := by
    apply ((ha.add hrow).div_const 2).mono'
    · exact (Lp.aestronglyMeasurable a).smul hmeas
    · exact .of_forall fun d => by
        change ‖a d • row C s d‖ ≤ (‖a d‖ ^ 2 + ‖row C s d‖ ^ 2) / 2
        rw [norm_smul]
        nlinarith [sq_nonneg (‖a d‖ - ‖row C s d‖)]
  apply ext_inner_left ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
  change _ = (innerSL ℂ v) (∫ d, a d • row C s d)
  rw [← (innerSL ℂ v).integral_comp_comm hInt]
  apply integral_congr_ae
  filter_upwards [read_row C s hs v] with d hd
  change ⟪(read C s hs) v d, a d⟫_ℂ = ⟪v, a d • row C s d⟫_ℂ
  rw [hd, inner_smul_right, RCLike.inner_apply', inner_conj_symm]
  exact mul_comm _ _

set_option maxHeartbeats 600000 in
/-- The adjoint of the exact radial read reconstructs the half-threshold
projection from a coefficient field of squared norm at most twice the
input norm squared. -/
theorem retained_synthesis (C : Taper) {s : Set ℝ} (hs : MeasurableSet s)
    (hf : volume s < ∞)
    {ι : Type} (b : HilbertBasis ι ℂ radialHilbert.E) (keep : Finset ι) (w : ι → ℝ)
    (hEigen : ∀ i, concentration C s hs (b i) = (w i : ℂ) • b i)
    (hkeep : ∀ i ∈ keep, 1 / 2 ≤ w i) :
    ∃ L : Radial →L[ℂ] Radial, ‖L‖ ^ 2 ≤ 2 ∧
      ∀ v : Radial, truncate b keep v = ∫ d, L v d • row C s d := by
  let G := concentration C s hs
  let A := read C s hs
  let D : Op radialHilbert :=
    ∑ i ∈ keep, ((w i)⁻¹ : ℂ) • InnerProductSpace.rankOne ℂ (b i) (b i)
  let L : Radial →L[ℂ] Radial := A.comp D
  have hD (v : Radial) : D v = ∑ i ∈ keep, (((w i)⁻¹ : ℂ) * ⟪b i, v⟫_ℂ) • b i := by
    simp [D, InnerProductSpace.rankOne_apply, smul_smul]
  have hReconstruct (v : Radial) : A.adjoint (L v) = truncate b keep v := by
    change G (D v) = _
    rw [hD, truncateApply, map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hpos : 0 < w i := lt_of_lt_of_le (by norm_num) (hkeep i hi)
    have hn : (w i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    rw [map_smul, hEigen, smul_smul, mul_comm (((w i)⁻¹ : ℂ) * _), ← mul_assoc,
      mul_inv_cancel₀ hn, one_mul]
  have hEnergy (v : Radial) : ‖L v‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 := by
    have hRay := concentration_ray C s hs (D v)
    change Complex.re ⟪D v, G (D v)⟫_ℂ = ‖L v‖ ^ 2 at hRay
    rw [show G (D v) = truncate b keep v from hReconstruct v] at hRay
    rw [← hRay, hD, truncateApply, b.orthonormal.inner_sum, ← Complex.reCLM_apply, map_sum]
    refine (Finset.sum_le_sum ?_).trans (by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (b.orthonormal.sum_inner_products_le (s := keep) v) (by norm_num))
    intro i hi
    have hpos : 0 < w i := lt_of_lt_of_le (by norm_num) (hkeep i hi)
    have hInv : (w i)⁻¹ ≤ 2 := by
      rw [inv_eq_one_div, div_le_iff₀ hpos, ← div_le_iff₀' (by norm_num : (0 : ℝ) < 2)]
      exact hkeep i hi
    rw [Complex.reCLM_apply, map_mul, map_inv₀, Complex.conj_ofReal, mul_assoc, Complex.conj_mul',
      ← Complex.ofReal_inv, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_le_mul_of_nonneg_right hInv (sq_nonneg _)
  have hL : ‖L‖ ≤ Real.sqrt 2 := by
    apply L.opNorm_le_bound (Real.sqrt_nonneg _)
    intro v
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    exact hEnergy v
  refine ⟨L, (pow_le_pow_left₀ (norm_nonneg _) hL 2).trans_eq (Real.sq_sqrt (by norm_num)), ?_⟩
  intro v
  rw [← adjoint_read_eq_integral C hs hf, hReconstruct]

end QG.Scalar.Evaporation.TerminalRadialWindow
