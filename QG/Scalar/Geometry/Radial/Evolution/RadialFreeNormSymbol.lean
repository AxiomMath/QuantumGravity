import QG.Scalar.Geometry.Radial.Regularity.RadialPhysicalParseval
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The exact Cartesian symbol sum for ordered commutes of the
unsymmetrized momentum and position-gradient variables. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal ComplexConjugate

namespace QG.Scalar.Geometry
open QG.ScalarModel

private theorem radial_spatialWeight_product (l : List Axis) (f : Space3 → ℂ) (k : Space3) :
    spatialWeight l f k = (l.map fun i => (k i : ℂ) * Complex.I).prod * f k := by
  induction l with
  | nil => simp [spatialWeight]
  | cons i l ih =>
    change derivWeight i (spatialWeight l f) k = _
    rw [derivWeight, ih, List.map_cons, List.prod_cons]
    ring

private theorem radial_word_norm_sq {n : ℕ} (a : Fin n → Axis) (f : Space3 → ℂ)
    (k : Space3) :
    ‖spatialWeight (List.ofFn a) f k‖ ^ 2 = (∏ j, (k (a j)) ^ 2) * ‖f k‖ ^ 2 := by
  rw [radial_spatialWeight_product, List.map_ofFn, List.prod_ofFn, norm_mul, mul_pow,
    Complex.norm_prod]
  simp_rw [← Finset.prod_pow, Function.comp_apply, norm_mul, Complex.norm_I,
    Complex.norm_real, mul_one, Real.norm_eq_abs, sq_abs]

private theorem radial_axis_norm_sq (k : Space3) :
    (∑ i : Axis, (k i) ^ 2) = ‖k‖ ^ 2 := by
  simpa only [Real.norm_eq_abs, sq_abs] using (PiLp.norm_sq_eq_of_L2 (fun _ : Axis => ℝ) k).symm

/-- Every word of length `n` is counted once, including the empty word
when `n = 0`. -/
theorem radial_word_spectral_energy (n : ℕ) (f : Space3 → ℂ) (k : Space3) :
    (∑ a : Fin n → Axis, ‖spatialWeight (List.ofFn a) f k‖ ^ 2) =
      ‖k‖ ^ (2 * n) * ‖f k‖ ^ 2 := by
  simp_rw [radial_word_norm_sq]
  rw [← Finset.sum_mul, ← Fintype.sum_pow (fun i : Axis => (k i) ^ 2) n, radial_axis_norm_sq, ← pow_mul]

private theorem radial_word_app (a b : List Axis) (f : Space3 → ℂ) :
    spatialWeight (a ++ b) f = spatialWeight a (spatialWeight b f) := by
  simp only [spatialWeight, List.foldr_append]

private def radialPositionGradientSpectrum (y : Amp) (c : Component) (i : Axis) (k : Space3) : ℂ :=
  spatialWeight [i] positionFourierWeight k * (y k c + realMate y k c)

private def radialMomentumSpectrum (y : Amp) (c : Component) (k : Space3) : ℂ :=
  velocityFourierWeight k * (y k c - realMate y k c)

private theorem radial_position_gradient_spectral_energy (y : Amp) (c : Component)
    (k : Space3) (hk : k ≠ 0) :
    (∑ i : Axis, ‖radialPositionGradientSpectrum y c i k‖ ^ 2) =
      ‖y k c + realMate y k c‖ ^ 2 / 2 := by
  have hK : ‖k‖ ≠ 0 := norm_ne_zero_iff.mpr hk
  have hS : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  simp only [radialPositionGradientSpectrum, radial_spatialWeight_product, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one, norm_mul, Complex.norm_real,
    Complex.norm_I, Real.norm_eq_abs, positionFourierWeight, norm_inv, abs_of_nonneg (norm_nonneg k),
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, sq_abs, ← Finset.sum_mul, radial_axis_norm_sq]
  rw [inv_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp

private theorem radial_momentum_spectral_energy (y : Amp) (c : Component) (k : Space3) :
    ‖radialMomentumSpectrum y c k‖ ^ 2 = ‖y k c - realMate y k c‖ ^ 2 / 2 := by
  simp only [radialMomentumSpectrum, velocityFourierWeight, norm_mul, mul_pow, norm_div,
    norm_neg, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- Pointwise spectral energy of the momentum and the full Cartesian
configuration gradient after all ordered commutes of one degree. -/
theorem radial_free_spectral_energy_degree (y : Amp) (c : Component) (n : ℕ)
    (k : Space3) (hk : k ≠ 0) :
    (∑ a : Fin n → Axis, ‖spatialWeight (List.ofFn a) (radialMomentumSpectrum y c) k‖ ^ 2) +
      (∑ i : Axis, ∑ a : Fin n → Axis,
        ‖spatialWeight (List.ofFn a) (radialPositionGradientSpectrum y c i) k‖ ^ 2) =
      ‖k‖ ^ (2 * n) * (‖y k c‖ ^ 2 + ‖realMate y k c‖ ^ 2) := by
  simp_rw [radial_word_spectral_energy, ← Finset.mul_sum,
    radial_position_gradient_spectral_energy y c k hk, radial_momentum_spectral_energy]
  rw [← mul_add]
  congr 1
  have h := parallelogram_law_with_norm ℂ (y k c) (realMate y k c)
  linarith only [h]

end QG.Scalar.Geometry
