import QG.Scalar.BlackHoles.Microscopic.Residence.CavityDiscard
import Mathlib.Probability.Distributions.Gaussian.Real

/-! The translated inverse-temperature law of the stationary cavity and
its exact tilt and two-sided window bound. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Scalar.Records
open scoped Classical BigOperators ENNReal NNReal

namespace QG.Scalar.Microscopic

open private cavityGaussian_debit from QG.Scalar.BlackHoles.Microscopic.Residence.CavityCapacity
open private cavityGaussian_eq from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryGaussian

/-- The real Gaussian with mean `2 * rate * E` and variance `2 * rate`. -/
def cavityGaussianLaw (rate E : ℝ) : Measure ℝ :=
  gaussianReal (2 * rate * E) (Real.toNNReal (2 * rate))

/-- The Lebesgue density in the canonical trace law. -/
def cavityGaussianDensity (rate E u : ℝ) : ℝ :=
  Real.exp (-(u - 2 * rate * E) ^ 2 / (4 * rate)) / Real.sqrt (4 * Real.pi * rate)

private theorem cavityGaussian_variance_ne_zero {rate : ℝ} (hr : 0 < rate) :
    Real.toNNReal (2 * rate) ≠ 0 := (Real.toNNReal_pos.mpr (by positivity)).ne'

theorem cavityGaussianDensity_eq {rate : ℝ} (hr : 0 < rate) (E : ℝ) :
    cavityGaussianDensity rate E = gaussianPDFReal (2 * rate * E) (Real.toNNReal (2 * rate)) := by
  funext u
  rw [cavityGaussianDensity, gaussianPDFReal, Real.coe_toNNReal _ (by positivity)]
  have h : 2 * Real.pi * (2 * rate) = 4 * Real.pi * rate := by ring
  rw [h, show 2 * (2 * rate) = 4 * rate by ring, div_eq_mul_inv, mul_comm]

theorem integral_cavityGaussianLaw {rate : ℝ} (hr : 0 < rate) (E : ℝ) (f : ℝ → ℝ) :
    ∫ u, f u ∂cavityGaussianLaw rate E = ∫ u, cavityGaussianDensity rate E u * f u := by
  simp only [cavityGaussianLaw, cavityGaussianDensity_eq hr E]
  exact integral_gaussianReal_eq_integral_smul (cavityGaussian_variance_ne_zero hr)

theorem setIntegral_cavityGaussianLaw {rate : ℝ} (hr : 0 < rate) (E : ℝ) (f : ℝ → ℝ)
    {A : Set ℝ} (hA : MeasurableSet A) :
    ∫ u in A, f u ∂cavityGaussianLaw rate E = ∫ u in A, cavityGaussianDensity rate E u * f u := by
  rw [← integral_indicator hA, integral_cavityGaussianLaw hr, ← integral_indicator hA]
  congr 1
  funext u
  by_cases h : u ∈ A <;> simp [Set.indicator, h]

theorem cavityGaussianDensity_integral {rate : ℝ} (hr : 0 < rate) (E : ℝ) :
    ∫ u, cavityGaussianDensity rate E u = 1 := by
  rw [cavityGaussianDensity_eq hr E]
  exact integral_gaussianPDFReal_eq_one _ (cavityGaussian_variance_ne_zero hr)

/-- Both tails outside the open interval of inverse temperatures quoted
in Volume V. The bound is uniform over all positive rates and masses. -/
theorem cavityGaussianLaw_window_tail {rate E : ℝ} (hr : 0 < rate) (hE : 0 ≤ E) :
    (cavityGaussianLaw rate E).real (Ioo (rate * E) (3 * rate * E))ᶜ ≤
      2 * Real.exp (-(rate * E ^ 2 / 4)) := by
  let μg := cavityGaussianLaw rate E
  have hμg : IsProbabilityMeasure μg := inferInstanceAs
    (IsProbabilityMeasure (gaussianReal (2 * rate * E) (Real.toNNReal (2 * rate))))
  let : IsProbabilityMeasure μg := hμg
  have lo := measure_le_le_exp_mul_mgf (X := fun u : ℝ => u) (μ := μg) (rate * E)
    (show -E / 2 ≤ 0 by linarith) (integrable_exp_mul_gaussianReal (μ := 2 * rate * E)
      (v := Real.toNNReal (2 * rate)) (-E / 2))
  have hi := measure_ge_le_exp_mul_mgf (X := fun u : ℝ => u) (μ := μg) (3 * rate * E)
    (show 0 ≤ E / 2 by positivity) (integrable_exp_mul_gaussianReal (μ := 2 * rate * E)
      (v := Real.toNNReal (2 * rate)) (E / 2))
  change μg.real (Iic (rate * E)) ≤ _ at lo
  change μg.real (Ici (3 * rate * E)) ≤ _ at hi
  rw [show μg = gaussianReal (2 * rate * E) (Real.toNNReal (2 * rate)) from rfl,
    mgf_fun_id_gaussianReal, Real.coe_toNNReal _ (by positivity), ← Real.exp_add,
    show -(-E / 2) * (rate * E) + (2 * rate * E * (-E / 2) + 2 * rate * (-E / 2) ^ 2 / 2) =
      -(rate * E ^ 2 / 4) by ring] at lo
  rw [show μg = gaussianReal (2 * rate * E) (Real.toNNReal (2 * rate)) from rfl,
    mgf_fun_id_gaussianReal, Real.coe_toNNReal _ (by positivity), ← Real.exp_add,
    show -(E / 2) * (3 * rate * E) + (2 * rate * E * (E / 2) + 2 * rate * (E / 2) ^ 2 / 2) =
      -(rate * E ^ 2 / 4) by ring] at hi
  change μg.real (Ioo (rate * E) (3 * rate * E))ᶜ ≤ _
  change μg.real (Iic (rate * E)) ≤ _ at lo
  change μg.real (Ici (3 * rate * E)) ≤ _ at hi
  rw [show (Ioo (rate * E) (3 * rate * E))ᶜ = Iic (rate * E) ∪ Ici (3 * rate * E) by
    ext u
    simp only [mem_compl_iff, mem_Ioo, mem_union, mem_Iic, mem_Ici, not_and_or, not_lt]]
  calc
    μg.real (Iic (rate * E) ∪ Ici (3 * rate * E)) ≤
        μg.real (Iic (rate * E)) + μg.real (Ici (3 * rate * E)) := measureReal_union_le _ _
    _ ≤ _ := by linarith

private theorem cavityGaussian_tilt {rate : ℝ} (hr : 0 < rate) (E u : ℝ) :
    cavityGaussian rate E u = Real.exp (rate * E ^ 2) * cavityGaussianDensity rate E u := by
  rw [cavityGaussian_eq hr, cavityGaussianDensity]
  rw [show -(1 / (4 * rate)) * (u - 2 * rate * E) ^ 2 =
    -(u - 2 * rate * E) ^ 2 / (4 * rate) by ring]
  ring

/-- Removing the floor identifies the residual multiplicity with the
positive-frequency Gaussian expectation of the exact independent
occupation weight. The dimension factor is the unfloored body count. -/
theorem unflooredCavityResidual_eq_gaussian {s : IdleLaw.Setting} (d : Mesh s)
    (hs : 0 ≤ spacing s) {I : Finset Bin} {m : ℕ} (w : CavityWords I m) :
    unflooredCavityResidual d I (m - index w.val) =
      Real.exp (d.rate * IdleLaw.mass s m ^ 2) *
        ∫ u in Ioi 0, (thermalOccupationProduct (fun i : I => IdleLaw.mass s i.val.2)
          u (fun i => w.val i)).toReal ∂cavityGaussianLaw d.rate (IdleLaw.mass s m) := by
  have hr := d.allowed.2.2.2.2.1.1
  rw [setIntegral_cavityGaussianLaw hr _ _ measurableSet_Ioi, ← integral_const_mul]
  unfold unflooredCavityResidual
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [cavityGaussian_debit, cavityGaussian_tilt hr]
  unfold thermalOccupationProduct
  rw [ENNReal.toReal_prod, ← Finset.prod_coe_sort I]
  simp only [geometricOccupationWeight]
  have hnonneg (i : I) : 0 ≤ 1 - Real.exp (-u * IdleLaw.mass s i.val.2) := by
    apply sub_nonneg.mpr
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu.le)
      (mul_nonneg (Nat.cast_nonneg _) hs))
  simp_rw [ENNReal.toReal_ofReal (mul_nonneg (hnonneg _) (pow_nonneg (Real.exp_nonneg _) _))]
  ring

end QG.Scalar.Microscopic
