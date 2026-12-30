import QG.Approximation.Symbols.Screen
import Mathlib.MeasureTheory.Integral.Pi

/-! Fourier inversion in the angular variables. The unnormalized transform analyze includes the derivative factor i k. Each integrated free momentum contributes one factor of (2π)³. -/

noncomputable section
open MeasureTheory FourierTransform
open scoped Topology InnerProductSpace FourierTransform
namespace QG.Approximation
open ScalarModel

def oscillation (k x : Space3) := Complex.exp (↑⟪k,x⟫_ℝ * Complex.I)

theorem oscillation_norm (k x : Space3) : ‖oscillation k x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem oscillation_sum {ι : Type*} [Fintype ι] (k : ι → Space3) (x : Space3) :
    oscillation (∑ i, k i) x = ∏ i, oscillation (k i) x := by
  rw [oscillation,sum_inner,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]
  rfl

def angularVolume := (2 * Real.pi) ^ 3

theorem angularVolume_pos : 0 < angularVolume := by unfold angularVolume; positivity

theorem oscillation_integral (f : Test) (k : Space3) :
    (∫ x, oscillation k x * (f x : ℂ)) = analyze f (-k) := by
  change _ = 𝓕 (complexify f) (angularScale (-k))
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  refine integral_congr_ae (.of_forall fun x => ?_)
  change Complex.exp (↑⟪k,x⟫_ℝ * Complex.I) * (f x : ℂ) =
    Complex.exp (↑(-2 * Real.pi * ⟪x,(2 * Real.pi)⁻¹ • (-k)⟫_ℝ) * Complex.I) * ↑(f x)
  rw [real_inner_smul_right,inner_neg_right,real_inner_comm x]
  have hp := Real.pi_pos
  rw [show -2 * Real.pi * ((2 * Real.pi)⁻¹ * -⟪x,k⟫_ℝ) = ⟪x,k⟫_ℝ by field_simp]

theorem analyze_inversion (f : Test) (x : Space3) :
    (∫ k, oscillation k x * analyze f k) = (angularVolume : ℂ) * f x := by
  let a := 2 * Real.pi
  have ha : 0 < a := by unfold a; positivity
  let g (k : Space3) := Complex.exp (↑(a * ⟪k,x⟫_ℝ) * Complex.I) * 𝓕 (complexify f) k
  have hg : (∫ k, g k) = (f x : ℂ) := by
    have he : (𝓕⁻ (𝓕 (complexify f))) x = (f x : ℂ) := by
      rw [fourierInv_fourier_eq]; rfl
    rw [SchwartzMap.fourierInv_coe,Real.fourierInv_eq'] at he
    exact he
  have hk (k : Space3) : oscillation k x * analyze f k = g (a⁻¹ • k) := by
    unfold g oscillation
    rw [real_inner_smul_left,mul_inv_cancel_left₀ ha.ne']
    rfl
  simp_rw [hk]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume g ha.le,finrank_euclideanSpace_fin,
    hg,Complex.real_smul]
  rfl

end QG.Approximation
