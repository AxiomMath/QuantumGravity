import QG.Scalar.Scattering.Collision.Angular.SubleadingTensorWeight
import QG.Scalar.Scattering.Collision.Occupation.WeightedMarkPairing

/-! The tensor weight product converges in the physical angular integral. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

open private subleadingAngle_measurable from QG.Scalar.Scattering.Collision.Angular.SubleadingRowMean

private local instance : IsFiniteMeasure phaseTwo :=
  ⟨by rw [phaseTwo_univ_eq]; exact ENNReal.ofReal_lt_top⟩

/-- The squared error of one tensor weight controls the integrated error
of the product, uniformly in both incoming angles. -/
theorem exists_subleadingWeightProduct (A : CollisionData) :
    ∃ L : ℝ → ℝ, (∀ ξ > 0, 0 ≤ L ξ) ∧ Tendsto L (𝓝[>] 0) (𝓝 0) ∧
      ∀ (ξ : ℝ), 0 < ξ → ∀ b a : Angle,
        let f (l : Angle) := |subleadingTensorWeight A ξ (subleadingAngle l b) *
          subleadingTensorWeight A ξ (subleadingAngle l a) - 1|
        Integrable f phaseTwo ∧ (∫ l, f l ∂phaseTwo) ≤ L ξ := by
  obtain ⟨Q,hQ,hlim,hError⟩ := exists_subleadingTensorWeight_error A
  obtain ⟨C,hC,hBound⟩ := subleadingTensorWeight_bound A
  let R (ξ : ℝ) := Real.sqrt (Q ξ) * Real.sqrt (phaseTwo.real univ)
  let L (ξ : ℝ) := C * R ξ + R ξ
  have hR : Tendsto R (𝓝[>] 0) (𝓝 0) := by
    simpa only [R, Function.comp_def, Real.sqrt_zero, zero_mul] using
      ((Real.continuous_sqrt.tendsto 0).comp hlim).mul_const (Real.sqrt (phaseTwo.real univ))
  have hL : Tendsto L (𝓝[>] 0) (𝓝 0) := by
    simpa only [L, mul_zero, add_zero] using (hR.const_mul C).add hR
  refine ⟨L, fun ξ _ => by unfold L R; positivity, hL, ?_⟩
  intro ξ hξ b a f
  let w (p l : Angle) := subleadingTensorWeight A ξ (subleadingAngle l p)
  let e (p l : Angle) := |w p l - 1|
  have hw (p : Angle) : Measurable (w p) := by
    have he : (fun l => subleadingAngle l p) = subleadingAngle p := by
      funext l
      unfold subleadingAngle
      rw [real_inner_comm]
    exact (measurable_subleadingTensorWeight A hξ).comp
      (he.symm ▸ subleadingAngle_measurable p)
  have hwB (p l : Angle) : |w p l| ≤ C := by
    by_cases h : subleadingAngle l p ∈ Ioo (0 : ℝ) 1
    · exact hBound ξ hξ _ h
    · simpa only [w, subleadingTensorWeight, ite_eq_right h, abs_zero] using hC
  have heB (p l : Angle) : e p l ≤ C+1 := by
    dsimp only [e]
    calc
      _ ≤ |w p l| + |(1 : ℝ)| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (w p l) (-1)
      _ ≤ _ := by rw [abs_one]; exact add_le_add (hwB p l) le_rfl
  have he₂ (p : Angle) : MemLp (e p) 2 phaseTwo := by
    refine MemLp.of_bound (((hw p).sub_const 1).abs).aestronglyMeasurable (C+1) ?_
    exact Eventually.of_forall fun l => by
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      exact heB p l
  have he₁ (p : Angle) : Integrable (e p) phaseTwo := (he₂ p).integrable (by norm_num)
  have heI (p : Angle) : (∫ l, e p l ∂phaseTwo) ≤ R ξ := by
    have h := integral_mul_le_sqrt_integral_sq_mul (he₂ p) (memLp_const (1 : ℝ))
      (fun l => abs_nonneg _) (fun _ => zero_le_one)
    simp only [mul_one, one_pow, integral_const, smul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hError ξ hξ p))
      (Real.sqrt_nonneg _))
  have hpoint (l : Angle) : f l ≤ C * e a l + e b l := by
    change |w b l * w a l - 1| ≤ _
    rw [show w b l * w a l - 1 = w b l * (w a l - 1) + (w b l - 1) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (hwB b l) (abs_nonneg _)) le_rfl
  have hf : Integrable f phaseTwo := by
    have hm : Measurable f := (((hw b).mul (hw a)).sub_const 1).abs
    refine Integrable.of_bound hm.aestronglyMeasurable (C*(C+1)+(C+1))
      (Eventually.of_forall fun l => ?_)
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    exact (hpoint l).trans (add_le_add (mul_le_mul_of_nonneg_left (heB a l) hC) (heB b l))
  refine ⟨hf, ?_⟩
  calc
    _ ≤ ∫ l, C * e a l + e b l ∂phaseTwo :=
      integral_mono hf (((he₁ a).const_mul C).add (he₁ b)) hpoint
    _ ≤ L ξ := by
      rw [integral_add ((he₁ a).const_mul C) (he₁ b), integral_const_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (heI a) hC) (heI b)

end QG.Scalar.Scattering
