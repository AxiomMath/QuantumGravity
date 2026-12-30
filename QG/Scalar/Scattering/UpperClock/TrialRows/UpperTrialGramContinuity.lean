import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialGuardCoefficient
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialLocalizedContinuity

/-! Joint continuity of the Gram coefficient in the two external momenta. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel
open private trialFourierScale from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialLocalizedFourier

theorem trialLocalizedGram_continuous {g θ θ' : Space3 → ℝ} {D : Set Space3}
    (hg : Measurable g) (hgi : Integrable g) (hθc : Continuous θ) (hθ'm : Measurable θ')
    (hD : IsCompact D) (hSupp : Function.support θ' ⊆ D)
    (hθ : ∀ k, θ k ∈ Icc 0 1) (hθ' : ∀ k, θ' k ∈ Icc 0 1) (d e : Component) :
    Continuous (fun z : Space3 × Space3 => trialLocalizedGram g θ θ' z.1 z.2 d e) := by
  let C := 6 * trialFourierScale^2 * (∫ y, ‖g y‖)
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
    (integral_nonneg fun p : Space3 => show 0 ≤ ‖g p‖ from norm_nonneg _)
  have : IsFiniteMeasure ((volume : Measure Space3).restrict D) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hD.measure_lt_top⟩
  unfold trialLocalizedGram
  apply continuous_finsetSum
  intro a _
  let F (z : Space3 × Space3) (p : Space3) :=
    conj (trialLocalizedColumn g θ θ' a d p z.1) * trialLocalizedColumn g θ θ' a e p z.2
  have hFD (z : Space3 × Space3) : D.indicator (F z) = F z := by
    funext p
    by_cases hp : p ∈ D
    · exact indicator_of_mem hp _
    · rw [indicator_of_notMem hp]
      have h0 : θ' p = 0 := by
        by_contra hn
        exact hp (hSupp hn)
      simp [F, trialLocalizedColumn_output_support g θ θ' a d h0]
  have hEq (z : Space3 × Space3) :
      (∫ p, F z p) = ∫ p, F z p ∂(volume : Measure Space3).restrict D := by
    rw [← integral_indicator hD.measurableSet, hFD]
  change Continuous (fun z => ∫ p, F z p)
  simp_rw [hEq]
  apply continuous_of_dominated (bound := fun _ => C^2)
  · intro z
    have hmk (w : Space3) (i : Component) :
        Measurable (fun p => trialLocalizedColumn g θ θ' a i p w) :=
      (trialLocalizedColumn_measurable hg hθc.measurable hθ'm a i).comp
        (measurable_id.prodMk measurable_const)
    exact ((Complex.continuous_conj.measurable.comp (hmk z.1 d)).mul (hmk z.2 e)).aestronglyMeasurable
  · intro z
    exact Eventually.of_forall fun p => by
      simp only [F, norm_mul, Complex.norm_conj, pow_two]
      exact mul_le_mul (trialLocalizedColumn_norm_le g hθ hθ' d a p z.1)
        (trialLocalizedColumn_norm_le g hθ hθ' e a p z.2) (norm_nonneg _) hC
  · exact integrable_const _
  · exact Eventually.of_forall fun p =>
      (Complex.continuous_conj.comp
        ((trialLocalizedColumn_continuous hg hgi hθc θ' a d p).comp continuous_fst)).mul
          ((trialLocalizedColumn_continuous hg hgi hθc θ' a e p).comp continuous_snd)

end QG.Scalar.Scattering
