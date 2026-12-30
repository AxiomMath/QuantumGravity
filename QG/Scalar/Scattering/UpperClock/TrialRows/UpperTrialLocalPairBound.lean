import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalGramPair

/-! The sharp two-leg contraction on compactly supported physical test
columns, with the reserve multiplier on the last output. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel
open private trialFourierScale from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialLocalizedFourier

private theorem trialLocalLeg_memLp {D : Set Space3} (hD : IsCompact D)
    {f : Space3 → ℂ} (hf : Measurable f) {B : ℝ} (hB : ∀ k, ‖f k‖ ≤ B)
    (hS : ∀ k ∉ D, f k = 0) (p : ℝ≥0∞) : MemLp f p volume := by
  have hs : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact hD fun k hk => by
      by_contra h
      exact hk (hS k h)
  exact hs.memLp_of_bound hf.aestronglyMeasurable B (Eventually.of_forall hB)

variable {g θ θ' : Space3 → ℝ} (hg : Measurable g) (hG : ∀ y, |g y| ≤ 1)
variable (hθ : Measurable θ) (hθ₁ : ∀ k, θ k ∈ Icc 0 1)
variable (hθ' : Measurable θ') (hθ'₁ : ∀ k, θ' k ∈ Icc 0 1)

include hθ₁ in
private theorem trialLocalLeg_taper_norm_le (f : Space3 → ℂ) (k : Space3) :
    ‖(θ k : ℂ) * f k‖ ≤ ‖f k‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hθ₁ k).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (hθ₁ k).2

include hθ₁ hθ'₁ in
private theorem trialLocalPairFirst_bounded {f : TrialPairAmplitude}
    {D : Set Space3} (hD : IsCompact D) {B : ℝ}
    (hf : ∀ z a d, ‖f z a d‖ ≤ B) (hS : ∀ x ∉ D, ∀ y a d, f (x,y) a d = 0) :
    ∃ B' : ℝ, ∀ z a d, ‖trialLocalPairFirst g θ θ' f z a d‖ ≤ B' := by
  let C := 6 * trialFourierScale^2 * (∫ y, ‖g y‖)
  refine ⟨Fintype.card Component * ((volume : Measure Space3).real D * (C*B)), ?_⟩
  have : IsFiniteMeasure ((volume : Measure Space3).restrict D) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hD.measure_lt_top⟩
  intro z a d
  unfold trialLocalPairFirst trialLocalGramLeg
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Component, (volume : Measure Space3).real D * (C*B) := by
      apply Finset.sum_le_sum
      intro e _
      let F (k : Space3) := trialLocalizedColumn g θ θ' a e z.1 k * f (k,z.2) e d
      have hF : D.indicator F = F := by
        funext k
        by_cases hk : k ∈ D
        · exact indicator_of_mem hk _
        · rw [indicator_of_notMem hk]
          exact (mul_eq_zero_of_right _ (hS k hk z.2 e d)).symm
      change ‖∫ k, F k‖ ≤ _
      rw [← hF, integral_indicator hD.measurableSet]
      refine (norm_integral_le_of_norm_le_const (C := C*B) (Eventually.of_forall fun k => ?_)).trans_eq ?_
      · unfold F
        rw [norm_mul]
        exact mul_le_mul (trialLocalizedColumn_norm_le g hθ₁ hθ'₁ e a z.1 k)
          (hf _ _ _) (norm_nonneg _) (by
            have : 0 ≤ (∫ y : Space3, ‖g y‖) := integral_nonneg fun _ => norm_nonneg _
            dsimp [C]
            positivity)
      · rw [Measure.real, Measure.restrict_apply_univ, ← Measure.real, mul_comm]
    _ = _ := by simp

set_option maxHeartbeats 700000 in
include hg hG hθ hθ₁ hθ' hθ'₁ in
/-- The two-leg contraction applies to every bounded measurable test
supported in a product of compact momentum sets. -/
theorem trialLocalGramPair_energy_le_of_bounded (hgi : Integrable g) (f : TrialPairAmplitude)
    (hm : ∀ a d, Measurable (fun z => f z a d))
    {D E : Set Space3} (hD : IsCompact D) (hE : IsCompact E) {B : ℝ}
    (hf : ∀ z a d, ‖f z a d‖ ≤ B)
    (hS : ∀ x ∉ D, ∀ y a d, f (x,y) a d = 0)
    (hS' : ∀ y ∉ E, ∀ x a d, f (x,y) a d = 0) :
    trialLocalPairEnergy (trialLocalGramPair g θ θ' f) ≤ trialLocalPairEnergy f := by
  have hx (y : Space3) (a d : Component) : Measurable (fun x => f (x,y) a d) :=
    (hm a d).comp (measurable_id.prodMk measurable_const)
  have hy (x : Space3) (a d : Component) :
      Measurable (fun y => trialLocalPairFirst g θ θ' f (x,y) a d) :=
    (trialLocalPairFirst_measurable hg hθ hθ' hm a d).comp
      (measurable_const.prodMk measurable_id)
  obtain ⟨B', hB'⟩ := trialLocalPairFirst_bounded hθ₁ hθ'₁ hD hf hS
  have hz (y : Space3) (h : y ∉ E) (x : Space3) (a d : Component) :
      trialLocalPairFirst g θ θ' f (x,y) a d = 0 := by
    simp [trialLocalPairFirst, trialLocalGramLeg, hS' y h]
  refine trialLocalGramPair_energy_le hg hG hθ hθ₁ hθ' hθ'₁ hgi f hm
    (fun y a d => trialLocalLeg_memLp hD (hx y a d) (fun x => hf (x,y) a d)
      (fun x hx => hS x hx y a d) 2) ?_
    (fun x a d => trialLocalLeg_memLp hE (hy x a d) (fun y => hB' (x,y) a d)
      (fun y hy => hz y hy x a d) 2) ?_
  · intro y a d
    rw [← memLp_one_iff_integrable]
    refine trialLocalLeg_memLp hD (f := fun x => (θ x : ℂ) * f (x,y) a d)
      ((Complex.continuous_ofReal.measurable.comp hθ).mul (hx y a d))
      (fun x => (trialLocalLeg_taper_norm_le hθ₁ (fun k => f (k,y) a d) x).trans (hf (x,y) a d))
      (fun x hx => by rw [hS x hx y a d, mul_zero]) 1
  · intro x a d
    rw [← memLp_one_iff_integrable]
    refine trialLocalLeg_memLp hE (f := fun y => (θ y : ℂ) * trialLocalPairFirst g θ θ' f (x,y) a d)
      ((Complex.continuous_ofReal.measurable.comp hθ).mul (hy x a d))
      (fun y => (trialLocalLeg_taper_norm_le hθ₁ (fun k => trialLocalPairFirst g θ θ' f (x,k) a d) y).trans (hB' (x,y) a d))
      (fun y hy => by rw [hz y hy x a d, mul_zero]) 1

/-- The reserve is a multiplication on the last output, following both
localizations. Its cost is its actual squared multiplier bound. -/
theorem trialLocalPairEnergy_weighted_le (F : TrialPairAmplitude)
    (hF : ∀ a d, Measurable (fun z => F z a d))
    {w : Space3 → ℝ} {C : ℝ} (hw : ∀ p, w p ∈ Icc 0 C) :
    trialLocalPairEnergy (fun z a d => (Real.sqrt (w z.2) : ℂ) * F z a d) ≤
      ENNReal.ofReal C * trialLocalPairEnergy F := by
  have h (z : Space3 × Space3) :
      ‖(Real.sqrt (w z.2) : ℂ)‖ₑ ^ (2 : ℕ) = ENNReal.ofReal (w z.2) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hw _).1]
  unfold trialLocalPairEnergy
  rw [← lintegral_const_mul _ (Finset.measurable_sum _ fun a _ =>
    Finset.measurable_sum _ fun d _ => (hF a d).enorm.pow_const 2)]
  apply lintegral_mono
  intro z
  simp only [Finset.mul_sum, enorm_mul, mul_pow, h]
  exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun d _ =>
    mul_le_mul' (ENNReal.ofReal_le_ofReal (hw z.2).2) le_rfl

end QG.Scalar.Scattering
