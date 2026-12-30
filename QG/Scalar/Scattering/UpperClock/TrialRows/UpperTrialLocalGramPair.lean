import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalGram

/-! The two localized output legs in the Cartesian Wick insertion. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

abbrev TrialPairAmplitude := Space3 × Space3 → Component → Component → ℂ

/-- The physical energy of two measured legs, with both component sums. -/
def trialLocalPairEnergy (f : TrialPairAmplitude) : ℝ≥0∞ :=
  ∫⁻ z, ∑ a, ∑ d, ‖f z a d‖ₑ ^ (2 : ℕ) ∂((volume : Measure Space3).prod volume)

private def trialLocalPairFlip (f : TrialPairAmplitude) : TrialPairAmplitude :=
  fun z a d => f z.swap d a

private theorem trialLocalPairFlip_measurable {f : TrialPairAmplitude}
    (hf : ∀ a d, Measurable (fun z => f z a d)) (a d : Component) :
    Measurable (fun z => trialLocalPairFlip f z a d) :=
  (hf d a).comp measurable_swap

private theorem trialLocalPairEnergy_flip (f : TrialPairAmplitude) :
    trialLocalPairEnergy (trialLocalPairFlip f) = trialLocalPairEnergy f := by
  unfold trialLocalPairEnergy trialLocalPairFlip
  rw [← lintegral_prod_swap]
  apply lintegral_congr
  intro z
  exact Finset.sum_comm

def trialLocalPairFirst (g θ θ' : Space3 → ℝ)
    (f : TrialPairAmplitude) : TrialPairAmplitude :=
  fun z a d => trialLocalGramLeg g θ θ' (fun k e => f (k,z.2) e d) z.1 a

variable {g θ θ' : Space3 → ℝ} (hg : Measurable g) (hG : ∀ y, |g y| ≤ 1)
variable (hθ : Measurable θ) (hθ₁ : ∀ k, θ k ∈ Icc 0 1)
variable (hθ' : Measurable θ') (hθ'₁ : ∀ k, θ' k ∈ Icc 0 1)

include hg hθ hθ' in
theorem trialLocalPairFirst_measurable {f : TrialPairAmplitude}
    (hf : ∀ a d, Measurable (fun z => f z a d)) (a d : Component) :
    Measurable (fun z => trialLocalPairFirst g θ θ' f z a d) := by
  unfold trialLocalPairFirst trialLocalGramLeg
  apply Finset.measurable_sum
  intro e _
  exact (((trialLocalizedColumn_measurable hg hθ hθ' a e).comp
    (measurable_fst.fst.prodMk measurable_snd)).mul
    ((hf e d).comp (measurable_snd.prodMk measurable_fst.snd))).stronglyMeasurable.integral_prod_right'.measurable

private theorem trialLocalPairEnergy_iterate {f : TrialPairAmplitude}
    (hf : ∀ a d, Measurable (fun z => f z a d)) :
    trialLocalPairEnergy f =
      ∫⁻ y, ∑ d, ∫⁻ x, ∑ a, ‖f (x,y) a d‖ₑ ^ (2 : ℕ) := by
  unfold trialLocalPairEnergy
  rw [lintegral_prod_symm' _ (Finset.measurable_sum _ fun a _ =>
    Finset.measurable_sum _ fun d _ => (hf a d).enorm.pow_const 2)]
  apply lintegral_congr
  intro y
  simp_rw [Finset.sum_comm (f := fun a d => ‖f (_,y) a d‖ₑ ^ (2 : ℕ))]
  exact lintegral_finsetSum _ (fun d _ => Finset.measurable_sum _ fun a _ =>
    ((hf a d).comp (measurable_id.prodMk measurable_const)).enorm.pow_const 2)

include hg hG hθ hθ₁ hθ' hθ'₁ in
private theorem trialLocalPairEnergy_first_le (hgi : Integrable g) (f : TrialPairAmplitude)
    (hf : ∀ a d, Measurable (fun z => f z a d))
    (h₂ : ∀ y a d, MemLp (fun x => f (x,y) a d) 2 volume)
    (h₁ : ∀ y a d, Integrable (fun x => (θ x : ℂ) * f (x,y) a d)) :
    trialLocalPairEnergy (trialLocalPairFirst g θ θ' f) ≤ trialLocalPairEnergy f := by
  rw [trialLocalPairEnergy_iterate (trialLocalPairFirst_measurable hg hθ hθ' hf),
    trialLocalPairEnergy_iterate hf]
  exact lintegral_mono fun y => Finset.sum_le_sum fun d _ =>
    trialLocalGramLeg_lintegral_le hg hG hθ hθ₁ hθ' hθ'₁ hgi
      (fun x a => f (x,y) a d) (fun a => h₂ y a d) (fun a => h₁ y a d)

/-- Apply the two centered localization kernels at the same centre,
with the scalar and tensor components kept independently on each leg. -/
def trialLocalGramPair (g θ θ' : Space3 → ℝ) (f : TrialPairAmplitude) :
    TrialPairAmplitude :=
  trialLocalPairFlip (trialLocalPairFirst g θ θ'
    (trialLocalPairFlip (trialLocalPairFirst g θ θ' f)))

include hg hθ hθ' in
theorem trialLocalGramPair_measurable {f : TrialPairAmplitude}
    (hf : ∀ a d, Measurable (fun z => f z a d)) (a d : Component) :
    Measurable (fun z => trialLocalGramPair g θ θ' f z a d) :=
  trialLocalPairFlip_measurable (trialLocalPairFirst_measurable hg hθ hθ'
    (trialLocalPairFlip_measurable (trialLocalPairFirst_measurable hg hθ hθ' hf))) a d

include hg hG hθ hθ₁ hθ' hθ'₁ in
/-- Both localized legs are contractions on the original product measure.
The hypotheses are exactly the two section conditions for the integral
formula. They allow the other coordinates to be arbitrary spectators. -/
theorem trialLocalGramPair_energy_le (hgi : Integrable g) (f : TrialPairAmplitude)
    (hf : ∀ a d, Measurable (fun z => f z a d))
    (h₂ : ∀ y a d, MemLp (fun x => f (x,y) a d) 2 volume)
    (h₁ : ∀ y a d, Integrable (fun x => (θ x : ℂ) * f (x,y) a d))
    (h₂' : ∀ x a d, MemLp (fun y => trialLocalPairFirst g θ θ' f (x,y) a d) 2 volume)
    (h₁' : ∀ x a d, Integrable (fun y => (θ y : ℂ) * trialLocalPairFirst g θ θ' f (x,y) a d)) :
    trialLocalPairEnergy (trialLocalGramPair g θ θ' f) ≤ trialLocalPairEnergy f := by
  unfold trialLocalGramPair
  rw [trialLocalPairEnergy_flip]
  have hFirst := trialLocalPairEnergy_first_le hg hG hθ hθ₁ hθ' hθ'₁ hgi f hf h₂ h₁
  refine le_trans (trialLocalPairEnergy_first_le hg hG hθ hθ₁ hθ' hθ'₁ hgi _
    (trialLocalPairFlip_measurable (trialLocalPairFirst_measurable hg hθ hθ' hf))
    (fun x a d => h₂' x d a) (fun x a d => h₁' x d a)) ?_
  simpa only [trialLocalPairEnergy_flip] using hFirst

end QG.Scalar.Scattering
