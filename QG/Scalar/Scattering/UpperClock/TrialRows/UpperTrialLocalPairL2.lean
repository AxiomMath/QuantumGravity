import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalPairBound
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFibreAdjoint

/-! The two physical localizations contract arbitrary square-integrable
columns. The input taper makes the needed section integrals absolutely
convergent almost everywhere. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel
open private trialLocalPairFlip trialLocalPairFlip_measurable trialLocalPairEnergy_flip
  trialLocalPairEnergy_iterate from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalGramPair
open private trialMemLp_section from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFibreAdjoint

private abbrev Legs := Space3 × Space3
local notation "μ" => Measure.prod (volume : Measure Space3) volume

private theorem trialMemLp_two_of_energy {A : Type*} [MeasurableSpace A]
    {ν : Measure A} {u : A → ℂ} (hu : Measurable u)
    (h : (∫⁻ x, ‖u x‖ₑ ^ (2 : ℕ) ∂ν) < ⊤) : MemLp u 2 ν := by
  apply (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mpr
  refine ⟨(hu.norm.pow_const _).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  simpa only [enorm_pow, enorm_norm] using h

private theorem trialLocalPair_memLp {f : TrialPairAmplitude}
    (hm : ∀ a d, Measurable (fun z => f z a d)) (h : trialLocalPairEnergy f < ⊤) :
    ∀ a d, MemLp (fun z => f z a d) 2 μ := by
  intro a d
  apply trialMemLp_two_of_energy (hm a d)
  refine lt_of_le_of_lt (lintegral_mono fun z => ?_) h
  exact (Finset.single_le_sum (f := fun b => ‖f z a b‖ₑ ^ (2 : ℕ))
    (fun _ _ => bot_le) (Finset.mem_univ d)).trans
      (Finset.single_le_sum (f := fun b => ∑ e, ‖f z b e‖ₑ ^ (2 : ℕ))
        (fun _ _ => bot_le) (Finset.mem_univ a))

private theorem trialLocal_taper_integrable {θ : Space3 → ℝ}
    (hm : Measurable θ) (hθ : ∀ k, θ k ∈ Icc 0 1) {D : Set Space3}
    (hD : IsCompact D) (hSupp : Function.support θ ⊆ D)
    {f : Space3 → ℂ} (hf : MemLp f 2 volume) :
    Integrable (fun k => (θ k : ℂ) * f k) := by
  let F (k : Space3) := (θ k : ℂ) * f k
  have hF : MemLp F 2 volume := hf.mono
    ((Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (Eventually.of_forall fun k => by
      dsimp [F]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hθ k).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hθ k).2)
  have hcut : D.indicator F = F := by
    funext k
    by_cases hk : k ∈ D
    · exact indicator_of_mem hk _
    · have hz : θ k = 0 := by
        by_contra h
        exact hk (hSupp h)
      simp [F, hk, hz]
  let : IsFiniteMeasure ((volume : Measure Space3).restrict D) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hD.measure_lt_top⟩
  rw [← show D.indicator F = (fun k => (θ k : ℂ) * f k) from hcut]
  exact (integrable_indicator_iff hD.measurableSet).mpr ((hF.restrict D).integrable (by norm_num))

variable {g θ θ' : Space3 → ℝ} (hg : Measurable g) (hG : ∀ y, |g y| ≤ 1)
variable (hθ : Measurable θ) (hθ₁ : ∀ k, θ k ∈ Icc 0 1)
variable (hθ' : Measurable θ') (hθ'₁ : ∀ k, θ' k ∈ Icc 0 1) (hgi : Integrable g)
variable {D : Set Space3} (hD : IsCompact D) (hSupp : Function.support θ ⊆ D)

set_option maxHeartbeats 650000 in
include hg hG hθ hθ₁ hθ' hθ'₁ hgi hD hSupp in
private theorem trialLocalPairFirst_energy_le_L2 (f : TrialPairAmplitude)
    (hf : ∀ a d, Measurable (fun z => f z a d)) (hfin : trialLocalPairEnergy f < ⊤) :
    trialLocalPairEnergy (trialLocalPairFirst g θ θ' f) ≤ trialLocalPairEnergy f := by
  rw [trialLocalPairEnergy_iterate (trialLocalPairFirst_measurable hg hθ hθ' hf),
    trialLocalPairEnergy_iterate hf]
  have hsection (a d : Component) :
      ∀ᵐ y ∂(volume : Measure Space3), MemLp (fun x => f (x,y) a d) 2 volume :=
    by
      have hSwap : MeasurePreserving (Prod.swap : Legs → Legs) μ μ := measurePreserving_swap
      have h := (trialLocalPair_memLp hf hfin a d).comp_measurePreserving hSwap
      exact trialMemLp_section (σ := (volume : Measure Space3)) (ρ := (volume : Measure Space3)) h
  have hsections := ae_all_iff.mpr (fun a => ae_all_iff.mpr (hsection a))
  apply lintegral_mono_ae
  filter_upwards [hsections] with y hy
  apply Finset.sum_le_sum
  intro d _
  exact trialLocalGramLeg_lintegral_le hg hG hθ hθ₁ hθ' hθ'₁ hgi
    (fun x a => f (x,y) a d) (fun a => hy a d)
    (fun a => trialLocal_taper_integrable hθ hθ₁ hD hSupp (hy a d))

include hg hG hθ hθ₁ hθ' hθ'₁ hgi hD hSupp in
/-- The physical product-measure contraction holds for arbitrary L²
inputs, including the sections of the spin-valued spectator row. -/
theorem trialLocalGramPair_energy_le_L2 (f : TrialPairAmplitude)
    (hf : ∀ a d, Measurable (fun z => f z a d)) (hfin : trialLocalPairEnergy f < ⊤) :
    trialLocalPairEnergy (trialLocalGramPair g θ θ' f) ≤ trialLocalPairEnergy f := by
  let F := trialLocalPairFirst g θ θ' f
  have hFirst := trialLocalPairFirst_energy_le_L2 hg hG hθ hθ₁ hθ' hθ'₁ hgi hD hSupp f hf hfin
  unfold trialLocalGramPair
  rw [trialLocalPairEnergy_flip]
  have hF := trialLocalPairFlip_measurable (trialLocalPairFirst_measurable hg hθ hθ' hf)
  have hFfin : trialLocalPairEnergy (trialLocalPairFlip F) < ⊤ := by
    rw [trialLocalPairEnergy_flip]
    exact hFirst.trans_lt hfin
  refine (trialLocalPairFirst_energy_le_L2 hg hG hθ hθ₁ hθ' hθ'₁ hgi hD hSupp _ hF hFfin).trans ?_
  rwa [trialLocalPairEnergy_flip]

end QG.Scalar.Scattering
