import QG.Scalar.BlackHoles.Microscopic.Residence.StationarySurvivalEffect
import QG.Scalar.BlackHoles.Microscopic.Residence.ContactProbability
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-! The conditional exponential estimate for a bounded observable of
the original stationary transition and its restriction to strict paths. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical ENNReal BigOperators

namespace QG.Scalar.Microscopic.StationaryFirstZeroTrace

open private dimension_pos from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryGates
open private childWord installed from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryFirstZeroTrace

variable {s : IdleLaw.Setting} {d : Mesh s} {F : Barrier} {initial : ℕ}

private theorem contactTransition_nonneg (g : Gates F d) (m : ℕ) (a : IdleLaw.Word) :
    0 ≤ transition g m a := by
  unfold IdleLaw.transition
  positivity

private def contactPMF (g : Gates F d) (m : ℕ) : PMF IdleLaw.Word :=
  ⟨fun a => ENNReal.ofReal (transition g m a), by
    apply ENNReal.summable.hasSum_iff.mpr
    have h := transition_hasSum_one g m (dimension_pos d m)
    rw [← ENNReal.ofReal_tsum_of_nonneg (contactTransition_nonneg g m) h.summable,
      h.tsum_eq, ENNReal.ofReal_one]⟩

/-- A centered bounded observable on the original contact law satisfies
Hoeffding's estimate. Both signs of the parameter are allowed. -/
theorem contact_centered_exponential_le (g : Gates F d) (m : ℕ)
    (observable : IdleLaw.Word → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hbound : ∀ α, observable α ∈ Icc a b) (θ : ℝ) :
    let mean := ∑' α, transition g m α * observable α
    (∑' α, transition g m α * Real.exp (θ * (observable α - mean))) ≤
      Real.exp (((b - a) / 2) ^ 2 * θ ^ 2 / 2) := by
  let : MeasurableSpace IdleLaw.Word := ⊤
  let : MeasurableSingletonClass IdleLaw.Word := ⟨fun _ => trivial⟩
  let p := contactPMF g m
  let μ := p.toMeasure
  have hmeas : Measurable observable := fun _ _ => trivial
  have hμ : ∀ᵐ α ∂μ, observable α ∈ Icc a b := Eventually.of_forall hbound
  have hi : Integrable observable μ := Integrable.of_mem_Icc a b hmeas.aemeasurable hμ
  have he (α : IdleLaw.Word) : (p α).toReal = transition g m α :=
    ENNReal.toReal_ofReal (contactTransition_nonneg g m α)
  have hmean : (∫ α, observable α ∂μ) = ∑' α, transition g m α * observable α := by
    rw [PMF.integral_eq_tsum p observable hi]
    simp only [he, smul_eq_mul]
  have h := hasSubgaussianMGF_of_mem_Icc hmeas.aemeasurable hμ
  have hmgf := h.mgf_le θ
  rw [mgf, PMF.integral_eq_tsum p _ (h.integrable_exp_mul θ)] at hmgf
  have hco : (↑‖b - a‖₊ : ℝ) = b - a := by
    exact Real.norm_of_nonneg (sub_nonneg.mpr hab)
  simpa only [he, smul_eq_mul, hmean, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat,
    hco] using hmgf

variable (A : Allocation d) (root : UpperLevel (d := d) initial)
  (G : StationaryContactData d) (E : ExteriorFallbackMargins d)

/-- Haar's exact retained child row is a restriction of the same full
conditional law. It inherits the exponential bound without centering on
the restricted row or renormalizing its missing mass. -/
theorem survivalRow_centered_exponential_le (i : ℕ) (u : (upperTree A root).Node i)
    (observable : IdleLaw.Word → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hbound : ∀ α, observable α ∈ Icc a b) (θ : ℝ) :
    let g := installed A (F := F) (identityData (initial := initial) G) E
    let m := (upperTree A root).level i u |>.val
    let mean := ∑' α, transition g m α * observable α
    (∑ v : (upperTree A root).Child i u, survivalWordProbability A root (F := F) G E i u v *
      Real.exp (θ * (observable (childWord A root i u v).val - mean))) ≤
      Real.exp (((b - a) / 2) ^ 2 * θ ^ 2 / 2) := by
  let g := installed A (F := F) (identityData (initial := initial) G) E
  let m := (upperTree A root).level i u |>.val
  let mean := ∑' α, transition g m α * observable α
  let value (α : IdleLaw.Word) := transition g m α * Real.exp (θ * (observable α - mean))
  let word : (upperTree A root).Child i u ↪ IdleLaw.Word :=
    (childWord A root i u).trans ⟨Subtype.val, Subtype.val_injective⟩
  have hv (α : IdleLaw.Word) : 0 ≤ value α :=
    mul_nonneg (contactTransition_nonneg g m α) (Real.exp_pos _).le
  refine le_trans ?_ (contact_centered_exponential_le g m observable hab hbound θ)
  change _ ≤ ∑' α, value α
  simp_rw [survivalWordProbability_eq_transition]
  change (∑ v : (upperTree A root).Child i u, value (word v)) ≤ _
  rw [← Finset.sum_map]
  apply Summable.sum_le_tsum _ (fun α _ => hv α)
  have ht := (transition_hasSum_one g m (dimension_pos d m)).summable
  apply Summable.of_nonneg_of_le hv _ (ht.mul_right (Real.exp (max (θ * (a - mean)) (θ * (b - mean)))))
  intro α
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (contactTransition_nonneg g m α)
  obtain ⟨hlo, hhi⟩ := hbound α
  by_cases ht : 0 ≤ θ
  · exact (mul_le_mul_of_nonneg_left (sub_le_sub_right hhi _) ht).trans (le_max_right _ _)
  · exact (mul_le_mul_of_nonpos_left (sub_le_sub_right hlo _) (le_of_not_ge ht)).trans (le_max_left _ _)

end QG.Scalar.Microscopic.StationaryFirstZeroTrace
