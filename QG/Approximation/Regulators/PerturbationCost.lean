import QG.Approximation.Regulators.Observed
import QG.Approximation.Regulators.PerturbEntries
import QG.Approximation.Regulators.ControlledTest

/-! Uniform perturbation for a fixed degree and count. Use the same weight estimate at the two ends, by setting μ to zero at the old end. All constants precede the divided errors, the band vector and the realizations. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Spectral

variable {H : Hilbert} {g s : ℕ} {c C c' C' κ R a hbar : ℝ}
    {d : Occupation (g+s) → ℝ} (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc (g+s))
local notation "b" => occupationBasis hh U

theorem perturbation_cost (w w' j k m : ℕ) (hd : StepWeight d)
    (hc : 0 < c) (hC : 0 ≤ C) (hc' : 0 < c') (hC' : 0 ≤ C')
    (hκ : 0 ≤ κ) (Δ : ℝ) (ha : 0 < a) (hr : 0 ≤ R) :
    ∃ K : ℝ, 0 < K ∧ ∀ {T V μ r O W}, μ ∈ Set.Icc (0:ℝ) 1 →
      WeightedOrder w c C d (translateEntries T 1) →
      WeightedOrder w' c' C' (occupationPower (g+s) j) V →
      Observed b r κ Δ (perturbEntries T V μ) (O : ScalarModel.Oscillator H hbar g s) →
      Observed b r κ Δ T (W : ScalarModel.Oscillator H hbar g s) →
      |O.bottom-W.bottom| ≤ K * μ ∧
      MixedCost hh U O.dyn.energy W.dyn.energy O.dyn.S.vacuum W.dyn.S.vacuum k m a R (K * μ) := by
  obtain ⟨u,G,L,hu,hj,hg,hl,hrange⟩ := hd.uniform (max w w') j
  obtain ⟨B,D,hmodel⟩ := uniform_models (g := g) (s := s) (hbar := hbar)
    b (max w w') u (lt_min hc hc') (le_max_of_le_left hC) hg.le hl hκ Δ (C := max C C')
  obtain ⟨M,hm,hcost⟩ := controlled_test hh U (max w w') u k m hu B Δ D ha hr
  refine ⟨M * (C'+1),by positivity,?_⟩
  intro T V μ r O W hμ ht hv ho hw
  have h₁ := hmodel (hrange μ hμ) (T := perturbEntries T V μ)
    (by rw [translate_perturbEntries]; exact ht.perturb hv hd.lower hμ.1) ho
  have h₀ := hmodel (hrange 0 ⟨le_rfl,zero_le_one⟩) (T := T)
    (by simpa only [perturbEntries,Complex.ofReal_zero,zero_smul,add_zero]
      using ht.perturb hv hd.lower (show (0:ℝ) ≤ 0 from le_rfl)) hw
  have he := hv.perturb_difference T (le_max_right w w') hj hC' hμ.1
  obtain ⟨hb,hc⟩ := hcost h₁ h₀ he ho.trial ho.phase hw.trial hw.phase
  have hle : M * (μ*C') ≤ M * (C'+1) * μ := by
    rw [mul_comm μ,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      zero_le_one) hm.le) hμ.1
  exact ⟨hb.trans hle,hc.mono le_rfl le_rfl le_rfl hle⟩

end QG.Approximation
