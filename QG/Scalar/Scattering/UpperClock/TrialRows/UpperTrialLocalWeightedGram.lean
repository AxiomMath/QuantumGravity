import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialReserveEnergy
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialGuardCoefficient

/-! The weighted Gram factor of the last localized output uses the
actual reserve frequency multiplier. -/

noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel
open QG.Scalar.Fields (waveL2Multiplier waveL2Multiplier_ae)

/-- Weight the Gram integral at the output frequency of the localized leg. -/
def trialLocalizedWeightedGram (g θ θ' w : Space3 → ℝ)
    (k l : Space3) (d e : Component) : ℂ :=
  ∑ a, ∫ p, conj (trialLocalizedColumn g θ θ' a d p k) *
    ((w p : ℂ) * trialLocalizedColumn g θ θ' a e p l)

@[simp] theorem trialLocalizedWeightedGram_one (g θ θ' : Space3 → ℝ)
    (k l : Space3) (d e : Component) :
    trialLocalizedWeightedGram g θ θ' (fun _ => 1) k l d e =
      trialLocalizedGram g θ θ' k l d e := by
  simp only [trialLocalizedWeightedGram, trialLocalizedGram, Complex.ofReal_one, one_mul]

variable {g θ θ' w : Space3 → ℝ} (hg : Measurable g) (hθ : Measurable θ)
variable (hθ' : Measurable θ') (hθ₁ : ∀ k, θ k ∈ Icc 0 1)
variable (hθ'₁ : ∀ k, θ' k ∈ Icc 0 1) (hS : HasCompactSupport θ')
variable (hw : Measurable w) {C : ℝ} (hC : ∀ k, |w k| ≤ C)

private def trialLocalGramMultiplier :=
  waveL2Multiplier (Complex.continuous_ofReal.measurable.comp hw)
    (fun k => (Complex.norm_real (w k)).trans_le (hC k))

local notation "M" => trialLocalGramMultiplier hw hC
local notation "u[" a "," d "," k "]" => trialLocalizedLpColumn hg hθ hθ' hθ₁ hθ'₁ hS a d k

/-- The reserve Gram density is exactly the bounded Hilbert-space
multiplier pairing on the original Fourier columns. -/
theorem trialLocalizedWeightedGram_inner (k l : Space3) (d e : Component) :
    (∑ a : Component, ⟪u[a,d,k], M (u[a,e,l])⟫_ℂ) =
      trialLocalizedWeightedGram g θ θ' w k l d e := by
  unfold trialLocalizedWeightedGram
  apply Finset.sum_congr rfl
  intro a _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [trialLocalizedLpColumn_ae_eq hg hθ hθ' hθ₁ hθ'₁ hS a d k,
    trialLocalizedLpColumn_ae_eq hg hθ hθ' hθ₁ hθ'₁ hS a e l,
    waveL2Multiplier_ae (Complex.continuous_ofReal.measurable.comp hw)
      (fun k => (Complex.norm_real (w k)).trans_le (hC k)) (u[a,e,l])] with p hk hl hM
  change M (u[a,e,l]) p = _ at hM
  rw [hM, hk, hl, RCLike.inner_apply, Function.comp_apply]
  ring

/-- In the physical Taylor columns the two square-root leg factors
remain outside the output-frequency Gram density. -/
theorem trialWeightedEnergyTerm_columns (c : Constants) (k l : Space3) (d e : Component) :
    let U := trialTaylorColumn hg hθ hθ' hθ₁ hθ'₁ hS c d k
    let V := trialTaylorColumn hg hθ hθ' hθ₁ hθ'₁ hS c e l
    (trialWeightedEnergyTerm hw hC).form ![U,V] =
      (((Real.sqrt (c.hbar * ‖k‖) : ℂ) * (Real.sqrt (c.hbar * ‖l‖) : ℂ) *
        trialLocalizedWeightedGram g θ θ' w k l d e).re : ℂ) := by
  intro U V
  rw [trialWeightedEnergyTerm_apply]
  change (↑(∑ a : Component, (⟪U a, M (V a)⟫_ℂ).re) : ℂ) = _
  rw [← Complex.re_sum]
  congr 2
  rw [← trialLocalizedWeightedGram_inner hg hθ hθ' hθ₁ hθ'₁ hS hw hC, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [U, V, trialTaylorColumn, map_smul, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal]
  ring

end QG.Scalar.Scattering
