import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialStageGram
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialPairedFockLinear

/-! The two signed halves of the weighted quadratic Taylor term equal
the physical Gram on all occupations, before and after compression. -/

noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel QG.Recognition Canonical.RadialDelay
open private trialEnergyPairSignature trialEnergyPairNegative_card trialEnergyPairPositive_card
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialWeightedCoefficient
open private trialWeightedForm from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialWeightedPolarization
open private energyPairNegativeIndex energyPairPositiveIndex weightedGuardEntry_eq
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialWeightedGramEntries
open private trialNonlinearSpinKernel trialNonlinearSpinKernel_continuous trialNonlinearSpinKernel_support
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialNonlinearFockSeries
open private trialPairedTaylorFockTerm trialPairedTaylorDensity_bound
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialTaylorWickSum
open private trialReverseSpinKernel_measurable trialReverseSpinKernel_bound trialReverseSpinKernel_support
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialPairedFock
open private trialWindowedCartesianFockSeries_add_of_eq
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialPairedFockLinear
open private trialWeightedGram_reverse from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialWeightedGramCap
open private trialTripleKernel from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorEnergy
open private trialWeightedGramWindowed from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialStageGram

variable {c : Constants} (x : Realized c) {V : Set Space3} (hV : MeasurableSet V)
    {g θ θ' w : Space3 → ℝ} (hg : Measurable g) (hθc : Continuous θ)
    (hθ'm : Measurable θ') (hθ : ∀ k, θ k ∈ Icc 0 1) (hθ' : ∀ k, θ' k ∈ Icc 0 1)
    (hgi : Integrable g) {D : Set Space3} (hD : IsCompact D)
    (hSupp : Function.support θ' ⊆ D) {R : ℝ} (hR : 0 ≤ R)
    (hIn : ∀ k, θ k ≠ 0 → ‖k‖ ≤ R)
    {r L : ℝ} (hr : 1 ≤ r) (hL : 0 ≤ L) (f : ℝ → ℝ)
    (hw : Measurable w) {W : ℝ} (hwC : ∀ k, |w k| ≤ W)

local notation "hc" => hθc.measurable
local notation "hS" => HasCompactSupport.of_support_subset_isCompact hD hSupp
local notation "ε" => trialEnergyPairSignature
local notation "A" => trialSignatureProject [1,0] ε (trialWeightedForm hw hwC)
local notation "κ" => trialNonlinearSpinKernel hg hc hθ'm hθ hθ' hS ε A c
local notation "G" => trialTripleKernel c g θ θ' w

private theorem pairedGramKernel_congr {m n : ℕ} {κ' : Spins (m+2) → Spins (n+2) →
    Shell (m+2) × Shell (n+2) → ℂ} {G' : Spins 3 → Spins 3 → Shell 3 × Shell 3 → ℂ}
    {C C' : ℝ}
    (hκm : ∀ d e, Measurable (κ' d e)) (hκb : ∀ d e z, ‖κ' d e z‖ ≤ C)
    (hκs : ∀ d e {z}, κ' d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ ∀ i, ‖z.2 i‖ ≤ R)
    (hGm : ∀ d e, Measurable (G' d e)) (hGb : ∀ d e z, ‖G' d e z‖ ≤ C')
    (hGs : ∀ d e {z}, G' d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ ∀ i, ‖z.2 i‖ ≤ R)
    (hm : m = 1) (hn : n = 1)
    (hκ : ∀ d e z,
      (2 : ℂ) * κ' (d ∘ Fin.cast (congrArg (·+2) hm)) (e ∘ Fin.cast (congrArg (·+2) hn))
        (z.1 ∘ Fin.cast (congrArg (·+2) hm), z.2 ∘ Fin.cast (congrArg (·+2) hn)) = G' d e z)
    (hGr : trialReverseSpinKernel G' = G') :
    trialPairedWindowedFockRow x hV hR hκm hκb hκs hr hL f =
      trialWindowedCartesianFockSeries x hV hR hGm hGb hGs hr hL f 0 := by
  subst m
  subst n
  have hk (d e : Spins 3) (z : Shell 3 × Shell 3) : 2 * κ' d e z = G' d e z := by
    have hcast (h : (3 : ℕ) = 3) : Fin.cast h = id := funext fun _ => Fin.ext rfl
    simpa only [hcast, Function.comp_id, Prod.mk.eta] using hκ d e z
  have hK : G' = κ' + trialReverseSpinKernel κ' := by
    funext d e z
    have hr' := congrFun (congrFun (congrFun hGr d) e) z
    change conj (G' e d (z.2,z.1)) = G' d e z at hr'
    rw [← hk, ← hk] at hr'
    simp only [map_mul, map_ofNat] at hr'
    change G' d e z = κ' d e z + conj (κ' e d (z.2,z.1))
    rw [← hk]
    linear_combination -hr' / 2
  exact (trialWindowedCartesianFockSeries_add_of_eq x hV hR hr hL f hκm
    (trialReverseSpinKernel_measurable hκm) hGm hκb (trialReverseSpinKernel_bound hκb) hGb hκs
    (trialReverseSpinKernel_support hκs) hGs hK).symm

/-- On the original measured Fock space the paired weighted Taylor row
is exactly the weighted removal Gram, with the same count multiplier
on both sides. -/
theorem trialWeightedGramWindowed_eq_pairedTaylor (hw₀ : ∀ k, w k ∈ Icc 0 W) :
    trialWeightedGramWindowed x hV hg hθc hθ'm hθ hθ' hgi hD hSupp hR hIn hr hL f hw hwC =
      trialPairedTaylorFockTerm x hV hg hc hθ'm hθ hθ' hS
        hgi hθc hD hSupp hR hIn hr hL f ε A := by
  unfold trialWeightedGramWindowed trialPairedTaylorFockTerm
  symm
  exact pairedGramKernel_congr (κ' := κ) (G' := G) x hV hR hr hL f
    _ _ _ _ _ _ trialEnergyPairNegative_card trialEnergyPairPositive_card
    (fun d e z => (weightedGuardEntry_eq hg hc hθ'm hθ hθ' hS hw hwC d e z).symm)
    (trialWeightedGram_reverse (c := c) hw₀)

/-- After the exact physical dilation and both original free cuts,
the signed Taylor pair remains the literal weighted Gram. -/
theorem trialPhysicalWeightedGram_eq_pairedTaylor {a : ℝ} (hw₀ : ∀ k, w k ∈ Icc 0 W) :
    trialPhysicalWeightedGram x hV hg hθc hθ'm hθ hθ' hgi hD hSupp hR hIn
        (a := a) hr hL f hw hwC =
      let P := x.F.energy.P (Iic (c.mass * (4*a*r)))
      P * carry (x.F.scaling r)
        (trialPairedTaylorFockTerm x hV hg hc hθ'm hθ hθ' hS
          hgi hθc hD hSupp hR hIn hr hL f ε A) * P := by
  unfold trialPhysicalWeightedGram
  rw [trialWeightedGramWindowed_eq_pairedTaylor x hV hg hθc hθ'm hθ hθ' hgi hD hSupp hR hIn
    hr hL f hw hwC hw₀]

end QG.Scalar.Scattering
