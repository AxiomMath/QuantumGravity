import QG.Scalar.Scattering.UpperClock.Calibration.FittedGramSymmetryKernel

noncomputable section
open MeasureTheory Set QG.ScalarModel QG.Recognition QG.Canonical
open scoped Classical

namespace QG.Scalar.Scattering
namespace FittedGramSymmetry

open QG.Scalar.Binding QG.Scalar.Fields CellRegion RadialDelay FittedOrderedSymmetry FittedCartesianSymmetry
open private trialWeightedGramWindowed from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialStageGram
open private trialTripleKernel from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorEnergy

section Physical

variable {c : Constants} (x : Realized c) {V : Set Space3} (hV : MeasurableSet V)
    {g θ θ' w : Space3 → ℝ} (hg : Measurable g) (hθc : Continuous θ)
    (hθ'm : Measurable θ') (hθ : ∀ k, θ k ∈ Icc 0 1) (hθ' : ∀ k, θ' k ∈ Icc 0 1)
    (hgi : Integrable g) {D : Set Space3} (hD : IsCompact D)
    (hSupp : Function.support θ' ⊆ D) {R : ℝ} (hR : 0 ≤ R)
    (hIn : ∀ k, θ k ≠ 0 → ‖k‖ ≤ R)
    {a r L : ℝ} (hr : 1 ≤ r) (hL : 0 ≤ L) (f : ℝ → ℝ)
    (hw : Measurable w) {W : ℝ} (hwC : ∀ k, |w k| ≤ W)

set_option maxHeartbeats 1500000 in
theorem trialPhysicalWeightedGram_physical
    (hVQ : ∀ (Q : Space3 ≃ₗᵢ[ℝ] Space3) k, Q k ∈ V ↔ k ∈ V)
    (hgQ : Radial g) (hθQ : Radial θ) (hθ'Q : Radial θ') (hwQ : Radial w)
    (hf : ∀ y, |f y| ≤ 1) :
    Physical x (trialPhysicalWeightedGram x hV hg hθc hθ'm hθ hθ' hgi hD hSupp hR hIn
      (a := a) hr hL f hw hwC) := by
  unfold trialPhysicalWeightedGram
  apply energySandwich_physical measurableSet_Iic measurableSet_Iic
  apply carry_scaling_physical (zero_lt_one.trans_le hr)
  unfold trialWeightedGramWindowed
  apply trialWindowedCartesianFockSeries_physical x hV hVQ hR _ _ _ hr hL f hf
  · exact tripleKernel_rotation hg hθc.measurable hθ'm hw hθ hθ'
      (HasCompactSupport.of_support_subset_isCompact hD hSupp) hwC hgQ hθQ hθ'Q hwQ
  · exact tripleKernel_sign
  · exact tripleKernel_mate hθQ hθ'Q hwQ

end Physical

variable {c : Constants} (x : Realized c) (F : Profiles) (j : ℕ) (hj : 3 ≤ j)
    {a : ℝ} (ha : 0 < a) {q r : ℝ} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (L : ℝ) (hL : 0 < L)

set_option maxHeartbeats 1600000 in
theorem trialStagePhysicalWeightedGram_physical {w : Space3 → ℝ} {W : ℝ}
    (hw : Measurable w) (hwC : ∀ k, |w k| ≤ W) (hwQ : Radial w) :
    Physical x (trialStagePhysicalWeightedGram x F j hj ha hq hr L hL hw hwC) := by
  unfold trialStagePhysicalWeightedGram
  refine trialPhysicalWeightedGram_physical x _ _ _ _ _ _ _ _ _ _ _ hr _ _ hw hwC ?_ ?_ ?_ ?_ hwQ
    (trialAnnularEnergyWindow_bound j a)
  · intro Q k
    simp only [trialPhysicalAnnulus, mem_preimage, omega, Q.norm_map]
  · intro Q k
    simp only [trialPositionBump, norm_smul, Q.norm_map]
  · intro Q k
    change trialThetaAtLowerEdge F j q (omega c 1 (Q k)) = trialThetaAtLowerEdge F j q (omega c 1 k)
    simp only [omega, Q.norm_map]
  · intro Q k
    change trialPrimeThetaAtLowerEdge j q (omega c 1 (Q k)) = trialPrimeThetaAtLowerEdge j q (omega c 1 k)
    simp only [omega, Q.norm_map]

set_option maxHeartbeats 1000000 in
theorem trialStagePhysicalWeightedGram_pair_physical {b : ℝ}
    (hb : 0 < b) (hbj : b ≤ (j : ℝ)^18) :
    Physical x (trialStagePhysicalWeightedGram x F j hj ha hq hr L hL
      (w := fun _ => 1) (W := 1) measurable_const (fun _ => abs_one.le)) ∧
    Physical x (trialStagePhysicalWeightedGram x F j hj ha hq hr L hL
      (w := fun k => trialReserveWeight j b (omega c 1 k)) (W := b⁻¹)
      ((trialReserveWeight_measurable j b).comp (by unfold omega; fun_prop))
      (fun k => (abs_of_nonneg (trialReserveWeight_bound hj hb hbj (omega c 1 k)).1).trans_le
        (trialReserveWeight_bound hj hb hbj (omega c 1 k)).2)) := by
  refine ⟨trialStagePhysicalWeightedGram_physical x F j hj ha hq hr L hL
    measurable_const (fun _ => abs_one.le) (fun _ _ => rfl), ?_⟩
  apply trialStagePhysicalWeightedGram_physical
  intro Q k
  simp only [omega, Q.norm_map]

end FittedGramSymmetry
end QG.Scalar.Scattering
