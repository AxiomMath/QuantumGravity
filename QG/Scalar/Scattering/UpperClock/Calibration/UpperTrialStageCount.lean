import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialTaylorCount
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialCountDilation
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialStageGram
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialStagePhysical
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSigma

/-! Both physical Taylor copies and both Gram insertions preserve the
frozen small-leg classes when their physical annulus is above the cut. -/

noncomputable section
open MeasureTheory Set QG.Recognition
open scoped Classical

namespace QG.Scalar.Scattering
open ScalarModel Canonical.CellRegion Canonical.RadialDelay Canonical.CellFrame
open private normalizedLegRegion_measurable from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialCountDilation
open private trialStageTaylorWickWithTaper from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialStageTaylor
open private trialWeightedGramWindowed from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialStageGram
open private trialTripleKernel from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorEnergy
open private trialEnergyPairSignature trialEnergyPairNegative_card trialEnergyPairPositive_card
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialWeightedCoefficient
open private trialWeightedForm from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialWeightedPolarization
open private weightedGuardEntry_eq energyPairNegativeIndex energyPairPositiveIndex
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialWeightedGramEntries
open private trialNonlinearSpinKernel from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialNonlinearFockSeries
open private omega_eq_scale_legEnergy from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSigma

private theorem trialLocalizedWeightedGuardCoeff_taper {c : Constants} {g θ θ' w : Space3 → ℝ}
    (hg : Measurable g) (hmθ : Measurable θ) (hmθ' : Measurable θ') (hθ : ∀ k, θ k ∈ Icc 0 1)
    (hθ' : ∀ k, θ' k ∈ Icc 0 1) (hS : HasCompactSupport θ') (hw : Measurable w)
    {W : ℝ} (hwC : ∀ k, |w k| ≤ W) (d e : Spins 3) {z : Shell 3 × Shell 3}
    (hz : trialLocalizedWeightedGuardCoeff c g θ θ' w z.1 z.2 d e ≠ 0) :
    (∀ i, θ (z.1 i) ≠ 0) ∧ ∀ i, θ (z.2 i) ≠ 0 := by
  let ε := trialEnergyPairSignature
  let A := trialSignatureProject [1,0] ε (trialWeightedForm hw hwC)
  let negIndex := energyPairNegativeIndex
  let posIndex := energyPairPositiveIndex
  have hκ : trialNonlinearSpinKernel hg hmθ hmθ' hθ hθ' hS ε A c
      (d ∘ negIndex) (e ∘ posIndex) (z.1 ∘ negIndex, z.2 ∘ posIndex) ≠ 0 := by
    intro h
    exact hz (by rw [weightedGuardEntry_eq hg hmθ hmθ' hθ hθ' hS hw hwC, h, mul_zero])
  obtain ⟨h₁, h₂⟩ := trialLocalizedNonlinearCoeff_support hg hmθ hmθ' hθ hθ' hS ε A c
    (d ∘ negIndex) (e ∘ posIndex) (z.1 ∘ negIndex) (z.2 ∘ posIndex) hκ
  constructor
  · intro i
    let l : Fin (Fintype.card (TrialNegativeSlots ε)+2) := Fin.cast (by rw [trialEnergyPairNegative_card]) i
    have hi : negIndex l = i := Fin.ext rfl
    simpa only [Function.comp_apply, hi] using h₁ l
  · intro i
    let l : Fin (Fintype.card (TrialPositiveSlots ε)+2) := Fin.cast (by rw [trialEnergyPairPositive_card]) i
    have hi : posIndex l = i := Fin.ext rfl
    simpa only [Function.comp_apply, hi] using h₂ l

private theorem trialPhysicalWeightedGram_legCount {c : Constants} (x : Realized c)
    {U : Set Space3} (hU : MeasurableSet U) (I : Set ℕ)
    {V : Set Space3} (hV : MeasurableSet V)
    {g θ θ' w : Space3 → ℝ} (hg : Measurable g) (hθc : Continuous θ)
    (hθ'm : Measurable θ') (hθ : ∀ k, θ k ∈ Icc 0 1) (hθ' : ∀ k, θ' k ∈ Icc 0 1)
    (hgi : Integrable g) {D : Set Space3} (hD : IsCompact D)
    (hSupp : Function.support θ' ⊆ D) {R : ℝ} (hR : 0 ≤ R)
    (hIn : ∀ k, θ k ≠ 0 → ‖k‖ ≤ R) {a r L : ℝ} (hr : 1 ≤ r) (hL : 0 ≤ L)
    (f : ℝ → ℝ) (hf : ∀ y, |f y| ≤ 1) (hw : Measurable w) {W : ℝ} (hwC : ∀ k, |w k| ≤ W)
    (hTiny : ∀ k, r⁻¹ • k ∈ U → θ k = 0) :
    Commute (trialPhysicalWeightedGram x hV hg hθc hθ'm hθ hθ' hgi hD hSupp hR hIn
      (a := a) hr hL f hw hwC) (shellLegCountProjection x hU I) := by
  unfold trialPhysicalWeightedGram
  let S : Set ℝ := Iic (c.mass * (4*a*r))
  have hP : Commute (x.F.energy.P S) (shellLegCountProjection x hU I) := by
    rw [x.F.totalEnergy S measurableSet_Iic]
    exact (shellLegCountProjection_charge x hU I (measurable_fst measurableSet_Iic)).symm
  apply (hP.mul_left ?_).mul_left hP
  apply carry_commutes_shellLegCount x hU I (zero_lt_one.trans_le hr)
  unfold trialWeightedGramWindowed
  apply trialWindowedCartesianFockSeries_legCount x (normalizedLegRegion_measurable hU r) I hV
    hR _ _ _ hr hL f hf 0
  intro d e z hz
  have hs := trialLocalizedWeightedGuardCoeff_taper hg hθc.measurable hθ'm hθ hθ'
    (HasCompactSupport.of_support_subset_isCompact hD hSupp) hw hwC d e hz
  exact ⟨fun i h => hs.1 i (hTiny _ h), fun i h => hs.2 i (hTiny _ h)⟩

/-- The frozen dimensionless threshold corresponds to the original leg
energy and can be pulled back through the stage dilation. -/
def trialSmallLegRegion (c : Constants) (b : ℝ) : Set Space3 :=
  {k | legEnergy c k < b ^ (-4 : ℤ)}

theorem trialSmallLegRegion_measurable (c : Constants) (b : ℝ) :
    MeasurableSet (trialSmallLegRegion c b) :=
  measurableSet_lt (legEnergy_measurable c) measurable_const

variable {c : Constants} (x : Realized c) (F : Profiles) (j : ℕ) (hj : 3 ≤ j)
variable {a : ℝ} (ha : 0 < a) {q r : ℝ} (hq : 1 ≤ q) (hr : 1 ≤ r)
variable {b : ℝ} (hb : r * b ^ (-4 : ℤ) ≤ Real.exp (-(j : ℝ)^4)) (I : Set ℕ)

include hj hb hq hr in
private theorem trialThetaAtLowerEdge_zero_smallLeg (k : Space3)
    (hk : r⁻¹ • k ∈ trialSmallLegRegion c b) :
    trialThetaAtLowerEdge F j q (omega c 1 k) = 0 := by
  by_contra hn
  have h := trialThetaAtLowerEdge_support F hj hq (subset_tsupport _ hn)
  change Real.exp (-(j : ℝ)^4) ≤ omega c 1 k ∧ _ at h
  change legEnergy c (r⁻¹ • k) < b ^ (-4 : ℤ) at hk
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hl : legEnergy c (r⁻¹ • k) = r⁻¹ * legEnergy c k := by
    simp only [legEnergy, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr₀.le)]
    ring
  rw [hl, inv_mul_eq_div, div_lt_iff₀ hr₀] at hk
  rw [omega_eq_scale_legEnergy, one_mul] at h
  exact (hk.trans_le (by simpa only [mul_comm] using hb)).not_ge h.1

local notation "P" => shellLegCountProjection x (trialSmallLegRegion_measurable c b) I

include hb in
theorem trialStagePhysicalTaylorWick_legCount (L : ℝ) (hL : 0 < L) (β : ℝ) (ps : List TrialRealTaylorTerm) :
    Commute (trialStagePhysicalTaylorWick x F j hj ha hq hr L hL β ps) P := by
  unfold trialStagePhysicalTaylorWick
  have hP : Commute (x.F.energy.P (Iic (c.mass*(4*a*r)))) P := by
    rw [x.F.totalEnergy _ measurableSet_Iic]
    exact (shellLegCountProjection_charge x (trialSmallLegRegion_measurable c b) I
      (measurable_fst measurableSet_Iic)).symm
  apply (hP.mul_left ?_).mul_left hP
  apply carry_commutes_shellLegCount x (trialSmallLegRegion_measurable c b) I (zero_lt_one.trans_le hr)
  unfold trialStageTaylorWickAtLowerEdge trialStageTaylorWickWithTaper
  exact trialRealTaylorWickSum_legCount x (normalizedLegRegion_measurable (trialSmallLegRegion_measurable c b) r)
    I _ _ _ _ _ _ _ _ _ _ _ _ _ (trialAnnularEnergyWindow_bound j a)
    (trialThetaAtLowerEdge_zero_smallLeg F j hj hq hr hb) _ _ _ β ps

include hb in
theorem trialStagePhysicalWeightedGram_legCount (L : ℝ) (hL : 0 < L) {w : Space3 → ℝ} {W : ℝ}
    (hw : Measurable w) (hwC : ∀ k, |w k| ≤ W) :
    Commute (trialStagePhysicalWeightedGram x F j hj ha hq hr L hL hw hwC) P := by
  unfold trialStagePhysicalWeightedGram
  exact trialPhysicalWeightedGram_legCount x (trialSmallLegRegion_measurable c b) I
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ (trialAnnularEnergyWindow_bound j a) hw hwC
    (trialThetaAtLowerEdge_zero_smallLeg F j hj hq hr hb)

end QG.Scalar.Scattering
