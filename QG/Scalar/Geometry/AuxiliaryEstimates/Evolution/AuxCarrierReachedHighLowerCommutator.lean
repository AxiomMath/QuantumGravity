import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedHighLowerLeibniz
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedHighTimeCommutator

/-! The lower undivided time commutator uses only the order-44
coefficient norm. The auxiliary frequency truncation is removed before
taking the inverse time-block estimate. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

open private cylinderCutL1 cylinderCutL1_ae tendsto_cylinderCutL1 from QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedHighTimeCommutator
open private eLpNorm_cylinderMode_L1_eq eLpNorm_cylinderMode_L2_le from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private exists_weightedEnvelopeJet_Lp from QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierCommutator
open private carrierCutRescaledNorm_lt_top from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierProductParseval
open private carrierRescaledEnvelopeJet_eq_ordered from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledLeibniz
open private measurable_cylinderL2_density from QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierProductLimit

/-- A finite rescaled order-44 coefficient norm suffices for the
original cutoff's lower time commutator. This is the Young bound used
for the time inverse, with the same scale factor and no harmonic
word-moment assumption. -/
theorem exists_enorm_cylinderRescaledCutJet_lower_time_commutator_orderFortyFour_le :
    ∃ K : ℝ≥0∞, K < ∞ ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ {d : ℕ}, d ≤ 43 →
      ∀ (I : Fin d → Index) (n : ℕ) (B : CylinderL1) (v : CylinderL2),
      eLpNorm (cylinderRescaledMode ε 22 (fun l ξ => B (l,ξ))) 2 phaseFrequencyMeasure < ∞ →
      let J := cylinderRescaledCutJet ε (some ∘ I) n
      ‖J (cylinderTimePerturbation n B v) - cylinderTimePerturbation n B (J v)‖ₑ ≤
      (2 : ℝ≥0∞)^d * (K * ENNReal.ofReal (ε ^ (-3/2 : ℝ)) *
        eLpNorm (cylinderRescaledMode ε 22 (fun l ξ => B (l,ξ))) 2 phaseFrequencyMeasure *
        eLpNorm (cylinderRescaledMode ε 21 (fun l ξ => cylinderCut n v (l,ξ))) 2 phaseFrequencyMeasure) := by
  obtain ⟨K,hK,hOld⟩ := exists_enorm_cylinderRescaledCutJet_time_commutator_atFortyThree_le
  refine ⟨K,hK,?_⟩
  intro ε hε hε₁ d hd I n B v hBH J
  have hε' : |ε| ≤ 1 := (abs_of_pos hε).trans_le hε₁
  let f : ModeDensity := fun l ξ => B (l,ξ)
  have hf (l : ℤ) : Measurable (f l) :=
    (Lp.stronglyMeasurable B).measurable.comp (measurable_const.prodMk measurable_id)
  have hB₂ : MemLp (⇑B) 2 phaseFrequencyMeasure :=
    (eLpNorm_cylinderMode_L2_le ε 22 hf).trans_lt hBH
  let b := hB₂.toLp (⇑B)
  have hb : ⇑b =ᵐ[phaseFrequencyMeasure] ⇑B := hB₂.coeFn_toLp
  have hbH : eLpNorm (cylinderRescaledMode ε 22 (fun l ξ => b (l,ξ))) 2 phaseFrequencyMeasure =
      eLpNorm (cylinderRescaledMode ε 22 f) 2 phaseFrequencyMeasure :=
    eLpNorm_congr_ae (hb.mono fun p hp => by simp only [cylinderRescaledMode,f,hp])
  let F (A : CylinderL1) := J (cylinderTimePerturbation n A v) - cylinderTimePerturbation n A (J v)
  have hF : Continuous F := by
    unfold F
    fun_prop
  have hlim : Tendsto (fun m => ‖F (cylinderCutL1 m B)‖ₑ) atTop (𝓝 ‖F B‖ₑ) :=
    hF.enorm.continuousAt.tendsto.comp (tendsto_cylinderCutL1 B)
  change ‖F B‖ₑ ≤ _
  apply le_of_tendsto_of_tendsto hlim tendsto_const_nhds
  apply Eventually.of_forall
  intro m
  let a := cylinderCutL1 m B
  let bₘ := cylinderCut m b
  have hab : ⇑a =ᵐ[phaseFrequencyMeasure] ⇑bₘ := by
    refine (cylinderCutL1_ae m B).trans (?_ : (cylinderCutSet m).indicator (⇑B)
      =ᵐ[phaseFrequencyMeasure] (cylinderCutSet m).indicator (⇑b)) |>.trans
        (cylinderCut_ae m b).symm
    filter_upwards [hb] with p hp
    by_cases hc : p ∈ cylinderCutSet m
    · rw [indicator_of_mem hc,indicator_of_mem hc,hp]
    · rw [indicator_of_notMem hc,indicator_of_notMem hc]
  have hA (S : Finset (Fin d)) : modeSourceNorm 0 1
      (carrierRescaledEnvelopeJet ε I S (fun l ξ => a (l,ξ))) < ∞ := by
    rw [carrierRescaledEnvelopeJet_eq_ordered]
    let W (j : Fin S.card) := some (I (S.equivFin.symm j))
    have hcard : S.card ≤ d := by simpa using Finset.card_le_univ S
    have hbo : eLpNorm (cylinderWeightedMode 43 (fun l ξ => bₘ (l,ξ))) 2 phaseFrequencyMeasure < ∞ := by
      have he : cylinderWeightedMode 43 (fun l ξ => bₘ (l,ξ)) =
          cylinderRescaledMode 1 43 (fun l ξ => bₘ (l,ξ)) := by
        funext p
        simp only [cylinderWeightedMode,cylinderRescaledMode,one_pow,one_mul]
      rw [he]
      exact carrierCutRescaledNorm_lt_top m b 1 43
    obtain ⟨q,hq,hqL,_⟩ := exists_weightedEnvelopeJet_Lp hε' (by omega : 6+S.card ≤ 2*43) W bₘ hbo
    have ham (l : ℤ) : Measurable (fun ξ => a (l,ξ)) :=
      (Lp.stronglyMeasurable a).measurable.comp (measurable_const.prodMk measurable_id)
    have he₀ : (fun p : PhaseFrequency => cylinderEnvelopeDifferentiated ε W
        (fun l ξ => a (l,ξ)) p.1 p.2) =ᵐ[phaseFrequencyMeasure] fun p =>
        cylinderEnvelopeDifferentiated ε W (fun l ξ => bₘ (l,ξ)) p.1 p.2 :=
      hab.mono fun p hp => by simp only [cylinderEnvelopeDifferentiated,hp]
    have he := he₀.trans hq.symm
    rw [← eLpNorm_cylinderMode_L1_eq _ (cylinderEnvelopeDifferentiated_measurable ε W ham),
      eLpNorm_congr_ae he]
    exact hqL.eLpNorm_lt_top
  have hHigh : eLpNorm (cylinderRescaledMode ε 22 (fun l ξ => a (l,ξ))) 2 phaseFrequencyMeasure ≤
      eLpNorm (cylinderRescaledMode ε 22 f) 2 phaseFrequencyMeasure :=
    (eLpNorm_congr_ae (hab.mono fun p hp => by simp only [cylinderRescaledMode,hp,bₘ])).trans_le
      ((carrierRescaledNorm_cut_le ε 22 m b).trans_eq hbH)
  exact (hOld hε hd I n a v hA).trans
    (mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' le_rfl hHigh) le_rfl))

end QG.Scalar.Geometry.AuxiliaryPrice
