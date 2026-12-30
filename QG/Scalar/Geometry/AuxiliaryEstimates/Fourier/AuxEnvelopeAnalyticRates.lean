import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxEnvelopeOrbitPrices
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxEnvelopeStationaryGraph
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCauchyRateFamily

/-! Analytic coefficients and actual Cauchy rate products on smooth envelope orbits. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical QG.Geometry
open scoped ENNReal NNReal ContDiff Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

local instance envelopeAnalyticRatesLpTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
set_option maxHeartbeats 2000000

open private modeTaylorSeries_congr_ae from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxTranslationFixedPoint
open private envelopeTranslated_affineSum_ae envelopeTranslatedJetMode_ae from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxEnvelopeTranslationFixedPoint
open private withinCoefficientBall from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxReopenUpdateSmooth
open private contDiffOn_apply_bilinear coefficientProductCLM coefficientProduct_density intersectionDensity_smul'
  intersectionDensity_add' from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxSourceResidual
open private coefficientTimesRate from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCauchyCoefficientBudget
open private envelopeTranslateModes_add envelopeTranslateModes_const_mul envelopeTranslateModes_normalizedProduct from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxEnvelopeTranslationResidual

/-- The simultaneous L¹ and L² translated class is the one used by the
analytic expressions for the first Cauchy rates. -/
def HasSmoothRateEnvelopeOrbit (s : ℕ) (f : ModeDensity) : Prop :=
  ∃ F : (ℝ × Space3) → RateSource, ContDiff ℝ (∞ : ℕ∞ω) F ∧
    ∀ x l, intersectionDensity s (F x) l =ᵐ[volume] envelopeTranslateModes x f l

theorem modeSourceNorm_two_of_smoothRateEnvelopeOrbit {s : ℕ} {f : ModeDensity}
    (hf : ∀ l, Measurable (f l)) (h : HasSmoothRateEnvelopeOrbit s f) (m : ℕ) :
    modeSourceNorm m 2 f < ⊤ := by
  obtain ⟨F,hF,hD⟩ := h
  have hFv : ContDiff ℝ (∞ : ℕ∞ω) (fun x => (F x).val) :=
    ((SourceIntersection 2).subtypeL.restrictScalars ℝ).contDiff.comp hF
  exact modeSourceNorm_lt_top_of_smoothEnvelopeOrbit (fun l => (hf l).aestronglyMeasurable)
    ⟨fun x => (F x).val.2,hFv.snd,fun x l =>
      (intersectionDensity_eq_second s (F x) l).symm.trans (hD x l)⟩ m

/-- The affine data used in the original solve inherit the smooth orbit
of the free profiles and of the very same graph. -/
theorem affineSources_haveSmoothEnvelopeOrbits {s : ℕ} {Q : ℝ}
    {H : ValueIndex → ModeDensity} {W : RateIndex → ModeDensity}
    (hH : ∀ i, HasSmoothEnvelopeOrbit s 1 (H i))
    (hW : ∀ i, HasSmoothRateEnvelopeOrbit s (W i))
    {z : AuxiliaryModeGraph Q}
    (hz : ContDiff ℝ (∞ : ℕ∞ω) (fun x j => envelopeTranslateModeGraph s x (z j))) :
    (∀ i, HasSmoothEnvelopeOrbit s 1 (affineCarrierValues s H z i)) ∧
      (∀ i, HasSmoothRateEnvelopeOrbit s (affineCarrierRates s W z i)) := by
  let Z (x : ℝ × Space3) := fun j => envelopeTranslateModeGraph s x (z j)
  choose HS hcH hdH using hH
  choose WS hcW hdW using hW
  constructor
  · intro i
    refine ⟨fun x => HS i x + affineValueCorrectionCLM Q i (Z x),
      (hcH i).add (((affineValueCorrectionCLM Q i).restrictScalars ℝ).contDiff.comp hz),?_⟩
    intro x l
    exact (affineValueSource_density s (fun j => HS j x) (fun j => hdH j x) (Z x) i l).trans
      (envelopeTranslated_affineSum_ae x (auxiliaryValueEntry i) (H i)
        (fun b n => envelopeTranslatedJetMode_ae s x z (.inl b) n) l)
  · intro i
    refine ⟨fun x => WS i x + affineRateCorrectionCLM Q i (Z x),
      (hcW i).add (((affineRateCorrectionCLM Q i).restrictScalars ℝ).contDiff.comp hz),?_⟩
    intro x l
    exact (affineRateSource_density s (fun j => WS j x) (fun j => hdW j x) (Z x) i l).trans
      (envelopeTranslated_affineSum_ae x (auxiliaryRateEntry i) (W i)
        (fun b n => envelopeTranslatedJetMode_ae s x z (.inr b) n) l)

theorem modeTaylorSeries_hasSmoothEnvelopeOrbit {s : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (p : FormalMultilinearSeries ℝ (ι → ℝ) ℝ) {r : ℝ≥0}
    (hr : 0 < r) (hR : (r : ℝ≥0∞) < p.radius) {f : ι → ModeDensity}
    (hf : ∀ i l, Measurable (f i l)) (hF : ∀ i, HasSmoothEnvelopeOrbit s 1 (f i))
    {b : ℝ≥0∞} (hb : b < ⊤) (hN : ∀ i, modeSourceNorm s 1 (f i) ≤ b)
    (ht : normalizedProductConstant s * ((Fintype.card ι : ℝ≥0∞) * b) < (r : ℝ≥0∞)) :
    HasSmoothEnvelopeOrbit s 1 (modeTaylorSeries (coordinateTaylorCoefficient p) f) := by
  choose F hF hD using hF
  let G (x : ℝ × Space3) (i : ι) := F i x
  have hG : ContDiff ℝ (∞ : ℕ∞ω) G := contDiff_pi.mpr hF
  have hBound (x : ℝ × Space3) : ‖G x‖ₑ ≤ b := by
    rw [← ofReal_norm, ENNReal.ofReal_le_iff_le_toReal hb.ne]
    apply (pi_norm_le_iff_of_nonneg ENNReal.toReal_nonneg).mpr
    intro i
    have he := (envelopeTranslateModes_norm x s 1 (hf i)).trans_le (hN i)
    rw [← modeSourceNorm_congr_ae (hD i x),modeSourceNorm_sourceDensity] at he
    exact ENNReal.toReal_mono hb.ne he
  have hTaylor (x : ℝ × Space3) := sourceTaylorSum_smooth_and_density s p (G x) hr hR
    ((mul_le_mul_right (mul_le_mul_right (hBound x) _) _).trans_lt ht)
  let T := (sourceTaylorExpansion s (coordinateTaylorCoefficient p)).sum
  refine ⟨T ∘ G, contDiff_iff_contDiffAt.mpr (fun x => (hTaylor x).1.comp x hG.contDiffAt),?_⟩
  intro x l
  rw [envelopeTranslateModes_modeTaylorSeries]
  exact ((hTaylor x).2 l).trans (modeTaylorSeries_congr_ae _ (fun i => hD i x) l)

theorem coefficientTimesRate_hasSmoothEnvelopeOrbit {s : ℕ} {f w : ModeDensity}
    (g₀ : ℝ) (hf : HasSmoothEnvelopeOrbit s 1 f) (hw : HasSmoothRateEnvelopeOrbit s w) :
    HasSmoothRateEnvelopeOrbit s (coefficientTimesRate g₀ f w) := by
  obtain ⟨F,hF,hD⟩ := hf
  obtain ⟨W,hW,hDW⟩ := hw
  let K := coefficientProductCLM s (normalizedModeYoung_L2 s)
  let V (x : ℝ × Space3) := (g₀ : ℂ) • W x + K (F x) (W x)
  have hK : ContDiff ℝ (∞ : ℕ∞ω) (fun x => K (F x) (W x)) :=
    contDiffOn_univ.mp (contDiffOn_apply_bilinear K hF.contDiffOn hW.contDiffOn)
  refine ⟨V, (hW.const_smul (g₀ : ℂ)).add hK,?_⟩
  intro x l
  have hFirst := (intersectionDensity_smul' s (g₀ : ℂ) (W x) l).trans
    ((hDW x l).const_smul (g₀ : ℂ))
  have hSecond :=
    (coefficientProduct_density s (normalizedModeYoung_L2 s) (F x) (W x) l).trans
    (.of_forall fun k => congrFun (congrFun
      (normalizedModeProduct_congr_ae (hD x) (hDW x)) l) k)
  refine (intersectionDensity_add' s _ _ l).trans ((hFirst.add hSecond).trans ?_)
  rw [coefficientTimesRate,envelopeTranslateModes_add,envelopeTranslateModes_const_mul,
    envelopeTranslateModes_normalizedProduct]
  rfl

end QG.Scalar.Geometry.AuxiliaryPrice
