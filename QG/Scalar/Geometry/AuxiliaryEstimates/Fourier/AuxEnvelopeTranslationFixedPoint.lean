import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxEnvelopeTranslationResidual
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxTranslationFixedPoint

/-! The translated graph solves the original Fourier equation with
translated input data, including the almost-everywhere representatives. -/

noncomputable section
open Filter MeasureTheory
open scoped Convolution InnerProductSpace

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical QG.Geometry

open private rateValueModes_congr rateFluxModes_congr from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxTranslationFixedPoint

private theorem envelopeTranslatedJetMode_ae (s : ℕ) {Q : ℝ} (x : ℝ × Space3) (z : AuxiliaryModeGraph Q)
    (j : AuxiliaryJet) (l : ℤ) :
    affineAuxJetMode s (fun b => envelopeTranslateModeGraph s x (z b)) j l =ᵐ[volume]
      envelopeTranslateModes x (affineAuxJetMode s z j) l := by
  rcases j with j | ⟨j,i⟩
  · exact graphDensity_envelopeTranslateModeGraph s x (z j) l
  · filter_upwards [graphDensity_envelopeTranslateModeGraph s x (z j) l] with k hk
    dsimp only [affineAuxJetMode]
    rw [hk]
    unfold envelopeTranslateModes
    ring

private theorem envelopeTranslated_affineSum_ae (x : ℝ × Space3) {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (H : ModeDensity) {f g : ι → ModeDensity}
    (h : ∀ i l, g i l =ᵐ[volume] envelopeTranslateModes x (f i) l) (l : ℤ) :
    (envelopeTranslateModes x H + ∑ i, fun l k => (c i : ℂ) * g i l k) l =ᵐ[volume]
      envelopeTranslateModes x (H + ∑ i, fun l k => (c i : ℂ) * f i l k) l := by
  have hall : ∀ᵐ k ∂volume, ∀ i, g i l k = envelopeTranslateModes x (f i) l k :=
    ae_all_iff.mpr fun i => h i l
  filter_upwards [hall] with k hk
  simp only [Pi.add_apply, Finset.sum_apply, envelopeTranslateModes]
  rw [mul_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [hk i]
  unfold envelopeTranslateModes
  ring

/-- Residual loads commute with translation of the carrier and graph. -/
theorem envelopeTranslate_periodicResidual {s : ℕ} {Q : ℝ} (c : Constants) (x : ℝ × Space3)
    (a : RateCoefficientIndex → TaylorWord ValueIndex → ℝ)
    (H : ValueIndex → ModeDensity) (W : RateIndex → ModeDensity) (z : AuxiliaryModeGraph Q) :
    let z' := fun j => envelopeTranslateModeGraph s x (z j)
    let H' := fun i => envelopeTranslateModes x (H i)
    let W' := fun i => envelopeTranslateModes x (W i)
    (fun b => envelopeTranslateModes x (periodicResidualValue c s a H W z b)) =
      periodicResidualValue c s a H' W' z' ∧
    (fun i b => envelopeTranslateModes x (periodicResidualFlux s a H W z i b)) =
      periodicResidualFlux s a H' W' z' := by
  intro z' H' W'
  have hV (i : ValueIndex) (m : ℤ) : affineCarrierValues s H' z' i m =ᵐ[volume]
      envelopeTranslateModes x (affineCarrierValues s H z i) m :=
    envelopeTranslated_affineSum_ae x (auxiliaryValueEntry i) (H i)
      (fun b n => envelopeTranslatedJetMode_ae s x z (.inl b) n) m
  have hR (i : RateIndex) (m : ℤ) : affineCarrierRates s W' z' i m =ᵐ[volume]
      envelopeTranslateModes x (affineCarrierRates s W z i) m :=
    envelopeTranslated_affineSum_ae x (auxiliaryRateEntry i) (W i)
      (fun b n => envelopeTranslatedJetMode_ae s x z (.inr b) n) m
  have hG : (fun b => envelopeTranslateModes x (periodicResidualValue c s a H W z b)) =
      periodicResidualValue c s a H' W' z' := by
    funext b
    unfold periodicResidualValue
    rw [envelopeTranslateModes_rateValue, rateValueModes_congr c a hV hR b]
  have hF : (fun i b => envelopeTranslateModes x (periodicResidualFlux s a H W z i b)) =
      periodicResidualFlux s a H' W' z' := by
    funext i b
    unfold periodicResidualFlux
    rw [envelopeTranslateModes_rateFlux, rateFluxModes_congr a hV hR (b,i)]
  exact ⟨hG, hF⟩

/-- Each spatial translate of the auxiliary graph solves the same fixed
point equation with the carrier's free profiles translated. -/
theorem envelopeTranslate_fixedPoint {s : ℕ} {Q : ℝ} (c : Constants) (x : ℝ × Space3)
    (a : RateCoefficientIndex → TaylorWord ValueIndex → ℝ)
    (H : ValueIndex → ModeDensity) (W : RateIndex → ModeDensity) (z : AuxiliaryModeGraph Q)
    (h : ∀ j l, graphDensity s (z j) l =ᵐ[volume] residualInverseModes c Q
      (periodicResidualValue c s a H W z) (periodicResidualFlux s a H W z) j l) :
    let z' := fun j => envelopeTranslateModeGraph s x (z j)
    let H' := fun i => envelopeTranslateModes x (H i)
    let W' := fun i => envelopeTranslateModes x (W i)
    ∀ j l, graphDensity s (z' j) l =ᵐ[volume] residualInverseModes c Q
      (periodicResidualValue c s a H' W' z') (periodicResidualFlux s a H' W' z') j l := by
  intro z' H' W' j l
  obtain ⟨hG, hF⟩ := envelopeTranslate_periodicResidual c x a H W z
  refine (graphDensity_envelopeTranslateModeGraph s x (z j) l).trans ?_
  filter_upwards [h j l] with k hk
  have he := congrFun (congrFun (envelopeTranslateModes_residualInverse Q x c
    (periodicResidualValue c s a H W z) (periodicResidualFlux s a H W z) j) l) k
  change (fun b => envelopeTranslateModes x (periodicResidualValue c s a H W z b)) =
    periodicResidualValue c s a H' W' z' at hG
  change (fun i b => envelopeTranslateModes x (periodicResidualFlux s a H W z i b)) =
    periodicResidualFlux s a H' W' z' at hF
  rw [hG, hF] at he
  refine Eq.trans ?_ he
  unfold envelopeTranslateModes
  rw [hk]

end QG.Scalar.Geometry.AuxiliaryPrice
