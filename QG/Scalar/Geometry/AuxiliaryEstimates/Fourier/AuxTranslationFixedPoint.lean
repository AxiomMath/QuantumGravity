import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxTranslationResidual
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxPeriodicSolve

/-! The translated graph solves the original Fourier equation with
translated input data, including the almost-everywhere representatives. -/

noncomputable section
open Filter MeasureTheory
open scoped Convolution InnerProductSpace

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical QG.Geometry

private theorem normalizedModeProduct_congr {f f' g g' : ModeDensity}
    (hf : ∀ l, f l =ᵐ[volume] f' l) (hg : ∀ l, g l =ᵐ[volume] g' l) :
    normalizedModeProduct f g = normalizedModeProduct f' g' := by
  funext l k
  unfold normalizedModeProduct modeProduct
  congr 1
  apply tsum_congr
  intro m
  exact congrFun (convolution_congr (ContinuousLinearMap.mul ℝ ℂ) (hf m) (hg (l-m))) k

private theorem modeMonomial_congr_ae {n : ℕ} {f g : Fin (n + 1) → ModeDensity}
    (h : ∀ i l, f i l =ᵐ[volume] g i l) (l : ℤ) :
    modeMonomial n f l =ᵐ[volume] modeMonomial n g l := by
  induction n generalizing l with
  | zero => exact h 0 l
  | succ n ih =>
    have he := normalizedModeProduct_congr (h 0) (fun m => ih (fun i => h i.succ) m)
    exact Eventually.of_forall fun k => congrFun (congrFun he l) k

private theorem modeTaylorSeries_congr_ae {ι : Type*} [Fintype ι]
    (a : TaylorWord ι → ℝ) {f g : ι → ModeDensity}
    (h : ∀ i l, f i l =ᵐ[volume] g i l) (l : ℤ) :
    modeTaylorSeries a f l =ᵐ[volume] modeTaylorSeries a g l := by
  have hm (w : TaylorWord ι) : modeTaylorTerm a f w l =ᵐ[volume] modeTaylorTerm a g w l := by
    filter_upwards [modeMonomial_congr_ae (fun i => h (w.2 i)) l] with k hk
    simp only [modeTaylorTerm, hk]
  filter_upwards [ae_all_iff.mpr hm] with k hk
  exact tsum_congr hk

private theorem rateValueModes_congr (c : Constants) (a : RateCoefficientIndex → TaylorWord ValueIndex → ℝ)
    {H H' : ValueIndex → ModeDensity} {W W' : RateIndex → ModeDensity}
    (hH : ∀ i l, H i l =ᵐ[volume] H' i l) (hW : ∀ i l, W i l =ᵐ[volume] W' i l) (j : AuxiliarySlot) :
    rateValueModes c a H W j = rateValueModes c a H' W' j := by
  unfold rateValueModes
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  dsimp only
  rw [normalizedModeProduct_congr (hW i) (hW k),
    normalizedModeProduct_congr (modeTaylorSeries_congr_ae _ hH) (fun _ => EventuallyEq.rfl)]

private theorem rateFluxModes_congr (a : RateCoefficientIndex → TaylorWord ValueIndex → ℝ)
    {H H' : ValueIndex → ModeDensity} {W W' : RateIndex → ModeDensity}
    (hH : ∀ i l, H i l =ᵐ[volume] H' i l) (hW : ∀ i l, W i l =ᵐ[volume] W' i l)
    (j : AuxiliarySlot × Axis) : rateFluxModes a H W j = rateFluxModes a H' W' j := by
  unfold rateFluxModes
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  apply normalizedModeProduct_congr (modeTaylorSeries_congr_ae _ hH)
  intro l
  filter_upwards [hW i l, hW k l] with ξ hi hk
  rw [hi, hk]

private theorem translatedJetMode_ae (s : ℕ) {Q : ℝ} (x : Space3) (z : AuxiliaryModeGraph Q)
    (j : AuxiliaryJet) (l : ℤ) :
    affineAuxJetMode s (fun b => physicalTranslateModeGraph s x (z b)) j l =ᵐ[volume]
      physicalTranslateModes Q x (affineAuxJetMode s z j) l := by
  rcases j with j | ⟨j,i⟩
  · exact graphDensity_physicalTranslateModeGraph s x (z j) l
  · filter_upwards [graphDensity_physicalTranslateModeGraph s x (z j) l] with k hk
    dsimp only [affineAuxJetMode]
    rw [hk]
    unfold physicalTranslateModes
    ring

private theorem translated_affineSum_ae (Q : ℝ) (x : Space3) {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (H : ModeDensity) {f g : ι → ModeDensity}
    (h : ∀ i l, g i l =ᵐ[volume] physicalTranslateModes Q x (f i) l) (l : ℤ) :
    (physicalTranslateModes Q x H + ∑ i, fun l k => (c i : ℂ) * g i l k) l =ᵐ[volume]
      physicalTranslateModes Q x (H + ∑ i, fun l k => (c i : ℂ) * f i l k) l := by
  have hall : ∀ᵐ k ∂volume, ∀ i, g i l k = physicalTranslateModes Q x (f i) l k :=
    ae_all_iff.mpr fun i => h i l
  filter_upwards [hall] with k hk
  simp only [Pi.add_apply, Finset.sum_apply, physicalTranslateModes]
  rw [mul_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [hk i]
  unfold physicalTranslateModes
  ring

/-- Residual loads commute with translation of the carrier and graph. -/
theorem physicalTranslate_periodicResidual {s : ℕ} {Q : ℝ} (c : Constants) (x : Space3)
    (a : RateCoefficientIndex → TaylorWord ValueIndex → ℝ)
    (H : ValueIndex → ModeDensity) (W : RateIndex → ModeDensity) (z : AuxiliaryModeGraph Q) :
    let z' := fun j => physicalTranslateModeGraph s x (z j)
    let H' := fun i => physicalTranslateModes Q x (H i)
    let W' := fun i => physicalTranslateModes Q x (W i)
    (fun b => physicalTranslateModes Q x (periodicResidualValue c s a H W z b)) =
      periodicResidualValue c s a H' W' z' ∧
    (fun i b => physicalTranslateModes Q x (periodicResidualFlux s a H W z i b)) =
      periodicResidualFlux s a H' W' z' := by
  intro z' H' W'
  have hV (i : ValueIndex) (m : ℤ) : affineCarrierValues s H' z' i m =ᵐ[volume]
      physicalTranslateModes Q x (affineCarrierValues s H z i) m :=
    translated_affineSum_ae Q x (auxiliaryValueEntry i) (H i)
      (fun b n => translatedJetMode_ae s x z (.inl b) n) m
  have hR (i : RateIndex) (m : ℤ) : affineCarrierRates s W' z' i m =ᵐ[volume]
      physicalTranslateModes Q x (affineCarrierRates s W z i) m :=
    translated_affineSum_ae Q x (auxiliaryRateEntry i) (W i)
      (fun b n => translatedJetMode_ae s x z (.inr b) n) m
  have hG : (fun b => physicalTranslateModes Q x (periodicResidualValue c s a H W z b)) =
      periodicResidualValue c s a H' W' z' := by
    funext b
    unfold periodicResidualValue
    rw [physicalTranslateModes_rateValue, rateValueModes_congr c a hV hR b]
  have hF : (fun i b => physicalTranslateModes Q x (periodicResidualFlux s a H W z i b)) =
      periodicResidualFlux s a H' W' z' := by
    funext i b
    unfold periodicResidualFlux
    rw [physicalTranslateModes_rateFlux, rateFluxModes_congr a hV hR (b,i)]
  exact ⟨hG, hF⟩

/-- Each spatial translate of the auxiliary graph solves the same fixed
point equation with the carrier's free profiles translated. -/
theorem physicalTranslate_fixedPoint {s : ℕ} {Q : ℝ} (c : Constants) (x : Space3)
    (a : RateCoefficientIndex → TaylorWord ValueIndex → ℝ)
    (H : ValueIndex → ModeDensity) (W : RateIndex → ModeDensity) (z : AuxiliaryModeGraph Q)
    (h : ∀ j l, graphDensity s (z j) l =ᵐ[volume] residualInverseModes c Q
      (periodicResidualValue c s a H W z) (periodicResidualFlux s a H W z) j l) :
    let z' := fun j => physicalTranslateModeGraph s x (z j)
    let H' := fun i => physicalTranslateModes Q x (H i)
    let W' := fun i => physicalTranslateModes Q x (W i)
    ∀ j l, graphDensity s (z' j) l =ᵐ[volume] residualInverseModes c Q
      (periodicResidualValue c s a H' W' z') (periodicResidualFlux s a H' W' z') j l := by
  intro z' H' W' j l
  obtain ⟨hG, hF⟩ := physicalTranslate_periodicResidual c x a H W z
  refine (graphDensity_physicalTranslateModeGraph s x (z j) l).trans ?_
  filter_upwards [h j l] with k hk
  have he := congrFun (congrFun (physicalTranslateModes_residualInverse Q x c
    (periodicResidualValue c s a H W z) (periodicResidualFlux s a H W z) j) l) k
  change (fun b => physicalTranslateModes Q x (periodicResidualValue c s a H W z b)) =
    periodicResidualValue c s a H' W' z' at hG
  change (fun i b => physicalTranslateModes Q x (periodicResidualFlux s a H W z i b)) =
    periodicResidualFlux s a H' W' z' at hF
  rw [hG, hF] at he
  refine Eq.trans ?_ he
  unfold physicalTranslateModes
  rw [hk]

end QG.Scalar.Geometry.AuxiliaryPrice
