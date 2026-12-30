import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierSelectedAffineUncut
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierAffineADM
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierAffinePhysicalMatch

/-! The full physical first wait has one global order-20 Fourier pair
at each offer date. The pair is selected on the affine global solution
before transfer to any glued solution with the same constrained entrance. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxRecDepth 6500 in
set_option maxHeartbeats 9000000 in
theorem exists_eventually_carrierWholeSpace_offer_of_stationaryWindow (c : Constants)
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {B ρ T η : ℝ}
    (hB : 0 ≤ B) (W : CarrierStationaryWindow c B) (hρ : 0 < ρ) (hρT : ρ < T) (hη : 0 < η) (hη₁ : η < 1) :
    ∃ A : ℝ, ∃ K : ℝ≥0∞, 0 ≤ A ∧ K < ∞ ∧ ∀ᶠ S : ℝ in atTop,
      ∀ Q : ℝ, S ≤ Q → Q ≤ S * Real.log S ^ (1/20 : ℝ) →
      ∀ d : CarrierData, CarrierInput S Q B d →
      ∃ (a₀ : ℝ → Aux) (E : CarrierEntranceSlice c Q d a₀) (F : ℝ → Development),
        auxPrice Q 45 a₀ (A*weakScale S^2) ∧ CarrierEntranceGraph Q S A a₀ ∧
        selectedCarrierEntrance (S := S) (Q := Q) W d = some (a₀,E.development) ∧
        CarrierWholeSpaceSlab c ρ E.development F ∧
        ∀ (G : ℝ → Development), CarrierWholeSpaceSlab c ρ E.development G →
          ∀ t, t+1 ∈ Ioo (-ρ) ρ →
            CarrierDevelopedOfferSources c Q S η K (fun θ => carrierCanonicalDevelopment (G θ)) t univ := by
  obtain ⟨A,D,hA,hD,hUncut⟩ := exists_eventually_carrierAffineUncut_of_stationaryWindow c P M hB W hρ hρT hη
  obtain ⟨K,hK,hOffers⟩ := exists_eventually_carrierDevelopedOfferSources c hD hη.le hη₁
  have hADM := eventually_carrierAffine_adm_of_ordinary_fortyFour hD hη.le hη₁
  refine ⟨A,K,hA,hK,?_⟩
  filter_upwards [hUncut,hADM,hOffers] with S hUncut hADM hOffers
  intro Q hSQ hQmax d hd
  obtain ⟨a₀,E,a,v₀,V,G,U,u,hAux,hGraph,hTrace,hSelect,hPrice,hCompare,hOrd⟩ := hUncut Q hSQ hQmax d hd
  have hA0 j := (modeSourceNorm_order_mono (by decide : 0 ≤ 44) 1 _).trans (hPrice.valuePrice j)
  have hA20 j := (modeSourceNorm_order_mono (by decide : 20 ≤ 44) 1 _).trans (hPrice.valuePrice j)
  have hADM := hADM U hPrice.valueSymm hA0 hOrd
  have hPhysical := hCompare.wholeSpace_of_entrance E hρ hPrice.valueReality hPrice.gradient
    hPrice.valueRep hPrice.rateRep hTrace hADM
  refine ⟨a₀,E,U.development,hAux,hGraph,hSelect,hPhysical,?_⟩
  intro F hF t ht
  have hGlobal := hOffers hCompare hPrice.gradient hPrice.valueReality hA20 hOrd hADM t ht
  exact hGlobal.of_elapsed_germs fun θ x _ => hPhysical.germs_of_common_entrance hρ hF θ (t+1,x)
    ⟨ht,mem_univ _⟩

end QG.Scalar.Geometry.AuxiliaryPrice
