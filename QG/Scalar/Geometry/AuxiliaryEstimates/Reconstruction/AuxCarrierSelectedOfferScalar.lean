import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedFourierInputs
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierSelectedGlobalOffer

/-! Keep the original scalar configuration when the common affine offer is
transferred to a first flight with the selected stationary entrance. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

/-- The scalar value source uses the same affine field and observes the same
quadratic value scale as the developed ADM coefficients. -/
def CarrierDevelopedOfferScalar (Q S η : ℝ) (J : ℝ≥0∞) (Z : ℝ → Development) (t : ℝ) : Prop :=
  ∃ f : ModeDensity, (∀ l, Measurable (f l)) ∧
    modeSourceNorm 20 1 f ≤ J * ENNReal.ofReal (S^η * weakScale S^2) ∧
    ∀ θ x, evalMode Q f θ x = ((Z θ).2 (t,x) : ℂ)

set_option maxRecDepth 6500 in
set_option maxHeartbeats 9000000 in
/-- Combine the developed ADM pair and scalar value on one common selected
affine solution, then transfer all three readouts to the same physical first flight. -/
theorem exists_eventually_carrierWholeSpace_offerWithScalar_of_stationaryWindow (c : Constants)
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {B ρ T η : ℝ}
    (hB : 0 ≤ B) (W : CarrierStationaryWindow c B) (hρ : 0 < ρ) (hρT : ρ < T)
    (hη : 0 < η) (hη₁ : η < 1) :
    ∃ A : ℝ, ∃ K J : ℝ≥0∞, 0 ≤ A ∧ K < ∞ ∧ J < ∞ ∧ ∀ᶠ S : ℝ in atTop,
      ∀ Q : ℝ, S ≤ Q → Q ≤ S * Real.log S ^ (1/20 : ℝ) →
      ∀ d : CarrierData, CarrierInput S Q B d →
      ∃ (a₀ : ℝ → Aux) (E : CarrierEntranceSlice c Q d a₀) (F : ℝ → Development),
        auxPrice Q 45 a₀ (A*weakScale S^2) ∧ CarrierEntranceGraph Q S A a₀ ∧
        selectedCarrierEntrance (S := S) (Q := Q) W d = some (a₀,E.development) ∧
        CarrierWholeSpaceSlab c ρ E.development F ∧
        ∀ (G : ℝ → Development), CarrierWholeSpaceSlab c ρ E.development G →
          ∀ t, t+1 ∈ Ioo (-ρ) ρ →
            let Z := fun θ => carrierCanonicalDevelopment (G θ)
            CarrierDevelopedOfferSources c Q S η K Z t univ ∧ CarrierDevelopedOfferScalar Q S η J Z t := by
  obtain ⟨A,D,hA,hD,hUncut⟩ := exists_eventually_carrierAffineUncut_of_stationaryWindow c P M hB W hρ hρT hη
  obtain ⟨K,hK,hOffers⟩ := exists_eventually_carrierDevelopedOfferSources c hD hη.le hη₁
  obtain ⟨L,hL,hLoss⟩ := exists_developedSource_cylinderL2_constant
  let J := ENNReal.ofReal D + L
  have hJ : J < ∞ := ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,hL⟩
  have hADM := eventually_carrierAffine_adm_of_ordinary_fortyFour hD hη.le hη₁
  refine ⟨A,K,J,hA,hK,hJ,?_⟩
  filter_upwards [hUncut,hADM,hOffers,eventually_ge_atTop (1 : ℝ)] with S hUncut hADM hOffers hS
  intro Q hSQ hQmax d hd
  obtain ⟨a₀,E,a,v₀,V,G,U,u,hAux,hGraph,hTrace,hSelect,hPrice,hCompare,hOrd⟩ := hUncut Q hSQ hQmax d hd
  have hA0 j := (modeSourceNorm_order_mono (by decide : 0 ≤ 44) 1 _).trans (hPrice.valuePrice j)
  have hA20 j := (modeSourceNorm_order_mono (by decide : 20 ≤ 44) 1 _).trans (hPrice.valuePrice j)
  have hADM := hADM U hPrice.valueSymm hA0 hOrd
  have hPhysical := hCompare.wholeSpace_of_entrance E hρ hPrice.valueReality hPrice.gradient
    hPrice.valueRep hPrice.rateRep hTrace hADM
  refine ⟨a₀,E,U.development,hAux,hGraph,hSelect,hPhysical,?_⟩
  intro F hF t ht
  have hGerm (θ x) := hPhysical.germs_of_common_entrance hρ hF θ (t+1,x) ⟨ht,mem_univ _⟩
  have hGlobal := hOffers hCompare hPrice.gradient hPrice.valueReality hA20 hOrd hADM t ht
  refine ⟨hGlobal.of_elapsed_germs (fun θ x _ => hGerm θ x),?_⟩
  have ht' := Ioo_subset_Icc_self ht
  obtain ⟨f,hf,hfn,hfr⟩ := carrierUncut_offerScalarMode U ht' (fun s _ hf => hLoss s hf)
    (hPrice.valueReality (.inr ())) (hA20 (.inr ())) (hOrd.increment _ ht' (.inr ()))
  refine ⟨f,hf,hfn.trans ?_,fun θ x => ?_⟩
  · unfold J
    rw [add_mul]
    apply add_le_add_left
    rw [← ENNReal.ofReal_mul hD]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (sq_nonneg (weakScale S)) (Real.one_le_rpow hS hη.le)) hD)
  · exact (hfr θ x).trans (congrArg Complex.ofReal (hGerm θ x).2.eq_of_nhds)

end QG.Scalar.Geometry.AuxiliaryPrice
