import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferHamiltonianReadout
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenConstraints
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferConstraintProjection

/-! The changed physical constraints and the old Hamiltonian gauge rates
on one common cubic reopening witness. -/

noncomputable section
open Filter Set QG.ScalarModel QG.Canonical QG.Geometry QG.Scalar.Geometry
open scoped Topology ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice

/-- Preserve the selected auxiliary family when extracting its constraints
and Hamiltonian gauge rates. -/
theorem carrierWholeSpace_reopenedOffer_actualConstraintsAndGaugeRates
    {c : Constants} {S ξ ρ t : ℝ} {v : CarrierData} {E G : ℝ → Development} {A : ℝ → Aux}
    (hG : CarrierWholeSpaceSlab c ρ E G) (ht : t+1 ∈ Ioo (-ρ) ρ) (hv : RestartInput S ξ v)
    (hAux : ∀ θ j, ContDiff ℝ 20 (auxiliarySlot (A θ) j))
    (hWeak : CarrierOfferWeakResidual c v (fun θ => carrierCanonicalDevelopment (G θ)) t A)
    (θ : ℝ) :
    let Z := carrierCanonicalDevelopment (G θ)
    (fieldsOfOfferDensity c (reopenedOfferValues c v Z t (A θ))
      (reopenedOfferRates c v Z t (A θ)) (fun x => Z.2 (t,x) + v.q sc 0 x)).AdmEquations c ⟨0,0⟩ ∧
    OfferGeneratorGaugeRatesEqual
      (offerGenerator c (fun x => offerDensityValues Z (t,x))
        (fun x => offerDensityRates c Z (t,x)) (fun x => Z.2 (t,x)))
      (offerGenerator c (reopenedOfferValues c v Z t (A θ))
        (reopenedOfferRates c v Z t (A θ)) (fun x => Z.2 (t,x) + v.q sc 0 x)) := by
  have h₀ := carrierWholeSpace_oldOfferDensity_regular hG ht θ
  have h₁ := reopenedOfferDensity_regular h₀ hv (hAux θ) (hWeak θ).1
  exact ⟨reopenedOffer_admEquations_of_weakResidual hWeak θ h₀ h₁
    (carrierWholeSpace_oldOffer_admEquations hG ht θ),
    offerGenerator_gaugeRatesEqual_of_weakResidual hWeak θ h₀ h₁⟩

/-- Every accepted phase retains the original Hamiltonian gauge rates
and satisfies the ADM constraints at the actual first-wait offer date. -/
theorem CarrierOfferRegularWeakReopened.actualConstraintsAndGaugeRates
    {c : Constants} {S Q κ ξ ρ t : ℝ} {v : CarrierData} {E G : ℝ → Development}
    (hG : CarrierWholeSpaceSlab c ρ E G) (ht : t+1 ∈ Ioo (-ρ) ρ) (hv : RestartInput S ξ v)
    (h : CarrierOfferRegularWeakReopened c S Q κ v (fun θ => carrierCanonicalDevelopment (G θ)) t) :
    ∃ A : ℝ → Aux, auxPrice Q 20 A (weakScale S^3 * S^κ) ∧
      (∀ θ j, ContDiff ℝ 20 (auxiliarySlot (A θ) j)) ∧
      CarrierOfferWeakResidual c v (fun θ => carrierCanonicalDevelopment (G θ)) t A ∧
      ∀ θ, let Z := carrierCanonicalDevelopment (G θ)
        (fieldsOfOfferDensity c (reopenedOfferValues c v Z t (A θ))
          (reopenedOfferRates c v Z t (A θ)) (fun x => Z.2 (t,x) + v.q sc 0 x)).AdmEquations c ⟨0,0⟩ ∧
        OfferGeneratorGaugeRatesEqual
          (offerGenerator c (fun x => offerDensityValues Z (t,x))
            (fun x => offerDensityRates c Z (t,x)) (fun x => Z.2 (t,x)))
          (offerGenerator c (reopenedOfferValues c v Z t (A θ))
            (reopenedOfferRates c v Z t (A θ)) (fun x => Z.2 (t,x) + v.q sc 0 x)) := by
  obtain ⟨A,hPrice,hAux,hWeak⟩ := h
  exact ⟨A,hPrice,hAux,hWeak,carrierWholeSpace_reopenedOffer_actualConstraintsAndGaugeRates
    hG ht hv hAux hWeak⟩

end QG.Scalar.Geometry.AuxiliaryPrice
