import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferEndCharge
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedFourierReceiver
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferEndJet

/-! The restarted charge is evaluated on the actual harmonic Cauchy entrance. -/

noncomputable section
open Filter Set QG.ScalarModel QG.Canonical QG.Geometry
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open ProperChange

/-- At the restart date, the literal constrained harmonic entrance
has an ADM four-vector with the developed-price bound. The returned
four-vector is independent of the choice of time label for the same jet. -/
theorem eventually_carrierReopenedFourierEntrance_endCharge (c : Constants)
    {J : ℝ≥0∞} (hJ : J < ∞)
    {η ξ α κ δ B : ℝ} (hη : η ≤ α) (hξ : ξ ≤ α) (hα : 0 ≤ α)
    (hα' : α < 1/6) (hκ : κ < 1/2) (hgap : 3 * α ≤ δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ S : ℝ in atTop,
      ∀ Q (v : CarrierData) (Z : ℝ → Development) t, RestartInput S ξ v →
      ∀ R : CarrierOfferFourierReopening c S Q η κ J v Z t,
      ∀ {τ : ℝ} {V W : ℝ≥0∞}
        (E : CarrierReopenedFourierEntrance c Q t τ v Z R.auxiliary V W) θ,
        let Z₀ := Z θ
        let H₀ := fun x => offerDensityValues Z₀ (t,x)
        let D₀ := fun x => offerDensityRates c Z₀ (t,x)
        let φ₀ := fun x => Z₀.2 (t,x)
        let H₁ := reopenedOfferValues c v Z₀ t (R.auxiliary θ)
        let D₁ := reopenedOfferRates c v Z₀ t (R.auxiliary θ)
        let φ₁ := reopenedOfferScalar v Z₀ t
        RegularOfferDensity c H₀ D₀ φ₀ →
        RegularOfferDensity c H₁ D₁ φ₁ →
        (fieldsOfOfferDensity c H₀ D₀ φ₀).AdmEquations c slicePotentials →
        (fieldsOfOfferDensity c H₁ D₁ φ₁).AdmEquations c slicePotentials →
        ∀ {I : Set ℝ} {p : QG.ScalarModel.Four}, t ∈ I → Lab.Flight c Z₀ I p →
          ‖p‖ ≤ B * weakScale S ^ 2 →
          ∃ q, Lab.EndCharge c (E.extension θ) τ q ∧ ‖q‖ ≤ (B + K) * weakScale S ^ 2 ∧
            |q.1 - p.1| ≤ K * weakScale S ^ 3 * S ^ δ ∧
            ‖q - p‖ ≤ K * weakScale S ^ 3 * S ^ (3 * α : ℝ) := by
  obtain ⟨K,hK,hCharge⟩ :=
    eventually_carrierOffer_fourierEndCharge c (B := B) hJ hη hξ hα hα' hκ hgap
  refine ⟨K,hK,hCharge.mono fun S hCharge => ?_⟩
  intro Q v Z t hv R τ V W E θ Z₀ H₀ D₀ φ₀ H₁ D₁ φ₁ hReg₀ hReg₁ hC₀ hC₁ I p ht hFlight hB
  have hData : sliceData c (E.extension θ) τ =
      ((fun x => (H₁ x).metric), (fun x => (D₁ x).momentum), φ₁, fun x => (D₁ x).scalarMomentum) :=
    Prod.ext (funext fun x => congrArg DensityValues.metric (E.adm_read θ x).1) <|
      Prod.ext (funext fun x => congrArg DensityRates.momentum (E.adm_read θ x).2) <|
        Prod.ext (funext (E.jet θ).scalar)
          (funext fun x => congrArg DensityRates.scalarMomentum (E.adm_read θ x).2)
  obtain ⟨Rback,B₀,_,hB₀,hBack⟩ :=
    exists_reopenedOffer_annularBackground hFlight ht hv hReg₀
  exact hCharge Q v Z t hv R θ (E.extension θ) τ hReg₀ hReg₁ hC₀ hC₁ hData
    (fun i j => hFlight.endMetric t ht i.succ j.succ) ⟨Rback,B₀,hB₀,hBack⟩ p (hFlight.conserved t ht) hB

/-- Every regular development starting from the prescribed reopened
first jet carries the same ADM charge on that slice. -/
theorem CarrierReopenedFourierEntrance.endCharge_of_matchingJet
    {c : Constants} {Q t τ T θ : ℝ} {v : CarrierData}
    {Z : ℝ → Development} {a : ℝ → Aux} {B W : ℝ≥0∞} {F : Development}
    (E : CarrierReopenedFourierEntrance c Q t τ v Z a B W)
    (hReg : RegularOfferDensity c (reopenedOfferValues c v (Z θ) t (a θ))
      (reopenedOfferRates c v (Z θ) t (a θ)) (reopenedOfferScalar v (Z θ) t))
    (hDiff : ∀ x i j, ContDiffAt ℝ 1 (fun p => F.1 p i j) (T,x))
    (hMatch : ∀ x, CarrierCauchyJetEq F (E.extension θ) (T,x) (τ,x))
    {p : QG.ScalarModel.Four} (hCharge : Lab.EndCharge c (E.extension θ) τ p) :
    Lab.EndCharge c F T p := by
  have hRead (x : Space3) := E.adm_read_of_matchingJet hReg hDiff hMatch x
  have hMetric : Lab.sliceMetric F T = Lab.sliceMetric (E.extension θ) τ :=
    funext fun x => congrArg DensityValues.metric ((hRead x).1.trans (E.adm_read θ x).1.symm)
  have hMomentum : Lab.sliceMomentum c F T = Lab.sliceMomentum c (E.extension θ) τ :=
    funext fun x => congrArg DensityRates.momentum ((hRead x).2.trans (E.adm_read θ x).2.symm)
  simpa only [Lab.EndCharge, hMetric, hMomentum] using hCharge

end QG.Scalar.Geometry.AuxiliaryPrice
