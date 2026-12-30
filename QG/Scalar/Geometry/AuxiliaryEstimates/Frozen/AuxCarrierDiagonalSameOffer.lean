import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierDiagonalOfferUniqueness
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierAffinePhysicalMatch
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedDates
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierPhysicalEstimates

/-! The canonical witnesses agree throughout both waits of the same offer. -/

noncomputable section
open Filter Set QG.ScalarModel QG.Canonical
open scoped Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

/-- The selected entrance key fixes the old harmonic flight on the signed
comparison slab, including its physical-date germs. -/
theorem carrierCanonical_germs_of_same_selection {c : Constants} {B S Q ρ : ℝ}
    {d : CarrierData} (W : CarrierStationaryWindow c B) {a a' : ℝ → Aux}
    {E E' F F' : ℝ → Development}
    (h₁ : selectedCarrierEntrance (S := S) (Q := Q) W d = some (a,E))
    (h₂ : selectedCarrierEntrance (S := S) (Q := Q) W d = some (a',E'))
    (hρ : 0 < ρ) (hF : CarrierWholeSpaceSlab c ρ E F) (hF' : CarrierWholeSpaceSlab c ρ E' F')
    (θ : ℝ) (p : Four) (hp : p.1+1 ∈ Ioo (-ρ) ρ) :
    (carrierCanonicalDevelopment (F θ)).1 =ᶠ[𝓝 p] (carrierCanonicalDevelopment (F' θ)).1 ∧
    (carrierCanonicalDevelopment (F θ)).2 =ᶠ[𝓝 p] (carrierCanonicalDevelopment (F' θ)).2 := by
  have hE : E = E' := congrArg Prod.snd (Option.some.inj (h₁.symm.trans h₂))
  subst E'
  have hg := hF.germs_of_common_entrance hρ hF' θ (p.1+1,p.2) ⟨hp,mem_univ _⟩
  have hMove : Tendsto (fun z : Four => (z.1+1,z.2)) (𝓝 p) (𝓝 (p.1+1,p.2)) :=
    ((continuous_fst.add continuous_const).prodMk continuous_snd).continuousAt
  exact ⟨hg.1.comp_tendsto hMove,hg.2.comp_tendsto hMove⟩

/-- The same old germs and the same auxiliary correction determine the same
complete changed harmonic jet. Signed cone uniqueness compares the two
reopened developments using that jet. -/
theorem carrierReopened_germs_of_same_offer {c : Constants} {v : CarrierData} {t ρ : ℝ}
    {Z Z' E E' F F' : ℝ → Development} {a a' : ℝ → Aux}
    (hOld : ∀ θ x, (Z θ).1 =ᶠ[𝓝 (t,x)] (Z' θ).1 ∧ (Z θ).2 =ᶠ[𝓝 (t,x)] (Z' θ).2)
    (ha : a = a')
    (hE : ∀ θ, HasReopenedOfferJet c v (Z θ) t (a θ) (-1) (E θ))
    (hE' : ∀ θ, HasReopenedOfferJet c v (Z' θ) t (a' θ) (-1) (E' θ))
    (hρ : 0 < ρ) (hF : CarrierWholeSpaceSlab c ρ E F) (hF' : CarrierWholeSpaceSlab c ρ E' F')
    (θ : ℝ) (p : Four) (hp : (p+(-t,0)) ∈ carrierSignedSlab ρ) :
    (carrierReopenedAtDate t (F θ)).1 =ᶠ[𝓝 p] (carrierReopenedAtDate t (F' θ)).1 ∧
    (carrierReopenedAtDate t (F θ)).2 =ᶠ[𝓝 p] (carrierReopenedAtDate t (F' θ)).2 := by
  subst a'
  have hData θ x := offerDensity_of_germs (c := c) (hOld θ x).1 (hOld θ x).2
  have hV θ : reopenedOfferValues c v (Z θ) t (a θ) = reopenedOfferValues c v (Z' θ) t (a θ) := by
    funext x
    unfold reopenedOfferValues
    rw [(hData θ x).1]
  have hW θ : reopenedOfferRates c v (Z θ) t (a θ) = reopenedOfferRates c v (Z' θ) t (a θ) := by
    funext x
    unfold reopenedOfferRates
    rw [(hData θ x).2]
  have hΦ θ : reopenedOfferScalar v (Z θ) t = reopenedOfferScalar v (Z' θ) t := by
    funext x
    unfold reopenedOfferScalar
    rw [(hOld θ x).2.eq_of_nhds]
  have hJet θ x : CarrierCauchyJetEq (E' θ) (E θ) (-1,x) (-1,x) := by
    have hE₁ := hE θ
    unfold HasReopenedOfferJet at hE₁
    rw [hV θ,hW θ,hΦ θ] at hE₁
    exact (hE' θ).jetEq hE₁ x
  have hF'' : CarrierWholeSpaceSlab c ρ E F' :=
    ⟨hF'.metric_three,hF'.scalar_three,hF'.reduced,hF'.adm,hF'.harmonic,hF'.equation,
      fun φ x => (hF'.entrance φ x).trans (hJet φ x)⟩
  have hg := hF.germs_of_common_entrance hρ hF'' θ (p+(-t,0)) hp
  have hMove : Tendsto (fun q : Four => q+(-t,0)) (𝓝 p) (𝓝 (p+(-t,0))) :=
    (continuous_id.add continuous_const).continuousAt
  exact ⟨hg.1.comp_tendsto hMove,hg.2.comp_tendsto hMove⟩

/-- Transfer the margin from the stricter metric while retaining the
reference slab's fixed stress and metric-rate prices. -/
theorem globalSlab_margin_of_metric_eq {c : Constants} {F G : Development} {I : Set ℝ}
    {S B C ε ε' : ℝ} (hF : Lab.GlobalSlab c F I S B ε) (hG : Lab.GlobalSlab c G I S C ε')
    (hEq : ∀ p : Four, p.1 ∈ I → F.1 p = G.1 p) :
    Lab.GlobalSlab c F I S B ε' := by
  intro p hp
  obtain ⟨hF₁,hF₂,hF₃,hF₄,_,_,hF₅,_⟩ := hF p hp
  obtain ⟨_,_,_,_,hG₁,hG₂,hG₃,hG₄⟩ := hG p hp
  refine ⟨hF₁,hF₂,hF₃,hF₄,?_,?_,fun i j => ⟨?_,(hF₅ i j).2⟩,?_⟩
  · simpa only [hEq p hp] using hG₁
  · simpa only [hEq p hp] using hG₂
  · simpa only [hEq p hp] using (hG₃ i j).1
  · simpa only [hEq p hp] using hG₄

/-- The ADM four-vector on the slice is a function of the common germ. -/
theorem endCharge_of_development_germs {c : Constants} {F G : Development} {t : ℝ} {q : Four}
    (hGerm : ∀ x, F.1 =ᶠ[𝓝 (t,x)] G.1 ∧ F.2 =ᶠ[𝓝 (t,x)] G.2)
    (hCharge : Lab.EndCharge c F t q) : Lab.EndCharge c G t q := by
  have hMetric : Lab.sliceMetric F t = Lab.sliceMetric G t :=
    funext fun x => congrArg spatialBlock (hGerm x).1.eq_of_nhds
  have hMomentum : Lab.sliceMomentum c F t = Lab.sliceMomentum c G t :=
    funext fun x => congrArg DensityRates.momentum
      (offerDensity_of_germs (c := c) (hGerm x).1 (hGerm x).2).2
  simpa only [Lab.EndCharge,hMetric,hMomentum] using hCharge

end QG.Scalar.Geometry.AuxiliaryPrice
