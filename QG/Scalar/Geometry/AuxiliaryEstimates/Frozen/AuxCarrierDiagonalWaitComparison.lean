import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierDiagonalSameOffer
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedFourierEntrance

/-! Compare the two canonical closed physical waits of the same carrier offer. -/

noncomputable section
open Filter Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

/-- On the whole closed first wait, the two developments selected at the
same stationary entrance have equal metric and scalar germs. -/
theorem carrierCanonical_wait_germs_of_same_selection {c : Constants} {B S Q : ℝ}
    {d : CarrierData} (W : CarrierStationaryWindow c B) {a a' : ℝ → Aux}
    {E E' F F' : ℝ → Development}
    (h₁ : selectedCarrierEntrance (S := S) (Q := Q) W d = some (a,E))
    (h₂ : selectedCarrierEntrance (S := S) (Q := Q) W d = some (a',E'))
    (hF : CarrierWholeSpaceSlab c 7 E F) (hF' : CarrierWholeSpaceSlab c 7 E' F')
    (θ : ℝ) (p : Four) (hp : p.1 ∈ Icc (-2) 5) :
    (carrierCanonicalDevelopment (F θ)).1 =ᶠ[𝓝 p] (carrierCanonicalDevelopment (F' θ)).1 ∧
    (carrierCanonicalDevelopment (F θ)).2 =ᶠ[𝓝 p] (carrierCanonicalDevelopment (F' θ)).2 :=
  carrierCanonical_germs_of_same_selection W h₁ h₂ (by norm_num) hF hF' θ p
    ⟨by linarith [hp.1], by linarith [hp.2]⟩

/-- The common auxiliary graph and old offer germs identify the new metric
and scalar germs, all the way through the second closed wait. -/
theorem carrierReopened_wait_germs_of_same_graph {c : Constants}
    {S Q α α' κ κ' t : ℝ} {J J' V W V' W' : ℝ≥0∞} {v : CarrierData}
    {Z Z' F F' : ℝ → Development}
    {A : CarrierOfferFourierReopening c S Q α κ J v Z t}
    {A' : CarrierOfferFourierReopening c S Q α' κ' J' v Z' t}
    (E : CarrierReopenedFourierEntrance c Q t (-1) v Z A.auxiliary V W)
    (E' : CarrierReopenedFourierEntrance c Q t (-1) v Z' A'.auxiliary V' W')
    (hOld : ∀ θ x, (Z θ).1 =ᶠ[𝓝 (t,x)] (Z' θ).1 ∧ (Z θ).2 =ᶠ[𝓝 (t,x)] (Z' θ).2)
    (hGraph : A.graph = A'.graph) (ht : t ∈ Icc (-2) 5)
    (hF : CarrierWholeSpaceSlab c 8 E.extension F)
    (hF' : CarrierWholeSpaceSlab c 8 E'.extension F')
    (θ : ℝ) (p : Four) (hp : p.1 ∈ Icc t 5) :
    (carrierReopenedAtDate t (F θ)).1 =ᶠ[𝓝 p] (carrierReopenedAtDate t (F' θ)).1 ∧
    (carrierReopenedAtDate t (F θ)).2 =ᶠ[𝓝 p] (carrierReopenedAtDate t (F' θ)).2 := by
  have hAux : A.auxiliary = A'.auxiliary :=
    congrArg (fun z : AuxiliaryModeGraph Q =>
      reconstructedAux Q (fun j => graphDensity 20 (z j))) hGraph
  apply carrierReopened_germs_of_same_offer hOld hAux E.jet E'.jet (by norm_num) hF hF' θ p
  change p.1 + -t ∈ Ioo (-8 : ℝ) 8 ∧ _ ∈ (univ : Set Space3)
  exact ⟨⟨by linarith [hp.1], by linarith [ht.1,hp.2]⟩,mem_univ _⟩

/-- The end charges built on two developments with common germs at the
same physical slice are the identical four-vector. -/
theorem endCharge_eq_of_development_germs {c : Constants} {F G : Development} {t : ℝ} {p q : Four}
    (hGerm : ∀ x, F.1 =ᶠ[𝓝 (t,x)] G.1 ∧ F.2 =ᶠ[𝓝 (t,x)] G.2)
    (hp : Lab.EndCharge c F t p) (hq : Lab.EndCharge c G t q) : p = q :=
  (endCharge_of_development_germs hGerm hp).unique hq

end QG.Scalar.Geometry.AuxiliaryPrice
