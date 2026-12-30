import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedMeanOldChart
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierPhysicalDates

/-! The installed old flight supplies the harmonic Cauchy chart on its offer. -/

noncomputable section
open Filter Set Matrix QG.ScalarModel QG.Canonical QG.Geometry QG.Scalar.Geometry
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private waveGauge_physicalDates from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierPhysicalDates

set_option maxRecDepth 6000
set_option maxHeartbeats 7500000

/-- The regular old offer, positive ADM margin and local harmonic gauge
identify the old reduced rates with its inverse density chart. -/
theorem CarrierWholeSpaceSlab.canonical_oldOffer_hasDensityCauchyJet
    {c : Constants} {ρ t : ℝ} {E F : ℝ → Development}
    (H : CarrierWholeSpaceSlab c ρ E F) (ht : t+1 ∈ Ioo (-ρ) ρ) (θ : ℝ) :
    let Z := carrierCanonicalDevelopment (F θ)
    HasDensityCauchyJet c (fun x => offerDensityValues Z (t,x))
      (fun x => offerDensityRates c Z (t,x)) (fun x => Z.2 (t,x)) t Z := by
  let r : ScalarModel.Four → ScalarModel.Four := fun p => (p.1+1,p.2)
  let I := r ⁻¹' carrierSignedSlab ρ
  intro Z
  have hr : ContDiff ℝ 3 r := (contDiff_fst.add contDiff_const).prodMk contDiff_snd
  have hI : IsOpen I := (isOpen_carrierSignedSlab ρ).preimage hr.continuous
  have hx (x : Space3) : (t,x) ∈ I := ⟨ht,mem_univ _⟩
  have hADM (p : ScalarModel.Four) (hp : p ∈ I) : CarrierADMPrice (Z.1 p) := H.adm θ (r p) hp
  apply oldOffer_hasDensityCauchyJet c Z t (carrierWholeSpace_oldOfferDensity_regular H ht θ)
  · intro x i j
    have h := (H.metric_three θ i j).comp hr.contDiffOn (mapsTo_preimage r (carrierSignedSlab ρ))
    exact (h.contDiffAt (hI.mem_nhds (hx x))).differentiableAt (by decide)
  · intro x
    filter_upwards [hI.mem_nhds (hx x)] with p hp
    obtain ⟨hPos,_,hAssemble,_,_⟩ := hADM p hp
    exact hAssemble.symm ▸ ADM.assemble_symm _ _ _ (Matrix.isHermitian_iff_isSymm.mp hPos.1)
  · intro x
    have he (p : ScalarModel.Four) : p + (1,0) = (p.1+1,p.2) := by
      rcases p with ⟨p,y⟩
      change (p+1,y+0) = (p+1,y)
      rw [add_zero]
    have hD : Z = carrierAtPhysicalDates (F θ) := by
      apply Prod.ext <;> funext p <;>
        simp only [Z,carrierCanonicalDevelopment,carrierAtPhysicalDates,he]
    rw [hD,waveGauge_physicalDates,he]
    exact H.harmonic θ (t+1,x) ⟨ht,mem_univ _⟩
  · intro x
    let g := Z.1 (t,x)
    obtain ⟨hPos,hN,hAssemble,_,_⟩ := hADM (t,x) (hx x)
    have he : lapseOf g = ADM.blockLapse g :=
      (congrArg lapseOf hAssemble).trans (QG.Canonical.Energy.lapseOf_assemble _ _ _ hPos hN)
    exact ⟨hPos,he.symm ▸ hN,he.symm ▸ hAssemble⟩

end QG.Scalar.Geometry.AuxiliaryPrice
