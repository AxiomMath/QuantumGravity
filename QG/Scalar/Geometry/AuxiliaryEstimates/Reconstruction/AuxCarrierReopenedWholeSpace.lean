import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedEinsteinCone
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierSmoothSlab

/-! Glue the restarted comparisons on their physical signed cones. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

/-- The localized reduced limits with the prescribed changed jet glue to
one harmonic Einstein–scalar development at all phases. The relative
comparison time is zero at the new entrance. The auxiliary extension
stores that same jet with the label `-1` used by the gluing interface. -/
theorem CarrierReopenedFourierEntrance.wholeSpace_of_local_comparisons
    {c : Constants} {P : ReducedTaylorData c} {M : ReducedMassTaylor}
    {Q t ρ S B₀ : ℝ} {v : CarrierData} {Z : ℝ → Development} {a : ℝ → Aux}
    {B W : ℝ≥0∞} (E : CarrierReopenedFourierEntrance c Q t (-1) v Z a B W)
    (hρ : 0 < ρ)
    {A : Space3 → ReducedComponent → HarmonicLp 1}
    {D : Space3 → ReducedRate → CylinderL2}
    (U : ∀ o, CarrierUncutEvolution c P M Q ρ (A o) (D o))
    {u : Space3 → ℕ → ℝ → CylinderReducedState}
    (hU : ∀ o, CarrierUncutComparison S B₀ (U o) (u o))
    (hReal : ∀ o j, ModeConjugateSymmetric (sourceDensity 2 (A o j)))
    (hSpatial : ∀ o (i : Axis) j l, (fun ξ => D o (i.succ,j) (l,ξ)) =ᵐ[volume]
      phaseModeDerivative Q i (sourceDensity 2 (A o j)) l)
    (hReg : ∀ θ, RegularOfferDensity c (reopenedOfferValues c v (Z θ) t (a θ))
      (reopenedOfferRates c v (Z θ) t (a θ)) (reopenedOfferScalar v (Z θ) t))
    (hConstraints : ∀ θ, (fieldsOfOfferDensity c (reopenedOfferValues c v (Z θ) t (a θ))
      (reopenedOfferRates c v (Z θ) t (a θ)) (reopenedOfferScalar v (Z θ) t)).AdmEquations c
      ProperChange.slicePotentials)
    (hADM : ∀ o θ p, p ∈ carrierSignedSlab ρ → CarrierADMPrice (((U o).development θ).1 p))
    (hA : ∀ o θ x, x ∈ ball o (5 * (1 + ρ) + 1) → ∀ j,
      evalMode Q (sourceDensity 2 (A o j)) θ x = (carrierField (E.extension θ) j (-1,x) : ℂ))
    (hD : ∀ o θ x, x ∈ ball o (5 * (1 + ρ) + 1) → ∀ k : ReducedRate,
      evalMode Q (fun l ξ => D o k (l,ξ)) θ x =
        (d4 (carrierField (E.extension θ) k.2) k.1 (-1,x) : ℂ)) :
    ∃ F : ℝ → Development, CarrierWholeSpaceSlab c ρ E.extension F ∧
      ∀ o θ p, p ∈ carrierConeRegion ρ (5 * (1 + ρ) + 1) o →
        (F θ).1 =ᶠ[𝓝 p] ((U o).development θ).1 ∧ (F θ).2 =ᶠ[𝓝 p] ((U o).development θ).2 := by
  have hPatch (o : Space3) (θ : ℝ) : CarrierConePatch c ρ (5 * (1 + ρ) + 1) o
      (E.extension θ) ((U o).development θ) := by
    obtain ⟨hg,hφ,hEq⟩ := (hU o).development_three_reduced (hReal o) (hSpatial o) θ
    obtain ⟨hJet,_,hGauge⟩ := (hU o).reopened_einstein_on_cone E hρ (hReal o) (hSpatial o)
      (hA o θ) (hD o θ) (hReg θ) (hConstraints θ) (fun p hp => hADM o θ p ⟨hp.1,mem_univ _⟩)
    exact ⟨hg,hφ,hEq,hADM o θ,hJet,fun p hp => (hGauge p hp).1⟩
  exact exists_carrierWholeSpaceSlab_of_coneCover (o := id) hρ hPatch fun p hp =>
    ⟨p.2, carrierConeRegion_own_centre hp⟩

end QG.Scalar.Geometry.AuxiliaryPrice
