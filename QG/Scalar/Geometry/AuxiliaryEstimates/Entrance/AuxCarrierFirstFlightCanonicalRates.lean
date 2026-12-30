import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedMeanActualIncrement
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierDevelopedADMSource
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUncutSpacetimeRegularity

/-! Identify the uncut comparison’s rate densities at the old physical offer. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical QG.Geometry
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private evalMode_eq_ofReal_re from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxFlatTrace
open private d4_translateEntrance from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierDevelopedADMSource

set_option maxRecDepth 6000
set_option maxHeartbeats 8000000

/-- The actual old physical reduced first jet equals the rate density
of the same comparison with its origin translated by one. The supplied
germs allow use of the globally installed first-flight representative. -/
theorem CarrierUncutComparison.canonicalRate_readout
    {c : Constants} {P : ReducedTaylorData c} {M : ReducedMassTaylor}
    {Q ρ S B : ℝ} {a : ReducedComponent → HarmonicLp 1} {v₀ : ReducedRate → CylinderL2}
    {U : CarrierUncutEvolution c P M Q ρ a v₀} {u : ℕ → ℝ → CylinderReducedState}
    (C : CarrierUncutComparison S B U u)
    (hGrad : ∀ (i : Axis) j l, (fun ξ => v₀ (i.succ,j) (l,ξ)) =ᵐ[volume]
      phaseModeDerivative Q i (sourceDensity 2 (a j)) l)
    {t : ℝ} (ht : t+1 ∈ Ioo (-ρ) ρ) (Z : ℝ → Development)
    (hGerm : ∀ θ x j, carrierField (Z θ) j =ᶠ[𝓝 ((t,x) : ScalarModel.Four)]
      carrierField (U.canonicalDevelopment θ) j)
    (θ : ℝ) (x : Space3) (k : ReducedRate) :
    evalMode Q (fun l ξ => U.state (t+1) (.inr k) (l,ξ)) θ x =
      (d4 (carrierField (Z θ) k.2) k.1 (t,x) : ℂ) := by
  have hField : carrierField (U.canonicalDevelopment θ) k.2 =
      fun p : ScalarModel.Four => carrierField (U.development θ) k.2 (p.1+1,p.2) := by
    cases k.2 <;> rfl
  have hG : d4 (carrierField (Z θ) k.2) k.1 (t,x) =
      d4 (carrierField (U.canonicalDevelopment θ) k.2) k.1 (t,x) :=
    congrArg (fun L : ScalarModel.Four →L[ℝ] ℝ => L (unit4 k.1))
      ((hGerm θ x k.2).fderiv_eq (𝕜 := ℝ))
  have hDevelopment (j : ReducedComponent) :
      carrierField (U.development θ) j = U.configurationField θ j := by
    rcases j with ⟨i,j⟩ | j
    · funext p
      change flat4 i j + U.configurationField θ (.inl (i,j)) p - flat4 i j = _
      exact add_sub_cancel_left _ _
    · cases j
      rfl
  rw [hG,hField,d4_translateEntrance,hDevelopment]
  have hR := (C.configuration_contDiffOn_two hGrad θ k.2).2.1 (t+1,x) ⟨ht,mem_univ _⟩ k.1
  change d4 (U.configurationField θ k.2) k.1 (t+1,x) = _ at hR
  rw [hR]
  exact evalMode_eq_ofReal_re
    ((cylinderRealityReflection_eq_iff _).mp (U.real (t+1) (Ioo_subset_Icc_self ht) (.inr k))) θ x

/-- The ordinary forty-four cap of the old affine comparison contains
the unweighted cylinder bound needed for an order-20 L¹ rate source. -/
theorem CarrierOrdinaryFortyFour.rate_modeSourceNorm_lt_top {S η : ℝ} {I : Set ℝ}
    {u : ℝ → CylinderReducedState} (H : CarrierOrdinaryFortyFour S η I u)
    {r : ℝ} (hr : r ∈ I) (k : ReducedRate) :
    modeSourceNorm 20 1 (fun l ξ => u r (.inr k) (l,ξ)) < ∞ := by
  have hM (l : ℤ) : Measurable (fun ξ => u r (.inr k) (l,ξ)) :=
    (Lp.stronglyMeasurable (u r (.inr k))).measurable.comp (measurable_const.prodMk measurable_id)
  exact (developedSource_prices_finite_of_cylinderL2 20 hM
    ((H.rate r hr k).trans_lt ENNReal.ofReal_lt_top)).1

end QG.Scalar.Geometry.AuxiliaryPrice
