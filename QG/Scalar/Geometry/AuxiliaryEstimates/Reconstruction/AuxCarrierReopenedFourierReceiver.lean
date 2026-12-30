import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedFourierEntrance
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferSlice

/-! The spatial rate identity needed by the restarted reduced solver. -/

noncomputable section
open MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice

/-- The exact spatial rates of the reopened entrance are the derivatives of
its Fourier configurations, almost everywhere in each spatial frequency mode. -/
theorem CarrierReopenedFourierEntrance.spatial_rate {c : Constants} {Q t τ : ℝ} {v : CarrierData}
    {Z : ℝ → Development} {a : ℝ → Aux} {B W : ℝ≥0∞}
    (E : CarrierReopenedFourierEntrance c Q t τ v Z a B W) (hB : B < (∞ : ℝ≥0∞))
    (hW : W < (∞ : ℝ≥0∞)) (i : Axis) (j : ReducedComponent) (l : ℤ) :
    E.rate (i.succ,j) l =ᵐ[volume] phaseModeDerivative Q i (E.config j) l := by
  have hV := E.config_measurable j
  have hG := E.rate_measurable (i.succ,j)
  have hVn := (E.config_bound j).trans_lt hB
  have hGn := (E.rate_bound (i.succ,j) 1 (Or.inl rfl)).trans_lt hW
  have hmod := phaseModeDerivative_measurable Q i hV
  have hmodN := (modeSourceNorm_phaseModeDerivative_le Q i 19 hV).trans_lt
    (ENNReal.mul_lt_top enorm_lt_top hVn)
  refine evalMode_injective_ae Q hG hmod hGn hmodN (fun θ x => ?_) l
  let f := carrierField (E.extension θ) j
  have hf : ContDiff ℝ 20 f := by
    rcases j with ⟨u,v⟩ | ⟨⟩
    · exact (E.metric_smooth θ u v).sub contDiff_const
    · exact E.scalar_smooth θ
  have he : evalMode Q (E.config j) θ = fun r => (f (τ,r) : ℂ) := funext fun r => E.config_read θ r j
  have hs : HasFDerivAt (fun r : Space3 => (τ,r)) (ContinuousLinearMap.inr ℝ ℝ Space3) x :=
    (hasFDerivAt_const τ x).prodMk (hasFDerivAt_id x)
  have hd : HasFDerivAt (fun r => (f (τ,r) : ℂ))
      (Complex.ofRealCLM ∘SL fderiv ℝ f (τ,x) ∘SL ContinuousLinearMap.inr ℝ ℝ Space3) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x ((hf.differentiable (by decide) _).hasFDerivAt.comp x hs)
  rw [E.rate_read, ← fderiv_evalMode_apply_axis Q θ x i hV (phaseFrequencyIntegrable_of_modeNorm hV hVn)
    (phaseFrequency_firstMoment Q hV ((modeSourceNorm_order_mono (by decide : 1 ≤ 20) 1 _).trans_lt hVn)),
    he, hd.fderiv]
  rfl

/-- A differentiable development with the prescribed first jet reads the
same ADM data at its own entrance date. -/
theorem CarrierReopenedFourierEntrance.adm_read_of_matchingJet
    {c : Constants} {Q t τ T θ : ℝ} {v : CarrierData}
    {Z : ℝ → Development} {a : ℝ → Aux} {B W : ℝ≥0∞} {F : Development}
    (E : CarrierReopenedFourierEntrance c Q t τ v Z a B W)
    (hReg : RegularOfferDensity c (reopenedOfferValues c v (Z θ) t (a θ))
      (reopenedOfferRates c v (Z θ) t (a θ)) (reopenedOfferScalar v (Z θ) t))
    (hDiff : ∀ x i j, ContDiffAt ℝ 1 (fun p => F.1 p i j) (T,x))
    (hMatch : ∀ x, CarrierCauchyJetEq F (E.extension θ) (T,x) (τ,x))
    (x : Space3) :
    offerDensityValues F (T,x) = reopenedOfferValues c v (Z θ) t (a θ) x ∧
      offerDensityRates c F (T,x) = reopenedOfferRates c v (Z θ) t (a θ) x := by
  apply ((E.jet θ).of_matchingJet hMatch).offerDensity hDiff _ _ x
  · exact ⟨fun x k i j => (hReg.jets.metric x k i j).symm,
      fun x k => (hReg.jets.lapse x k).symm,
      fun x k j => (hReg.jets.shift x k j).symm,
      fun x k => (hReg.jets.scalar x k).symm⟩
  · intro x
    refine ⟨?_, (show (0 : ℝ) < 1 / 2 by norm_num).trans (E.lapse_margin θ x)⟩
    have hHalf : ((1 / 2 : ℝ) • (1 : Mat3)).PosDef :=
      Matrix.PosDef.one.smul (show (0 : ℝ) < 1 / 2 by norm_num)
    simpa only [sub_add_cancel] using (E.metric_margin θ x).add hHalf

end QG.Scalar.Geometry.AuxiliaryPrice
