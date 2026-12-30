import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierDevelopedADMCoefficients
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferSource
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierNearFlatADM

/-! The exact forward ADM first jet for the reduced field of a developed offer. -/

noncomputable section
open Filter Matrix QG.ScalarModel QG.Canonical QG.Scalar.Geometry
open scoped Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

private theorem reducedMetric_carrierField (Z : Development) (p : Four) :
    reducedMetric (fun j => carrierField Z j p) = Z.1 p := by
  ext i j
  change flat4 i j + (Z.1 p i j - flat4 i j) = Z.1 p i j
  ring

/-- A fixed flat-chart neighborhood identifies the actual ADM slots with
the corresponding analytic finite-dimensional expressions. The underlying
first derivatives are those of the same physical development at the point. -/
theorem exists_offerDensity_of_reducedFirstJet :
    ∃ δ > (0 : ℝ), ∀ (c : Constants) (Z : Development) (p : Four),
      ‖fun j => carrierField Z j p‖ < δ →
      (∀ᶠ q in 𝓝 p, (Z.1 q).IsSymm) →
      (∀ j, DifferentiableAt ℝ (carrierField Z j) p) →
      let z := fun j => carrierField Z j p
      let r := fun k j => d4 (carrierField Z j) k p
      offerDensityValues Z p = developedDensityValues z ∧
      offerDensityRates c Z p = developedDensityRates c z r := by
  obtain ⟨δ,hδ,hADM⟩ := exists_carrierNearFlat_adm
  refine ⟨δ,hδ,?_⟩
  intro c Z p hSmall hSym hD
  dsimp only
  let F (q : Four) (j : ReducedComponent) := carrierField Z j q
  let z := F p
  let r (k : Index) (j : ReducedComponent) := d4 (carrierField Z j) k p
  have hF : DifferentiableAt ℝ F p := differentiableAt_pi.mpr hD
  have hNear : ∀ᶠ q in 𝓝 p, ‖F q‖ < δ :=
    hF.continuousAt.norm.eventually (gt_mem_nhds hSmall)
  have hReg : ∀ᶠ q in 𝓝 p,
      (spatialBlock (reducedMetric (F q))).PosDef ∧
      (1/2 : ℝ) < ADM.blockLapse (reducedMetric (F q)) ∧
      reducedMetric (F q) = assemble (spatialBlock (reducedMetric (F q)))
        (ADM.blockLapse (reducedMetric (F q))) (shiftOf (reducedMetric (F q))) := by
    filter_upwards [hNear,hSym] with q hq hs
    have hzsym (i j : Index) : F q (.inl (i,j)) = F q (.inl (j,i)) := by
      change Z.1 q i j - flat4 i j = Z.1 q j i - flat4 j i
      have hFlat : (flat4 : Tensor).IsSymm := ADM.assemble_symm _ _ _ isSymm_one
      rw [hs.apply i j, hFlat.apply i j]
    have h := hADM (F q) hq hzsym
    exact ⟨h.1,h.2.1,h.2.2.2.1⟩
  have hLapseEq : (fun q => lapseOf (Z.1 q)) =ᶠ[𝓝 p]
      fun q => ADM.blockLapse (reducedMetric (F q)) := by
    filter_upwards [hReg] with q hq
    rw [← reducedMetric_carrierField Z q]
    change lapseOf (reducedMetric (F q)) = _
    conv_lhs => rw [hq.2.2]
    exact Energy.lapseOf_assemble _ _ _ hq.1 (by linarith [hq.2.1])
  have hShiftEq (i : Axis) : (fun q => shiftOf (Z.1 q) i) =
      (fun q => shiftOf (reducedMetric (F q)) i) :=
    funext fun q => congrArg (fun g => shiftOf g i) (reducedMetric_carrierField Z q).symm
  have hz := hReg.self_of_nhds
  have hDet : (spatialBlock (reducedMetric z)).det ≠ 0 := hz.1.det_pos.ne'
  have hN : 0 < ADM.blockLapseSq (reducedMetric z) :=
    Real.sqrt_pos.mp (show 0 < ADM.blockLapse (reducedMetric z) from by linarith [hz.2.1])
  have hFRead (k : Index) : fderiv ℝ F p (unit4 k) = r k := by
    funext j
    have hProj := (ContinuousLinearMap.proj j :
      (ReducedComponent → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp p hF.hasFDerivAt
    exact (congrArg (fun L : Four →L[ℝ] ℝ => L (unit4 k)) hProj.fderiv).symm
  have hGradN (k : Index) : d4 (fun q => lapseOf (Z.1 q)) k p =
      fderiv ℝ (fun v => ADM.blockLapse (reducedMetric v)) z (r k) := by
    unfold d4
    rw [hLapseEq.fderiv_eq]
    change fderiv ℝ ((fun v => ADM.blockLapse (reducedMetric v)) ∘ F) p (unit4 k) = _
    rw [fderiv_comp p (analyticAt_developedLapse z hDet hN).differentiableAt hF,
      ContinuousLinearMap.comp_apply,hFRead]
  have hGradV (k : Index) (i : Axis) : d4 (fun q => shiftOf (Z.1 q) i) k p =
      fderiv ℝ (fun v => shiftOf (reducedMetric v) i) z (r k) := by
    unfold d4
    rw [hShiftEq]
    change fderiv ℝ ((fun v => shiftOf (reducedMetric v) i) ∘ F) p (unit4 k) = _
    rw [fderiv_comp p (analyticAt_developedShift z hDet i).differentiableAt hF,
      ContinuousLinearMap.comp_apply,hFRead]
  have hGradG (k i j : Index) : d4 (fun q => Z.1 q i j) k p = r k (.inl (i,j)) := by
    change _ = fderiv ℝ (fun q => Z.1 q i j - flat4 i j) p (unit4 k)
    rw [fderiv_sub_const]
    rfl
  have hGradS (k : Index) : d4 Z.2 k p = r k (.inr ()) := rfl
  have hG : Z.1 p = reducedMetric z := (reducedMetric_carrierField Z p).symm
  have hL : lapseOf (Z.1 p) = ADM.blockLapse (reducedMetric z) := hLapseEq.eq_of_nhds
  change offerDensityValues Z p = developedDensityValues z ∧
    offerDensityRates c Z p = developedDensityRates c z r
  constructor
  · simp only [offerDensityValues, developedDensityValues, hL]
    rw [hG]
  · simp only [offerDensityRates, developedDensityRates, developedDensityValues, densitized,
      scalarPi, Kslice, hL, hGradG, hGradV, hGradN, hGradS]
    rw [hG]

end QG.Scalar.Geometry.AuxiliaryPrice
