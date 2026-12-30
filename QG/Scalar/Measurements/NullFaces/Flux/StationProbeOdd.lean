import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatWronskian
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterTrace
import QG.Scalar.Measurements.NullFaces.Flux.SeedOddEnergy

/-! Odd radial skew with the boundary value of the signed probe retained. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel
open QG.ScalarModel.Null (ModeIndex Completion Seed Param movePoints tensorT energyDomain angular)
open QG.Canonical.Null (completeIn NullData oddProfile)
open QG.Scalar.Barriers (modes)
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private stationFlatWronskian_odd_eq stationFlatWronskian_scalar_eq
  from QG.Scalar.Measurements.Stations.QuantumFields.StationFlatWronskian
open private stationFlatWronskian_integrable_deriv stationFlatWronskian_tensor_data
  stationFlatWronskian_tensor_eq from QG.Scalar.Measurements.Stations.QuantumFields.StationFlatWronskianRadial
open private stationFlatWronskian_mode_data from QG.Scalar.Measurements.Stations.QuantumFields.StationFlatWronskianBounds
open private stationFluxOdd_data from QG.Scalar.Measurements.NullFaces.Flux.StationFluxOdd
open private oddEnergy_integrand oddEnergy_integrand_smooth from QG.Scalar.Measurements.NullFaces.Flux.SeedOddEnergy
open private seedTrace_integral_smoothAt from QG.Scalar.Measurements.NullFaces.MasterFields.SeedTraceAngular

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem stationProbeOdd_continuous
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false →
      ∀ j : ModeIndex, j.type = .odd →
        ContinuousOn (fun r => Real.sqrt c.hbar * oddProfile D modes (A-R).1 j r) (Icc 0 D.rim) := by
  intro D J R A hR hA j hj
  obtain ⟨Z,hZ,hZ₀,hRead⟩ := P.signedGreen_oddEnergy_projection hχ hz hR hA
  let X (p : FlatFaceRayPoint) := Z (p.1.2,p.2)
  let k := Real.sqrt (angular j/(angular j-2)) / Real.sqrt (c.gamma*c.hbar) / angular j
  let y (r : ℝ) := k * ∫ n : Angle, oddEnergy_integrand modes j X ((0,r),n.val) ∂solid
  have hy : ContinuousOn y (Icc 0 D.rim) := by
    intro r hr
    have hX (n : Angle) (i : Axis) : ContDiffAt ℝ 1 (fun p => X p i) ((0,r),n.val) :=
      ((contDiffAt_pi.mp (hZ r hr n 1)) i).comp ((0,r),n.val)
        ((contDiffAt_snd.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
    have hi := seedTrace_integral_smoothAt (a := (0,r)) 1
      (fun n => oddEnergy_integrand_smooth modes hj n (hX n))
    exact (continuousAt_const.mul (hi.continuousAt.comp (f := fun r : ℝ => (0,r))
      (continuous_const.prodMk continuous_id).continuousAt)).continuousWithinAt
  refine ((continuousOn_const (c := Real.sqrt c.hbar)).mul hy).congr ?_
  intro r hr
  rcases hr.1.eq_or_lt with h | h
  · subst r
    simp [oddProfile, y, oddEnergy_integrand, X, hZ₀]
  · exact congrArg (Real.sqrt c.hbar * ·) (hRead modes j hj r ⟨h,hr.2⟩)

/-- The odd skew on the positive member is the physical curl skew plus the probe's rim term. -/
theorem SeedDiamondRawInputs.stationProbeOdd
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {Ju Ru Au Jv Rv Av : Source}, completeIn D Ju →
      Green c D.g D.field D.slab Ju Ru true → Green c D.g D.field D.slab Ju Au false →
      Green c D.g D.field D.slab Jv Rv true → Green c D.g D.field D.slab Jv Av false →
      ∀ (U : SeedMasterMove P hχ hz (Au-Ru)) (V : SeedMasterMove P hχ hz (Av-Rv)),
        let u := movePoints D.g D.field (Au-Ru) U.ξ
        let v := movePoints D.g D.field (Av-Rv) V.ξ
        let F := U.read modes
        NullData D modes true (Au-Ru) F → energyDomain true D.B F →
        ∀ j : ModeIndex, j.type = .odd →
          let S := stationFluxMode D u j
          let T := stationFluxMode D v j
          let G := fun r => Real.sqrt c.hbar * F j (D.affine r)
          let H := fun r => Real.sqrt c.hbar * oddProfile D modes (Av-Rv).1 j r
          (∫ r in Ioc 0 D.rim, S r * deriv T r - deriv S r * T r) =
            S D.rim * tensorT T D.rim +
            (∫ r in Ioc 0 D.rim, G r * deriv H r - deriv G r * H r) := by
  intro D Ju Ru Au Jv Rv Av _hJu hRu hAu hRv hAv U V u v F hF hE j hj S T G H
  have hR : 0 < D.rim := P.rim_pos
  obtain ⟨hS,hS₀,hSd,_,_,hSb,hSdb⟩ :=
    stationFlatWronskian_mode_data P hχ hz hRu hAu U.gauge U.bondi j
  obtain ⟨hT,hT₀,hTd,_,_,hTb,hTdb⟩ :=
    stationFlatWronskian_mode_data P hχ hz hRv hAv V.gauge V.bondi j
  obtain ⟨hGC,hG₀,hGode,hGI⟩ := stationFlatWronskian_tensor_data hR hS hSd hS₀ hSb hSdb
  obtain ⟨hHC,hH₀,hHode,hHI⟩ := stationFlatWronskian_tensor_data hR hT hTd hT₀ hTb hTdb
  obtain ⟨hGphys,_,hGcont,_,hGrim⟩ :=
    stationFluxOdd_data P hχ hz hRu hAu U.gauge U.bondi hF hE j hj
  have hGeq : EqOn (tensorT S) G (Ioc 0 D.rim) :=
    stationFlatWronskian_odd_eq hR hGC hGcont hGode (fun r hr => (hGphys r hr).2)
  have hHphys := P.signedGreen_oddFluxDerivative hχ hz hRv hAv V.gauge V.bondi j hj
  have hHeq : EqOn (tensorT T) H (Ioc 0 D.rim) :=
    stationFlatWronskian_odd_eq hR hHC (stationProbeOdd_continuous P hχ hz hRv hAv j hj)
      hHode (fun r hr => (hHphys r hr).2)
  have hGR : tensorT S D.rim = 0 := (hGeq ⟨hR,le_rfl⟩).trans hGrim
  have hRaw : IntegrableOn (fun r => S r * deriv T r - deriv S r * T r) (Ioc 0 D.rim) :=
    ((stationFlatWronskian_integrable_deriv hTdb).continuousOn_mul_of_subset
      hS isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self).sub
      ((stationFlatWronskian_integrable_deriv hSdb).mul_continuousOn_of_subset
        hT measurableSet_Ioc isCompact_Icc Ioc_subset_Icc_self)
  have hReduced : IntegrableOn
      (fun r => tensorT S r * deriv (tensorT T) r - deriv (tensorT S) r * tensorT T r)
      (Ioc 0 D.rim) :=
    (hHI.continuousOn_mul_of_subset hGC isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self).sub
      (hGI.mul_continuousOn_of_subset hHC measurableSet_Ioc isCompact_Icc Ioc_subset_Icc_self)
  rw [stationFlatWronskian_tensor_eq hR hS hT hSd hTd hGC hHC hG₀ hH₀ hGR hGode hHode hHI hRaw,
    ← stationFlatWronskian_scalar_eq hR hGC hHC (fun r hr => (hGode r hr).1)
      (fun r hr => (hHode r hr).1) hG₀ hGR hHI hReduced]
  congr 1
  rw [integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  have hGerm : tensorT S =ᶠ[𝓝 r] G :=
    (isOpen_Ioo.eventually_mem hr).mono fun _ hs => hGeq (Ioo_subset_Ioc_self hs)
  have hHerm : tensorT T =ᶠ[𝓝 r] H :=
    (isOpen_Ioo.eventually_mem hr).mono fun _ hs => hHeq (Ioo_subset_Ioc_self hs)
  rw [hGerm.eq_of_nhds,hHerm.eq_of_nhds,hGerm.deriv_eq,hHerm.deriv_eq]

end QG.Scalar.Laboratory
