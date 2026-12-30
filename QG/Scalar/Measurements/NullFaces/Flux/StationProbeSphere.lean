import QG.Scalar.Measurements.NullFaces.Flux.StationProbeCurrent
import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatKomarSphere
import QG.Scalar.Measurements.NullFaces.Flux.SeedFluxKomarIntegral
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedRadial
import QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereHarmonic

/-! Angular integration of the mixed equation against the rim displacement. -/

noncomputable section

open Filter MeasureTheory Metric Set QG.ScalarModel QG.ScalarModel.Null
open QG.Canonical.Null (completeIn φr)
open scoped ContDiff InnerProductSpace Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private seedPolarLie_divergence from QG.Scalar.Measurements.NullFaces.Flux.SeedPolarRimProjectedGauge
open private seedBondiUnit_eq from QG.Scalar.Measurements.NullFaces.Curvature.SeedBondiParametrization
open private seedFluxKomarCorrection seedFluxKomarCorrection_integral
  from QG.Scalar.Measurements.NullFaces.Flux.SeedFluxKomarIntegral
open private SeedDiamondRawInputs.seedRicci_lapse_row seedRicciCut_hasDerivAt
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedRadial
open private flatFaceSpherePartial_add flatFaceSpherePartial_scale
  from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereHarmonic
open private flatFace_integrableSphere_of_continuousAt from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereProjection

set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem probeSphere_cutJet_regular {F : FlatFaceRayPoint → ℝ}
    {a : QuotientPoint} {n : Space3} (h : ContDiffAt ℝ 2 F (a,n)) :
    ContDiffAt ℝ 1 (fun y => flatRicciCutDerivative F (a,y)) n :=
  ((h.fderiv_right (m := 1) (by decide)).clm_apply
    (contDiffAt_const (c := (((0,1),0) : FlatFaceRayPoint)))).comp n
      (contDiffAt_const.prodMk contDiffAt_id)

theorem SeedDiamondRawInputs.stationProbeSphere
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {Ju Ru Au Jv Rv Av : Source}, completeIn D Ju →
      Green c D.g D.field D.slab Ju Ru true → Green c D.g D.field D.slab Ju Au false →
      Green c D.g D.field D.slab Jv Rv true → Green c D.g D.field D.slab Jv Av false →
      ∀ (U : SeedMasterMove P hχ hz (Au-Ru)) (V : SeedMasterMove P hχ hz (Av-Rv)),
        let u := movePoints D.g D.field (Au-Ru) U.ξ
        let v := movePoints D.g D.field (Av-Rv) V.ξ
        let X := P.polarLieCoordinate U.ξ
        let R := D.rim
        let A := fun n : Angle => X ((0,R),n.val)
        let W := fun (r : ℝ) (n : Angle) =>
          r^2 * (∑ i : Axis, seedSphereMixedFlux D v.1 r i n.val * (A n).2 i) +
          2/R * (A n).1.2 * (2*r * seedRicciLapse D v.1 ((0,r),n.val) +
            r^2 * flatRicciCutDerivative (seedRicciLapse D v.1) ((0,r),n.val))
        ∀ r ∈ Ioc 0 R,
          (∫ n : Angle, W r n ∂solid) =
            r^2 * stationProbeBlockJet D u v r / (2*R^2) +
              2*c.gamma/R * stationProbeMoment D V.E X r := by
  intro D Ju Ru Au Jv Rv Av hJu hRu hAu hRv hAv U V u v X R A W r hr
  let a : QuotientPoint := (0,r)
  let aR : QuotientPoint := (0,R)
  let Z (i : Axis) (y : Space3) := (X (aR,y)).2 i
  let β (y : Space3) := (X (aR,y)).1.2
  let ℓ (y : Space3) := seedRicciLapse D v.1 (a,y)
  let ℓ₁ (y : Space3) := flatRicciCutDerivative (seedRicciLapse D v.1) (a,y)
  let ψ (y : Space3) := seedSphereScalar D v.2 (a,y)
  let B (y : Space3) := seedSphereBlockJet D v.1 (a,y)
  let F (y : Space3) := (c.gamma * φr D r) * ψ y + (-(2/r)) * ℓ y + ℓ₁ y
  let T (n : Angle) := ∑ i : Axis, flatFaceSphereTensorDiv B i n.val * Z i n.val
  let M (n : Angle) := β n.val * stationProbeScalar D V.E r n.val
  have hR : 0 < R := hr.1.trans_le hr.2
  have ha : a ∈ D.patch := D.chart.2.1 hr
  have hRim := (P.signedGreen_rimGauge hχ hz hJu hRu hAu U.gauge U.bondi).self_of_nhds
  have haR : aR ∈ D.patch := hRim.1
  have hn (n : Angle) : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  have hX (n : Angle) : ContDiffAt ℝ 1 X (aR,n.val) :=
    P.polarLieCoordinate_smooth_cut hχ hz haR 1
      (fun n => U.gauge.1 aR haR n.val (hn n) 1) n
  have hXcut (n : Angle) : ContDiffAt ℝ 1 (fun y : Space3 => X (aR,y)) n.val :=
    (hX n).comp n.val (contDiffAt_const.prodMk contDiffAt_id)
  have hZ (i : Axis) (n : Angle) : ContDiffAt ℝ 1 (Z i) n.val :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp n.val (hXcut n).snd
  have hβ (n : Angle) : flatFaceSphereDiv Z n.val = -2 * β n.val / R := by
    have hT : ⟪n.val,(X (aR,n.val)).2⟫_ℝ = 0 := by
      simpa only [seedBondiUnit_eq (hn n)] using
        P.polarLieCoordinate_tangent ⟨haR.1,haR.2.1⟩ hR
          (norm_ne_zero_iff.mp ((hn n).trans_ne one_ne_zero)) U.ξ
    have h := (hRim.2 n).2.2
    rw [seedPolarLie_divergence (hn n) (hX n).differentiableAt_one hT] at h
    apply (eq_div_iff hR.ne').2
    change 2 * β n.val = -R * flatFaceSphereDiv Z n.val at h
    linarith only [h]
  have hReg := P.seedSphere_signed_regular hχ hz hRv hAv V.gauge
  have hMetric (q : QuotientPoint) (hq : q ∈ D.patch) (n : Space3) (hn : ‖n‖ = 1) :
      ContDiffAt ℝ 2 v.1 (radialMap D.q q n) ∧ (v.1 (radialMap D.q q n)).IsSymm :=
    ⟨(hReg q hq n hn 2).1, (hReg q hq n hn 2).2.2⟩
  have hLine (n : Angle) : ContDiffAt ℝ 1 (fun y : Space3 => (a,y)) n.val :=
    contDiffAt_const.prodMk contDiffAt_id
  have hLapse (n : Angle) : ContDiffAt ℝ 2 (seedRicciLapse D v.1) (a,n.val) :=
    (seedSphere_fields_contDiffAt D v.1 ha (hMetric a ha n.val (hn n)).1
      (P.seedSphere_V_contDiffAt hχ hz a ha 2)).1
  have hℓ (n : Angle) : ContDiffAt ℝ 1 ℓ n.val :=
    ((hLapse n).of_le (by decide)).comp n.val (hLine n)
  have hℓ₁ (n : Angle) : ContDiffAt ℝ 1 ℓ₁ n.val := probeSphere_cutJet_regular (hLapse n)
  have hψ (n : Angle) : ContDiffAt ℝ 1 ψ n.val :=
    (seedSphere_scalar_contDiffAt D v.2 ha (hReg a ha n.val (hn n) 1).2.1).comp n.val (hLine n)
  have hB (n : Angle) (i j : Axis) : ContDiffAt ℝ 1 (fun y => B y i j) n.val :=
    probeSphere_cutJet_regular
      (seedSphere_block_contDiffAt D v.1 ha (hMetric a ha n.val (hn n)).1 i j)
  have hLeft (n : Angle) : ContDiffAt ℝ 1 (fun y => (c.gamma * φr D r) * ψ y) n.val :=
    contDiffAt_const.mul (hψ n)
  have hRight (n : Angle) : ContDiffAt ℝ 1 (fun y => (-(2/r)) * ℓ y) n.val :=
    contDiffAt_const.mul (hℓ n)
  have hF (n : Angle) : ContDiffAt ℝ 1 F n.val := ((hLeft n).add (hRight n)).add (hℓ₁ n)
  have hFlux (n : Angle) (i : Axis) : seedSphereMixedFlux D v.1 r i n.val =
      flatFaceSpherePartial F i n.val - flatFaceSphereTensorDiv B i n.val := by
    unfold F
    rw [flatFaceSpherePartial_add ((hLeft n).add (hRight n)).differentiableAt_one
      (hℓ₁ n).differentiableAt_one, flatFaceSpherePartial_add (hLeft n).differentiableAt_one
      (hRight n).differentiableAt_one, flatFaceSpherePartial_scale, flatFaceSpherePartial_scale]
    have h := P.signedGreen_seedSphere_mixed hχ hz hRv hAv V.gauge V.bondi ha n.val (hn n) i
    change seedSphereMixedFlux D v.1 r i n.val + (2/r)*flatFaceSpherePartial ℓ i n.val -
      flatFaceSpherePartial ℓ₁ i n.val + flatFaceSphereTensorDiv B i n.val =
      c.gamma * φr D r * flatFaceSpherePartial ψ i n.val at h
    linear_combination h
  obtain ⟨_, hCorrectionInt, hCorrection⟩ := seedFluxKomarCorrection_integral hZ hF
  have hBInt : Integrable T solid :=
    (flatFaceSphereTensorDiv_vector_adjoint hB (fun n i => hZ i n)).1
  have hTensor : (∫ n : Angle, T n ∂solid) = -stationProbeBlockJet D u v r / (2*R^2) :=
    P.signedGreen_komarSphere_adjoint hχ hz hJu hRu hAu U.gauge U.bondi B
      (fun n => seedSphere_blockJet_screen D v.1 V.bondi hMetric ha (hn n)) hB
  have hE (n : Angle) : ContDiffAt ℝ 2 V.E (a,n.val) :=
    V.onCut r ⟨hr.1.le, hr.2⟩ n 2
  let G (p : FlatFaceRayPoint) := p.1.2 * V.E p
  have hG (n : Angle) : ContDiffAt ℝ 2 G (a,n.val) := contDiffAt_fst.snd.mul (hE n)
  have hScalarCut (n : Angle) : stationProbeScalar D V.E r n.val =
      r^2 * φr D r * flatRicciCutDerivative G (a,n.val) := by
    rw [← (seedRicciCut_hasDerivAt ((hG n).differentiableAt two_ne_zero)).deriv]
    rfl
  have hMomentInt : Integrable M solid := by
    refine (flatFace_integrableSphere_of_continuousAt (f := fun y =>
      β y * (r^2 * φr D r * flatRicciCutDerivative G (a,y))) fun n =>
        (hXcut n).fst.snd.continuousAt.mul
          (continuousAt_const.mul (probeSphere_cutJet_regular (hG n)).continuousAt)).congr ?_
    exact ae_of_all _ fun n => by simp only [M, hScalarCut n]
  have hNear : ∀ᶠ s in 𝓝 r, (0,s) ∈ D.patch :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (D.chart.1.mem_nhds ha)
  have hLapseRow (n : Angle) : ℓ₁ n.val =
      c.gamma/2 * r * φr D r * deriv (fun s => V.E ((0,s),n.val)) r := by
    have hEq : (fun s => V.E ((0,s),n.val)) =ᶠ[𝓝 r]
        fun s => v.2 (radialMap D.q (0,s) n.val) :=
      hNear.mono fun s hs => V.scalar (0,s) hs n.val (hn n)
    have hRow := SeedDiamondRawInputs.seedRicci_lapse_row P hχ hz hRv hAv V.gauge V.bondi ha (hn n)
    rw [hEq.deriv_eq]
    exact (seedRicciCut_hasDerivAt ((hLapse n).differentiableAt two_ne_zero)).deriv.symm.trans hRow.deriv
  have hScalar (n : Angle) : stationProbeScalar D V.E r n.val =
      r^2 * φr D r * (ψ n.val + r * deriv (fun s => V.E ((0,s),n.val)) r) := by
    have hDer : DifferentiableAt ℝ (fun s => V.E ((0,s),n.val)) r :=
      (seedRicciCut_hasDerivAt ((hE n).differentiableAt two_ne_zero)).differentiableAt
    have hProd := ((hasDerivAt_id' r).fun_mul hDer.hasDerivAt).deriv
    have hVal : V.E ((0,r),n.val) = ψ n.val := V.scalar a ha n.val (hn n)
    simp only [stationProbeScalar, hProd, one_mul, hVal]
  have hPoint (n : Angle) : W r n =
      r^2 * seedFluxKomarCorrection Z F n.val - r^2 * T n + (2*c.gamma/R) * M n := by
    have hSum : (∑ i : Axis, seedSphereMixedFlux D v.1 r i n.val * Z i n.val) =
        (∑ i : Axis, Z i n.val * flatFaceSpherePartial F i n.val) - T n := by
      simp only [hFlux n, sub_mul, Finset.sum_sub_distrib, T]
      congr 1
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    change r^2 * (∑ i : Axis, seedSphereMixedFlux D v.1 r i n.val * Z i n.val) +
      2/R * β n.val * (2*r * ℓ n.val + r^2 * ℓ₁ n.val) = _
    rw [hSum]
    simp only [seedFluxKomarCorrection, M, hβ n, F, hLapseRow n, hScalar n]
    field_simp [hr.1.ne', hR.ne']
    ring
  rw [integral_congr_ae (ae_of_all _ hPoint)]
  have hSplit :
      (∫ n : Angle, r^2 * seedFluxKomarCorrection Z F n.val - r^2 * T n + (2*c.gamma/R) * M n ∂solid) =
        (∫ n : Angle, r^2 * seedFluxKomarCorrection Z F n.val - r^2 * T n ∂solid) +
          ∫ n : Angle, (2*c.gamma/R) * M n ∂solid :=
    integral_add ((hCorrectionInt.const_mul _).sub (hBInt.const_mul _)) (hMomentInt.const_mul _)
  have hSub :
      (∫ n : Angle, r^2 * seedFluxKomarCorrection Z F n.val - r^2 * T n ∂solid) =
        (∫ n : Angle, r^2 * seedFluxKomarCorrection Z F n.val ∂solid) -
          ∫ n : Angle, r^2 * T n ∂solid :=
    integral_sub (hCorrectionInt.const_mul _) (hBInt.const_mul _)
  rw [hSplit, hSub]
  simp only [integral_const_mul, hCorrection, hTensor, mul_zero, zero_sub]
  change -(r^2 * (-stationProbeBlockJet D u v r / (2*R^2))) +
    2*c.gamma/R * (∫ n : Angle, M n ∂solid) = _
  change _ = r^2 * stationProbeBlockJet D u v r / (2*R^2) +
    2*c.gamma/R * (∫ n : Angle, M n ∂solid)
  ring

end QG.Scalar.Laboratory
