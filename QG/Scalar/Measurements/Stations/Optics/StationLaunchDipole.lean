import QG.Scalar.Measurements.Stations.Optics.StationLaunchDipoleVertex
import QG.Scalar.Measurements.Stations.Optics.StationLaunchDipoleGauge
import QG.Scalar.Measurements.NullFaces.Flux.StationProbeGreen

/-! The physical signed Green probe has no dipole launch curl. -/

noncomputable section

open Filter MeasureTheory Metric Set QG.ScalarModel QG.Scalar.Laboratory
open QG.ScalarModel.Null hiding tangentMix
open QG.Canonical.Null (Diamond tangentMix)
open QG.Scalar.Barriers (modes)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open private radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedBondi_pair_at from QG.Scalar.Measurements.NullFaces.Curvature.SeedBondiCommonMove
open private flatFace_integrableSphere_of_continuousAt
  from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereProjection

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem stationLaunchDipole_sub (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ V : SeedMasterMove P hχ hz (A-R),
        let v := movePoints D.g D.field (A-R) V.ξ
        ∀ (i : Fin 3) (p : QuotientPoint), p ∈ D.patch → ∀ w : QuotientPoint,
          stationLaunchMix D (modes.Y 1 i) (A-R).1 w p =
            stationLaunchMix D (modes.Y 1 i) v.1 w p -
              stationLaunchMix D (modes.Y 1 i) (lie D.g V.ξ) w p := by
  intro D J R A hR hA V v i p hp w
  let j := scalarDipoleMode i
  let Y := modes.Y 1 i
  let F (h : Metric4) (n : Angle) := ∑ l : Axis, tangentMix D h p n.val w l * oddCurl Y n.val l
  have hChart : p ∈ P.U ×ˢ P.S := ⟨hp.1,hp.2.1⟩
  have hSlice (n : Space3) :
      ContinuousAt (fun y : Space3 => ((p,y) : FlatFaceRayPoint)) n :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hUnit (n : Angle) : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  have hOdd (n : Angle) (l : Axis) : ContinuousAt (fun y => oddCurl Y y l) n.val :=
    (seedOddCurl_contDiffAt modes j l n.val).continuousAt
  have hF₁ : Integrable (F (A-R).1) solid := integrable_finsetSum _ fun l _ =>
    flatFace_integrableSphere_of_continuousAt fun n =>
      (((P.oddEnergy_smoothRows hχ hz hR hA (p,n.val) hChart 1).1 w l).continuousAt.comp
        (f := fun y => (p,y)) (hSlice n.val)).mul (hOdd n l)
  let G (l : Axis) (s : FlatFaceRayPoint) :=
    metricPair (s.1.2^2 • V.K s) (seedBondiRayTangent P.q w s)
      (s.1.2 • seedBondiScreen P.q (axis l) s)
  have hG (l : Axis) (n : Angle) : ContDiffAt ℝ 1 (G l) (p,n.val) := by
    have hRegion : seedAxis_region P.U P.S ∈ 𝓝 (p,n.val) :=
      (seedAxis_region_open P.open_u P.open_s).mem_nhds ⟨hChart,mem_univ _⟩
    have hRadius : ContDiffAt ℝ 1 (fun q : FlatFaceRayPoint => q.1.2) (p,n.val) :=
      contDiffAt_snd.comp (p,n.val) contDiffAt_fst
    exact seedBondi_pair_at ((hRadius.pow 2).smul (V.metricSmooth p hChart hp.2.2.le n.val 1))
      ((P.bondiRayTangent_smooth w 1).contDiffAt hRegion)
      (hRadius.smul ((P.bondiScreen_smooth (axis l) 1).contDiffAt hRegion))
  have hGe (n : Angle) (l : Axis) :
      tangentMix D v.1 p n.val w l = G l (p,n.val) := by
    unfold tangentMix G
    change metricPair (v.1 (radialMap P.q p n.val)) (polarFrame P.q p n.val w 0)
      (polarFrame P.q p n.val 0 (axis l)) = _
    have hm : v.1 (radialMap P.q p n.val) = p.2^2 • V.K (p,n.val) :=
      V.metric p hp n.val (hUnit n)
    rw [hm, P.bondiRayTangent_eq, P.bondiScreen_eq hChart]
  have hF₂ : Integrable (F v.1) solid := by
    refine (integrable_finsetSum _ (fun l (_ : l ∈ Finset.univ) =>
      flatFace_integrableSphere_of_continuousAt (fun n =>
        ((hG l n).continuousAt.comp (f := fun y => (p,y)) (hSlice n.val)).mul
          (hOdd n l)))).congr ?_
    exact .of_forall fun n => by simp only [F,hGe,Pi.mul_apply,Function.comp_apply]
  have hLie : F (lie D.g V.ξ) = F v.1 - F (A-R).1 := by
    funext n
    simp only [F,v,movePoints,tangentMix,metricPair,Pi.add_apply,Matrix.add_apply,
      add_mul,Finset.sum_add_distrib,Pi.sub_apply,add_sub_cancel_left]
  change (∫ n, F (A-R).1 n ∂solid) / p.2^2 =
    (∫ n, F v.1 n ∂solid) / p.2^2 - (∫ n, F (lie D.g V.ξ) n ∂solid) / p.2^2
  rw [hLie]
  simp only [Pi.sub_apply]
  rw [integral_sub hF₂ hF₁]
  ring

/-- No degree-one axial component survives in the launch curl of the original Ward variation. -/
theorem stationLaunchDipole (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    StationEquatorFamily D → ∀ w : Label, ∀ a ∈ D.patch, ∀ j,
      stationLaunchCurl D (modes.Y 1 j) (faceWardVariation D w).1 a = 0 := by
  intro D E w a ha i
  obtain ⟨J,R,A,hR,hA,hWard⟩ := E.probeGreen w
  obtain ⟨V⟩ := P.signedGreen_masterMove hχ hz hR hA
  let v := movePoints D.g D.field (A-R) V.ξ
  let j := scalarDipoleMode i
  let Y := modes.Y 1 i
  let U := seedMasterReadOddShift D modes j v.1
  have hAngular : angular j = 2 := by norm_num [j, scalarDipoleMode, angular]
  have hRad : radialSliceDeriv U a = 0 := stationLaunchDipole_radial P hχ hz hR hA V i a ha
  have hU := (P.signedGreen_seedMasterRegular hχ hz hR hA V.gauge ha modes j).2.2.2.2.2.2
  have hR₀ : HasDerivAt (fun r => U (a.1,r)) 0 a.2 := by
    have hSlice : DifferentiableAt ℝ (fun r : ℝ => (a.1,r)) a.2 :=
      (differentiableAt_const (c := a.1)).prodMk differentiableAt_id
    change deriv (fun r => U (a.1,r)) a.2 = 0 at hRad
    rw [← hRad]
    exact ((hU.differentiableAt (by decide)).comp a.2 hSlice).hasDerivAt
  have hNearR : ∀ᶠ r in 𝓝 a.2, (a.1,r) ∈ D.patch :=
    (continuous_const.prodMk continuous_id).continuousAt (D.chart.1.mem_nhds ha)
  have hNearU : ∀ᶠ u in 𝓝 a.1, (u,a.2) ∈ D.patch :=
    (continuous_id.prodMk continuous_const).continuousAt (D.chart.1.mem_nhds ha)
  have hMovedR : HasDerivAt (fun r => stationLaunchMix D Y v.1 (1,0) (a.1,r)) 0 a.2 := by
    have h : HasDerivAt (fun r => (-2) * U (a.1,r)) 0 a.2 := by
      simpa only [mul_zero] using hR₀.const_mul (-2)
    apply h.congr_of_eventuallyEq
    filter_upwards [hNearR] with r hr
    simp only [stationLaunchMix, U, seedMasterReadOddShift, seedSphereOddShiftRead,
      seedSphereShift, neg_mul, Finset.sum_neg_distrib, integral_neg, hAngular]
    have hYeq : modes.atMode j = Y := rfl
    rw [hYeq]
    field_simp [(D.chart.2.2.2 (a.1,r) hr).2.1.ne']
  have hMovedU : HasDerivAt (fun u => stationLaunchMix D Y v.1 (0,1) (u,a.2)) 0 a.1 := by
    apply (hasDerivAt_const a.1 (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [hNearU] with u hu
    have hZero (n : Angle) : ∀ l, tangentMix D v.1 (u,a.2) n.val (0,1) l = 0 :=
      (V.bondi _ hu n.val (mem_sphere_zero_iff_norm.mp n.property)).2.1
    simp [stationLaunchMix, hZero]
  have hY : ContDiff ℝ ∞ Y := contDiff_infty.mpr (modes.smooth 1 i)
  obtain ⟨k,hLieR,hLieU⟩ := stationLaunchDipole_lieDerivs P hχ hz V.gauge.1 hY a ha
  have hR₁ : HasDerivAt (fun r => stationLaunchMix D Y (A-R).1 (1,0) (a.1,r)) (0-k) a.2 :=
    (hMovedR.sub hLieR).congr_of_eventuallyEq (hNearR.mono fun r hr =>
      stationLaunchDipole_sub P hχ hz hR hA V i (a.1,r) hr (1,0))
  have hU₁ : HasDerivAt (fun u => stationLaunchMix D Y (A-R).1 (0,1) (u,a.2)) (0-k) a.1 :=
    (hMovedU.sub hLieU).congr_of_eventuallyEq (hNearU.mono fun u hu =>
      stationLaunchDipole_sub P hχ hz hR hA V i (u,a.2) hu (0,1))
  rw [← hWard]
  change stationLaunchCurl D Y (A-R).1 a = 0
  simp only [stationLaunchCurl, hR₁.deriv, hU₁.deriv, sub_self]

end QG.Scalar.Measurements.Stations
