import QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciMixed

/-! The linearized vacuum Ricci angular trace in the incoming areal chart. -/

noncomputable section

open Filter Set Matrix QG.ScalarModel QG.Scalar.Fields
open QG.ScalarModel.Null (Completion Seed movePoints radialMap)
open QG.Canonical.Null (Bondi)
open QG.Scalar.Geometry.Gauge (coordinate matrixD_apply pullMetric)
open QG.Scalar.Geometry.ADM (contDiffAt_metric_iff d4_comm_at)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private flatIncomingStereographicMetric flatBondiVariation flatRicci_chart
  SeedDiamondRawInputs.flatRicci_chart_bondiForm SeedDiamondRawInputs.flatRicci_chart_lapse
  flatRicci_chart_point
  from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadial
open private flatRicci_pole_firstJet flatRicci_pole_secondJet flatRicci_pole_inverse
  from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciMixed
open private arealInverse base pole_coords stereo stereo_norm dconst dneg from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private connectionDerivativeVariation connectionNumeratorSecond metricSecond
  inverseDerivative inverseDerivativeVariation from QG.Scalar.Fields.Peierls.MetricWaveVariation

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- The unit-sphere trace, with the stereographic pole factor of four.
All six functions are the entries of the coordinate metric variation. -/
theorem flatBondi_angularTraceRicciVariation_of_chart
    (T L U₁ U₂ C S : Function4) (u r : ℝ) (hr : r ≠ 0)
    (hm : ContDiffAt ℝ 2 (flatBondiVariation T L U₁ U₂ C S) (facePastArealPole u r)) :
    let p := facePastArealPole u r
    let R := ricciVariation flatIncomingStereographicMetric (flatBondiVariation T L U₁ U₂ C S) p
    (R 2 2 + R 3 3)/4 =
      2*(T p-2*L p+r*(d4 T 1 p-d4 L 1 p)) + (d4 (d4 L 2) 2 p+d4 (d4 L 3) 3 p)/4 +
      (d4 (d4 C 2) 2 p-d4 (d4 C 3) 3 p+2*d4 (d4 S 2) 3 p)/(16*r^2) -
      (d4 (d4 U₁ 1) 2 p+d4 (d4 U₂ 1) 3 p+2*(d4 U₁ 2 p+d4 U₂ 3 p)/r)/4 := by
  intro p R
  have hD := flatRicci_pole_firstJet u r
  have hDD (i j a b : Index) :
      d4 (d4 (fun q => flatIncomingStereographicMetric q a b) j) i (facePastArealPole u r) =
        if (a = 2 ∧ b = 2) ∨ (a = 3 ∧ b = 3) then
          if i = 1 ∧ j = 1 then 8
          else if (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 3) then -16*r^2 else 0
        else 0 := flatRicci_pole_secondJet u r i j a b
  have hInv := flatRicci_pole_inverse u r hr
  have hN (i : Index) : d4 (fun q => -C q) i = fun q => -d4 C i q :=
    funext fun q => dneg C i q
  have hZ (i : Index) : d4 (fun _ => (0 : ℝ)) i = fun _ => 0 :=
    funext fun q => dconst 0 i q
  have hU₁ : ContDiffAt ℝ 2 U₁ p := contDiffAt_metric_iff.mp hm 0 2
  have hU₂ : ContDiffAt ℝ 2 U₂ p := contDiffAt_metric_iff.mp hm 0 3
  have hS : ContDiffAt ℝ 2 S p := contDiffAt_metric_iff.mp hm 2 3
  have hU₁₂ : d4 (d4 U₁ 2) 1 p = d4 (d4 U₁ 1) 2 p := d4_comm_at hU₁ 2 1
  have hU₂₃ : d4 (d4 U₂ 3) 1 p = d4 (d4 U₂ 1) 3 p := d4_comm_at hU₂ 3 1
  have hS₂₃ : d4 (d4 S 3) 2 p = d4 (d4 S 2) 3 p := d4_comm_at hS 3 2
  dsimp only [p] at hU₁₂ hU₂₃ hS₂₃
  dsimp only [R,p]
  simp only [ricciVariation,Matrix.of_apply,ricciVariationQuadratic,connectionVariation,
    connectionDerivativeVariation,connectionDerivativeVariationLower,connectionNumeratorSecond,
    inverseDerivative,inverseDerivativeVariation,connection_eq_sum,connectionNumerator,raise,
    Matrix.mul_apply,Matrix.neg_apply,Matrix.add_apply,matrixD_apply,metricSecond,
    Fin.sum_univ_four]
  simp [hD,hDD,hInv,arealInverse,flatBondiVariation,hN,hZ,dconst,dneg,hU₁₂,hU₂₃,hS₂₃]
  field_simp [hr]
  ring

/-- The mixed and angular-trace equations on the actual moved signed Green
pair. A rotation chooses the physical ray at the stereographic pole. -/
theorem SeedDiamondRawInputs.vacuum_signedGreen_polarRicciAtPole
    {c : Constants} {x : Realized c} {e : QG.Canonical.Background x} {τ b : ℝ}
    (P : SeedDiamondRawInputs e (0 : Label) τ b) {χ : Test} {shape : ℝ}
    (hχ : Completion χ) (hz : Seed c χ (0,shape) 0) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      Bondi D v.1 →
      (∀ a ∈ D.patch, ∀ n : Space3, ‖n‖ = 1 →
        let p := radialMap D.q a n
        ContDiffAt ℝ 3 ξ p ∧ ricciVariation D.g v.1 p = 0) →
      ∀ (O : Space3 ≃ₗᵢ[ℝ] Space3) (u r : ℝ), (u,r) ∈ D.patch →
        let p := facePastArealPole u r
        let K := pullMetric (flatRicci_chart D.q O) v.1
        let T (q : Four) := K q 0 0
        let L (q : Four) := K q 0 1
        let U₁ (q : Four) := K q 0 2
        let U₂ (q : Four) := K q 0 3
        let C (q : Four) := K q 2 2
        let S (q : Four) := K q 2 3
        0 = -(2*d4 L 2 p/r) - d4 (d4 U₁ 1) 1 p + 2*U₁ p/r^2 +
          (d4 (d4 C 1) 2 p + d4 (d4 S 1) 3 p - 2*(d4 C 2 p+d4 S 3 p)/r)/(4*r^2) ∧
        0 = -(2*d4 L 3 p/r) - d4 (d4 U₂ 1) 1 p + 2*U₂ p/r^2 +
          (d4 (d4 S 1) 2 p - d4 (d4 C 1) 3 p - 2*(d4 S 2 p-d4 C 3 p)/r)/(4*r^2) ∧
        0 = 2*(T p-2*L p+r*d4 T 1 p) + (d4 (d4 L 2) 2 p+d4 (d4 L 3) 3 p)/4 +
          (d4 (d4 C 2) 2 p-d4 (d4 C 3) 3 p+2*d4 (d4 S 2) 3 p)/(16*r^2) -
          (d4 (d4 U₁ 1) 2 p+d4 (d4 U₂ 1) 3 p+2*(d4 U₁ 2 p+d4 U₂ 3 p)/r)/4 := by
  intro D J R A hR hA ξ v hB hPhysical O u r ha p K T L U₁ U₂ C S
  have hP : base p = (u,r) := (pole_coords u r).1
  have hp : base p ∈ D.patch := hP.symm ▸ ha
  have hr : 0 < r := (D.chart.2.2.2 (u,r) ha).2.1
  let Y := flatRicci_chart D.q O
  have hMetric (q : Four) (hq : base q ∈ D.patch) :
      ContDiffAt ℝ 2 v.1 (Y q) ∧ (∀ᶠ z in 𝓝 (Y q), (v.1 z).IsSymm) ∧
        ricciVariation D.g v.1 (Y q) = 0 := by
    let n := O (stereo q)
    have hn : ‖n‖ = 1 := by simpa only [n,LinearIsometryEquiv.norm_map] using stereo_norm q
    have hChart : Y q = radialMap D.q (base q) n := flatRicci_chart_point D.q O q
    obtain ⟨hξ,hRic⟩ := hPhysical (base q) hq n hn
    obtain ⟨hPatch,hSeg⟩ := P.vacuum_patch_ray_segment hχ hz (base q) hq
    have hRad : 0 < (base q).2 := (D.chart.2.2.2 _ hq).2.1
    have hDate : (radialMap D.q (base q) n).1 ∈ D.slab := by
      change (D.q (base q)).1 ∈ D.slab
      rw [hPatch]
      exact hSeg (base q).2 ⟨hRad.le,le_rfl⟩
    obtain ⟨hv,hSym⟩ := P.vacuum_signedGreen_move_metric_germ hχ hz hR hA hDate hξ
    rw [← hChart] at hv hSym hRic
    exact ⟨hv,hSym,hRic⟩
  obtain ⟨hv,hSym,hRic⟩ := hMetric p hp
  obtain ⟨_,_,hm,hZero⟩ :=
    SeedDiamondRawInputs.flatRicci_chart_bondiForm P hχ hz O v.1 hp hB hv hSym hRic
  have hBase : Continuous base := ((coordinate 0).prod (coordinate 1)).continuous
  have hL : d4 L 1 =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [hBase.continuousAt.tendsto.eventually (D.chart.1.mem_nhds hp)] with q hq
    obtain ⟨hV,hS,hR⟩ := hMetric q hq
    exact (SeedDiamondRawInputs.flatRicci_chart_lapse P hχ hz O v.1 hq hB hV hS hR).2
  have hDL (i : Index) : d4 (d4 L 1) i p = 0 := by
    change fderiv ℝ (d4 L 1) p (unit4 i) = 0
    rw [hL.fderiv_eq (𝕜 := ℝ)]
    simp
  have hMix := flatBondi_mixedRicciVariation_of_chart T L U₁ U₂ C S u r hr.ne' hm
  have hTrace := flatBondi_angularTraceRicciVariation_of_chart T L U₁ U₂ C S u r hr.ne' hm
  dsimp only at hMix hTrace
  rw [hZero] at hMix hTrace
  have hL₀ : d4 L 1 (facePastArealPole u r) = 0 := hL.eq_of_nhds
  have hL₂ : d4 (d4 L 1) 2 (facePastArealPole u r) = 0 := hDL 2
  have hL₃ : d4 (d4 L 1) 3 (facePastArealPole u r) = 0 := hDL 3
  simp only [Matrix.zero_apply,mul_zero,zero_add,zero_div,hL₀,hL₂,hL₃,sub_zero,zero_sub] at hMix hTrace
  exact ⟨hMix.1,hMix.2,hTrace⟩

end QG.Scalar.Laboratory
