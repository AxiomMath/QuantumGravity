import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterAngularChart

/-! The trace-free difference of the angular Ricci variation at the areal pole. -/

noncomputable section

open Matrix QG.ScalarModel QG.Scalar.Fields
open QG.ScalarModel.Null (QuotientPoint)
open QG.Scalar.Geometry.Gauge (matrixD_apply)
open QG.Scalar.Geometry.ADM (contDiffAt_metric_iff d4_comm_at)
open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private flatBondiVariation from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadial
open private seedRicci_poleFirstJet seedRicci_poleSecondJet seedRicci_poleInverse
  from QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciAngularTrace
open private arealInverse slopeR dconst dneg from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private connectionDerivativeVariation connectionNumeratorSecond metricSecond
  inverseDerivative inverseDerivativeVariation from QG.Scalar.Fields.Peierls.MetricWaveVariation

set_option autoImplicit false
set_option maxHeartbeats 4000000

private theorem seedMaster_backRicciShape_comm {F : Function4} {p : Four}
    (hF : ContDiffAt ℝ 2 F p) {i j : Index} (_hij : i < j) :
    d4 (d4 F j) i p = d4 (d4 F i) j p := d4_comm_at hF j i

/-- The scaled trace-free diagonal Ricci row before imposing the background
radial equation. The final term is proportional to the background
angular Ricci equation. -/
theorem seedMaster_backRicciShape_of_chart
    {K E : QuotientPoint → ℝ} (T L U₁ U₂ C S : Function4) (u r : ℝ)
    (hr : r ≠ 0) (hk : K (u,r) ≠ 0)
    (hK : ContDiffAt ℝ 2 K (u,r)) (hE : ContDiffAt ℝ 2 E (u,r))
    (hm : ContDiffAt ℝ 2 (flatBondiVariation T L U₁ U₂ C S) (facePastArealPole u r)) :
    let p := facePastArealPole u r
    let k := K (u,r)
    let e := E (u,r)
    let kr := slopeR K p
    let er := slopeR E p
    let d := -e/k
    let dr := -(er/k-e*kr/k^2)
    let B := ricciVariation (facePastArealMetric K E) (flatBondiVariation T L U₁ U₂ C S) p
    (-2)*k*((B 2 2 - B 3 3)/2) =
      2*d4 (d4 C 1) 0 p - 2*d4 C 0 p/r -
        (d*d4 (d4 C 1) 1 p + (dr - 2*d/r)*d4 C 1 p +
          (2*d/r^2 - 2*dr/r)*C p + d4 (d4 U₁ 1) 2 p - d4 (d4 U₂ 1) 3 p -
          (d4 (d4 L 2) 2 p - d4 (d4 L 3) 3 p)) - 2*(k+d+r*dr)*C p/r^2 := by
  intro p k e kr er d dr B
  have hD := seedRicci_poleFirstJet (hK.differentiableAt two_ne_zero) (hE.differentiableAt two_ne_zero)
  have hDD := seedRicci_poleSecondJet hK hE
  have hInv := seedRicci_poleInverse (E := E) hk hr
  have hZ (i : Index) : d4 (fun _ => (0 : ℝ)) i = fun _ => 0 :=
    funext fun q => dconst 0 i q
  have hU₁ : ContDiffAt ℝ 2 U₁ p := contDiffAt_metric_iff.mp hm 0 2
  have hU₂ : ContDiffAt ℝ 2 U₂ p := contDiffAt_metric_iff.mp hm 0 3
  have hC : ContDiffAt ℝ 2 C p := contDiffAt_metric_iff.mp hm 2 2
  have hS : ContDiffAt ℝ 2 S p := contDiffAt_metric_iff.mp hm 2 3
  have hN (i : Index) : d4 (fun q => -C q) i = fun q => -d4 C i q :=
    funext fun q => dneg C i q
  dsimp only [p] at hU₁ hU₂ hC hS
  dsimp only [B,p,k,e,kr,er,d,dr]
  simp only [ricciVariation,Matrix.of_apply,ricciVariationQuadratic,connectionVariation,
    connectionDerivativeVariation,connectionDerivativeVariationLower,connectionNumeratorSecond,
    inverseDerivative,inverseDerivativeVariation,connection_eq_sum,connectionNumerator,raise,
    Matrix.mul_apply,Matrix.neg_apply,Matrix.add_apply,matrixD_apply,Fin.sum_univ_four]
  simp [hD,hDD,hInv,arealInverse,flatBondiVariation,dconst,dneg]
  simp (disch := decide) [metricSecond,flatBondiVariation,hN,hZ,dconst,dneg,
    seedMaster_backRicciShape_comm hU₁,seedMaster_backRicciShape_comm hU₂,
    seedMaster_backRicciShape_comm hC,seedMaster_backRicciShape_comm hS]
  field_simp [hk,hr]
  ring

end QG.Scalar.Laboratory
