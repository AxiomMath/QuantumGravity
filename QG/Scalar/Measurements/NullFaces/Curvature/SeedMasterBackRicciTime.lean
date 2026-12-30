import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackRicciTimeBackground
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackRicciTimeShift

/-! Corrected time component of the Ricci variation at the areal pole. -/

noncomputable section

open Matrix QG.ScalarModel QG.Scalar.Fields
open QG.ScalarModel.Null (QuotientPoint)
open QG.Scalar.Geometry.Gauge (coordinate matrixD_apply)
open QG.Scalar.Geometry.ADM (contDiffAt_metric_iff)
open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private flatBondiVariation from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadial
open private seedRicci_poleFirstJet seedRicci_poleSecondJet seedRicci_poleInverse
  from QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciAngularTrace
open private seedMaster_backRicciTime_comm
  from QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackRicciTimeShift
open private base pole_coords arealInverse slopeU slopeR dconst dneg
  from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private connectionDerivativeVariation connectionNumeratorSecond metricSecond
  inverseDerivative inverseDerivativeVariation from QG.Scalar.Fields.Peierls.MetricWaveVariation

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- At the areal pole the time combination, including the variation of
the coefficient of the background time-radial Ricci entry, depends only
on the displayed lapse, clock and angular shift jets. -/
theorem seedMaster_backRicciTime_of_chart
    {K E : QuotientPoint → ℝ} (T L A B C S : Function4) (u r : ℝ)
    (hr : r ≠ 0) (hk : K (u,r) ≠ 0)
    (hK : ContDiffAt ℝ 2 K (u,r)) (hE : ContDiffAt ℝ 2 E (u,r))
    (hm : ContDiffAt ℝ 2 (flatBondiVariation T L A B C S) (facePastArealPole u r)) :
    let p := facePastArealPole u r
    let k := K (u,r)
    let d := E (u,r)/k
    let ku := slopeU K p
    let eu := slopeU E p
    let er := slopeR E p
    let R := ricci (facePastArealMetric K E) p
    let V := ricciVariation (facePastArealMetric K E) (flatBondiVariation T L A B C S) p
    V 0 0 + d*V 0 1 - ((T p + d*L p)/k)*R 0 1 =
      (2*(d4 (d4 A 0) 2 p + d4 (d4 B 0) 3 p) +
        d*(d4 (d4 A 1) 2 p + d4 (d4 B 1) 3 p) -
        ((er+2*ku)/k)*(d4 A 2 p + d4 B 3 p) -
        (d4 (d4 T 2) 2 p + d4 (d4 T 3) 3 p) -
        d*(d4 (d4 L 2) 2 p + d4 (d4 L 3) 3 p))/(8*r^2) +
      (d4 T 0 p + 2*d*d4 L 0 p)/(k*r) + (eu*L p - 2*ku*(T p + 2*d*L p))/(k^2*r) := by
  intro p k d ku eu er R V
  have hD := seedRicci_poleFirstJet (hK.differentiableAt two_ne_zero) (hE.differentiableAt two_ne_zero)
  have hDD := seedRicci_poleSecondJet hK hE
  have hInv := seedRicci_poleInverse (E := E) hk hr
  have hN (i : Index) : d4 (fun q => -C q) i = fun q => -d4 C i q :=
    funext fun q => dneg C i q
  have hZ (i : Index) : d4 (fun _ => (0 : ℝ)) i = fun _ => 0 :=
    funext fun q => dconst 0 i q
  have hEneg (i : Index) :
      d4 (fun q => -E (base q)) i = fun q => -d4 (fun z => E (base z)) i q :=
    funext fun q => dneg (fun z => E (base z)) i q
  have hT : ContDiffAt ℝ 2 T p := contDiffAt_metric_iff.mp hm 0 0
  have hBase : ContDiff ℝ 2 base := ((coordinate 0).prod (coordinate 1)).contDiff
  have hBaseE : ContDiffAt ℝ 2 (fun q => E (base q)) p :=
    ((pole_coords u r).1.symm ▸ hE).comp p hBase.contDiffAt
  dsimp only [p] at hT hBaseE
  rw [show R 0 1 = _ from seedMaster_backRicciTimeBackground_of_chart u r hr hk hK hE]
  dsimp only [V,p,k,d,ku,eu,er]
  simp only [ricciVariation,Matrix.of_apply,ricciVariationQuadratic,connectionVariation,
    connectionDerivativeVariation,connectionDerivativeVariationLower,connectionNumeratorSecond,
    inverseDerivative,inverseDerivativeVariation,connection_eq_sum,connectionNumerator,raise,
    Matrix.mul_apply,Matrix.neg_apply,Matrix.add_apply,matrixD_apply,Fin.sum_univ_four]
  simp [hD,hDD,hInv,arealInverse,flatBondiVariation,dconst,dneg]
  simp (disch := decide) [metricSecond,flatBondiVariation,hN,hZ,dconst,dneg,hEneg,
    seedMaster_backRicciTime_comm hT,seedMaster_backRicciTime_comm hBaseE]
  field_simp [hk,hr]
  ring

end QG.Scalar.Laboratory
