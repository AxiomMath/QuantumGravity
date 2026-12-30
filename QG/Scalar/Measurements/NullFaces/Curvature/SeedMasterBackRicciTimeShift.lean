import QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciMixed

/-! Mixed time-angular Ricci variation at the areal stereographic pole. -/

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
open private arealInverse slopeU slopeR dconst dneg from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private connectionDerivativeVariation connectionNumeratorSecond metricSecond
  inverseDerivative inverseDerivativeVariation from QG.Scalar.Fields.Peierls.MetricWaveVariation

set_option autoImplicit false
set_option maxHeartbeats 4000000

private theorem seedMaster_backRicciTime_comm {F : Function4} {p : Four}
    (hF : ContDiffAt ℝ 2 F p) {i j : Index} (_hij : i < j) :
    d4 (d4 F j) i p = d4 (d4 F i) j p := d4_comm_at hF j i

/-- The two time-angular components after adding the corresponding
radial-angular components weighted by `E/K`. The angular second jets of
the shifts occur as derivatives of their curl. -/
theorem seedMaster_backRicciTimeShift_of_chart
    {K E : QuotientPoint → ℝ} (T L A B C S : Function4) (u r : ℝ)
    (hr : r ≠ 0) (hk : K (u,r) ≠ 0)
    (hK : ContDiffAt ℝ 2 K (u,r)) (hE : ContDiffAt ℝ 2 E (u,r))
    (hm : ContDiffAt ℝ 2 (flatBondiVariation T L A B C S) (facePastArealPole u r)) :
    let p := facePastArealPole u r
    let k := K (u,r)
    let e := E (u,r)
    let d := e/k
    let ku := slopeU K p
    let kr := slopeR K p
    let er := slopeR E p
    let shiftCoefficient := (er + ku + d*(k/r-kr))/(k^2*r)
    let lapseCoefficient := (er + ku + 2*e/r)/(2*k^2)
    let R := ricciVariation (facePastArealMetric K E) (flatBondiVariation T L A B C S) p
    R 0 2 + d*R 1 2 =
      (2*d4 A 0 p/r - d4 (d4 A 0) 1 p)/(2*k) + ku*d4 A 1 p/(2*k^2) - shiftCoefficient*A p +
      (d4 (d4 T 1) 2 p - d4 (d4 L 0) 2 p)/(2*k) + lapseCoefficient*d4 L 2 p +
      (d4 (d4 B 2) 3 p - d4 (d4 A 3) 3 p + d4 (d4 C 0) 2 p + d4 (d4 S 0) 3 p +
        d*(d4 (d4 C 1) 2 p + d4 (d4 S 1) 3 p - 2*(d4 C 2 p + d4 S 3 p)/r))/(8*r^2) ∧
    R 0 3 + d*R 1 3 =
      (2*d4 B 0 p/r - d4 (d4 B 0) 1 p)/(2*k) + ku*d4 B 1 p/(2*k^2) - shiftCoefficient*B p +
      (d4 (d4 T 1) 3 p - d4 (d4 L 0) 3 p)/(2*k) + lapseCoefficient*d4 L 3 p +
      (d4 (d4 A 2) 3 p - d4 (d4 B 2) 2 p + d4 (d4 S 0) 2 p - d4 (d4 C 0) 3 p +
        d*(d4 (d4 S 1) 2 p - d4 (d4 C 1) 3 p - 2*(d4 S 2 p - d4 C 3 p)/r))/(8*r^2) := by
  intro p k e d ku kr er shiftCoefficient lapseCoefficient R
  have hD := seedRicci_poleFirstJet (hK.differentiableAt two_ne_zero) (hE.differentiableAt two_ne_zero)
  have hDD := seedRicci_poleSecondJet hK hE
  have hInv := seedRicci_poleInverse (E := E) hk hr
  have hN (i : Index) : d4 (fun q => -C q) i = fun q => -d4 C i q :=
    funext fun q => dneg C i q
  have hZ (i : Index) : d4 (fun _ => (0 : ℝ)) i = fun _ => 0 :=
    funext fun q => dconst 0 i q
  have hT : ContDiffAt ℝ 2 T p := contDiffAt_metric_iff.mp hm 0 0
  have hL : ContDiffAt ℝ 2 L p := contDiffAt_metric_iff.mp hm 0 1
  have hA : ContDiffAt ℝ 2 A p := contDiffAt_metric_iff.mp hm 0 2
  have hB : ContDiffAt ℝ 2 B p := contDiffAt_metric_iff.mp hm 0 3
  dsimp only [p] at hT hL hA hB
  have hRadial := seedRicci_mixedVariation_of_chart T L A B C S u r hr hk hK hE hm
  have half_of_double (v w : ℝ) (h : 2*v = w) : v = w/2 := by linarith only [h]
  have hRadial₂ := half_of_double _ _ hRadial.1
  have hRadial₃ := half_of_double _ _ hRadial.2
  constructor <;> first
    | rw [show R 1 2 = _ from hRadial₂]
    | rw [show R 1 3 = _ from hRadial₃]
  all_goals
    dsimp only [R,p,k,e,d,ku,kr,er,shiftCoefficient,lapseCoefficient]
    simp only [ricciVariation,Matrix.of_apply,ricciVariationQuadratic,connectionVariation,
      connectionDerivativeVariation,connectionDerivativeVariationLower,connectionNumeratorSecond,
      inverseDerivative,inverseDerivativeVariation,connection_eq_sum,connectionNumerator,raise,
      Matrix.mul_apply,Matrix.neg_apply,Matrix.add_apply,matrixD_apply,Fin.sum_univ_four]
    simp [hD,hDD,hInv,arealInverse,flatBondiVariation,dconst,dneg]
    simp (disch := decide) [metricSecond,flatBondiVariation,hN,hZ,dconst,dneg,
      seedMaster_backRicciTime_comm hT,seedMaster_backRicciTime_comm hL,
      seedMaster_backRicciTime_comm hA,seedMaster_backRicciTime_comm hB]
    field_simp [hk,hr]
    ring

end QG.Scalar.Laboratory
