import QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciAngularTrace

/-! The mixed radial-angular variation of the curved Ricci tensor. -/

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
set_option maxHeartbeats 2100000

/-- The mixed components in the curved stereographic areal chart.
The two shift terms are the derivative of (r^4 U'/k) after
expressing the normalized shift by the raw coordinate metric entry. -/
theorem seedRicci_mixedVariation_of_chart
    {K E : QuotientPoint → ℝ} (T L U₁ U₂ C S : Function4) (u r : ℝ)
    (hr : r ≠ 0) (hk : K (u,r) ≠ 0)
    (hK : ContDiffAt ℝ 2 K (u,r)) (hE : ContDiffAt ℝ 2 E (u,r))
    (hm : ContDiffAt ℝ 2 (flatBondiVariation T L U₁ U₂ C S) (facePastArealPole u r)) :
    let p := facePastArealPole u r
    let k := K (u,r)
    let kr := slopeR K p
    let B := ricciVariation (facePastArealMetric K E) (flatBondiVariation T L U₁ U₂ C S) p
    2*B 1 2 = -(d4 (d4 L 1) 2 p)/k + d4 L 2 p*kr/k^2 + 2*d4 L 2 p/(r*k) +
      (d4 (d4 U₁ 1) 1 p - 2*U₁ p/r^2)/k - kr*(d4 U₁ 1 p - 2*U₁ p/r)/k^2 +
      (d4 (d4 C 1) 2 p + d4 (d4 S 1) 3 p - 2*(d4 C 2 p+d4 S 3 p)/r)/(4*r^2) ∧
    2*B 1 3 = -(d4 (d4 L 1) 3 p)/k + d4 L 3 p*kr/k^2 + 2*d4 L 3 p/(r*k) +
      (d4 (d4 U₂ 1) 1 p - 2*U₂ p/r^2)/k - kr*(d4 U₂ 1 p - 2*U₂ p/r)/k^2 +
      (d4 (d4 S 1) 2 p - d4 (d4 C 1) 3 p - 2*(d4 S 2 p-d4 C 3 p)/r)/(4*r^2) := by
  intro p k kr B
  have hD := seedRicci_poleFirstJet (hK.differentiableAt two_ne_zero) (hE.differentiableAt two_ne_zero)
  have hDD := seedRicci_poleSecondJet hK hE
  have hInv := seedRicci_poleInverse (E := E) hk hr
  have hN (i : Index) : d4 (fun q => -C q) i = fun q => -d4 C i q :=
    funext fun q => dneg C i q
  have hZ (i : Index) : d4 (fun _ => (0 : ℝ)) i = fun _ => 0 :=
    funext fun q => dconst 0 i q
  have hL : ContDiffAt ℝ 2 L p := contDiffAt_metric_iff.mp hm 0 1
  have hL2 : d4 (d4 L 2) 1 p = d4 (d4 L 1) 2 p := d4_comm_at hL 2 1
  have hL3 : d4 (d4 L 3) 1 p = d4 (d4 L 1) 3 p := d4_comm_at hL 3 1
  dsimp only [p] at hL2 hL3
  constructor <;> dsimp only [B,p,k,kr] <;>
    simp only [ricciVariation,Matrix.of_apply,ricciVariationQuadratic,connectionVariation,
      connectionDerivativeVariation,connectionDerivativeVariationLower,connectionNumeratorSecond,
      inverseDerivative,inverseDerivativeVariation,connection_eq_sum,connectionNumerator,raise,
      Matrix.mul_apply,Matrix.neg_apply,Matrix.add_apply,matrixD_apply, Fin.sum_univ_four] <;>
    simp [hD,hDD,hInv,arealInverse,flatBondiVariation,dconst,dneg] <;>
    simp [metricSecond,flatBondiVariation,hN,hZ,dconst,dneg,hL2,hL3] <;>
    field_simp [hk,hr] <;> ring

end QG.Scalar.Laboratory
