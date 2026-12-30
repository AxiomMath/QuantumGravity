import QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciAngularTrace
import QG.Scalar.Fields.Reconstruction.MetricJetRead

/-! The background time-radial Ricci coefficient at the areal pole. -/

noncomputable section

open Matrix
open QG.Scalar.Fields (d4Matrix metricJetAt jetRiemann_eq jetRiemann)
open QG.ScalarModel (Four Index d4 ricci riemann)
open QG.ScalarModel.Null (QuotientPoint)
open QG.Scalar.Geometry.Gauge (coordinate)
open QG.Scalar.Geometry.ADM (d4_comm_at)
open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private base radius stereographicDenominator sphereFactor den_pos pole_coords
  areal_det_unit arealInverse slopeU slopeR dneg from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private seedRicci_poleFirstJet seedRicci_poleSecondJet seedRicci_poleInverse
  from QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciAngularTrace
open private metricSecond from QG.Scalar.Fields.Peierls.MetricWaveVariation
open private jetConnection jetConnectionDerivative connectionNumerator
  from QG.Scalar.Fields.Reconstruction.MetricJetRead

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- The background Ricci coefficient used by the correction to the
time component of the Ricci variation. -/
theorem seedMaster_backRicciTimeBackground_of_chart
    {K E : QuotientPoint → ℝ} (u r : ℝ) (hr : r ≠ 0) (hk : K (u,r) ≠ 0)
    (hK : ContDiffAt ℝ 2 K (u,r)) (hE : ContDiffAt ℝ 2 E (u,r)) :
    let p := facePastArealPole u r
    let k := K (u,r)
    let ku := slopeU K p
    let kr := slopeR K p
    let er := slopeR E p
    ricci (facePastArealMetric K E) p 0 1 =
      -er/(k*r) + er*kr/(2*k^2) - d4 (d4 (fun q => E (base q)) 1) 1 p/(2*k) -
        d4 (d4 (fun q => K (base q)) 0) 1 p/k + ku*kr/k^2 := by
  intro p k ku kr er
  obtain ⟨hb,hrp,_,_⟩ := pole_coords u r
  have hBase : ContDiff ℝ 2 base := ((coordinate 0).prod (coordinate 1)).contDiff
  have hBaseK : ContDiffAt ℝ 2 (fun q => K (base q)) p :=
    (hb.symm ▸ hK).comp p hBase.contDiffAt
  have hBaseE : ContDiffAt ℝ 2 (fun q => E (base q)) p :=
    (hb.symm ▸ hE).comp p hBase.contDiffAt
  have hDen : ContDiff ℝ 2 stereographicDenominator := by
    unfold stereographicDenominator
    fun_prop
  have hSphere : ContDiffAt ℝ 2 sphereFactor p :=
    contDiffAt_const.div (hDen.contDiffAt.pow 2) (pow_ne_zero 2 (den_pos p).ne')
  have hRad : ContDiff ℝ 2 radius := (coordinate 1).contDiff
  have hAngular : ContDiffAt ℝ 2 (fun q => (radius q)^2*sphereFactor q) p :=
    (hRad.contDiffAt.pow 2).mul hSphere
  have hg (i j : Index) : ContDiffAt ℝ 2 (fun q => facePastArealMetric K E q i j) p := by
    fin_cases i <;> fin_cases j <;>
      simp [facePastArealMetric,contDiffAt_const,hBaseK,hBaseE.neg,hAngular]
  have hdet : (facePastArealMetric K E p).det ≠ 0 :=
    (areal_det_unit (hb.symm ▸ hk) (hrp.symm ▸ hr)).ne_zero
  have hD := seedRicci_poleFirstJet (hK.differentiableAt two_ne_zero) (hE.differentiableAt two_ne_zero)
  have hDD := seedRicci_poleSecondJet hK hE
  have hInv := seedRicci_poleInverse (E := E) hk hr
  have hSecond (i j a b : Index) :
      d4Matrix (d4Matrix (facePastArealMetric K E) j) i p a b =
        metricSecond (facePastArealMetric K E) p i j a b := rfl
  have hEneg (i : Index) :
      d4 (fun q => -E (base q)) i = fun q => -d4 (fun z => E (base z)) i q :=
    funext fun q => dneg (fun z => E (base z)) i q
  have hKcomm := d4_comm_at hBaseK 1 0
  have hJet (a b i j : Index) :
      riemann (facePastArealMetric K E) p a b i j =
        jetRiemann (metricJetAt (facePastArealMetric K E) p) a b i j :=
    (jetRiemann_eq hg hdet a b i j).symm
  simp only [ricci,Matrix.of_apply,hJet,jetRiemann,jetConnection,jetConnectionDerivative,
    metricJetAt,connectionNumerator,Matrix.mul_apply,Matrix.neg_apply,Fin.sum_univ_four,hSecond]
  dsimp only [p] at hKcomm
  dsimp only [p,k,ku,kr,er]
  simp [d4Matrix,hD,hDD,hInv,arealInverse,hEneg,dneg,hKcomm]
  field_simp [hk,hr]
  ring

end QG.Scalar.Laboratory
