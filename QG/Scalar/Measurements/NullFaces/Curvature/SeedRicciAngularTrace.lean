import QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciRadial
import QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciMixed

/-! The angular trace of the Ricci variation in the curved areal chart. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel QG.Scalar.Fields
open QG.ScalarModel.Null (QuotientPoint)
open QG.Scalar.Geometry.Gauge (coordinate matrixD_apply)
open QG.Scalar.Geometry.ADM (contDiffAt_metric_iff d4_comm_at)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private flatBondiVariation from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadial
open private flatRicci_pole_angularJets from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciMixed
open private base radius slopeU slopeR sphereFactor stereographicDenominator pole_coords
  arealInverse areal_inverse base_d4 dconst dneg from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private connectionDerivativeVariation connectionNumeratorSecond metricSecond
  inverseDerivative inverseDerivativeVariation from QG.Scalar.Fields.Peierls.MetricWaveVariation

set_option autoImplicit false
set_option maxHeartbeats 2200000

private theorem seedRicci_poleFirstJet {K E : QuotientPoint → ℝ} {u r : ℝ}
    (hK : DifferentiableAt ℝ K (u,r)) (hE : DifferentiableAt ℝ E (u,r))
    (i a b : Index) :
    let p := facePastArealPole u r
    d4 (fun q => facePastArealMetric K E q a b) i p =
      if a = 0 ∧ b = 0 then -![slopeU E p,slopeR E p,0,0] i
      else if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then ![slopeU K p,slopeR K p,0,0] i
      else if i = 1 ∧ ((a = 2 ∧ b = 2) ∨ (a = 3 ∧ b = 3)) then 8*r else 0 := by
  intro p
  have h := (flatRicci_pole_angularJets u r).1
  have he := base_d4 ((pole_coords u r).1.symm ▸ hE) i
  have hk := base_d4 ((pole_coords u r).1.symm ▸ hK) i
  fin_cases a <;> fin_cases b <;>
    simp [facePastArealMetric,p,dconst,dneg,he,hk,h]

private theorem seedRicci_poleQuotientSecondJet {F : QuotientPoint → ℝ}
    {p : Four} (hF : ContDiffAt ℝ 2 F (base p)) (i j : Index)
    (h : i = 2 ∨ i = 3 ∨ j = 2 ∨ j = 3) : d4 (d4 (fun q => F (base q)) j) i p = 0 := by
  have hBase : Continuous base := ((coordinate 0).prod (coordinate 1)).continuous
  have hA (j : Index) (hj : j = 2 ∨ j = 3) :
      d4 (fun q => F (base q)) j =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [hBase.continuousAt.tendsto.eventually (hF.eventually (by norm_num))] with q hq
    rw [base_d4 (hq.differentiableAt two_ne_zero)]
    rcases hj with rfl | rfl <;> rfl
  have hSecond (i j : Index) (hj : j = 2 ∨ j = 3) :
      d4 (d4 (fun q => F (base q)) j) i p = 0 := by
    change fderiv ℝ _ p (unit4 i) = 0
    rw [(hA j hj).fderiv_eq]
    exact dconst 0 i p
  by_cases hj : j = 2 ∨ j = 3
  · exact hSecond i j hj
  · have hComp : ContDiffAt ℝ 2 (fun q : Four => F (base q)) p :=
      hF.comp p ((coordinate 0).prod (coordinate 1)).contDiff.contDiffAt
    exact (d4_comm_at hComp j i).trans (hSecond j i (by tauto))

private theorem seedRicci_poleSecondJet {K E : QuotientPoint → ℝ} {u r : ℝ}
    (hK : ContDiffAt ℝ 2 K (u,r)) (hE : ContDiffAt ℝ 2 E (u,r)) (i j a b : Index) :
    let p := facePastArealPole u r
    metricSecond (facePastArealMetric K E) p i j a b =
      if a = 0 ∧ b = 0 then
        if i = 2 ∨ i = 3 ∨ j = 2 ∨ j = 3 then 0 else d4 (d4 (fun q => -E (base q)) j) i p
      else if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then
        if i = 2 ∨ i = 3 ∨ j = 2 ∨ j = 3 then 0 else d4 (d4 (fun q => K (base q)) j) i p
      else if (a = 2 ∧ b = 2) ∨ (a = 3 ∧ b = 3) then
        if i = 1 ∧ j = 1 then 8
        else if (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 3) then -16*r^2 else 0
      else 0 := by
  intro p
  have h := (flatRicci_pole_angularJets u r).2
  have hConst : (d4 (fun _ => (0 : ℝ)) j) = (fun _ => 0) := funext fun q => dconst 0 j q
  have hk (hh : i = 2 ∨ i = 3 ∨ j = 2 ∨ j = 3) :
      d4 (d4 (fun q => K (base q)) j) i p = 0 :=
    seedRicci_poleQuotientSecondJet ((pole_coords u r).1.symm ▸ hK) i j hh
  have he (hh : i = 2 ∨ i = 3 ∨ j = 2 ∨ j = 3) :
      d4 (d4 (fun q => -E (base q)) j) i p = 0 :=
    seedRicci_poleQuotientSecondJet ((pole_coords u r).1.symm ▸ hE.neg) i j hh
  by_cases hh : i = 2 ∨ i = 3 ∨ j = 2 ∨ j = 3
  · fin_cases a <;> fin_cases b <;>
      simp [metricSecond,facePastArealMetric,p,dconst,hConst,h,hh,hk hh,he hh]
  · fin_cases a <;> fin_cases b <;>
      simp [metricSecond,facePastArealMetric,p,dconst,hConst,h,hh]

private theorem seedRicci_poleInverse {K E : QuotientPoint → ℝ} {u r : ℝ}
    (hk : K (u,r) ≠ 0) (hr : r ≠ 0) :
    (facePastArealMetric K E (facePastArealPole u r))⁻¹ =
      arealInverse (K (u,r)) (E (u,r)) (4*r^2) := by
  obtain ⟨hb,hr',hx,hy⟩ := pole_coords u r
  have hF : sphereFactor (facePastArealPole u r) = 4 := by
    simp [sphereFactor,stereographicDenominator,hx,hy]
  rw [areal_inverse (hb.symm ▸ hk) (hr'.symm ▸ hr),hb,hr',hF,mul_comm (r^2) 4]

/-- The unit-sphere trace of the curved Ricci variation. The first two terms
are the unprojected relative lapse and radial clock variation. -/
theorem seedRicci_angularTraceVariation_of_chart
    {K E : QuotientPoint → ℝ} (T L U₁ U₂ C S : Function4) (u r : ℝ)
    (hr : r ≠ 0) (hk : K (u,r) ≠ 0)
    (hK : ContDiffAt ℝ 2 K (u,r)) (hE : ContDiffAt ℝ 2 E (u,r))
    (hm : ContDiffAt ℝ 2 (flatBondiVariation T L U₁ U₂ C S) (facePastArealPole u r)) :
    let p := facePastArealPole u r
    let k := K (u,r)
    let e := E (u,r)
    let kr := slopeR K p
    let er := slopeR E p
    let l := L p/k
    let lr := d4 L 1 p/k - L p*kr/k^2
    let B := ricciVariation (facePastArealMetric K E) (flatBondiVariation T L U₁ U₂ C S) p
    (B 2 2 + B 3 3)/4 =
      2/k * ((T p+2*e*l)/k + r*(d4 T 1 p + 2*er*l + e*lr)/k -
        r*(T p+2*e*l)*kr/k^2) -
      (d4 (d4 L 2) 2 p+d4 (d4 L 3) 3 p)/(4*k) +
      (d4 (d4 C 2) 2 p-d4 (d4 C 3) 3 p+2*d4 (d4 S 2) 3 p)/(16*r^2) +
      (d4 (d4 U₁ 1) 2 p+d4 (d4 U₂ 1) 3 p+2*(d4 U₁ 2 p+d4 U₂ 3 p)/r)/(4*k) := by
  intro p k e kr er l lr B
  have hD := seedRicci_poleFirstJet (hK.differentiableAt two_ne_zero) (hE.differentiableAt two_ne_zero)
  have hDD := seedRicci_poleSecondJet hK hE
  have hInv := seedRicci_poleInverse (E := E) hk hr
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
  dsimp only [B,p,k,e,kr,er,l,lr]
  simp only [ricciVariation,Matrix.of_apply,ricciVariationQuadratic,connectionVariation,
    connectionDerivativeVariation,connectionDerivativeVariationLower,connectionNumeratorSecond,
    inverseDerivative,inverseDerivativeVariation,connection_eq_sum,connectionNumerator,raise,
    Matrix.mul_apply,Matrix.neg_apply,Matrix.add_apply,matrixD_apply,
    Fin.sum_univ_four]
  simp [hD,hDD,hInv,arealInverse,flatBondiVariation,dconst,dneg]
  simp [metricSecond,flatBondiVariation,hN,hZ,dconst,dneg,hU₁₂,hU₂₃,hS₂₃]
  field_simp [hk,hr]
  ring

end QG.Scalar.Laboratory
