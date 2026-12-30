import QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciMixed
import QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciPhysicalClock

/-! The off-diagonal angular Ricci equation for the signed moved metric. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel QG.Scalar.Fields
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint movePoints)
open QG.Canonical.Null (Bondi polarGauge)
open QG.Scalar.Geometry.Gauge (matrixD_apply pullMetric)
open QG.Scalar.Geometry.ADM (contDiffAt_metric_iff d4_comm_at)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private flatBondiVariation flatRicci_chart from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadial
open private seedRicci_poleFirstJet seedRicci_poleSecondJet seedRicci_poleInverse
  from QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciAngularTrace
open private base arealInverse pole_coords slopeR dconst dneg from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private seedRicciArealMetric from QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciChart
open private connectionDerivativeVariation connectionNumeratorSecond metricSecond
  inverseDerivative inverseDerivativeVariation from QG.Scalar.Fields.Peierls.MetricWaveVariation

set_option autoImplicit false
set_option maxHeartbeats 2200000

/-- The scaled off-diagonal Ricci row before imposing the background
radial equation. The final term is proportional to the background
angular Ricci equation. -/
private theorem seedRicci_angularOffDiag_of_chart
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
    (-2)*k*B 2 3 =
      2*d4 (d4 S 1) 0 p - 2*d4 S 0 p/r -
        (d*d4 (d4 S 1) 1 p + (dr - 2*d/r)*d4 S 1 p +
          (2*d/r^2 - 2*dr/r)*S p + d4 (d4 U₂ 1) 2 p + d4 (d4 U₁ 1) 3 p -
          2*d4 (d4 L 2) 3 p) - 2*(k+d+r*dr)*S p/r^2 := by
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
  have hC23 := d4_comm_at hC 3 2
  have hU13 := d4_comm_at hU₁ 3 1
  have hU22 := d4_comm_at hU₂ 2 1
  have hS01 := d4_comm_at hS 0 1
  dsimp only [p] at hC23 hU13 hU22 hS01
  dsimp only [B,p,k,e,kr,er,d,dr]
  simp only [ricciVariation,Matrix.of_apply,ricciVariationQuadratic,connectionVariation,
    connectionDerivativeVariation,connectionDerivativeVariationLower,connectionNumeratorSecond,
    inverseDerivative,inverseDerivativeVariation,connection_eq_sum,connectionNumerator,raise,
    Matrix.mul_apply,Matrix.neg_apply,Matrix.add_apply,matrixD_apply,Fin.sum_univ_four]
  simp [hD,hDD,hInv,arealInverse,flatBondiVariation,dconst,dneg]
  simp [metricSecond,flatBondiVariation,hZ,dconst,hC23,hU13,hU22,hS01]
  field_simp [hk,hr]
  ring

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- At every rotated stereographic pole of the curved areal patch, the
off-diagonal angular entry of the moved metric satisfies the trace-free
angular evolution equation. -/
theorem SeedDiamondRawInputs.signedGreen_seedMasterAngularChart
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v → Bondi D v.1 →
      ∀ (O : Space3 ≃ₗᵢ[ℝ] Space3) {u r : ℝ}, (u,r) ∈ D.patch →
        let p := facePastArealPole u r
        let K := pullMetric (flatRicci_chart D.q O) v.1
        let S (q : Four) := K q 2 3
        let L (q : Four) := K q 0 1
        let U₁ (q : Four) := K q 0 2
        let U₂ (q : Four) := K q 0 3
        let k := D.k (u,r)
        let V := D.V (u,r)
        2*d4 (d4 S 1) 0 p - 2*d4 S 0 p/r =
          (V/r)*d4 (d4 S 1) 1 p + (k/r-3*V/r^2)*d4 S 1 p +
          (4*V/r^3-2*k/r^2)*S p + d4 (d4 U₂ 1) 2 p + d4 (d4 U₁ 1) 3 p -
          2*d4 (d4 L 2) 3 p := by
  intro D J R A hR hA ξ v hGauge hBondi O u r ha p K S L U₁ U₂ k V
  let κ (a : QuotientPoint) := -D.k a
  let E (a : QuotientPoint) := D.k a * (D.V a / a.2)
  have hp : base p ∈ D.patch := (pole_coords u r).1.symm ▸ ha
  have hData := D.chart.2.2.2 (u,r) ha
  have hr : r ≠ 0 := hData.2.1.ne'
  have hκ : κ (u,r) ≠ 0 := neg_ne_zero.mpr hData.1.ne'
  have hOpen : P.U ×ˢ P.S ∈ 𝓝 (u,r) :=
    (P.open_u.prod P.open_s).mem_nhds ⟨ha.1,ha.2.1⟩
  have hKq := (contDiffOn_infty.mp P.fields.smooth.1 2).contDiffAt hOpen
  have hVq := (contDiffOn_infty.mp P.fields.smooth.2.1 2).contDiffAt hOpen
  have hκs : ContDiffAt ℝ 2 κ (u,r) := hKq.neg
  have hEs : ContDiffAt ℝ 2 E (u,r) := hKq.mul (hVq.div contDiffAt_snd hr)
  have hLine : HasDerivAt (fun s : ℝ => ((u,s) : QuotientPoint)) (0,1) r :=
    (hasDerivAt_const r u).prodMk (hasDerivAt_id' r)
  have hSlice {F : QuotientPoint → ℝ} (hF : DifferentiableAt ℝ F (u,r)) :
      HasDerivAt (fun s => F (u,s)) (slopeR F p) r := by
    unfold slopeR
    rw [show base p = (u,r) from (pole_coords u r).1]
    exact hF.hasFDerivAt.comp_hasDerivAt r hLine
  have hV0 : HasDerivAt (fun s => D.V (u,s)) k r :=
    ((hVq.differentiableAt two_ne_zero).comp r hLine.differentiableAt).hasDerivAt.congr_deriv
      hData.2.2.1
  have hNear : (fun s => -E (u,s)/κ (u,s)) =ᶠ[𝓝 r] (fun s => D.V (u,s)/s) := by
    filter_upwards [hLine.continuousAt.tendsto.eventually (D.chart.1.mem_nhds ha)] with s hs
    have hsData := D.chart.2.2.2 (u,s) hs
    dsimp only [E,κ]
    field_simp [hsData.1.ne',hsData.2.1.ne']
  have hd : -E (u,r)/κ (u,r) = V/r := hNear.self_of_nhds
  have hRatioDeriv : HasDerivAt (fun s => -E (u,s)/κ (u,s)) _ r :=
    (hSlice (hEs.differentiableAt two_ne_zero)).neg.fun_div
      (hSlice (hκs.differentiableAt two_ne_zero)) hκ
  have hdr : -(slopeR E p/κ (u,r)-E (u,r)*slopeR κ p/(κ (u,r))^2) = k/r-V/r^2 := by
    calc
      _ = deriv (fun s => -E (u,s)/κ (u,s)) r := by
        rw [hRatioDeriv.deriv]
        simp only [Pi.neg_apply]
        field_simp [hκ]
        ring
      _ = deriv (fun s => D.V (u,s)/s) r := hNear.deriv_eq
      _ = _ := by
        rw [(hV0.fun_div (hasDerivAt_id' r) hr).deriv]
        change (k*r - V*1)/r^2 = _
        field_simp [hr]
  obtain ⟨_, _, hM, _, _⟩ := P.signedGreen_seedRicci_chart hχ hz hR hA hGauge hBondi O hp
  obtain ⟨hAng, _⟩ := P.signedGreen_seedRicci_angularSources hχ hz hR hA hGauge hBondi O hp
  let B := ricciVariation (seedRicciArealMetric D) (seedRicciChartVariation K) p
  have h23 : B 2 3 = 0 := hAng 2 3 (Or.inl rfl) (Or.inr rfl)
  have hOff := seedRicci_angularOffDiag_of_chart (fun q => K q 0 0) L U₁ U₂
    (fun q => K q 2 2) S u r hr hκ hκs hEs hM
  change (-2)*κ (u,r)*B 2 3 = _ at hOff
  rw [h23,mul_zero,hd,hdr] at hOff
  have hκValue : κ (u,r) = -k := rfl
  rw [hκValue] at hOff
  field_simp [hr] at hOff ⊢
  linear_combination -hOff

end QG.Scalar.Laboratory
