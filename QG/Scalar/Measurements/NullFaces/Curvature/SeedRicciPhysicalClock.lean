import QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedRadial
import QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciClock
import QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciSources

/-! The radial clock constraint for the moved Green pair in the curved chart. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel QG.Scalar.Fields
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint polarFrame radialMap movePoints)
open QG.Canonical.Null (Diamond Bondi polarGauge)
open QG.Scalar.Geometry.Gauge (pullMetric pullMetric_eq)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private base stereo pole_coords from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private flatRicci_chart flatRicci_chart_point flatRicci_directions
  flatRicci_stereo_pole flatRicci_tangent_zero from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadial
open private seedRicciArealMetric from QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciChart

set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- Clock variation on one ray, in terms of the physical timelike and
radial coordinate legs. -/
def seedRicciClock (D : Diamond e b z) (v : Metric4) (p : QuotientPoint × Space3) : ℝ :=
  -p.1.2 * metricPair (v (radialMap D.q p.1 p.2))
    (polarFrame D.q p.1 p.2 (1,0) 0) (polarFrame D.q p.1 p.2 (1,0) 0) /
    D.k p.1 - D.V p.1 * seedRicciLapse D v p

/-- On every physical ray, the unprojected clock derivative equals the
angular-trace terms of the original moved Green difference. The angular
jets here are the pulled-back metric entries at the stereographic pole. -/
theorem SeedDiamondRawInputs.signedGreen_seedRicci_clock
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v → Bondi D v.1 →
      ∀ (O : Space3 ≃ₗᵢ[ℝ] Space3) {u r : ℝ}, (u,r) ∈ D.patch →
        let p := facePastArealPole u r
        let n := O (axis 0)
        let K := pullMetric (flatRicci_chart D.q O) v.1
        let L (q : Four) := K q 0 1
        let U₁ (q : Four) := K q 0 2
        let U₂ (q : Four) := K q 0 3
        let C (q : Four) := K q 2 2
        let S (q : Four) := K q 2 3
        2 * deriv (fun s => seedRicciClock D v.1 ((u,s),n)) r =
          -2 * L p + (d4 (d4 L 2) 2 p + d4 (d4 L 3) 3 p) / 4 +
          D.k (u,r) * (d4 (d4 C 2) 2 p - d4 (d4 C 3) 3 p + 2*d4 (d4 S 2) 3 p) /
            (16*r^2) -
          (d4 (d4 U₁ 1) 2 p + d4 (d4 U₂ 1) 3 p +
            2 * (d4 U₁ 2 p + d4 U₂ 3 p) / r) / 4 := by
  intro D J R A hR hA ξ v hGauge hBondi O u r ha p n K L U₁ U₂ C S
  let w (s : ℝ) := facePastArealPole u s
  let k (a : QuotientPoint) := -D.k a
  let E (a : QuotientPoint) := D.k a * (D.V a / a.2)
  let T (q : Four) := K q 0 0
  have hw (s : ℝ) : base (w s) = (u,s) := (pole_coords u s).1
  have hp : base p ∈ D.patch := (hw r).symm ▸ ha
  have hr : 0 < r := (D.chart.2.2.2 (u,r) ha).2.1
  have hk : k (u,r) ≠ 0 := neg_ne_zero.mpr (D.chart.2.2.2 (u,r) ha).1.ne'
  have hOpen : P.U ×ˢ P.S ∈ 𝓝 (u,r) :=
    (P.open_u.prod P.open_s).mem_nhds ⟨ha.1,ha.2.1⟩
  have hKq := (contDiffOn_infty.mp P.fields.smooth.1 2).contDiffAt hOpen
  have hVq := (contDiffOn_infty.mp P.fields.smooth.2.1 2).contDiffAt hOpen
  have hks : ContDiffAt ℝ 2 k (u,r) := hKq.neg
  have hEs : ContDiffAt ℝ 2 E (u,r) :=
    hKq.mul (hVq.div contDiffAt_snd hr.ne')
  have hLine : ContDiffAt ℝ 2 (fun s : ℝ => ((u,s) : QuotientPoint)) r :=
    contDiffAt_const.prodMk contDiffAt_id
  have hV0 : HasDerivAt (fun s => D.V (u,s)) (D.k (u,r)) r :=
    ((hVq.comp r hLine).differentiableAt two_ne_zero).hasDerivAt.congr_deriv
      (D.chart.2.2.2 (u,r) ha).2.2.1
  have hNear : ∀ᶠ s : ℝ in 𝓝 r, (u,s) ∈ D.patch :=
    hLine.continuousAt.tendsto.eventually (D.chart.1.mem_nhds ha)
  have hV : HasDerivAt (fun s => s * E (u,s) / k (u,s)) (k (u,r)) r := by
    refine hV0.neg.congr_of_eventuallyEq (hNear.mono fun s hs => ?_)
    have hsData := D.chart.2.2.2 (u,s) hs
    change s * E (u,s) / k (u,s) = -D.V (u,s)
    dsimp only [E,k]
    field_simp [hsData.1.ne',hsData.2.1.ne']
  obtain ⟨_,_,hM,_,_⟩ := P.signedGreen_seedRicci_chart hχ hz hR hA hGauge hBondi O hp
  obtain ⟨hAng,_⟩ := P.signedGreen_seedRicci_angularSources hχ hz hR hA hGauge hBondi O hp
  have h22 := hAng 2 2 (Or.inl rfl) (Or.inl rfl)
  have h33 := hAng 3 3 (Or.inr rfl) (Or.inr rfl)
  have hTrace := seedRicci_angularTrace_clock_of_chart T L U₁ U₂ C S u r
    hr.ne' hk hks hEs hV hM
  let B := ricciVariation (seedRicciArealMetric D) (seedRicciChartVariation K) p
  change (B 2 2 + B 3 3) / 4 = _ at hTrace
  change B 2 2 = 0 at h22
  change B 3 3 = 0 at h33
  rw [h22,h33] at hTrace
  let chartClock (s : ℝ) :=
    s * (T (w s) + E (u,s) * (L (w s) / k (u,s))) / k (u,s)
  have hClock : chartClock =ᶠ[𝓝 r] (fun s => seedRicciClock D v.1 ((u,s),n)) := by
    filter_upwards [hNear] with s hs
    have hsW : base (w s) ∈ D.patch := (hw s).symm ▸ hs
    have hsData := D.chart.2.2.2 (u,s) hs
    have hFrame := seedRicci_chart_derivative O
      ((D.chart.2.2.1 3).1.contDiffAt (D.chart.1.mem_nhds hsW))
    have hArg (i : Index) (hi : i = 0 ∨ i = 1) :
        fderiv ℝ (flatRicci_chart D.q O) (w s) (unit4 i) =
          polarFrame D.q (u,s) n (flatRicci_directions i) 0 := by
      rw [hFrame,hw,show stereo (w s) = axis 0 from flatRicci_stereo_pole _ _,
        flatRicci_tangent_zero _ _ hi,map_zero]
    have hPoint : flatRicci_chart D.q O (w s) = radialMap D.q (u,s) n := by
      rw [flatRicci_chart_point,hw,show stereo (w s) = axis 0 from flatRicci_stereo_pole _ _]
    dsimp only [chartClock,T,L,K,seedRicciClock,seedRicciLapse,E,k]
    simp only [pullMetric_eq,Matrix.of_apply,hArg 0 (Or.inl rfl),hArg 1 (Or.inr rfl),
      hPoint,flatRicci_directions,Matrix.cons_val_zero,Matrix.cons_val_one]
    field_simp [hsData.1.ne',hsData.2.1.ne']
    ring
  have hEq : deriv chartClock r =
      deriv (fun s => seedRicciClock D v.1 ((u,s),n)) r := hClock.deriv_eq
  change (0+0:ℝ) / 4 = 2 * (L p / k (u,r)) + 2 / k (u,r) * deriv chartClock r -
    (d4 (d4 L 2) 2 p + d4 (d4 L 3) 3 p)/(4*k (u,r)) +
    (d4 (d4 C 2) 2 p - d4 (d4 C 3) 3 p + 2*d4 (d4 S 2) 3 p)/(16*r^2) +
    (d4 (d4 U₁ 1) 2 p + d4 (d4 U₂ 1) 3 p +
      2*(d4 U₁ 2 p + d4 U₂ 3 p)/r)/(4*k (u,r)) at hTrace
  rw [hEq] at hTrace
  dsimp only [k] at hTrace
  have hk₀ := (D.chart.2.2.2 (u,r) ha).1.ne'
  field_simp [hk₀,hr.ne'] at hTrace ⊢
  linear_combination hTrace

end QG.Scalar.Laboratory
