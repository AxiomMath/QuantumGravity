import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackChart
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackChartJets
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackHarmonicSmooth
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackSphereRegular
import QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciMixed

/-! Smooth quotient coefficients and equality of their curvature with the physical column. -/

noncomputable section

open Filter QG.ScalarModel QG.Scalar.Fields
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint Harmonics ModeIndex)
open QG.Canonical.Null (Diamond)
open QG.Scalar.Geometry (pullMetric_smoothAt)
open QG.Scalar.Geometry.Gauge (coordinate pullMetric)
open QG.Scalar.Geometry.ADM (contDiffAt_metric_iff)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private base radius stereo stereo_norm sphereFactor sphereFactor_pos stereographicDenominator
  den_pos areal_det_unit from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private flatBondiVariation flatRicci_chart flatRicci_chart_point flatRicci_variation_congr
  from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadial
open private seedRicciArealMetric seedRicci_chart_smooth
  from QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciChart
open private radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceR from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

theorem seedMasterChart_base_contDiff : ContDiff ℝ ∞ base :=
  ((coordinate 0).prod (coordinate 1)).contDiff

theorem SeedDiamondRawInputs.seedMasterChart_background
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) {p : Four} :
    let D := P.realize hχ hz
    let K (a : QuotientPoint) := -D.k a
    let E (a : QuotientPoint) := D.k a * (D.V a / a.2)
    base p ∈ D.patch →
      ContDiffAt ℝ 2 K (base p) ∧ ContDiffAt ℝ 2 E (base p) ∧
      ContDiffAt ℝ 2 (seedRicciArealMetric D) p ∧ IsUnit (seedRicciArealMetric D p).det := by
  intro D K E hp
  have hk := ((D.chart.2.2.1 2).2.1.contDiffAt (D.chart.1.mem_nhds hp))
  have hV := P.seedSphere_V_contDiffAt hχ hz (base p) hp 2
  have hr := (D.chart.2.2.2 _ hp).2.1.ne'
  have hkb := (D.chart.2.2.2 _ hp).1.ne'
  have hK : ContDiffAt ℝ 2 K (base p) := hk.neg
  have hE : ContDiffAt ℝ 2 E (base p) := hk.mul (hV.div contDiffAt_snd hr)
  have hb := seedMasterChart_base_contDiff.contDiffAt (x := p) |>.of_le (by decide : (2 : ℕ∞ω) ≤ ∞)
  have hd : ContDiffAt ℝ 2 stereographicDenominator p := by
    unfold stereographicDenominator
    fun_prop
  have hh : ContDiffAt ℝ 2 (fun q => (radius q)^2 * sphereFactor q) p :=
    (((coordinate 1).contDiff.contDiffAt (x := p)).pow 2).mul
      (contDiffAt_const.div (hd.pow 2) (pow_ne_zero 2 (den_pos p).ne'))
  refine ⟨hK,hE,contDiffAt_metric_iff.mpr fun i j => ?_,areal_det_unit (neg_ne_zero.mpr hkb) hr⟩
  fin_cases i <;> fin_cases j <;>
    first
    | exact (hE.comp p hb).neg
    | exact hK.comp p hb
    | exact hh
    | exact contDiffAt_const

theorem SeedDiamondRawInputs.seedMasterChart_background_ratio
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    {a : QuotientPoint} (ha : a ∈ (P.realize hχ hz).patch) :
    let D := P.realize hχ hz
    radialSliceDeriv (fun q => D.V q / q.2) a =
      (D.k a - D.V a / a.2) / a.2 := by
  intro D
  have hV := P.seedSphere_V_contDiffAt hχ hz a ha 1
  have hv := (seedUpper_sliceR hV.differentiableAt_one).congr_deriv (D.chart.2.2.2 a ha).2.2.1
  have hr := (D.chart.2.2.2 a ha).2.1.ne'
  have h := (hv.div (hasDerivAt_id' a.2) hr).deriv
  change radialSliceDeriv (fun q => D.V q / q.2) a = _ at h
  rw [h]
  field_simp [hr]
  rfl

end QG.Scalar.Laboratory

namespace QG.Scalar.Measurements.Stations.SeedMasterAmplitude

open QG.Scalar.Laboratory

open private base stereo stereo_norm from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private flatBondiVariation flatRicci_chart flatRicci_chart_point flatRicci_variation_congr
  from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadial
open private seedRicciArealMetric seedRicci_chart_smooth
  from QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciChart

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

def chartTime (v : SeedMasterAmplitude) (D : Diamond e b z) (a : QuotientPoint) : ℝ :=
  -D.k a * (D.V a * v.lapse a + v.clock a) / a.2

def chartLapse (v : SeedMasterAmplitude) (D : Diamond e b z) (a : QuotientPoint) : ℝ :=
  -D.k a * v.lapse a

def chartShift (v : SeedMasterAmplitude) (a : QuotientPoint) : ℝ := -a.2^2 * v.shift a
def chartShear (v : SeedMasterAmplitude) (a : QuotientPoint) : ℝ := a.2^2 * v.shear a

theorem chart_coefficients_smooth (v : SeedMasterAmplitude) (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) {a : QuotientPoint}
    (ha : a ∈ (P.realize hχ hz).patch) (hv : v.SmoothAt a) :
    let D := P.realize hχ hz
    ContDiffAt ℝ 2 (v.chartTime D) a ∧ ContDiffAt ℝ 2 (v.chartLapse D) a ∧
      ContDiffAt ℝ 2 v.chartShift a ∧ ContDiffAt ℝ 2 v.chartShear a := by
  intro D
  have hk := (D.chart.2.2.1 2).2.1.contDiffAt (D.chart.1.mem_nhds ha)
  have hV := P.seedSphere_V_contDiffAt hχ hz a ha 2
  have hr := (D.chart.2.2.2 a ha).2.1.ne'
  obtain ⟨hs,_,hU,hL,hw⟩ := hv
  have hL₂ := hL.of_le (by decide : (2 : ℕ∞ω) ≤ ∞)
  exact ⟨(hk.neg.mul ((hV.mul hL₂).add (hw.of_le (by decide)))).div contDiffAt_snd hr,
    hk.neg.mul hL₂, (contDiffAt_snd.pow 2).neg.mul (hU.of_le (by decide)),
    (contDiffAt_snd.pow 2).mul (hs.of_le (by decide))⟩

/-- The separated coefficients give the same Ricci variation and scalar first
derivatives as the physical column, on each regular chart germ. -/
theorem metric_chart_residual (v : SeedMasterAmplitude) (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) (H : Harmonics) (j : ModeIndex)
    (O : Space3 ≃ₗᵢ[ℝ] Space3) {p : Four} :
    let D := P.realize hχ hz
    let Y := flatRicci_chart D.q O
    let y := seedMasterSphereScalar H j O
    let F := seedMasterSphereVector H j O
    let B := seedMasterSphereTensor H j O
    let T (q : Four) := v.chartTime D (base q) * y q
    let L (q : Four) := v.chartLapse D (base q) * y q
    let A₁ (q : Four) := v.chartShift (base q) * F 2 q
    let A₂ (q : Four) := v.chartShift (base q) * F 3 q
    let C (q : Four) := v.chartShear (base q) * B 2 2 q
    let S (q : Four) := v.chartShear (base q) * B 2 3 q
    let m := flatBondiVariation T L A₁ A₂ C S
    let ψ (q : Four) := v.scalar (base q) * y q
    base p ∈ D.patch → v.SmoothAt (base p) →
      ContDiffAt ℝ 2 m p ∧
      (∀ i l, metricScalarRicciVariation c.gamma (seedRicciArealMetric D)
        (pullMetric Y (v.metric P H j).1) (D.φ ∘ base) ((v.metric P H j).2 ∘ Y) p i l =
        metricScalarRicciVariation c.gamma (seedRicciArealMetric D) m (D.φ ∘ base) ψ p i l) := by
  intro D Y y F B T L A₁ A₂ C S m ψ hp hv
  have hn : ‖O (stereo p)‖ = 1 := by simpa using stereo_norm p
  have hpN := D.chart.1.mem_nhds hp
  have hReg := (v.metric_smoothAt P hχ hz H j hp hn hv).1
  rw [← flatRicci_chart_point D.q O p] at hReg
  have hY := seedRicci_chart_smooth O ((D.chart.2.2.1 3).1.contDiffAt hpN)
  have hPull : ContDiffAt ℝ 2 (pullMetric Y (v.metric P H j).1) p :=
    pullMetric_smoothAt hY (hReg.of_le (by decide))
  have hNear : ∀ᶠ q in 𝓝 p, base q ∈ D.patch :=
    seedMasterChart_base_contDiff.continuous.continuousAt.preimage_mem_nhds hpN
  have hm : pullMetric Y (v.metric P H j).1 =ᶠ[𝓝 p] m := hNear.mono fun _ hq =>
    (v.metric_chart P hχ hz H j O hq).1
  have hψ : (v.metric P H j).2 ∘ Y =ᶠ[𝓝 p] ψ := hNear.mono fun _ hq =>
    (v.metric_chart P hχ hz H j O hq).2
  have hm₂ := hPull.congr_of_eventuallyEq hm.symm
  obtain ⟨_,_,hG,hdet⟩ := P.seedMasterChart_background hχ hz hp
  have hR : ricciVariation (seedRicciArealMetric D) (pullMetric Y (v.metric P H j).1) p =
      ricciVariation (seedRicciArealMetric D) m p :=
    flatRicci_variation_congr hG hPull hG hm₂ hdet EventuallyEq.rfl hm
  refine ⟨hm₂,fun i l => ?_⟩
  simp only [metricScalarRicciVariation,hR,d4,hψ.fderiv_eq]

end QG.Scalar.Measurements.Stations.SeedMasterAmplitude
