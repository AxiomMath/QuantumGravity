import QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRowNormalization
import QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciAngularChart

/-! The physical metric entries as stereographic reads with explicit radius factors. -/

noncomputable section

open Filter Set Matrix QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology InnerProductSpace Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open QG.Scalar.Geometry.Gauge (coordinate pullMetric)
open private base radius stereo stereoTangent stereo_smooth stereo_norm
  from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private flatRicci_chart flatRicci_screen flatRicci_screen_apply
  from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadial
open private metricPair_scale_left metricPair_scale_right from QG.Scalar.Measurements.NullFaces.Charts.FaceWardProjectedReads
open private flatFaceClockVector flatFaceUnitAngular from QG.Scalar.Measurements.NullFaces.Charts.FlatFacePolarMetricMoments
open private flatFaceAxisExpansion flatFaceMetricBilinear flatFaceMetricBilinear_apply
  from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceBondiCancellation
open private flatRicci_metricPair_contDiffAt from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRowNormalization

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- The rotated cut variables of the four-dimensional polar chart. -/
def flatRicciChartCut (O : Space3 ≃ₗᵢ[ℝ] Space3) (p : Four) : QuotientPoint × Space3 :=
  (base p,O (stereo p))

/-- Contraction of a joint angular covector with a rotated angular chart leg. -/
def flatRicciCovectorChart (O : Space3 ≃ₗᵢ[ℝ] Space3)
    (m : Axis → QuotientPoint × Space3 → ℝ) (i : Index) (p : Four) : ℝ :=
  ∑ k : Axis, O (stereoTangent i p) k * m k (flatRicciChartCut O p)

/-- Contraction of a joint angular block with two rotated angular chart legs. -/
def flatRicciBlockChart (O : Space3 ≃ₗᵢ[ℝ] Space3)
    (B : QuotientPoint × Space3 → Mat3) (i j : Index) (p : Four) : ℝ :=
  ∑ k : Axis, ∑ l : Axis, O (stereoTangent i p) k * B (flatRicciChartCut O p) k l *
    O (stereoTangent j p) l

/-- The normalized entries of the literal physical block are joint smooth
functions of the quotient and angular direction at a positive cut. -/
theorem flatRicci_normalizedBlock_contDiffAt {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {b : ℝ} (D : QG.Canonical.Null.Diamond e b (0 : Label))
    (v : Metric4) {p : QuotientPoint × Space3} (hp : p.1 ∈ D.patch)
    {k : ℕ} (hv : ContDiffAt ℝ k v (radialMap D.q p.1 p.2)) (i j : Axis) :
    ContDiffAt ℝ k (fun z => flatRicciNormalizedBlock D v z i j) p := by
  have hr : p.1.2 ≠ 0 := (D.chart.2.2.2 p.1 hp).2.1.ne'
  have hq := ((D.chart.2.2.1 k).1.contDiffAt (D.chart.1.mem_nhds hp)).comp p contDiffAt_fst
  have hmap : ContDiffAt ℝ k (fun z : QuotientPoint × Space3 => radialMap D.q z.1 z.2) p :=
    hq.fst.prodMk (hq.snd.smul contDiffAt_snd)
  have hEntry (a l : Index) :
      ContDiffAt ℝ k (fun z : QuotientPoint × Space3 => v (radialMap D.q z.1 z.2) a l) p := by
    have he : ContDiffAt ℝ k (fun z : Four => v z a l) (radialMap D.q p.1 p.2) :=
      QG.Scalar.Geometry.ADM.contDiffAt_metric_iff.mp hv a l
    exact he.comp p hmap
  have hFrame (a : Axis) : ContDiffAt ℝ k (fun z : QuotientPoint × Space3 =>
      polarFrame D.q z.1 z.2 0 (axis a)) p := by
    have hS : ContDiffAt ℝ k (fun z : QuotientPoint × Space3 =>
        axis a - ⟪z.2,axis a⟫_ℝ • z.2) p :=
      contDiffAt_const.sub ((contDiffAt_snd.inner ℝ contDiffAt_const).smul contDiffAt_snd)
    let F (z : QuotientPoint × Space3) : Space3 := (D.q z.1).2 • (axis a - ⟪z.2,axis a⟫_ℝ • z.2)
    have hF : ContDiffAt ℝ k F p := hq.snd.smul hS
    simp only [polarFrame,map_zero,zero_add]
    exact (contDiffAt_const (c := (0 : ℝ))).prodMk hF
  have hR : ContDiffAt ℝ k (fun z : QuotientPoint × Space3 => (z.1.2^2)⁻¹) p :=
    ((contDiffAt_snd.comp p contDiffAt_fst).pow 2).inv (pow_ne_zero 2 hr)
  simp only [flatRicciNormalizedBlock,Matrix.smul_apply,smul_eq_mul,QG.Canonical.Null.tangentBlock,Matrix.of_apply]
  exact hR.mul (flatRicci_metricPair_contDiffAt hEntry (hFrame i) (hFrame j))

/-- The angular block, shift, lapse and clock of the pulled-back metric
come from one moved metric and the original normalized physical reads. -/
theorem SeedDiamondRawInputs.vacuum_polarChart_normalizedFields
    {c : Constants} {x : Realized c} {e : QG.Canonical.Background x} {τ b : ℝ}
    (P : SeedDiamondRawInputs e (0 : Label) τ b) {χ : Test} {shape : ℝ}
    (hχ : Completion χ) (hz : Seed c χ (0,shape) 0)
    (v : Metric4) (O : Space3 ≃ₗᵢ[ℝ] Space3) {p : Four} :
    let D := P.realize hχ hz
    base p ∈ D.patch →
    let K := pullMetric (flatRicci_chart D.q O) v p
    K 0 0 = -flatRicciClock D v (flatRicciChartCut O p) ∧
    K 0 1 = -flatRicciLapse D v (flatRicciChartCut O p) ∧
    (∀ i, i = 2 ∨ i = 3 → K 0 i = -radius p * flatRicciCovectorChart O (flatRicciShift D v) i p) ∧
    (∀ i j, i = 2 ∨ i = 3 → j = 2 ∨ j = 3 →
      K i j = (radius p)^2 * flatRicciBlockChart O (flatRicciNormalizedBlock D v) i j p) := by
  intro D hp K
  let a := base p
  let n := O (stereo p)
  let t (i : Index) := O (stereoTangent i p)
  let F := flatRicci_screen 1 n
  let M := v (radialMap D.q a n)
  have hr : a.2 ≠ 0 := (D.chart.2.2.2 a hp).2.1.ne'
  obtain ⟨hT,hL,hU,hC⟩ := P.vacuum_polarChart_cutReads hχ hz v O hp
  refine ⟨by simpa only [flatRicciClock,flatRicciChartCut,neg_neg] using hT,
    by simpa only [flatRicciLapse,flatRicciChartCut,neg_neg] using hL,?_,?_⟩
  · intro i hi
    have hAng (k : Axis) : F (axis k) = flatFaceUnitAngular n k := by
      simp [F,flatRicci_screen_apply,flatFaceUnitAngular]
    have hRead : metricPair M flatFaceClockVector (F (t i)) =
        ∑ k : Axis, t i k * metricPair M flatFaceClockVector (flatFaceUnitAngular n k) := by
      let A := (flatFaceMetricBilinear M flatFaceClockVector).comp F
      change metricPair M flatFaceClockVector (F (t i)) = _
      rw [← flatFaceMetricBilinear_apply]
      change A (t i) = _
      conv_lhs => rw [← flatFaceAxisExpansion (t i)]
      simp only [map_sum,map_smul,smul_eq_mul,A,ContinuousLinearMap.comp_apply,flatFaceMetricBilinear_apply,hAng]
    change pullMetric (flatRicci_chart D.q O) v p 0 i = _
    rw [hU i hi]
    change a.2 * metricPair M flatFaceClockVector (F (t i)) =
      -a.2 * (∑ k : Axis, t i k * -metricPair M flatFaceClockVector (flatFaceUnitAngular n k))
    rw [hRead]
    simp only [mul_neg,Finset.sum_neg_distrib,neg_mul,neg_neg]
  · intro i j hi hj
    have he (k l : Axis) : flatRicciNormalizedBlock D v (a,n) k l =
        metricPair M (F (axis k)) (F (axis l)) := by
      have hFrame (k : Axis) : polarFrame D.q a n 0 (axis k) = a.2 • F (axis k) := by
        rw [P.vacuum_patch_frame hχ hz a hp,flatRicci_screen_apply]
        simp
      change (a.2^2)⁻¹ * metricPair M (polarFrame D.q a n 0 (axis k))
        (polarFrame D.q a n 0 (axis l)) = _
      rw [hFrame,hFrame,metricPair_scale_left,metricPair_scale_right]
      field_simp [hr]
    have hAng : metricPair M (F (t i)) (F (t j)) =
        ∑ k : Axis, ∑ l : Axis, t i k * metricPair M (F (axis k)) (F (axis l)) * t j l := by
      rw [← flatFaceMetricBilinear_apply]
      conv_lhs => rw [← flatFaceAxisExpansion (t i), ← flatFaceAxisExpansion (t j)]
      simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,Finset.mul_sum,
        flatFaceMetricBilinear_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    change pullMetric (flatRicci_chart D.q O) v p i j = _
    rw [hC i j hi hj]
    change a.2^2 * metricPair M (F (t i)) (F (t j)) = a.2^2 *
      (∑ k : Axis, ∑ l : Axis, t i k * flatRicciNormalizedBlock D v (a,n) k l * t j l)
    simp_rw [hAng,he]

end QG.Scalar.Laboratory
