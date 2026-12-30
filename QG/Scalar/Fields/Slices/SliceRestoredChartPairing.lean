import QG.Scalar.Fields.Slices.SliceReducedLoadOrbit
import QG.Scalar.Fields.Slices.SliceLoadOrbit
import QG.Scalar.Fields.Slices.SliceProbeWeight
import QG.Scalar.Fields.Slices.SliceChartVariation
import QG.Scalar.Fields.Slices.SliceRestoredPairing

/-! Identification of the physical slice pairing from the restored
metric and scalar chart tangents. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology Interval

namespace QG.Scalar.Fields
open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1700000

/-- The actual source dual pairs with the reconstructed metric and scalar
chart tangent in every smooth physical energy direction. -/
theorem actualWait_slicePair_of_chart_tangent {c : Constants} {x : Realized c}
    (e : Canonical.Background x) (B : StationaryEnergy c) (hr : e.radius ≤ B.radius)
    (hmatch : e.lift = B.lift) {d : History} {i : ℕ} (hd : Canonical.Regular e d)
    (hi : i < d.length)
    (hfields : Canonical.RegularSlices.SmoothFields B.lift (Canonical.segment e d i) (interior d i))
    (hcoords : ∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ Canonical.segment e d i) (interior d i))
    {J : Source} (hJ : CompleteSource (Canonical.waitMetric e d i) (Canonical.waitScalar e d i)
      (interior d i) J) {f : ℝ → Amp} (hf : Canonical.SliceDual e d i J f)
    {t : ℝ} (ht : t ∈ interior d i) {v : Amp} (hv : SmoothEnergy v) :
    let y := Canonical.segment e d i t
    let p : FieldInput := (coordinates 2 y,B.w (coordinates 2 y))
    let V := stationarySliceChartDirection B y v
    sourcePairAt (Canonical.waitMetric e d i) J
      (fun a => sliceChartMetricTangent c p V a.2, fun a => sliceChartScalarTangent V a.2) t =
      2 * c.hbar * (pairAmp (toAmp c v) (f t)).im := by
  let I := interior d i
  let y := Canonical.segment e d i
  let ρ (r : Space3) := massElement (liftMetric c (y t) (B.lift (y t)) r)
  let p : FieldInput := (coordinates 2 (y t),B.w (coordinates 2 (y t)))
  let V := stationarySliceChartDirection B (y t) v
  have hI : IsOpen I := isOpen_Ioo
  have hy (s : ℝ) (hs : s ∈ I) : inBall B.radius (y s) ∧ SmoothEnergy (y s) := by
    have h := segment_branch e hd hi hs
    exact ⟨⟨h.ball.1,h.ball.2.trans_le hr⟩,h.smooth⟩
  obtain ⟨L,hL,hcov,_,hD⟩ := physicalSlice_reduced_load_orbit B hI hfields hy hcoords hJ
  obtain ⟨a,ha,hac,hrep⟩ := sliceEnergyRepresentative_of_translated_loads c hI hL hcov
  let f₀ := slicePhysicalRepresentative c (a t)
  have hvalid : Amplitude f₀ := ((slicePhysical_probe_smooth c ha hac).1 t ht).1
  have he : f t =ᵐ[volume] f₀ := by
    apply label_separates c (hf t ht).1 hvalid
    intro z
    let w := energyData c z
    have hw : SmoothEnergy w := Canonical.CarrierLabels.smoothLabels c z
    have hv := hD t ht w hw
    rw [hrep t ht w (hw 6), ← slicePhysicalRepresentative_pair c z (a t)] at hv
    have hcanonical : HasDerivAt (sliceReading e J t (y t) z)
        (2 * c.hbar * (pairAmp (amplitude c.hbar z) f₀).im) 0 :=
      hv.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp [sliceReading, w, hmatch, y])
    have hp := c.quantum
    exact mul_left_cancel₀ (show 2 * c.hbar ≠ 0 by positivity)
      (((hf t ht).2 z).2.unique hcanonical)
  have hweights := completeSource_sliceWeights_integrable (t := t) hJ
    (physicalSliceDensity_continuous B (hy t ht).1 (hy t ht).2)
  have hchart := stationarySliceReading_hasDerivAt_chart_pair B (hy t ht).1 (hy t ht).2 hv J t ρ
    hweights.1 hweights.2
  have hEq := hchart.unique (hD t ht v hv)
  rw [hrep t ht v (hv 6), ← slicePhysicalRepresentative_pair_toAmp c v (a t)] at hEq
  rw [realFrame_pair_congr EventuallyEq.rfl he]
  simpa only [sourcePairAt, Canonical.waitMetric, metricPath, hmatch, ρ, y, p, V, f₀] using hEq

/-- Matching the restored metric and scalar to their reconstructed chart
tangents identifies the restoring-gauge pairing with physical inverse
transport on the actual wait. -/
theorem actualWait_restored_pairing_of_chart_tangents {c : Constants} {x : Realized c}
    (e : Canonical.Background x) (B : StationaryEnergy c) (hr : e.radius ≤ B.radius)
    (hmatch : e.lift = B.lift) {d : History} {i : ℕ} (hd : Canonical.Regular e d) (hi : i < d.length)
    (hfields : Canonical.RegularSlices.SmoothFields B.lift (Canonical.segment e d i) (interior d i))
    (hcoords : ∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ Canonical.segment e d i) (interior d i))
    {J v : Source} {X : ScalarModel.Four → ScalarModel.Four}
    (hJ : CompleteSource (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J)
    (hv : ContinuousOn v.1 (Prod.fst ⁻¹' interior d i))
    (hw : ContinuousOn v.2 (Prod.fst ⁻¹' interior d i))
    (hX : ContDiffOn ℝ 1 X (Prod.fst ⁻¹' interior d i))
    (R : ℝ → Tangent) {K : ℝ} {u : Amp} (hu : Amplitude u) {f : ℝ → Amp}
    (hR : ∀ t ∈ uIcc 0 (waitTime d i), TangentBound K (R t))
    (hstrong : ∀ a, Amplitude a →
      ContinuousOn (fun t => ampLp ((R t).inverse a)) (uIcc 0 (waitTime d i)))
    (hdual : Canonical.SliceDual e d i J f) (hf : ∀ t, Amplitude (f t))
    (hc : Continuous (fun t => ampLp (f t))) (hzero : ∀ t ∉ Prod.fst '' locus J, f t = 0)
    (w : ℝ → Amp) (hwSmooth : ∀ t ∈ interior d i, SmoothEnergy (w t))
    (hwt : ∀ t ∈ interior d i, (R t).direct u =ᵐ[volume] toAmp c (w t))
    (hmetric : ∀ t ∈ interior d i, ∀ r,
      let y := Canonical.segment e d i t
      let p : FieldInput := (coordinates 2 y,B.w (coordinates 2 y))
      v.1 (t,r) = sliceChartMetricTangent c p (stationarySliceChartDirection B y (w t)) r)
    (hscalar : ∀ t ∈ interior d i, ∀ r,
      v.2 (t,r) = sliceChartScalarTangent
        (stationarySliceChartDirection B (Canonical.segment e d i t) (w t)) r) :
    sourcePair (Canonical.waitMetric e d i) J
      (Null.movePoints (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) v X) =
      sourceSymplectic c (ampLp u)
        (∫ t in min 0 (waitTime d i)..max 0 (waitTime d i), ampLp ((R t).inverse (f t))) := by
  apply actualWait_restored_pairing_of_slices e hd hi hJ hv hw hX R hu hR hstrong hf hc hzero
  intro t ht
  let y := Canonical.segment e d i t
  let p : FieldInput := (coordinates 2 y,B.w (coordinates 2 y))
  let V := stationarySliceChartDirection B y (w t)
  let v₀ : Source := (fun a => sliceChartMetricTangent c p V a.2,
    fun a => sliceChartScalarTangent V a.2)
  have he : sourcePairAt (Canonical.waitMetric e d i) J v t =
      sourcePairAt (Canonical.waitMetric e d i) J v₀ t := by
    apply integral_congr_ae
    apply Eventually.of_forall
    intro r
    change (contract (J.1 (t,r)) (v.1 (t,r)) + J.2 (t,r) * v.2 (t,r)) *
      massElement (Canonical.waitMetric e d i (t,r)) =
      (contract (J.1 (t,r)) (sliceChartMetricTangent c p V r) +
        J.2 (t,r) * sliceChartScalarTangent V r) * massElement (Canonical.waitMetric e d i (t,r))
    rw [hmetric t ht r, hscalar t ht r]
  rw [he, realFrame_pair_congr (hwt t ht) EventuallyEq.rfl]
  exact actualWait_slicePair_of_chart_tangent e B hr hmatch hd hi hfields hcoords hJ hdual ht
    (hwSmooth t ht)

end QG.Scalar.Fields
