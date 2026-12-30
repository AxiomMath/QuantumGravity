import QG.Scalar.Fields.Slices.PhysicalSliceDual

/-! The pointwise reconstructed variation and its compact spatial pairing. -/

noncomputable section
open Filter MeasureTheory
open scoped BoundedContinuousFunction ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields
open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1500000

private abbrev SpatialValue := Space3 →ᵇ ℝ

/-- The metric tangent obtained by differentiating the assembled strong
spacetime metric on a slice. -/
def sliceChartMetricTangent (c : Constants) (p v : FieldInput) (r : Space3) : Tensor :=
  Matrix.of fun i j => fderiv ℝ (fun q => assembledSlice c q i j) p v r

/-- The scalar tangent in the strong slice chart. -/
def sliceChartScalarTangent (v : FieldInput) : Space3 → ℝ :=
  strongReadingScalar v.1

/-- Evaluation commutes with the metric derivative in the strong slice chart. -/
theorem sliceChartMetric_hasFDerivAt (c : Constants) (p : FieldInput) (r : Space3) (i j : Index) :
    HasFDerivAt (fun q => assembledSlice c q i j r)
      ((BoundedContinuousFunction.evalCLM ℝ r).comp
        (fderiv ℝ (fun q => assembledSlice c q i j) p)) p := by
  let E : SpatialValue →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ r
  have hf := ((assembledSlice_contDiff c i j).differentiable (by simp) p).hasFDerivAt
  change HasFDerivAt (E ∘ fun q => assembledSlice c q i j)
    (E.comp (fderiv ℝ (fun q => assembledSlice c q i j) p)) p
  exact E.hasFDerivAt.comp p hf

private theorem weightedMul_integrable {a : Space3 → ℝ} (ha : Integrable a)
    (f : SpatialValue) : Integrable (fun r => a r * f r) :=
  ha.mul_bdd f.continuous.aestronglyMeasurable (ae_of_all _ fun r => f.norm_coe_le_norm r)

/-- The compact reading derivative equals the spatial integral of the
reconstructed chart tangent with the background density held fixed. -/
theorem strongSliceReading_fderiv_eq_chart_tangent (c : Constants) (J : Source) (t : ℝ)
    (ρ : Space3 → ℝ) (hm : ∀ i j, Integrable (sliceWeight J t ρ i j))
    (hs : Integrable (sliceScalarWeight J t ρ)) (p v : FieldInput) :
    fderiv ℝ (strongSliceReading c J t ρ hm hs) p v =
      ∫ r, (contract (J.1 (t,r)) (sliceChartMetricTangent c p v r) +
        J.2 (t,r) * sliceChartScalarTangent v r) * ρ r := by
  let D (i j : Index) : FieldInput →L[ℝ] SpatialValue :=
    fderiv ℝ (fun q => assembledSlice c q i j) p
  let M (i j : Index) : FieldInput →L[ℝ] ℝ := (weightedValue _ (hm i j)).comp (D i j)
  let S : FieldInput →L[ℝ] SpatialValue :=
    strongReadingScalar.comp (ContinuousLinearMap.fst ℝ Phase (Auxiliary 2))
  let Q := (weightedValue _ hs).comp S
  have hM (i j : Index) :
      HasFDerivAt (fun q => weightedValue _ (hm i j) (assembledSlice c q i j)) (M i j) p := by
    have hA : HasFDerivAt (fun q => assembledSlice c q i j) (D i j) p :=
      ((assembledSlice_contDiff c i j).differentiable (by simp) p).hasFDerivAt
    exact (weightedValue _ (hm i j)).hasFDerivAt.comp p hA
  have hQ : HasFDerivAt (fun q : FieldInput => weightedValue _ hs (strongReadingScalar q.1)) Q p :=
    Q.hasFDerivAt
  have htotal : HasFDerivAt (strongSliceReading c J t ρ hm hs) ((∑ i, ∑ j, M i j) + Q) p :=
    (HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ => hM i j).fun_add hQ
  rw [htotal.fderiv]
  have hMint (i j : Index) : Integrable (fun r => sliceWeight J t ρ i j r * D i j v r) :=
    weightedMul_integrable (hm i j) _
  have hSint : Integrable (fun r => sliceScalarWeight J t ρ r * S v r) :=
    weightedMul_integrable hs _
  simp only [add_apply, sum_apply]
  change (∑ i, ∑ j, ∫ r, sliceWeight J t ρ i j r * D i j v r) +
    (∫ r, sliceScalarWeight J t ρ r * S v r) = _
  simp_rw [← integral_finsetSum _ (fun j _ => hMint _ j)]
  rw [← integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hMint i j)),
    ← integral_add (integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hMint i j))) hSint]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro r
  simp only [D, S, sliceChartMetricTangent, sliceChartScalarTangent, sliceWeight, sliceScalarWeight,
    contract, add_mul, Finset.sum_mul, ContinuousLinearMap.comp_apply,
    Matrix.of_apply]
  simp only [mul_assoc, mul_comm (ρ r)]
  rfl

/-- The free direction and the derivative of the selected stationary graph
form the strong chart direction of the reconstructed spacetime variation. -/
def stationarySliceChartDirection {c : Constants} (B : StationaryEnergy c) (y v : Amp) : FieldInput :=
  (coordinates 2 v, fderiv ℝ B.w (coordinates 2 y) (coordinates 2 v))

/-- On every smooth energy direction, the reconstructed chart variation
gives the derivative of the actual compact paired metric and scalar. -/
theorem stationarySliceReading_hasDerivAt_chart_pair {c : Constants} (B : StationaryEnergy c)
    {y v : Amp} (hy : inBall B.radius y) (hys : SmoothEnergy y) (hv : SmoothEnergy v)
    (J : Source) (t : ℝ) (ρ : Space3 → ℝ)
    (hm : ∀ i j, Integrable (sliceWeight J t ρ i j)) (hs : Integrable (sliceScalarWeight J t ρ)) :
    let p : FieldInput := (coordinates 2 y,B.w (coordinates 2 y))
    let V := stationarySliceChartDirection B y v
    HasDerivAt (fun s : ℝ => ∫ r,
      (contract (J.1 (t,r)) (liftMetric c (y+s • v) (B.lift (y+s • v)) r) +
        J.2 (t,r) * position (y+s • v) sc r) * ρ r)
      (∫ r, (contract (J.1 (t,r)) (sliceChartMetricTangent c p V r) +
        J.2 (t,r) * sliceChartScalarTangent V r) * ρ r) 0 := by
  let q := coordinates 2 y
  let p : FieldInput := (q,B.w q)
  let line (s : ℝ) := q + s • coordinates 2 v
  let graph (s : ℝ) : FieldInput := (line s, B.w (line s))
  let V := stationarySliceChartDirection B y v
  have h0 : line 0 = q := by simp [line]
  have hp0 : graph 0 = p := by simp [graph,h0,p]
  have hline : HasDerivAt line (coordinates 2 v) 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const (coordinates 2 v)).const_add q)
  have hq : q ∈ Metric.ball 0 B.radius := reading_coordinates_ball B hy
  have hW := (B.graph_analytic q hq).differentiableAt.hasFDerivAt
  have hG : HasDerivAt graph V 0 :=
    hline.prodMk (hW.comp_hasDerivAt_of_eq (0 : ℝ) hline h0.symm)
  have hF := (strongSliceReading_contDiff c J t ρ hm hs).differentiable (by simp) p
  have hd := hF.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hG hp0.symm
  rw [strongSliceReading_fderiv_eq_chart_tangent] at hd
  apply hd.congr_of_eventuallyEq
  apply Eventually.of_forall
  intro s
  let u := y + s • v
  have hu : SmoothEnergy u := fun m => x_add (hys m) (x_smul s (hv m))
  have hcoord : coordinates 2 u = line s := by
    rw [show u = y+s • v from rfl, coordinates_add (hys 2) (x_smul s (hv 2)),
      coordinates_smul s (hv 2)]
  change (∫ r, (contract (J.1 (t,r)) (liftMetric c u (B.lift u) r) +
    J.2 (t,r) * position u sc r) * ρ r) = strongSliceReading c J t ρ hm hs (graph s)
  rw [show graph s = (coordinates 2 u, B.w (coordinates 2 u)) by simp only [graph,hcoord]]
  exact (strongSliceReading_eq c J t ρ hm hs hu (B.w (coordinates 2 u))).symm

end QG.Scalar.Fields
