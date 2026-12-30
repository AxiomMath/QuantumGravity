import QG.Scalar.Fields.Peierls.WaitBoundaryFrame
import QG.Scalar.Fields.Slices.ADMFrameBoundary
import QG.Scalar.Fields.Slices.WaitSourceTrace

/-! The time boundary potential in the ADM shift frame. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel
open QG.Scalar.Geometry.ADM
open private contract_frame from QG.Scalar.Geometry.Spacetime.ADMGauss
open private covariantMetricVariation_symm from QG.Scalar.Fields.Peierls.ScalarWaveVariation

private theorem frame_covariant_contraction {g m Q : Metric4} {p : Four}
    (hg : (g p).IsSymm) (hm : ContDiffAt ℝ 1 m p) (hQ : ContDiffAt ℝ 1 Q p)
    (hdet : IsUnit (Q p).det) :
    (∑ i, ∑ j, (frameMetric g Q p)⁻¹ i j *
      frameCovariantVariation g Q (frameMetric m Q) i p 0 j) =
        ∑ b, Q p b 0 * (∑ i, ∑ j, (g p)⁻¹ i j * covariantMetricVariation g m p i b j) := by
  let T : Tensor := Matrix.of fun i j => ∑ b, Q p b 0 * covariantMetricVariation g m p i b j
  have hs (i j : Index) :
      frameCovariantVariation g Q (frameMetric m Q) i p 0 j = ((Q p)ᵀ * T * Q p) i j := by
    have he := congrArg (fun A : Tensor => A 0 j) (frame_covariantMetricVariation (g := g) hm hQ hdet i)
    change frameCovariantVariation g Q (frameMetric m Q) i p 0 j = _ at he
    rw [he]
    simp only [T, Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => by ring
  simp_rw [hs]
  change contract ((Q p)ᵀ * g p * Q p)⁻¹ ((Q p)ᵀ * T * Q p) = _
  rw [contract_frame _ _ _ hdet hg]
  simp only [contract, T, Matrix.of_apply, Finset.mul_sum]
  calc
    _ = ∑ i, ∑ b, ∑ j, (g p)⁻¹ i j * (Q p b 0 * covariantMetricVariation g m p i b j) := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      refine Finset.sum_congr rfl fun i _ => ?_
      exact Finset.sum_congr rfl fun j _ => by ring

private theorem frame_trace_normal {g m : Metric4} {V : Axis → Function4}
    {p : Four} (hg : ∀ᶠ q in 𝓝 p, (g q).IsSymm) :
    normalD V (fun q => contract (frameMetric g (admFrame V) q)⁻¹
        (frameMetric m (admFrame V) q)) p =
      ∑ b, admFrame V p b 0 * d4 (fun q => contract (g q)⁻¹ (m q)) b p := by
  have he : (fun q => contract (frameMetric g (admFrame V) q)⁻¹
        (frameMetric m (admFrame V) q)) =ᶠ[𝓝 p]
      fun q => contract (g q)⁻¹ (m q) := hg.mono fun q hq =>
        contract_frame _ _ _ (shiftFrame_isUnit_det _) hq
  unfold normalD
  simp only [d4, he.fderiv_eq]
  rw [Fin.sum_univ_succ (n := 3)]
  change _ - _ = 1 * _ + ∑ j : Axis, -V j p * _
  simp only [one_mul, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]

private theorem trace_covariantMetricVariation {g m : Metric4} {p : Four}
    (hg : ContDiffAt ℝ 1 g p) (hm : ContDiffAt ℝ 1 m p)
    (hdet : IsUnit (g p).det) (hs : ∀ᶠ q in 𝓝 p, (g q).IsSymm) (b : Index) :
    d4 (fun q => contract (g q)⁻¹ (m q)) b p =
      ∑ i, ∑ j, (g p)⁻¹ i j * covariantMetricVariation g m p b i j := by
  rw [metricTraceDerivative hg hm hdet hs]
  unfold contract
  rw [show covariantTensorDerivativeMatrix g m b p = covariantMetricVariation g m p b by
    unfold covariantTensorDerivativeMatrix covariantMetricVariation
    noncomm_ring]

private theorem frameCovariantVariation_congr {g Q A B : Metric4} {p : Four}
    (hAB : A =ᶠ[𝓝 p] B) (i : Index) :
    frameCovariantVariation g Q A i p = frameCovariantVariation g Q B i p := by
  unfold frameCovariantVariation frameD
  simp only [hAB.self_of_nhds, matrixD_congr_at hAB]

/-- The metric time potential expressed using the lapse-scaled normal
and the ADM variation of the shift and spatial metric. -/
theorem einsteinBoundaryFlux_time_ADM {c : Constants} {h δh : Four → Mat3}
    {N δN : Function4} {V δV : Axis → Function4} {m : Metric4} {p : Four}
    (H : RegularADM h N V p) (hm : ContDiffAt ℝ 1 m p)
    (hms : ∀ᶠ q in 𝓝 p, (m q).IsSymm)
    (hδN : DifferentiableAt ℝ δN p) (hδV : ∀ i, DifferentiableAt ℝ (δV i) p)
    (hδh : ∀ i j, DifferentiableAt ℝ (fun q => δh q i j) p)
    (hframe : frameMetric m (admFrame V) =ᶠ[𝓝 p] admFrameVariation h N δN δV δh) :
    let L := Matrix.of (lapseCurvature h V p)
    einsteinScalarBoundaryFlux c (admMetric h N V) 0 (m,0) 0 p =
      -(Real.sqrt (h p).det / (c.gamma * N p)) *
        (shiftVariationDivergence h δV p + (∑ i, d4 N i.succ p * δV i p) / N p -
          dot3 ((h p)⁻¹ * L * (h p)⁻¹) (δh p) +
          (2 * δN p / N p) * dot3 (h p)⁻¹ L -
          normalD V (fun q => dot3 (h q)⁻¹ (δh q)) p) := by
  dsimp only
  let g := admMetric h N V
  let Q := admFrame V
  let B (b : Index) := ∑ i, ∑ j, (g p)⁻¹ i j * covariantMetricVariation g m p i b j
  let T (b : Index) := ∑ i, ∑ j, (g p)⁻¹ i j * covariantMetricVariation g m p b i j
  have hsym (i j b : Index) : covariantMetricVariation g m p i j b =
      covariantMetricVariation g m p i b j :=
    (covariantMetricVariation_symm hms g i).apply b j
  rw [einsteinBoundaryFlux_eq_covariant H.symmetry hms H.metric_unit]
  have hBs (b : Index) : (∑ i, ∑ j, (g p)⁻¹ i j * covariantMetricVariation g m p i j b) = B b :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      congrArg ((g p)⁻¹ i j * ·) (hsym i j b)
  change massElement (g p) / c.gamma *
    (∑ b, (g p)⁻¹ 0 b * ((∑ i, ∑ j, (g p)⁻¹ i j * covariantMetricVariation g m p i j b) - T b)) = _
  simp_rw [hBs]
  change massElement (g p) / c.gamma * ((g p)⁻¹ *ᵥ (B - T)) 0 = _
  have hp := H.positive.self_of_nhds.1
  have hn := H.positive.self_of_nhds.2
  have hInv : ((g p)⁻¹ *ᵥ (B - T)) 0 = -((∑ b, Q p b 0 * (B b - T b)) / N p) / N p := by
    change ((assemble (h p) (N p) (fun i => V i p))⁻¹ *ᵥ (B - T)) 0 = _
    rw [inv_assemble_mulVec _ _ _ hp hn]
    simp only [Fin.cases_zero, Pi.sub_apply]
    congr 3
    rw [Fin.sum_univ_succ (n := 3)]
    change _ - _ = 1 * _ + ∑ j : Axis, -V j p * _
    simp only [one_mul, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
  have hG : ContDiffAt ℝ 1 g p := H.metric.of_le (by norm_num)
  have hTrace : normalD V (fun q => contract (frameMetric g Q q)⁻¹ (frameMetric m Q q)) p =
      ∑ b, Q p b 0 * T b := by
    rw [frame_trace_normal H.symmetry]
    exact Finset.sum_congr rfl fun b _ =>
      congrArg (Q p b 0 * ·) (trace_covariantMetricVariation hG hm H.metric_unit H.symmetry b)
  have hB := frame_covariant_contraction H.symmetry.self_of_nhds hm
    (H.frame.of_le (show 1 ≤ 2 by norm_num)) (shiftFrame_isUnit_det fun i => V i p)
  change _ = ∑ b, Q p b 0 * B b at hB
  have hContract : (∑ b, Q p b 0 * (B b - T b)) =
      (∑ i, ∑ j, (frameMetric g Q p)⁻¹ i j *
        frameCovariantVariation g Q (admFrameVariation h N δN δV δh) i p 0 j) -
      normalD V (fun q => contract (frameMetric g Q q)⁻¹
        (admFrameVariation h N δN δV δh q)) p := by
    have he : (fun q => contract (frameMetric g Q q)⁻¹ (frameMetric m Q q)) =ᶠ[𝓝 p]
        fun q => contract (frameMetric g Q q)⁻¹ (admFrameVariation h N δN δV δh q) :=
      hframe.mono fun q hq => congrArg (contract (frameMetric g Q q)⁻¹) hq
    simp_rw [frameCovariantVariation_congr hframe] at hB
    have heD : normalD V (fun q => contract (frameMetric g Q q)⁻¹ (frameMetric m Q q)) p =
        normalD V (fun q => contract (frameMetric g Q q)⁻¹
          (admFrameVariation h N δN δV δh q)) p := by
      simp only [normalD, d4, he.fderiv_eq]
    rw [heD] at hTrace
    calc
      _ = (∑ b, Q p b 0 * B b) - (∑ b, Q p b 0 * T b) := by
        simp only [mul_sub, Finset.sum_sub_distrib]
      _ = _ := congrArg₂ (· - ·) hB.symm hTrace.symm
  rw [hInv, hContract, H.frameBoundaryContraction hδN hδV hδh]
  change massElement (assemble (h p) (N p) (fun i => V i p)) / _ * _ = _
  rw [massElement_assemble _ _ _ hp hn]
  field_simp [hn.ne']

end QG.Scalar.Fields
