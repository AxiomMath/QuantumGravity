import QG.Scalar.Fields.Reconstruction.StrongMetricSourceCoeff
import QG.Scalar.Fields.Reconstruction.SourcedVariation
import QG.Scalar.Geometry.Dirichlet.FieldMargins
import Mathlib.Topology.Instances.Matrix

/-! Uniform flat metric margins in the sourced strong chart. -/

noncomputable section
open Filter Set Matrix
open scoped Topology

namespace QG.Scalar.Fields
open ScalarModel QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

private theorem coefficient_uniform_close {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → Function3} (hf : Coefficient f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝 0, ∀ r, ‖f z r - f 0 r‖ < ε := by
  obtain ⟨a,u,ha,hu,hu₀,he⟩ := hf
  let P := scalarDerivativeBCF [] (by simp)
  have hC : ContinuousAt (fun z => ‖a z - a 0‖ + ‖P (u z)‖) 0 :=
    (ha.continuousAt.sub continuousAt_const).norm.add (P.continuous.continuousAt.comp hu.continuousAt).norm
  have h := hC.eventually (gt_mem_nhds (show ‖a 0 - a 0‖ + ‖P (u 0)‖ < ε by
    simpa only [hu₀, sub_self, map_zero, norm_zero, zero_add] using hε))
  filter_upwards [he,h] with z hz hnear r
  rw [hz r, he.self_of_nhds r, hu₀, map_zero, add_zero, add_sub_right_comm]
  exact (norm_add_le _ _).trans_lt
    ((add_le_add_right ((P (u z)).norm_coe_le_norm r) _).trans_lt hnear)

private theorem flatTensor_det_neg : (assemble (1 : Mat3) 1 0).det < 0 := by
  rw [vacuum_assemble, Matrix.det_diagonal, Fin.prod_univ_succ]
  norm_num [metricVacuumDiagonal]

/-- The metric margins persist on one norm ball independent of the time
slice and source. Symmetry is required only for the physical positive block. -/
theorem realizeAux_sourced_margins (c : Constants) :
    ∃ R > 0, ∀ (y : Amp) (p : Auxiliary 2) (s : MetricSourceCoordinates),
      SmoothEnergy y → xNorm 2 y + ‖s‖ + ‖p‖ < R →
      (∀ r, (metricSourceValue s r).IsSymm) →
      ∀ r, (spatialMetric c y (realizeAux p) r).PosDef ∧ 0 < 1 + (realizeAux p).2.1 r ∧
        (spatialBlock (liftMetric c y (realizeAux p) r + metricSourceValue s r)).PosDef ∧
        (liftMetric c y (realizeAux p) r + metricSourceValue s r).det < 0 := by
  obtain ⟨d,hd,hmetric⟩ := small_metric_bounds
  let g₀ : Tensor := assemble (1 : Mat3) 1 0
  let g₀' : Index → Index → ℝ := fun i j => g₀ i j
  have hc : Continuous (fun g : Index → Index → ℝ => (Matrix.of g).det) :=
    (continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)).matrix_det
  have hdet : ∀ᶠ g : Index → Index → ℝ in 𝓝 g₀', (Matrix.of g).det < 0 :=
    hc.continuousAt.eventually (gt_mem_nhds flatTensor_det_neg)
  obtain ⟨e,he,hball⟩ := Metric.eventually_nhds_iff.mp hdet
  let ε := min d e
  have hε : 0 < ε := lt_min hd he
  have hclose : ∀ᶠ z : StrongMetricInput in 𝓝 0, ∀ i j r,
      ‖strongSourceMetric c z r i j - g₀ i j‖ < ε := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    simpa only [strongSourceMetric_zero] using
      (coefficient_uniform_close (sourceMetricCoefficient c i j) hε)
  obtain ⟨a,ha,hentries⟩ := Metric.eventually_nhds_iff.mp hclose
  obtain ⟨b,hb,hmargins⟩ := realizeAux_stationary_margins c
  refine ⟨min a b, lt_min ha hb, fun y p s hy hsz hsym r => ?_⟩
  let z : StrongMetricInput := ((coordinates 2 y, p), s)
  have hx : 0 ≤ xNorm 2 y := xNorm_nonneg 2 y
  have hsum : xNorm 2 y + ‖p‖ ≤ xNorm 2 y + ‖s‖ + ‖p‖ := by
    linarith only [norm_nonneg s]
  have hz : dist z 0 < a := by
    rw [dist_zero_right, Prod.norm_def, Prod.norm_def]
    have hy' := coordinates_norm_le_xNorm (hy 2)
    exact (max_le (max_le (hy'.trans (by linarith only [norm_nonneg s,norm_nonneg p])) (by linarith only [hx,norm_nonneg s]))
      (by linarith only [hx,norm_nonneg p])).trans_lt (hsz.trans_le (min_le_left _ _))
  obtain ⟨hsp,hn,_,_⟩ := hmargins y p hy ((hsum.trans_lt hsz).trans_le (min_le_right _ _)) r
  let g := liftMetric c y (realizeAux p) r + metricSourceValue s r
  have hg : strongSourceMetric c z r = g := strongSourceMetric_recover c hy p s r
  have hentry (i j : Index) : ‖g i j - g₀ i j‖ < ε := by
    rw [← hg]
    exact hentries hz i j r
  let g' : Index → Index → ℝ := fun i j => g i j
  have hgd : dist g' g₀' < e := by
    rw [dist_eq_norm, pi_norm_lt_iff he]
    intro i
    rw [pi_norm_lt_iff he]
    intro j
    exact (hentry i j).trans_le (min_le_right _ _)
  have hblock : (spatialBlock g).IsSymm := by
    have hs : (spatialMetric c y (realizeAux p) r).IsSymm := Matrix.isHermitian_iff_isSymm.mp hsp.1
    have hadd := hs.add ((hsym r).submatrix Fin.succ)
    change (spatialBlock (liftMetric c y (realizeAux p) r) + spatialBlock (metricSourceValue s r)).IsSymm
    rwa [liftMetric, Energy.spatialBlock_assemble]
  have he' (i j : Axis) : ‖spatialBlock g i j - kr i j‖ < d := by
    change ‖g i.succ j.succ - kr i j‖ < d
    have hi := (hentry i.succ j.succ).trans_le (min_le_left _ _)
    simpa only [g₀, assemble, Fin.cases_succ, Matrix.of_apply, Matrix.one_apply, kr] using hi
  obtain ⟨hlo,_⟩ := hmetric _ hblock he'
  refine ⟨hsp, hn, ?_, hball hgd⟩
  have hI : ((2 : ℝ)⁻¹ • (1 : Mat3)).PosDef := Matrix.PosDef.one.smul (by norm_num)
  simpa only [sub_add_cancel] using hlo.add hI

end QG.Scalar.Fields
