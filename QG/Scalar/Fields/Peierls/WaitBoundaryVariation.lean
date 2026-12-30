import QG.Scalar.Fields.Peierls.WaitBoundaryADM

/-! ADM coefficient variations of a covariant metric direction. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel
open QG.Scalar.Geometry.ADM
open private shiftFrame_col_space from QG.Scalar.Geometry.Spacetime.ADMFrame
open private matrix_inv_smoothAt from QG.Scalar.Geometry.Spacetime.FrameCurvature

/-- Spatial metric variation in the given coordinates. -/
def boundarySpatialVariation (m : Metric4) (q : Four) : Mat3 := spatialBlock (m q)

/-- Lapse variation obtained from the normal-normal metric slot. -/
def boundaryLapseVariation (N : Function4) (V : Axis → Function4) (m : Metric4)
    (q : Four) : ℝ := -(frameMetric m (admFrame V) q 0 0) / (2 * N q)

/-- Shift variation obtained by raising the mixed normal-spatial slot. -/
def boundaryShiftVariation (h : Four → Mat3) (V : Axis → Function4) (m : Metric4)
    (i : Axis) (q : Four) : ℝ :=
  ((h q)⁻¹ *ᵥ fun j => frameMetric m (admFrame V) q j.succ 0) i

private theorem frameMetric_adm_spatial (m : Metric4) (V : Axis → Function4)
    (q : Four) (i j : Axis) :
    frameMetric m (admFrame V) q i.succ j.succ = spatialBlock (m q) i j := by
  let Q := admFrame V q
  change ((Qᵀ * m q) * Q) i.succ j.succ = _
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  have hcol (k : Axis) : (fun a => Q a k.succ) = Pi.single k.succ 1 :=
    shiftFrame_col_space _ k
  simp only [show ∀ a, Q a j.succ = (Pi.single j.succ 1 : Form4) a from congrFun (hcol j),
    show ∀ a, Q a i.succ = (Pi.single i.succ 1 : Form4) a from congrFun (hcol i),
    Pi.single_apply, mul_ite, ite_mul, mul_one, one_mul, mul_zero,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

/-- An arbitrary symmetric covariant direction is the ADM frame variation
with the recovered spatial metric, lapse and shift directions. -/
theorem frameMetric_eq_admFrameVariation {h : Four → Mat3} {N : Function4}
    {V : Axis → Function4} {m : Metric4} {q : Four}
    (hh : (h q).PosDef) (hn : N q ≠ 0) (hm : (m q).IsSymm) :
    frameMetric m (admFrame V) q =
      admFrameVariation h N (boundaryLapseVariation N V m) (boundaryShiftVariation h V m)
        (boundarySpatialVariation m) q := by
  let Q := admFrame V q
  let B := frameMetric m (admFrame V) q
  let w (j : Axis) := B j.succ 0
  let δV := (h q)⁻¹ *ᵥ w
  have hv : h q *ᵥ δV = w := by
    dsimp only [δV]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hh.det_pos.ne'),
      Matrix.one_mulVec]
  have hB : B.IsSymm := by
    change ((Qᵀ * m q) * Q)ᵀ = (Qᵀ * m q) * Q
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hm.eq, Matrix.mul_assoc]
  ext i j
  refine Fin.cases (fun j => ?_) (fun i j => ?_) i j
  · refine Fin.cases ?_ (fun j => ?_) j
    · change B 0 0 = -2 * N q * (-B 0 0 / (2 * N q))
      field_simp [hn]
    · change B 0 j.succ = (h q *ᵥ δV) j
      rw [hv, hB.apply j.succ 0]
  · refine Fin.cases ?_ (fun j => ?_) j
    · change w i = (h q *ᵥ δV) i
      rw [hv]
    · exact frameMetric_adm_spatial m V q i j

/-- The time boundary potential in the actual ADM coefficient variations of
an arbitrary symmetric covariant direction. -/
theorem einsteinBoundaryFlux_time_ADM_of_metric {c : Constants} {h : Four → Mat3}
    {N : Function4} {V : Axis → Function4} {m : Metric4} {p : Four}
    (H : RegularADM h N V p) (hm : ContDiffAt ℝ 1 m p)
    (hs : ∀ᶠ q in 𝓝 p, (m q).IsSymm) :
    let δh := boundarySpatialVariation m
    let δN := boundaryLapseVariation N V m
    let δV := boundaryShiftVariation h V m
    let L := Matrix.of (lapseCurvature h V p)
    einsteinScalarBoundaryFlux c (admMetric h N V) 0 (m,0) 0 p =
      -(Real.sqrt (h p).det / (c.gamma * N p)) *
        (shiftVariationDivergence h δV p + (∑ i, d4 N i.succ p * δV i p) / N p -
          dot3 ((h p)⁻¹ * L * (h p)⁻¹) (δh p) +
          (2 * δN p / N p) * dot3 (h p)⁻¹ L -
          normalD V (fun q => dot3 (h q)⁻¹ (δh q)) p) := by
  dsimp only
  have hq : ContDiffAt ℝ 1 (admFrame V) p := H.frame.of_le (by norm_num)
  have hqt : ContDiffAt ℝ 1 (fun q => (admFrame V q)ᵀ) p :=
    contDiffAt_metric_iff.mpr fun i j => contDiffAt_metric_iff.mp hq j i
  have hB : ContDiffAt ℝ 1 (frameMetric m (admFrame V)) p := (hqt.mul hm).mul hq
  have hBi := contDiffAt_metric_iff.mp hB
  have hN := (H.lapse.of_le (show 1 ≤ 2 by norm_num)).differentiableAt one_ne_zero
  have hn := H.positive.self_of_nhds.2.ne'
  have hδN : DifferentiableAt ℝ (boundaryLapseVariation N V m) p := by
    unfold boundaryLapseVariation
    have hden : DifferentiableAt ℝ (fun q => 2 * N q) p := hN.const_mul 2
    have hi : DifferentiableAt ℝ (fun q => (2 * N q)⁻¹) p :=
      ((hasFDerivAt_inv (mul_ne_zero two_ne_zero hn)).comp p hden.hasFDerivAt).differentiableAt
    simp only [div_eq_mul_inv]
    change DifferentiableAt ℝ
      ((-fun q => frameMetric m (admFrame V) q 0 0) * (fun q => (2 * N q)⁻¹)) p
    exact ((hBi 0 0).differentiableAt one_ne_zero).neg.mul hi
  have hδV (i : Axis) : DifferentiableAt ℝ (boundaryShiftVariation h V m i) p := by
    have hH := contDiffAt_mat3_iff.mp H.spatial_inv
    unfold boundaryShiftVariation Matrix.mulVec dotProduct
    exact DifferentiableAt.fun_sum fun j _ =>
      ((hH i j).differentiableAt (by norm_num)).mul ((hBi j.succ 0).differentiableAt one_ne_zero)
  have hδh (i j : Axis) : DifferentiableAt ℝ (fun q => boundarySpatialVariation m q i j) p :=
    ((contDiffAt_metric_iff.mp hm) i.succ j.succ).differentiableAt one_ne_zero
  apply einsteinBoundaryFlux_time_ADM H hm hs hδN hδV hδh
  filter_upwards [H.positive, hs] with q hq hsq using
    frameMetric_eq_admFrameVariation hq.1 hq.2.ne' hsq

end QG.Scalar.Fields
