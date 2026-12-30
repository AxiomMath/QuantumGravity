import QG.Scalar.Geometry.Spacetime.HarmonicSpatialCurvature

/-! The spatial metric velocity on a harmonic patch of an actual solved wait. -/

noncomputable section
open Filter Set Matrix
open scoped ContDiff Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical QG.Canonical.CommonDevelopment Gauge
open QG.Geometry (lieMetric)

/-- The actual comparison wait supplies the derivatives and ADM rate needed
by the pulled-back spatial curvature identity. -/
theorem comparisonWait_pullMetric_spatial_time_jet {c : Constants} {x : Realized c}
    (e : QG.Canonical.Background x) {y : Amp} {δ t : ℝ} (hy : SmoothEnergy y)
    (hsize : xNorm 6 y ≤ δ) (hδ : δ ∈ Ioc 0 e.small) (ht : t ∈ comparisonTimes e δ)
    {Y : Four → Four} {r : Space3} {P : Space3 → Space3}
    (hY : ContDiffAt ℝ 2 Y (0,r)) (hP : DifferentiableAt ℝ P r)
    (hSlice : (fun w : Space3 => Y (0,w)) =ᶠ[𝓝 r] fun w => (t,P w))
    (hNorm : let a := e.lift (e.flow y t)
      (fun w : Space3 => fderiv ℝ Y (0,w) (1,0)) =ᶠ[𝓝 r]
        fun w => admUnitNormal (1 + a.2.1 (P w))
          (WithLp.toLp 2 fun j : Axis => a.2.2 j (P w))) (i j : Axis) :
    let A := comparisonWait e y δ t ht
    HasDerivAt (fun s => pullMetric Y A.metric (s,r) i.succ j.succ)
      (2 * tensorPair (A.cauchy.curvature (P r)) (fderiv ℝ P r (axis i)) (fderiv ℝ P r (axis j))) 0 := by
  intro A
  let a := e.lift (e.flow y t)
  let N : Space3 → ℝ := fun w => 1 + a.2.1 w
  let V : Space3 → Space3 := fun w => WithLp.toLp 2 (fun j : Axis => a.2.2 j w)
  let p : Four := (t,P r)
  let h := spatialMetric c (e.flow y t) a
  have hSolved := comparisonWait_solved e hy hsize hδ ht
  have hOpen := hSolved.times_open.prod (isOpen_univ : IsOpen (univ : Set Space3))
  have hp : p ∈ A.times ×ˢ (univ : Set Space3) := ⟨ht,mem_univ _⟩
  have hDiff (i j : Index) : DifferentiableAt ℝ (fun q => A.metric q i j) p :=
    ((hSolved.metric_smooth i j).contDiffAt (hOpen.mem_nhds hp)).differentiableAt (by simp)
  obtain ⟨hflow,_,_⟩ := e.evolution y δ hy hsize hδ
  obtain ⟨hb,hs,_⟩ := hflow.2 t (Ioo_subset_Icc_self ht)
  obtain ⟨hPos, hN, _, _⟩ := (e.constrained _ hb hs).1.margins (P r)
  obtain ⟨I, hI, hInc, hSmooth⟩ := (e.regularSlices y δ hy hsize hδ).smooth
  have htI := hInc (Ioo_subset_Icc_self ht)
  have hdI : I ×ˢ univ ∈ 𝓝 p := (hI.prod isOpen_univ).mem_nhds ⟨htI,mem_univ _⟩
  have hSliceDiff : DifferentiableAt ℝ (fun w : Space3 => ((t,w) : Four)) (P r) :=
    ((hasFDerivAt_const t (P r)).prodMk (hasFDerivAt_id (P r))).differentiableAt
  have hND : DifferentiableAt ℝ N (P r) := by
    have hd := ((hSmooth.lapse.contDiffAt hdI).differentiableAt (by simp)).comp (P r) hSliceDiff
    exact (differentiableAt_const (c := (1 : ℝ))).add hd
  have hVD (j : Axis) : DifferentiableAt ℝ (fun w => V w j) (P r) :=
    (((hSmooth.shift j).contDiffAt hdI).differentiableAt (by simp)).comp (P r) hSliceDiff
  have hV : DifferentiableAt ℝ V (P r) := by
    exact (EuclideanSpace.equiv Axis ℝ).symm.differentiableAt.comp (P r)
      (differentiableAt_pi.mpr hVD)
  have hBlock : (fun w => Matrix.of fun i j : Axis => A.metric (t,w) i.succ j.succ) = h := rfl
  have hSymm : (h (P r)).IsSymm := Matrix.isHermitian_iff_isSymm.mp hPos.1
  have hRate (i j : Axis) : HasDerivAt (fun s => A.metric (s,P r) i.succ j.succ)
      (2 * N (P r) * A.cauchy.curvature (P r) i j + lieMetric h (fun k w => V w k) i j (P r)) t :=
    (comparisonWait_velocities e hy hsize hδ ht (P r)).metricADM i j
  exact pullMetric_spatial_time_jet_of_ADM hY hP hSlice hNorm hN hND hV hDiff
    (by rw [congrFun hBlock]; exact hSymm) rfl (by rw [hBlock]; exact hRate) i j

end QG.Scalar.Geometry
