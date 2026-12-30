import QG.Scalar.Fields.Slices.SliceCompactLoad
import QG.Scalar.Fields.Slices.SliceAdjointInverse

/-! The strong stationary Hessian restores the inhomogeneous auxiliary
constraint and gives the corresponding reduced source. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace QG.Scalar.Fields
open ScalarModel Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1600000

private theorem stationaryChart_actionBall {c : Constants} (B : StationaryEnergy c) {y : Amp}
    (hy : inBall B.radius y) :
    (coordinates 2 y, B.w (coordinates 2 y)) ∈ Metric.ball (0 : FieldInput) (2 * B.radius) := by
  rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
  exact (max_le ((coordinates_norm_le_xNorm hy.1).trans
    (le_add_of_nonneg_right (norm_nonneg _)))
    (le_add_of_nonneg_left (xNorm_nonneg 2 y))).trans_lt (B.graph_in_action y hy)

/-- A homogeneous strong chart tangent solves the auxiliary equation
at every smooth free direction. -/
theorem stationaryChart_auxiliary_hessian {c : Constants} (B : StationaryEnergy c)
    {y v : Amp} (hy : inBall B.radius y) (hys : SmoothEnergy y) (hv : SmoothEnergy v)
    (u : Auxiliary 2) :
    let q := coordinates 2 y
    let p := (q,B.w q)
    let z := coordinates 2 v
    fderiv ℝ (fderiv ℝ B.A) p (z,fderiv ℝ B.w q z) (0,u) = 0 := by
  dsimp only
  let q := coordinates 2 y
  let z := coordinates 2 v
  let p : FieldInput := (q, B.w q)
  let line (s : ℝ) : Phase := q + s • z
  let graph (s : ℝ) : FieldInput := (line s, B.w (line s))
  have hzero : line 0 = q := by simp [line]
  have hg0 : graph 0 = p := by simp only [graph, hzero, p]
  have hline : HasDerivAt line z 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const z).const_add q
  have hw : HasFDerivAt B.w (fderiv ℝ B.w q) (line 0) := by
    rw [hzero]
    exact (B.graph_analytic q (reading_coordinates_ball B hy)).differentiableAt.hasFDerivAt
  have hg : HasDerivAt graph ((z, fderiv ℝ B.w q z) : FieldInput) 0 :=
    hline.prodMk (hw.comp_hasDerivAt 0 hline)
  have hA₂ : ContDiffAt ℝ 2 B.A p := (B.action_analytic p (stationaryChart_actionBall B hy)).contDiffAt
  have hA₁ : ContDiffAt ℝ 1 (fderiv ℝ B.A) p := hA₂.fderiv_right le_rfl
  have hA : HasFDerivAt (fderiv ℝ B.A) (fderiv ℝ (fderiv ℝ B.A) p) p :=
    (hA₁.differentiableAt one_ne_zero).hasFDerivAt
  let U : FieldInput := (0, u)
  let V : FieldInput := (z, fderiv ℝ B.w q z)
  have hComp : HasDerivAt (fun s => fderiv ℝ B.A (graph s))
      (fderiv ℝ (fderiv ℝ B.A) p V) 0 := by
    simpa only [Function.comp_def, V] using
      (HasFDerivAt.comp_hasDerivAt_of_eq (l := fderiv ℝ B.A)
        (l' := fderiv ℝ (fderiv ℝ B.A) p) (0 : ℝ) hA hg hg0.symm)
  have hD : HasDerivAt (fun s => fderiv ℝ B.A (graph s) U)
      (fderiv ℝ (fderiv ℝ B.A) p V U) 0 := by
    have h := hComp.clm_apply (hasDerivAt_const (0 : ℝ) U)
    rwa [map_zero, add_zero] at h
  have hsta : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 (0 : ℝ)] fun s => fderiv ℝ B.A (graph s) U := by
    filter_upwards [energy_ray_ball hy (hv 2)] with s hs
    have hc : coordinates 2 (y+s • v) = line s := by
      rw [coordinates_add hy.1 (x_smul s (hv 2)), coordinates_smul s (hv 2)]
    have hsm : SmoothEnergy (y + s • v) := fun m => x_add (hys m) (x_smul s (hv m))
    have h := stationary_action_aux_fderiv B hs hsm u
    simpa only [hc, graph, U] using h.symm
  exact (hD.congr_of_eventuallyEq hsta).unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))

/-- The auxiliary response to the compact source is supplied by the
actual strong inverse. With the source subtracted in the Hamiltonian,
the corrected direction satisfies the forced auxiliary Hessian equation,
and its physical residual is the reduced slice differential with a minus sign. -/
theorem stationaryChart_compact_source_expansion {c : Constants} (B : StationaryEnergy c) :
    ∃ r > 0, r ≤ B.radius ∧ ∀ {y : Amp}, inBall r y → SmoothEnergy y →
      ∀ {g : Metric4} {φ : Function4} {I : Set ℝ} {J : Source}, CompleteSource g φ I J →
      ∀ (t : ℝ)
        (hm : ∀ i j, Integrable (sliceWeight J t
          (fun x => massElement (liftMetric c y (B.lift y) x)) i j))
        (hs : Integrable (sliceScalarWeight J t (fun x => massElement (liftMetric c y (B.lift y) x)))),
        let q := coordinates 2 y
        let p := (q,B.w q)
        let H := fderiv ℝ (fderiv ℝ B.A) p
        let L := strongSliceLoad B J t (fun x => massElement (liftMetric c y (B.lift y) x)) hm hs q
        let graph := fun z : Phase => ((z,fderiv ℝ B.w q z) : FieldInput)
        ∃ a : Auxiliary 2, (∀ v : Amp, SmoothEnergy v →
          ∀ u : Auxiliary 2, H (graph (coordinates 2 v) + ((0,a) : FieldInput)) (0,u) = L (0,u)) ∧
          (∀ v w : Amp, SmoothEnergy v → SmoothEnergy w →
            H (graph (coordinates 2 v) + ((0,a) : FieldInput)) (coordinates 2 w,0) - L (coordinates 2 w,0) =
              H (graph (coordinates 2 v)) (coordinates 2 w,0) - L (graph (coordinates 2 w))) := by
  obtain ⟨r,hr,hrB,hAdj⟩ := stationarySlice_aux_adjoint_near_vacuum B
  refine ⟨r,hr,hrB,?_⟩
  intro y hy hys g φ I J hJ t hm hs
  let q := coordinates 2 y
  let p := (q,B.w q)
  let H := fderiv ℝ (fderiv ℝ B.A) p
  let L := strongSliceLoad B J t (fun x => massElement (liftMetric c y (B.lift y) x)) hm hs q
  let G (z : Phase) : FieldInput := (z,fderiv ℝ B.w q z)
  have hyB : inBall B.radius y := ⟨hy.1,hy.2.trans_le hrB⟩
  obtain ⟨a,ha⟩ := hAdj hy hys L (strongSliceLoad_elliptic B hJ t hyB hys hm hs)
  have hA : ContDiffAt ℝ 2 B.A p := (B.action_analytic p (stationaryChart_actionBall B hyB)).contDiffAt
  have hH (z z' : FieldInput) : H z z' = H z' z := (hA.isSymmSndFDerivAt (by simp)).eq z z'
  have hG (w : Amp) (hw : SmoothEnergy w) (u : Auxiliary 2) :
      H (G (coordinates 2 w)) (0,u) = 0 := stationaryChart_auxiliary_hessian B hyB hys hw u
  refine ⟨a,?_ ,?_⟩
  · intro v hv u
    change H (G (coordinates 2 v) + ((0,a) : FieldInput)) (0,u) = L (0,u)
    rw [map_add, add_apply, hG v hv u, zero_add, hH (0,a) (0,u)]
    exact ha u
  · intro v w hv hw
    let z := coordinates 2 w
    let u := fderiv ℝ B.w q z
    change H (G (coordinates 2 v) + ((0,a) : FieldInput)) (z,0) - L (z,0) =
      H (G (coordinates 2 v)) (z,0) - L (G z)
    have hsplit : G z = (z,0) + (0,u) := by simp [G, u]
    have hres := hG w hw a
    change H (G z) (0,a) = 0 at hres
    rw [hsplit, map_add, add_apply, ha u] at hres
    rw [map_add, add_apply, hH (0,a) (z,0), hsplit, map_add]
    linarith only [hres]

end QG.Scalar.Fields
