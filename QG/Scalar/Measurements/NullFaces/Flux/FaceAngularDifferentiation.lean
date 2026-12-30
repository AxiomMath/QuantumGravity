import QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciHarmonic
import QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadialProjection

/-! Joint radial and angular regularity for the sphere adjoints on a closed ray. -/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped Classical ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {d : ℝ} {f : ℝ × Space3 → ℝ}

/-- Only smooth germs along the physical spheres are used. -/
def FaceAngularSmooth (d : ℝ) (f : ℝ × Space3 → ℝ) : Prop :=
  ∀ r ∈ Icc 0 d, ∀ n : Angle, ∀ m : ℕ, ContDiffAt ℝ m f (r,n.val)

theorem FaceAngularSmooth.coord (d : ℝ) (i : Axis) :
    FaceAngularSmooth d (fun p => p.2 i) := by
  intro r _ n m
  exact ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt).comp _ contDiffAt_snd

private theorem smooth_partial (h : FaceAngularSmooth d f) (i : Axis) :
    FaceAngularSmooth d (fun p => partialD (fun n => f (p.1,n)) i p.2) := by
  intro r hr n m
  have h' : ContDiffAt ℝ (m+1 : ℕ)
      (Function.uncurry (fun (p : ℝ × Space3) (y : Space3) => f (p.1,y)))
      ((r,n.val),n.val) :=
    (h r hr n (m+1)).comp (f := fun p : (ℝ × Space3) × Space3 => (p.1.1,p.2))
      ((r,n.val),n.val) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact (ContDiffAt.fderiv (f := fun (p : ℝ × Space3) (y : Space3) => f (p.1,y))
    (g := Prod.snd) (m := (m : ℕ∞ω)) h' contDiffAt_snd (by norm_cast)).clm_apply
      contDiffAt_const

private theorem smooth_spherePartial (h : FaceAngularSmooth d f) (i : Axis) :
    FaceAngularSmooth d (fun p => flatFaceSpherePartial (fun n => f (p.1,n)) i p.2) := by
  intro r hr n m
  exact (smooth_partial h i r hr n m).sub ((FaceAngularSmooth.coord d i r hr n m).mul
    (ContDiffAt.sum fun j _ => (FaceAngularSmooth.coord d j r hr n m).mul
      (smooth_partial h j r hr n m)))

theorem faceAngular_div {V : Axis → ℝ × Space3 → ℝ}
    (h : ∀ i, FaceAngularSmooth d (V i)) :
    FaceAngularSmooth d (fun p => flatFaceSphereDiv (fun i n => V i (p.1,n)) p.2) := by
  intro r hr n m
  exact (ContDiffAt.sum fun i _ => smooth_spherePartial (h i) i r hr n m).sub
    (contDiffAt_const.mul (ContDiffAt.sum fun i _ =>
      (FaceAngularSmooth.coord d i r hr n m).mul (h i r hr n m)))

def faceAngularLaplacian (f : ℝ × Space3 → ℝ) (p : ℝ × Space3) :=
  flatFaceSphereDiv (fun i => flatFaceSpherePartial (fun n => f (p.1,n)) i) p.2

theorem FaceAngularSmooth.laplacian (h : FaceAngularSmooth d f) :
    FaceAngularSmooth d (faceAngularLaplacian f) :=
  faceAngular_div (V := fun i p => flatFaceSpherePartial (fun n => f (p.1,n)) i p.2)
    (smooth_spherePartial h)

theorem FaceAngularSmooth.radial (h : FaceAngularSmooth d f) :
    FaceAngularSmooth d (fun p => fderiv ℝ f p (1,0)) := by
  intro r hr n m
  exact ((h r hr n (m+1)).fderiv_right (m := (m : ℕ∞ω)) (by norm_cast)).clm_apply
    contDiffAt_const

/-- Put a finite list of angular entries on one open neighbourhood
of the unit sphere, at fixed radius. -/
theorem faceAngular_neighbourhood {ι : Type} [Fintype ι] {v : ι → Function3}
    (m : ℕ) (h : ∀ i, ∀ n : Angle, ContDiffAt ℝ m (v i) n.val) :
    ∃ U, IsOpen U ∧ sphere (0 : Space3) 1 ⊆ U ∧ ∀ i, ContDiffOn ℝ m (v i) U := by
  refine ⟨{n | ∀ i, ContDiffAt ℝ m (v i) n},?_,fun n hn i => h i ⟨n,hn⟩,
    fun i n hn => (hn i).contDiffWithinAt⟩
  refine isOpen_iff_mem_nhds.mpr (fun n hn => ?_)
  exact eventually_all.mpr fun i => (hn i).eventually (by simp)

theorem FaceAngularSmooth.laplacian_read (h : FaceAngularSmooth d f)
    (H : Harmonics) (j : ModeIndex) (hj : 2 ≤ j.degree) {r : ℝ} (hr : r ∈ Icc 0 d) :
    readScalar H j (fun n => faceAngularLaplacian f (r,n)) =
      -(angular j * readScalar H j (fun n => f (r,n))) := by
  obtain ⟨U,hU,hS,hf⟩ := faceAngular_neighbourhood (v := fun (_ : Unit) n => f (r,n))
    2 (fun _ n => (h r hr n 2).comp (f := fun y : Space3 => (r,y)) n.val
      (contDiffAt_const.prodMk contDiffAt_id))
  exact flatFaceSphereLaplacian_read (f := fun y => f (r,y)) hU hS H j hj (hf ())

end QG.Scalar.Measurements.Stations
