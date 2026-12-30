import QG.Scalar.Measurements.Area.Focusing.AngularGreen
import QG.Scalar.Measurements.NullFaces.Charts.FaceKomarCut

/-! Angular integration by parts in the ambient Cartesian screen. -/

noncomputable section

open Filter MeasureTheory Metric Set QG.ScalarModel QG.Geometry
open QG.ScalarModel.Null (sphereGradient)
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private coordinate_partial coordinate_smooth rotationDeriv rotationDeriv_mul
  rotationDeriv_smooth rotationDeriv_solid_integral solid_continuous_integrable
  from QG.Scalar.Measurements.Area.Focusing.AngularGreen
open private faceSpatialCurrent_cutoff from QG.Scalar.Measurements.NullFaces.Charts.FaceKomarCut

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The derivative in the projected Cartesian coordinate direction on the unit sphere. -/
def flatFaceSpherePartial (f : Function3) (i : Axis) (n : Space3) : ℝ :=
  partialD f i n - n i * ∑ j : Axis, n j * partialD f j n

/-- The sphere divergence of the tangential projection of the ambient field.
The normal term accounts for differentiating the projection. -/
def flatFaceSphereDiv (v : Vector3) (n : Space3) : ℝ :=
  (∑ i : Axis, flatFaceSpherePartial (v i) i n) - 2 * ∑ i : Axis, n i * v i n

private theorem flatFaceSpherePartial_rotations (f : Function3) (i : Axis) {n : Space3}
    (hn : ‖n‖ = 1) :
    flatFaceSpherePartial f i n = ∑ j : Axis, n j * rotationDeriv j i f n := by
  have hN : (∑ j : Axis, n j ^ 2) = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq,hn,one_pow]
  unfold flatFaceSpherePartial rotationDeriv
  simp_rw [mul_sub,Finset.sum_sub_distrib,
    show ∀ j : Axis, n j * (n j * partialD f i n) = n j ^ 2 * partialD f i n from
      fun j => by ring,
    show ∀ j : Axis, n j * (n i * partialD f j n) = n i * (n j * partialD f j n) from
      fun j => by ring, ← Finset.sum_mul, ← Finset.mul_sum, hN, one_mul]

private theorem flatFaceSphereDiv_rotations {v : Vector3} {n : Space3} (hn : ‖n‖ = 1)
    (hv : ∀ i, DifferentiableAt ℝ (v i) n) :
    flatFaceSphereDiv v n =
      ∑ i : Axis, ∑ j : Axis, rotationDeriv j i (fun x => x j * v i x) n := by
  have hD (i j : Axis) : rotationDeriv j i (fun x => x j * v i x) n =
      n j * rotationDeriv j i (v i) n + ((if j = i then n j else 0) - n i) * v i n := by
    rw [rotationDeriv_mul j i ((coordinate_smooth j 1).differentiable one_ne_zero n) (hv i)]
    have hX : rotationDeriv j i (fun x => x j) n = (if j = i then n j else 0) - n i := by
      unfold rotationDeriv
      rw [coordinate_partial,coordinate_partial,ite_eq_left rfl,mul_one]
      split_ifs <;> ring
    rw [hX, mul_comm (v i n)]
  have hRow (i : Axis) :
      (∑ j : Axis, rotationDeriv j i (fun x => x j * v i x) n) =
        flatFaceSpherePartial (v i) i n - 2 * (n i * v i n) := by
    simp_rw [hD]
    rw [Finset.sum_add_distrib,← flatFaceSpherePartial_rotations _ _ hn,
      ← Finset.sum_mul,Finset.sum_sub_distrib]
    have hs : (∑ j : Axis, if j = i then n j else 0) = n i := by simp
    have hc : (∑ _ : Axis, n i) = 3 * n i := by norm_num [Finset.sum_const,Axis]
    rw [hs,hc]
    ring
  simp_rw [hRow,Finset.sum_sub_distrib,← Finset.mul_sum,flatFaceSphereDiv]

private theorem flatFaceSphereDiv_integral_global {v : Vector3}
    (hv : ∀ i, ContDiff ℝ 1 (v i)) :
    (∫ n : Angle, flatFaceSphereDiv v n.val ∂solid) = 0 := by
  have h (i j : Axis) : ContDiff ℝ 1 (fun x => x j * v i x) :=
    (coordinate_smooth j 1).mul (hv i)
  have hI (i j : Axis) :
      Integrable (fun n : Angle => rotationDeriv j i (fun x => x j * v i x) n.val) solid :=
    solid_continuous_integrable (rotationDeriv_smooth (m := 0) (h i j) j i).continuous
  have he (n : Angle) := flatFaceSphereDiv_rotations (v := v)
    (mem_sphere_zero_iff_norm.mp n.property) (fun i => (hv i).differentiable one_ne_zero n.val)
  rw [integral_congr_ae (.of_forall he),
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hI i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hI _ j),rotationDeriv_solid_integral (h _ _),
    Finset.sum_const_zero]

private theorem flatFaceSpherePartial_congr {f g : Function3} {n : Space3}
    (h : f =ᶠ[𝓝 n] g) (i : Axis) :
    flatFaceSpherePartial f i n = flatFaceSpherePartial g i n := by
  simp only [flatFaceSpherePartial,partialD,h.fderiv_eq (𝕜 := ℝ)]

private theorem flatFaceSphereDiv_congr {v w : Vector3} {n : Space3}
    (h : ∀ i, v i =ᶠ[𝓝 n] w i) : flatFaceSphereDiv v n = flatFaceSphereDiv w n := by
  simp only [flatFaceSphereDiv,flatFaceSpherePartial_congr (h _) _,(h _).eq_of_nhds]

private theorem flatFaceSpherePartial_mul {f g : Function3} {n : Space3}
    (hf : DifferentiableAt ℝ f n) (hg : DifferentiableAt ℝ g n) (i : Axis) :
    flatFaceSpherePartial (fun x => f x * g x) i n =
      f n * flatFaceSpherePartial g i n + g n * flatFaceSpherePartial f i n := by
  simp only [flatFaceSpherePartial,partialD_mul hf hg]
  simp_rw [mul_add,Finset.sum_add_distrib,
    show ∀ j : Axis, n j * (f n * partialD g j n) = f n * (n j * partialD g j n) from
      fun j => by ring,
    show ∀ j : Axis, n j * (g n * partialD f j n) = g n * (n j * partialD f j n) from
      fun j => by ring, ← Finset.mul_sum]
  ring

private theorem flatFaceSphereDiv_mul {v : Vector3} {f : Function3} {n : Space3}
    (hv : ∀ i, DifferentiableAt ℝ (v i) n) (hf : DifferentiableAt ℝ f n) :
    flatFaceSphereDiv (fun i x => f x * v i x) n =
      f n * flatFaceSphereDiv v n + ∑ i : Axis, v i n * flatFaceSpherePartial f i n := by
  simp only [flatFaceSphereDiv,flatFaceSpherePartial_mul hf (hv _),Finset.sum_add_distrib,
    ← Finset.mul_sum]
  simp_rw [show ∀ i : Axis, n i * (f n * v i n) = f n * (n i * v i n) from
    fun i => by ring, ← Finset.mul_sum]
  ring

private theorem flatFaceSpherePartial_smooth {m : ℕ} {f : Function3}
    (hf : ContDiff ℝ (m+1 : ℕ) f) (i : Axis) : ContDiff ℝ m (flatFaceSpherePartial f i) :=
  (partialD_smooth hf i).sub ((coordinate_smooth i m).mul
    (ContDiff.sum fun j _ => (coordinate_smooth j m).mul (partialD_smooth hf j)))

private theorem flatFaceSphereDiv_smooth {m : ℕ} {v : Vector3}
    (hv : ∀ i, ContDiff ℝ (m+1 : ℕ) (v i)) : ContDiff ℝ m (flatFaceSphereDiv v) :=
  (ContDiff.sum fun i _ => flatFaceSpherePartial_smooth (hv i) i).sub
    (contDiff_const.mul (ContDiff.sum fun i _ => (coordinate_smooth i m).mul
      ((hv i).of_le (by norm_cast; omega))))

private theorem flatFaceSphereDiv_adjoint_global {v : Vector3} {f : Function3}
    (hv : ∀ i, ContDiff ℝ 1 (v i)) (hf : ContDiff ℝ 1 f) :
    (∫ n : Angle, flatFaceSphereDiv v n.val * f n.val ∂solid) =
      -(∫ n : Angle, ∑ i : Axis, v i n.val * flatFaceSpherePartial f i n.val ∂solid) := by
  have h := flatFaceSphereDiv_integral_global (v := fun i x => f x * v i x)
    (fun i => hf.mul (hv i))
  have hleft : Integrable (fun n : Angle => f n.val * flatFaceSphereDiv v n.val) solid :=
    solid_continuous_integrable (hf.continuous.mul (flatFaceSphereDiv_smooth (m := 0) hv).continuous)
  have hright : Integrable (fun n : Angle => ∑ i : Axis, v i n.val * flatFaceSpherePartial f i n.val)
      solid := solid_continuous_integrable (continuous_finsetSum _ fun i _ =>
        (hv i).continuous.mul (flatFaceSpherePartial_smooth (m := 0) hf i).continuous)
  have he (n : Angle) := flatFaceSphereDiv_mul (v := v) (f := f)
    (fun i => (hv i).differentiable one_ne_zero n.val) (hf.differentiable one_ne_zero n.val)
  rw [integral_congr_ae (.of_forall he),integral_add hleft hright] at h
  simp_rw [mul_comm (flatFaceSphereDiv v _)]
  exact eq_neg_iff_add_eq_zero.mpr h

/-- Angular integration by parts on the canonical solid-angle measure.
Only a smooth extension to an open neighborhood of the unit sphere is used. -/
theorem flatFaceSphereDiv_adjoint {v : Vector3} {f : Function3} {U : Set Space3}
    (hU : IsOpen U) (hSphere : sphere (0 : Space3) 1 ⊆ U)
    (hv : ∀ i, ContDiffOn ℝ 1 (v i) U) (hf : ContDiffOn ℝ 1 f U) :
    (∫ n : Angle, flatFaceSphereDiv v n.val * f n.val ∂solid) =
      -(∫ n : Angle, ∑ i : Axis, v i n.val * flatFaceSpherePartial f i n.val ∂solid) := by
  obtain ⟨χ,hχ,_,hV⟩ := faceSpatialCurrent_cutoff isClosed_sphere hU hSphere hv
  obtain ⟨η,hη,_,hF⟩ := faceSpatialCurrent_cutoff (v := fun _ => f)
    isClosed_sphere hU hSphere (fun _ => hf)
  let w (i : Axis) (x : Space3) := χ x * v i x
  let g (x : Space3) := η x * f x
  have h1 (n : Angle) : flatFaceSphereDiv w n.val * g n.val =
      flatFaceSphereDiv v n.val * f n.val := by
    rw [flatFaceSphereDiv_congr (fun i => hV i n.val n.property),
      show g n.val = f n.val from (hF 0 n.val n.property).eq_of_nhds]
  have h2 (n : Angle) : (∑ i : Axis, w i n.val * flatFaceSpherePartial g i n.val) =
      ∑ i : Axis, v i n.val * flatFaceSpherePartial f i n.val := by
    exact Finset.sum_congr rfl fun i _ => by
      rw [flatFaceSpherePartial_congr (hF 0 n.val n.property),
        show w i n.val = v i n.val from (hV i n.val n.property).eq_of_nhds]
  have h := flatFaceSphereDiv_adjoint_global (v := w) (f := g) hχ (hη 0)
  rw [integral_congr_ae (.of_forall h1),integral_congr_ae (.of_forall h2)] at h
  exact h

/-- The component of the literal canonical sphere gradient is the
projected Cartesian derivative. -/
theorem flatFaceSpherePartial_eq_gradient (f : Function3) (i : Axis) {n : Space3}
    (hn : ‖n‖ = 1) : flatFaceSpherePartial f i n = sphereGradient f n i := by
  change _ = ∑ j : Axis, Project n i j * partialD f j n
  simp only [Project,Matrix.of_apply,kr,hn,one_pow,div_one,sub_mul,Finset.sum_sub_distrib,
    ite_mul,zero_mul,one_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,mul_assoc,← Finset.mul_sum,
    flatFaceSpherePartial]

end QG.Scalar.Laboratory
