import QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedSphereHarmonic
import QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleScreenOde

/-! The pointwise scalar harmonic eigenvalue for the projected gradient. -/

noncomputable section

open Matrix QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Laboratory

open private coordinate_smooth from QG.Scalar.Measurements.Area.Focusing.AngularGreen
open private flatFaceSpherePartial_normal flatFaceSpherePartial_coordTrace
  flatFaceSpherePartial_scale from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereHarmonic
open private flatFaceSpherePartial_mul from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereAdjoint
open private seedSphere_div_gradient from QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedSphereHarmonic
open private screenAxis_tangent from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleScreenOde
open private exists_unitCurve from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleMatchedSky
open private flatFaceSpherePartial_apply_screen from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceRimAngularLie

set_option autoImplicit false

private theorem seedMaster_backScalar_partial_eq_on_sphere {f g : Function3} {n : Space3}
    (hn : ‖n‖ = 1) (hf : DifferentiableAt ℝ f n) (hg : DifferentiableAt ℝ g n)
    (hEq : ∀ x : Space3, ‖x‖ = 1 → f x = g x) (i : Axis) :
    flatFaceSpherePartial f i n = flatFaceSpherePartial g i n := by
  obtain ⟨γ,_,hγ₀,hγ,hγnorm⟩ := exists_unitCurve hn (screenAxis_tangent n hn i)
  have hF := (hγ₀.symm ▸ hf).hasFDerivAt.comp_hasDerivAt 0 hγ
  have hG := (hγ₀.symm ▸ hg).hasFDerivAt.comp_hasDerivAt 0 hγ
  have hComp : f ∘ γ = g ∘ γ := funext fun t => hEq (γ t) (hγnorm t)
  rw [hComp] at hF
  rw [flatFaceSpherePartial_apply_screen,flatFaceSpherePartial_apply_screen]
  simpa only [hγ₀] using hF.unique hG

private theorem seedMaster_backScalar_div_eq_on_sphere {v w : Vector3} {n : Space3}
    (hn : ‖n‖ = 1) (hv : ∀ i, DifferentiableAt ℝ (v i) n)
    (hw : ∀ i, DifferentiableAt ℝ (w i) n)
    (hEq : ∀ i (x : Space3), ‖x‖ = 1 → v i x = w i x) :
    flatFaceSphereDiv v n = flatFaceSphereDiv w n := by
  simp only [flatFaceSphereDiv,hEq _ n hn,
    seedMaster_backScalar_partial_eq_on_sphere hn (hv _) (hw _) (hEq _)]

private theorem seedMaster_backScalar_partial_diff {f : Function3} {n : Space3}
    (hf : ContDiffAt ℝ 2 f n) (i : Axis) :
    DifferentiableAt ℝ (flatFaceSpherePartial f i) n := by
  have hD (j : Axis) : DifferentiableAt ℝ (partialD f j) n :=
    ((hf.fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const).differentiableAt_one
  have hX (j : Axis) : DifferentiableAt ℝ (fun x : Space3 => x j) n :=
    (coordinate_smooth j 1).differentiable one_ne_zero n
  exact (hD i).sub ((hX i).mul
    (DifferentiableAt.fun_sum fun j (_ : j ∈ Finset.univ) => (hX j).mul (hD j)))

private theorem seedMaster_backScalar_lap_eq_on_sphere {f g : Function3} {n : Space3}
    (hn : ‖n‖ = 1) (hf : ∀ x : Space3, ‖x‖ = 1 → ContDiffAt ℝ 2 f x)
    (hg : ∀ x : Space3, ‖x‖ = 1 → ContDiffAt ℝ 2 g x)
    (hEq : ∀ x : Space3, ‖x‖ = 1 → f x = g x) :
    flatFaceSphereDiv (flatFaceSpherePartial f) n = flatFaceSphereDiv (flatFaceSpherePartial g) n :=
  seedMaster_backScalar_div_eq_on_sphere hn (seedMaster_backScalar_partial_diff (hf n hn))
    (seedMaster_backScalar_partial_diff (hg n hn)) fun i x hx =>
      seedMaster_backScalar_partial_eq_on_sphere hx ((hf x hx).differentiableAt two_ne_zero)
        ((hg x hx).differentiableAt two_ne_zero) hEq i

private theorem seedMaster_backScalar_div_scale (a : ℝ) (v : Vector3) (n : Space3) :
    flatFaceSphereDiv (fun i x => a * v i x) n = a * flatFaceSphereDiv v n := by
  simp only [flatFaceSphereDiv,flatFaceSpherePartial_scale]
  simp only [show ∀ x y : ℝ, x*(a*y) = a*(x*y) from fun _ _ => by ring, ← Finset.mul_sum]
  ring

private theorem seedMaster_backScalar_partial_sub {f g : Function3} {n : Space3}
    (hf : DifferentiableAt ℝ f n) (hg : DifferentiableAt ℝ g n) (i : Axis) :
    flatFaceSpherePartial (fun x => f x - g x) i n =
      flatFaceSpherePartial f i n - flatFaceSpherePartial g i n := by
  have hD (j : Axis) : partialD (fun x => f x - g x) j n = partialD f j n - partialD g j n := by
    simp only [partialD,fderiv_fun_sub hf hg,_root_.sub_apply]
  simp only [flatFaceSpherePartial,hD,mul_sub,Finset.sum_sub_distrib]
  ring

private theorem seedMaster_backScalar_div_radial {f : Function3} {n : Space3}
    (hn : ‖n‖ = 1) (hf : DifferentiableAt ℝ f n) :
    flatFaceSphereDiv (fun i x => f x * x i) n = 0 := by
  have hNorm : (∑ i : Axis, n i ^ 2) = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq,hn,one_pow]
  simp only [flatFaceSphereDiv,flatFaceSpherePartial_mul hf
    ((coordinate_smooth _ 1).differentiable one_ne_zero n),Finset.sum_add_distrib,
    ← Finset.mul_sum,flatFaceSpherePartial_coordTrace hn,flatFaceSpherePartial_normal f hn,add_zero]
  have h : (∑ i : Axis, n i * (f n * n i)) = f n := by
    simp_rw [show ∀ x y : ℝ, x * (y * x) = y * x^2 from fun _ _ => by ring,
      ← Finset.mul_sum,hNorm,mul_one]
  rw [h]
  ring

private theorem seedMaster_backScalar_div_sub {v w : Vector3} {n : Space3}
    (hv : ∀ i, DifferentiableAt ℝ (v i) n) (hw : ∀ i, DifferentiableAt ℝ (w i) n) :
    flatFaceSphereDiv (fun i x => v i x - w i x) n =
      flatFaceSphereDiv v n - flatFaceSphereDiv w n := by
  simp only [flatFaceSphereDiv,seedMaster_backScalar_partial_sub (hv _) (hw _),mul_sub,
    Finset.sum_sub_distrib]
  ring

/-- The intrinsic divergence of a single mode's tangential gradient. -/
theorem seedMaster_backScalar_div_gradient (H : Harmonics) (j : ModeIndex)
    {n : Space3} (hn : ‖n‖ = 1) :
    flatFaceSphereDiv (fun i x => sphereGradient (H.atMode j) x i) n =
      -angular j * H.atMode j n := by
  let Y := H.atMode j
  let F (x : Space3) := (∑ k : Axis, x k * partialD Y k x) / ‖x‖^2
  have hY : ContDiff ℝ 2 Y := H.smooth j.degree j.component 2
  have hPartial (i : Axis) : ContDiffAt ℝ 1 (partialD Y i) n :=
    ((hY.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const).contDiffAt
  have hCoord (i : Axis) : ContDiffAt ℝ 1 (fun x : Space3 => x i) n :=
    (coordinate_smooth i 1).contDiffAt
  have hn₀ : n ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
  have hNum : ContDiffAt ℝ 1 (fun x : Space3 => ∑ k : Axis, x k * partialD Y k x) n :=
    ContDiffAt.sum fun k _ => (hCoord k).mul (hPartial k)
  have hDen : ContDiffAt ℝ 1 (fun x : Space3 => ‖x‖^2) n := (contDiffAt_norm ℝ hn₀).pow 2
  have hDenNe : ‖n‖^2 ≠ 0 := by simp [hn]
  have hF : DifferentiableAt ℝ F n := (hNum.div hDen hDenNe).differentiableAt_one
  have hGrad (i : Axis) (x : Space3) : sphereGradient Y x i = partialD Y i x - F x * x i := by
    simp only [sphereGradient,Project,Matrix.of_apply,sub_mul,Finset.sum_sub_distrib,
      kr,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,F]
    congr 1
    rw [Finset.sum_div,Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  change flatFaceSphereDiv (fun i x => sphereGradient Y x i) n = _
  simp_rw [hGrad]
  rw [seedMaster_backScalar_div_sub (v := partialD Y) (w := fun i x => F x * x i)
      (fun i => (hPartial i).differentiableAt_one)
      (fun i => hF.mul (hCoord i).differentiableAt_one),
    seedMaster_backScalar_div_radial hn hF,sub_zero]
  exact seedSphere_div_gradient H j n

end QG.Scalar.Laboratory
