import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalTensorSeparation
import QG.Scalar.Geometry.Radial.Mesh.RadialMeshTTProjection
import QG.Scalar.BlackHoles.Records.Outgoing.SolidAngleModes

/-! The pointwise Cartesian screen projection in the canonical solid-angle law. -/

noncomputable section

open Filter MeasureTheory MvPolynomial QG.ScalarModel QG.Boson QG.Boson.TensorTests
open QG.Scalar.Barriers QG.Scalar.Geometry QG.Scalar.Evaporation.TerminalAngularTranslation
open scoped ENNReal Topology InnerProductSpace

namespace QG.Scalar.Laboratory

open private plane kronecker momentumSquare tensorCoeff from QG.Boson.TensorTests.Screen
open private radialMeshFibreProjection_inner from QG.Scalar.Geometry.Radial.Mesh.RadialMeshTTProjection
open private HasPolynomialComponents polynomialComponents_real polynomialComponents_zero
  polynomialComponents_add
  from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalTensorSeparation

private theorem angle_norm (n : Angle) : ‖n.val‖ = 1 :=
  mem_sphere_zero_iff_norm.mp n.property

private theorem angle_ne_zero (n : Angle) : n.val ≠ 0 := by
  exact norm_ne_zero_iff.mp (by rw [angle_norm]; norm_num)

private def planePolynomial (i j : Axis) : CartesianPolynomial :=
  MvPolynomial.C (kronecker i j) - MvPolynomial.X j * MvPolynomial.X i

private theorem planePolynomial_eval (n : Angle) (i j : Axis) :
    restrictSpherePolynomial (planePolynomial i j) n = plane n.val i j := by
  have hsq : momentumSquare n.val = 1 := by
    unfold momentumSquare
    rw [← EuclideanSpace.real_norm_sq_eq, angle_norm, one_pow]
  change MvPolynomial.eval (fun a => n.val a) (planePolynomial i j) = _
  simp [planePolynomial, plane, hsq]

private def tensorProjectionPolynomial (x y i j : Axis) : CartesianPolynomial :=
  C (1/2) * (planePolynomial x i * planePolynomial y j +
    planePolynomial y i * planePolynomial x j - planePolynomial x y * planePolynomial i j)

private theorem tensorProjectionPolynomial_eval (n : Angle) (x y i j : Axis) :
    restrictSpherePolynomial (tensorProjectionPolynomial x y i j) n = tensorCoeff n.val x y i j := by
  have hc : restrictSpherePolynomial (C (1/2)) n = (1/2 : ℝ) := MvPolynomial.eval_C _
  simp only [tensorProjectionPolynomial, map_mul, map_add, map_sub, ContinuousMap.mul_apply,
    ContinuousMap.add_apply, ContinuousMap.sub_apply, planePolynomial_eval, hc, tensorCoeff]
  ring

/-- The literal projector matrix entries on the unit sphere are restrictions
of real Cartesian polynomials. -/
theorem areaAngularScreenCoordinate_polynomial (a b : Component) : ∃ P : CartesianPolynomial,
    ∀ n : Angle, screenCoordinate a n.val b = (restrictSpherePolynomial P n : ℂ) := by
  rcases a with ⟨x,y⟩ | a <;> rcases b with ⟨i,j⟩ | b
  · exact ⟨tensorProjectionPolynomial x y i j, fun n => by
      rw [tensorProjectionPolynomial_eval]; simp [screenCoordinate, angle_ne_zero n]⟩
  · exact ⟨0, fun n => by simp [screenCoordinate]⟩
  · exact ⟨0, fun n => by simp [screenCoordinate]⟩
  · exact ⟨1, fun n => by simp [screenCoordinate]⟩

/-- The Cartesian scalar-plus-TT projection on one fibre of the sphere. -/
def areaAngularProject (n : Angle) (v : RealFrameFibre) : RealFrameFibre :=
  WithLp.toLp 2 (radialMeshFibreProjection n.val (WithLp.ofLp v))

theorem areaAngularProject_apply (n : Angle) (v : RealFrameFibre) (b : Component) :
    areaAngularProject n v b = ∑ a, v a * screenCoordinate a n.val b := rfl

private theorem areaAngularProject_add (n : Angle) (x y : RealFrameFibre) :
    areaAngularProject n (x+y) = areaAngularProject n x + areaAngularProject n y := by
  ext b
  simp only [areaAngularProject_apply, PiLp.add_apply, add_mul, Finset.sum_add_distrib]

private theorem areaAngularProject_smul (n : Angle) (z : ℂ) (x : RealFrameFibre) :
    areaAngularProject n (z • x) = z • areaAngularProject n x := by
  ext b
  simp only [areaAngularProject_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem areaAngularProject_screen (n : Angle) (v : RealFrameFibre) :
    Screen n.val (WithLp.ofLp (areaAngularProject n v)) :=
  radialMeshFibreProjection_screen n.val _

theorem areaAngularProject_eq_of_screen (n : Angle) {v : RealFrameFibre}
    (hv : Screen n.val (WithLp.ofLp v)) : areaAngularProject n v = v := by
  unfold areaAngularProject
  rw [radialMeshFibreProjection_eq_of_screen (angle_ne_zero n) hv, WithLp.toLp_ofLp]

theorem areaAngularProject_norm_le (n : Angle) (v : RealFrameFibre) :
    ‖areaAngularProject n v‖ ≤ ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [EuclideanSpace.norm_sq_eq]
  exact radialMeshFibreProjection_sum_norm_sq_le n.val _

theorem areaAngularProject_continuous :
    Continuous (fun p : Angle × RealFrameFibre => areaAngularProject p.1 p.2) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Component => ℂ)).comp
  apply continuous_pi
  intro b
  change Continuous (fun p : Angle × RealFrameFibre => areaAngularProject p.1 p.2 b)
  simp only [areaAngularProject_apply]
  apply continuous_finsetSum
  intro a _
  obtain ⟨P, hP⟩ := areaAngularScreenCoordinate_polynomial a b
  simp_rw [hP]
  exact ((PiLp.continuous_apply 2 (fun _ : Component => ℂ) a).comp continuous_snd).mul
    ((Complex.continuous_ofReal.comp (restrictSpherePolynomial P).continuous).comp continuous_fst)

private theorem areaAngularProject_memLp (f : Lp RealFrameFibre 2 solid) :
    MemLp (fun n => areaAngularProject n (f n)) 2 solid := by
  apply (Lp.memLp f).of_le _ (ae_of_all _ (fun n => areaAngularProject_norm_le n (f n)))
  exact (areaAngularProject_continuous.measurable.comp_aemeasurable
    (aemeasurable_id.prodMk (Lp.aestronglyMeasurable f).aemeasurable)).aestronglyMeasurable

private def angularProjectValue (v : Lp RealFrameFibre 2 solid) : Lp RealFrameFibre 2 solid :=
  (areaAngularProject_memLp v).toLp _

private theorem angularProjectValue_ae (v : Lp RealFrameFibre 2 solid) :
    angularProjectValue v =ᵐ[solid] fun n => areaAngularProject n (v n) :=
  (areaAngularProject_memLp v).coeFn_toLp

/-- Contractive solid-angle L² realization of the pointwise screen projection. -/
def areaAngularScreenProject : Lp RealFrameFibre 2 solid →L[ℂ] Lp RealFrameFibre 2 solid :=
  let P : Lp RealFrameFibre 2 solid →ₗ[ℂ] Lp RealFrameFibre 2 solid := {
    toFun := angularProjectValue
    map_add' := fun x y => by
      apply Lp.ext
      filter_upwards [angularProjectValue_ae (x+y), angularProjectValue_ae x, angularProjectValue_ae y,
        Lp.coeFn_add x y, Lp.coeFn_add (angularProjectValue x) (angularProjectValue y)] with n hxy hx hy ha hb
      rw [hxy, ha, hb, Pi.add_apply, Pi.add_apply, hx, hy, areaAngularProject_add]
    map_smul' := fun z x => by
      apply Lp.ext
      filter_upwards [angularProjectValue_ae (z • x), angularProjectValue_ae x, Lp.coeFn_smul z x,
        Lp.coeFn_smul z (angularProjectValue x)] with n hzx hx h₁ h₂
      change angularProjectValue (z • x) n = (z • angularProjectValue x) n
      rw [hzx, h₁, h₂, Pi.smul_apply, Pi.smul_apply, hx, areaAngularProject_smul] }
  P.mkContinuous 1 fun v => by
    rw [one_mul]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [angularProjectValue_ae v] with n hn
    change ‖angularProjectValue v n‖ ≤ ‖v n‖
    rw [hn]
    exact areaAngularProject_norm_le n (v n)

theorem areaAngularScreenProject_ae (v : Lp RealFrameFibre 2 solid) :
    areaAngularScreenProject v =ᵐ[solid] fun n => areaAngularProject n (v n) :=
  angularProjectValue_ae v

theorem areaAngularScreenProject_norm_le (v : Lp RealFrameFibre 2 solid) :
    ‖areaAngularScreenProject v‖ ≤ ‖v‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [areaAngularScreenProject_ae v] with n hn
  rw [hn]
  exact areaAngularProject_norm_le n (v n)

/-- The range consists precisely of sections obeying the original
symmetry, trace and transversality constraints almost everywhere. -/
theorem areaAngularScreenProject_fixed_iff (v : Lp RealFrameFibre 2 solid) :
    areaAngularScreenProject v = v ↔ ∀ᵐ n ∂solid, Screen n.val (WithLp.ofLp (v n)) := by
  constructor
  · intro h
    filter_upwards [areaAngularScreenProject_ae v] with n hn
    rw [h] at hn
    rw [hn]
    exact areaAngularProject_screen n (v n)
  · intro h
    apply Lp.ext
    filter_upwards [h, areaAngularScreenProject_ae v] with n hn hP
    rw [hP, areaAngularProject_eq_of_screen n hn]

theorem areaAngularScreenProject_idempotent (v : Lp RealFrameFibre 2 solid) :
    areaAngularScreenProject (areaAngularScreenProject v) = areaAngularScreenProject v := by
  apply (areaAngularScreenProject_fixed_iff _).2
  filter_upwards [areaAngularScreenProject_ae v] with n hn
  rw [hn]
  exact areaAngularProject_screen n (v n)

/-- The pointwise projection is orthogonal in the original solid-angle L² pairing. -/
theorem areaAngularScreenProject_inner (u v : Lp RealFrameFibre 2 solid) :
    ⟪areaAngularScreenProject u, v⟫_ℂ = ⟪u, areaAngularScreenProject v⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [areaAngularScreenProject_ae u, areaAngularScreenProject_ae v] with n hu hv
  rw [hu, hv]
  simpa only [areaAngularProject, PiLp.inner_apply, RCLike.inner_apply'] using
    radialMeshFibreProjection_inner n.val (WithLp.ofLp (u n)) (WithLp.ofLp (v n))

private theorem polynomialComponents_mul_real {f : Angle → ℂ} (hf : HasPolynomialComponents f)
    (R : CartesianPolynomial) : HasPolynomialComponents (fun n => f n * (restrictSpherePolynomial R n : ℂ)) := by
  obtain ⟨P, Q, h⟩ := hf
  refine ⟨P * R, Q * R, fun n => ?_⟩
  simp [h n, add_mul, mul_assoc]

private theorem angularProject_polynomial {f : Angle → RealFrameFibre}
    (hf : ∀ a : Component, HasPolynomialComponents (fun n => f n a)) (b : Component) :
    HasPolynomialComponents (fun n => areaAngularProject n (f n) b) := by
  simp only [areaAngularProject_apply]
  classical
  have hTerm (a : Component) : HasPolynomialComponents (fun n => f n a * screenCoordinate a n.val b) := by
    obtain ⟨R, hR⟩ := areaAngularScreenCoordinate_polynomial a b
    simp_rw [hR]
    exact polynomialComponents_mul_real (hf a) R
  have hSum (s : Finset Component) :
      HasPolynomialComponents (fun n => ∑ a ∈ s, f n a * screenCoordinate a n.val b) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact polynomialComponents_zero
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact polynomialComponents_add (hTerm a) ih
  exact hSum Finset.univ

/-- The projection preserves componentwise polynomial restrictions. -/
theorem areaAngularProject_polynomial {f : Angle → RealFrameFibre}
    (hf : ∀ a : Component, ∃ P Q : CartesianPolynomial, ∀ n : Angle, f n a =
      (restrictSpherePolynomial P n : ℂ) + Complex.I * (restrictSpherePolynomial Q n : ℂ))
    (b : Component) : ∃ P Q : CartesianPolynomial, ∀ n : Angle, areaAngularProject n (f n) b =
      (restrictSpherePolynomial P n : ℂ) + Complex.I * (restrictSpherePolynomial Q n : ℂ) :=
  angularProject_polynomial hf b

end QG.Scalar.Laboratory
