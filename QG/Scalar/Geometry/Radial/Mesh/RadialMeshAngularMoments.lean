import QG.Scalar.Geometry.Radial.Mesh.RadialMeshDerivativeMoments
import QG.Scalar.Measurements.NullFaces.Flux.FaceParseval

/-! The angular Laplacian multiplier on the installed product basis. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace ENNReal
namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Scalar.Laboratory
open private angularLaplace_coefficient from QG.Scalar.Measurements.NullFaces.Flux.FaceParseval

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 600000

local instance angularMomentFiniteSolid : IsFiniteMeasure solid :=
  inferInstanceAs (IsFiniteMeasure (volume : Measure Space3).toSphere)

local instance angularMomentCompactAngle : CompactSpace Angle :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)

variable {T : ℝ} [Fact (0 < T)]

/-- The coefficient of the ambient angular Laplacian agrees with the
spherical eigenvalue in the same canonical basis, for complex input. -/
theorem radialMesh_angular_coefficient (f g : Function3)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (i : SolidHarmonicIndex) :
    (∫ n : Angle, (solidHarmonic i n : ℂ) *
        ((angularLaplace f n.val : ℂ) + Complex.I * (angularLaplace g n.val : ℂ)) ∂solid) =
      ((i.1 : ℂ) * ((i.1 : ℂ) + 1)) *
        ∫ n : Angle, (solidHarmonic i n : ℂ) * ((f n.val : ℂ) + Complex.I * (g n.val : ℂ)) ∂solid := by
  have h (u : Function3) (hu : ContDiff ℝ 2 u) :
      Continuous (angularLaplace u) := by
    have hs : ContDiff ℝ 0 (angularLaplace u) := by
      have d (i : Axis) := QG.Geometry.partialD_smooth (m := 1) (by exact hu) i
      have d' (i k : Axis) := QG.Geometry.partialD_smooth (m := 0) (by exact d i) k
      have cx (i : Axis) : ContDiff ℝ 0 (fun x : Space3 => x i) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
      unfold angularLaplace grad2
      exact ((ContDiff.sum fun i _ => ContDiff.sum fun k _ =>
        ((cx i).mul (cx k)).mul (d' i k)).sub
        (ContDiff.sum fun i _ => d' i i)).add
        (contDiff_const.mul (ContDiff.sum fun i _ => (cx i).mul ((d i).of_le (by simp))))
    exact hs.continuous
  have hInt (u : Function3) (hu : Continuous u) :
      Integrable (fun n : Angle => ((solidHarmonic i n * u n.val : ℝ) : ℂ)) solid :=
    (Complex.continuous_ofReal.comp ((solidHarmonic i).continuous.mul
      (hu.comp continuous_subtype_val))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hSplit (u v : Function3) (hu : Continuous u) (hv : Continuous v) :
      (∫ n : Angle, (solidHarmonic i n : ℂ) * ((u n.val : ℂ) + Complex.I * (v n.val : ℂ)) ∂solid) =
        ((solidCoefficient u i : ℝ) : ℂ) + Complex.I * ((solidCoefficient v i : ℝ) : ℂ) := by
    simp_rw [mul_add, mul_left_comm (Complex.ofReal (solidHarmonic i _)) Complex.I,
      ← Complex.ofReal_mul]
    rw [integral_add (hInt u hu) ((hInt v hv).const_mul _), integral_const_mul,
      integral_complex_ofReal, integral_complex_ofReal]
    simp only [solidCoefficient, solidHarmonic_apply, mul_comm]
  rw [hSplit _ _ (h f hf) (h g hg), hSplit _ _ hf.continuous hg.continuous]
  rw [angularLaplace_coefficient hf, angularLaplace_coefficient hg]
  push_cast
  ring

private theorem radialMeshProduct_repr_angularSlice {F : Angle × AddCircle T → ℂ}
    (hF : MemLp F 2 (radialMeshMeasure T)) (i : RadialMeshIndex) :
    (radialMeshProductBasis T).repr (hF.toLp F) i =
      ∫ t : AddCircle T, conj (fourier i.1 t) *
        (∫ x : Angle, (solidHarmonic i.2 x : ℂ) * F (x, t) ∂solid) ∂AddCircle.haarAddCircle := by
  let mode : C(Angle × AddCircle T, ℂ) := ⟨fun x => conj (radialMeshProductMode i x),
    Complex.continuous_conj.comp (radialMeshProductMode i).continuous⟩
  have hmode : MemLp (fun x => conj (radialMeshProductMode i x)) 2 (radialMeshMeasure T) :=
    mode.memLp (p := 2) (μ := radialMeshMeasure T) ℂ
  rw [radialMeshProduct_repr hF]
  rw [integral_prod_symm (fun p => conj (radialMeshProductMode i p) * F p) (hmode.integrable_mul hF)]
  apply integral_congr_ae
  refine .of_forall fun t => ?_
  dsimp only
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  simp only [radialMeshProductMode, ContinuousMap.coe_mk, map_mul, Complex.conj_ofReal]
  ring

/-- The angular multiplier identity on the product basis follows from
the canonical harmonic identity on each circle slice. -/
theorem radialMeshProduct_angular_derivative {F G : Angle × AddCircle T → ℂ}
    (hF : MemLp F 2 (radialMeshMeasure T)) (hG : MemLp G 2 (radialMeshMeasure T))
    (h : ∀ t i, (∫ x : Angle, (solidHarmonic i x : ℂ) * G (x, t) ∂solid) =
      ((i.1 : ℂ) * ((i.1 : ℂ) + 1)) * ∫ x : Angle, (solidHarmonic i x : ℂ) * F (x, t) ∂solid)
    (i : RadialMeshIndex) :
    (radialMeshProductBasis T).repr (hG.toLp G) i =
      ((i.2.1 : ℂ) * ((i.2.1 : ℂ) + 1)) * (radialMeshProductBasis T).repr (hF.toLp F) i := by
  rw [radialMeshProduct_repr_angularSlice hG, radialMeshProduct_repr_angularSlice hF,
    ← integral_const_mul]
  apply integral_congr_ae
  refine .of_forall fun t => ?_
  dsimp only
  rw [h t i.2]
  ring

/-- The angular eigenvalue controls the degree factor used by the joint
first moment, including the zero angular mode. -/
theorem radialMeshProduct_angular_moment_le (F G : Lp ℂ 2 (radialMeshMeasure T))
    (h : ∀ i : RadialMeshIndex, (radialMeshProductBasis T).repr G i =
      ((i.2.1 : ℂ) * ((i.2.1 : ℂ) + 1)) * (radialMeshProductBasis T).repr F i)
    (i : RadialMeshIndex) :
    (i.2.1 : ℝ)^2 * ‖(radialMeshProductBasis T).repr F i‖ ^ 2 ≤
      ‖(radialMeshProductBasis T).repr G i‖ ^ 2 := by
  rw [h, ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_mul,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (le_mul_of_one_le_right (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) i.2.1])) _) (sq_nonneg _)

/-- The angular derivative of a plane phase, evaluated on a unit vector. -/
def radialMeshAngularPhase (w x : Space3) : ℂ :=
  (((‖w‖^2 - ⟪w, x⟫_ℝ^2 : ℝ) : ℂ) + (2 * Complex.I) * (⟪w, x⟫_ℝ : ℂ)) * cis ⟪w, x⟫_ℝ

theorem radialMeshAngularPhase_continuous : Continuous (fun p : Space3 × Space3 =>
    radialMeshAngularPhase p.1 p.2) := by
  unfold radialMeshAngularPhase cis
  fun_prop

theorem radialMeshAngularPhase_norm_le (w x : Space3) (hx : ‖x‖ = 1) :
    ‖radialMeshAngularPhase w x‖ ≤ 2 * ‖w‖^2 + 2 * ‖w‖ := by
  have h := abs_real_inner_le_norm w x
  rw [hx, mul_one] at h
  have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hsq
  unfold radialMeshAngularPhase
  rw [norm_mul, cis, Complex.norm_exp_I_mul_ofReal, mul_one]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [Complex.norm_real]
    calc
      _ ≤ ‖‖w‖^2‖ + ‖⟪w, x⟫_ℝ^2‖ := norm_sub_le _ _
      _ ≤ _ := by
        rw [Real.norm_of_nonneg (sq_nonneg ‖w‖), Real.norm_of_nonneg (sq_nonneg ⟪w, x⟫_ℝ)]
        linarith
  · rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [show ‖(2 : ℂ)‖ = 2 by norm_num]
    exact mul_le_mul_of_nonneg_left h (by norm_num)

theorem radialMeshAngularPhase_coefficient (w : Space3) (c : ℂ) (i : SolidHarmonicIndex) :
    (∫ n : Angle, (solidHarmonic i n : ℂ) * (c * radialMeshAngularPhase w n.val) ∂solid) =
      ((i.1 : ℂ) * ((i.1 : ℂ) + 1)) *
        ∫ n : Angle, (solidHarmonic i n : ℂ) * (c * cis ⟪w, n.val⟫_ℝ) ∂solid := by
  let l := innerSL ℝ w
  let f (x : Space3) := Real.cos (l x)
  let g (x : Space3) := Real.sin (l x)
  have hf : ContDiff ℝ 2 f := Real.contDiff_cos.comp l.contDiff
  have hg : ContDiff ℝ 2 g := Real.contDiff_sin.comp l.contDiff
  have hl (i : Axis) : l (axis i) = w i := by
    simp [l, axis, EuclideanSpace.inner_single_right]
  have df (i : Axis) : partialD f i = fun x => -g x * w i := by
    funext x
    rw [partialD, show fderiv ℝ f x = (-Real.sin (l x)) • l from
      ((Real.hasDerivAt_cos (l x)).comp_hasFDerivAt x l.hasFDerivAt).fderiv]
    rw [smul_apply, smul_eq_mul, hl]
  have dg (i : Axis) : partialD g i = fun x => f x * w i := by
    funext x
    rw [partialD, show fderiv ℝ g x = Real.cos (l x) • l from
      ((Real.hasDerivAt_sin (l x)).comp_hasFDerivAt x l.hasFDerivAt).fderiv]
    rw [smul_apply, smul_eq_mul, hl]
  have ddf (i k : Axis) (x : Space3) : partialD (partialD f i) k x = -f x * w k * w i := by
    have hd : DifferentiableAt ℝ (fun x => -g x) x :=
      (hg.differentiable (by norm_num) x).neg
    rw [df i, QG.Geometry.partialD_mul hd (differentiableAt_const (w i))]
    rw [show (fun x => -g x) = -g from rfl, QG.Geometry.partialD_neg, Pi.neg_apply, dg]
    simp [partialD]
    ring
  have ddg (i k : Axis) (x : Space3) : partialD (partialD g i) k x = -g x * w k * w i := by
    rw [dg i, QG.Geometry.partialD_mul (hf.differentiable (by norm_num) x)
      (differentiableAt_const (w i))]
    rw [df]
    simp [partialD, mul_comm]
  have hcos (x : Space3) : angularLaplace f x =
      (‖w‖^2 - (l x)^2) * f x - 2 * l x * g x := by
    unfold angularLaplace grad2
    simp_rw [ddf, df]
    have hi : l x = ∑ i : Axis, x i * w i := by
      simp [l, PiLp.inner_apply, mul_comm]
    have hw : ‖w‖^2 = ∑ i : Axis, w i ^ 2 := EuclideanSpace.real_norm_sq_eq w
    rw [hi, hw]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    ring
  have hsin (x : Space3) : angularLaplace g x =
      (‖w‖^2 - (l x)^2) * g x + 2 * l x * f x := by
    unfold angularLaplace grad2
    simp_rw [ddg, dg]
    have hi : l x = ∑ i : Axis, x i * w i := by
      simp [l, PiLp.inner_apply, mul_comm]
    have hw : ‖w‖^2 = ∑ i : Axis, w i ^ 2 := EuclideanSpace.real_norm_sq_eq w
    rw [hi, hw]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    ring
  have hcis (x : Space3) : cis ⟪w, x⟫_ℝ = (f x : ℂ) + Complex.I * (g x : ℂ) := by
    rw [cis, mul_comm Complex.I, Complex.exp_mul_I]
    dsimp [f, g, l]
    rw [Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  have hAng (x : Space3) :
      (angularLaplace f x : ℂ) + Complex.I * (angularLaplace g x : ℂ) =
        radialMeshAngularPhase w x := by
    rw [hcos, hsin, radialMeshAngularPhase, hcis]
    change _ = (((‖w‖^2 - (l x)^2 : ℝ) : ℂ) + (2 * Complex.I) * (l x : ℂ)) * _
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have h := radialMesh_angular_coefficient f g hf hg i
  simp_rw [hAng, ← hcis] at h
  simp_rw [mul_left_comm (Complex.ofReal (solidHarmonic i _)) c, integral_const_mul, h]
  ring

end QG.Scalar.Geometry
