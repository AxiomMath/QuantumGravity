import QG.Scalar.Laboratory.Resets.CubicPhaseDerivative
import QG.Scalar.Laboratory.Resets.SchwartzNumberForm
import QG.Scalar.Laboratory.Resets.SchwartzVacuumGaussian

/-! Exact ordinary oscillator number of a real Wick cubic phase on the vacuum. -/

noncomputable section

open MeasureTheory
open scoped ContDiff ComplexConjugate InnerProductSpace LineDeriv NNReal

namespace QG.Scalar.Laboratory
open ScalarModel Oscillator Spectral Recognition Boson Approximation

open private coordinateId coordL2 numberAction numberAction_graph from QG.Scalar.Laboratory.Resets.ResetNumber
open private schwartz_inner_eq_integral from QG.Oscillator.Schwartz
open private D schwartzLower dir Q_apply numberAction_form from QG.Scalar.Laboratory.Resets.SchwartzNumberForm
open private vacuumSchwartz vacuumSchwartz_apply vacuumSchwartz_toLp vacuumDensity
  vacuumDensity_measurable vacuumMeasure stdRead stdRead_apply stdRead_measurePreserving
  from QG.Scalar.Laboratory.Resets.SchwartzVacuumGaussian

variable {n : ℕ}

private theorem wickCubic_temperate (B : Fin n → Fin n → Fin n → ℝ) :
    (wickCubic B).HasTemperateGrowth := by
  have h (i : Fin n) : (fun x : Fin n → ℝ => x i).HasTemperateGrowth :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasTemperateGrowth
  have subtr (a b c : Fin n) :
      (fun x : Fin n → ℝ => if a = b then x c else 0).HasTemperateGrowth := by
    by_cases hh : a = b
    · simpa [hh] using h c
    · simp [hh]
  unfold wickCubic
  apply Function.HasTemperateGrowth.sum
  intro i _
  apply Function.HasTemperateGrowth.sum
  intro j _
  apply Function.HasTemperateGrowth.sum
  intro k _
  have hentry := ((((h i).mul (h j)).mul (h k)).sub (subtr i j k)).sub (subtr i k j)
  exact (Function.HasTemperateGrowth.const (B i j k)).mul (hentry.sub (subtr j k i))

private def phaseAt (B : Fin n → Fin n → Fin n → ℝ) (t : ℝ) (x : Coord n) : ℂ :=
  wave t (wickCubic B (stdRead n x))

private theorem phaseAt_temperate (B : Fin n → Fin n → Fin n → ℝ) (t : ℝ) :
    (phaseAt B t).HasTemperateGrowth := by
  have h := (Function.HasTemperateGrowth.const (E := Fin n → ℝ) t).mul (wickCubic_temperate B)
  have hc := Complex.hasTemperateGrowth_exp_mul_I.comp (h.comp (stdRead n).hasTemperateGrowth)
  convert hc using 1
  funext x
  exact congrArg Complex.exp (mul_comm _ _)

private def cubicSchwartz (B : Fin n → Fin n → Fin n → ℝ) (t : ℝ) :
    SchwartzMap (Coord n) ℂ :=
  SchwartzMap.smulLeftCLM ℂ (phaseAt B t) (vacuumSchwartz n)

private theorem cubicSchwartz_apply (B : Fin n → Fin n → Fin n → ℝ) (t : ℝ) (x : Coord n) :
    cubicSchwartz B t x = phaseAt B t x * vacuumSchwartz n x :=
  SchwartzMap.smulLeftCLM_apply_apply (phaseAt_temperate B t) _ _

private theorem stdRead_dir (i : Fin n) (x : Coord n) (B : Fin n → Fin n → Fin n → ℝ)
    (hs : CubicSymmetric B) :
    HasDerivAt (fun s : ℝ => wickCubic B (stdRead n (x + s • dir i)))
      (Real.sqrt 2 * (3 * wickQuad (B i) (stdRead n x))) 0 := by
  simp only [map_add, map_smul]
  convert wickCubic_hasDerivAt B hs (stdRead n x) (stdRead n (dir i)) using 1
  simp [stdRead_apply, dir, EuclideanSpace.single, ite_mul, Finset.sum_ite_eq']
  ring

private theorem phaseAt_dir (B : Fin n → Fin n → Fin n → ℝ) (hs : CubicSymmetric B)
    (t : ℝ) (i : Fin n) (x : Coord n) :
    fderiv ℝ (phaseAt B t) x (dir i) =
      Complex.I * (t * (Real.sqrt 2 * (3 * wickQuad (B i) (stdRead n x))) : ℝ) * phaseAt B t x := by
  rw [← ((phaseAt_temperate B t).1.differentiable (by simp) x).lineDeriv_eq_fderiv]
  apply HasLineDerivAt.lineDeriv
  unfold HasLineDerivAt phaseAt wave
  simpa only [zero_smul, add_zero, mul_comm (Complex.exp _)] using
    (((stdRead_dir i x B hs).const_mul t).ofReal_comp.const_mul Complex.I).cexp

private theorem vacuumSchwartz_deriv (i : Fin n) (x : Coord n) :
    fderiv ℝ (vacuumSchwartz n) x (dir i) = -(x i : ℂ) * vacuumSchwartz n x := by
  rw [show (vacuumSchwartz n : Coord n → ℂ) = fun y =>
    (‖core one_pos (coordinateId n) (packet 1 0)‖ : ℂ)⁻¹ * gaussian 1 y from
    funext vacuumSchwartz_apply]
  rw [fderiv_const_mul (gaussian_diff 1 x), smul_apply, smul_eq_mul, gaussian_deriv]
  push_cast
  ring

private theorem lower_cubicSchwartz (B : Fin n → Fin n → Fin n → ℝ) (hs : CubicSymmetric B)
    (t : ℝ) (i : Fin n) (x : Coord n) :
    schwartzLower i (cubicSchwartz B t) x =
      (Complex.I * (t * (Real.sqrt 2 * (3 * wickQuad (B i) (stdRead n x))) : ℝ)) *
        cubicSchwartz B t x := by
  simp only [schwartzLower, add_apply, Q_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  rw [show (cubicSchwartz B t : Coord n → ℂ) = phaseAt B t * vacuumSchwartz n from
    funext (cubicSchwartz_apply B t)]
  rw [fderiv_mul ((phaseAt_temperate B t).1.differentiable (by simp) x)
    ((vacuumSchwartz n).differentiable x)]
  simp only [add_apply, smul_apply, smul_eq_mul, Pi.mul_apply, phaseAt_dir B hs,
    vacuumSchwartz_deriv]
  ring

private theorem coordL2_norm_sq (f : SchwartzMap (Coord n) ℂ) :
    ‖coordL2 f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  have hLp := f.coeFn_toLp 2 volume
  have hi : Integrable (fun x => ⟪f x, f x⟫_ℂ) volume := by
    apply (L2.integrable_inner (𝕜 := ℂ) (coordL2 f) (coordL2 f)).congr
    filter_upwards [hLp] with x hx
    exact congrArg (fun z : ℂ => ⟪z, z⟫_ℂ) hx
  calc
    ‖coordL2 f‖ ^ 2 = RCLike.re ⟪coordL2 f, coordL2 f⟫_ℂ :=
      norm_sq_eq_re_inner (𝕜 := ℂ) (coordL2 f)
    _ = RCLike.re (∫ x, ⟪f x, f x⟫_ℂ) :=
      congrArg RCLike.re (schwartz_inner_eq_integral f f)
    _ = ∫ x, ‖f x‖ ^ 2 := by
      rw [← integral_re hi]
      simp only [← norm_sq_eq_re_inner (𝕜 := ℂ)]

private theorem lower_cubicSchwartz_norm (B : Fin n → Fin n → Fin n → ℝ)
    (hs : CubicSymmetric B) (t : ℝ) (i : Fin n) :
    ‖coordL2 (schwartzLower i (cubicSchwartz B t))‖ ^ 2 =
      2 * t ^ 2 * ∫ x, (3 * wickQuad (B i) x) ^ 2 ∂gaussLaw 0 := by
  have hmeas : Measurable (fun y : Fin n → ℝ => (3 * wickQuad (B i) y) ^ 2) := by
    unfold wickQuad
    fun_prop
  have hmap := integral_map (μ := vacuumMeasure n) (stdRead n).continuous.measurable.aemeasurable
    hmeas.aestronglyMeasurable
  rw [(stdRead_measurePreserving n).map_eq] at hmap
  rw [coordL2_norm_sq, hmap, vacuumMeasure,
    integral_withDensity_eq_integral_smul (vacuumDensity_measurable n)]
  rw [← integral_const_mul]
  congr 1
  funext x
  rw [lower_cubicSchwartz B hs, norm_mul, norm_mul, Complex.norm_I, one_mul,
    cubicSchwartz_apply, norm_mul, phaseAt, waveNorm, one_mul, mul_pow, Complex.norm_real]
  simp only [vacuumDensity, NNReal.smul_def, NNReal.coe_pow, coe_nnnorm, smul_eq_mul]
  rw [Real.norm_eq_abs, sq_abs, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  ring

/-- The finite real Wick cubic phase applied to the ordinary normalized oscillator vacuum,
in coordinates with oscillator scale one. -/
def coordinateCubicPhase (B : Fin n → Fin n → Fin n → ℝ) (t : ℝ) : Osc n :=
  coordL2 (cubicSchwartz B t)

/-- The vector is the unit-modulus cubic multiplier on the normalized vacuum.
The argument of the cubic has variance one in each coordinate. -/
theorem coordinateCubicPhase_ae (B : Fin n → Fin n → Fin n → ℝ) (t : ℝ) :
    ⇑(coordinateCubicPhase B t) =ᵐ[(volume : Measure (Coord n))]
      fun x => wave t (wickCubic B (fun i => Real.sqrt 2 * x i)) * (show Osc n from coordinateVacuum n) x := by
  have hg := (vacuumSchwartz n).coeFn_toLp 2 volume
  change ⇑(coordL2 (vacuumSchwartz n)) =ᵐ[volume] vacuumSchwartz n at hg
  rw [vacuumSchwartz_toLp] at hg
  filter_upwards [(cubicSchwartz B t).coeFn_toLp 2 volume, hg] with x hf hx
  exact hf.trans (by rw [cubicSchwartz_apply, ← hx]; rfl)

/-- An exact graph witness and first number form for the finite cubic phase on vacuum.
The derivative sum uses the independent variance-one Gaussian coordinates. -/
theorem coordinateCubicPhase_number (B : Fin n → Fin n → Fin n → ℝ) (hs : CubicSymmetric B)
    (t : ℝ) :
    ∃ w : Osc n,
      Graph (number one_pos (coordinateId n)).operator (coordinateCubicPhase B t) w ∧
      Complex.re ⟪coordinateCubicPhase B t, w⟫_ℂ =
        t ^ 2 * (∑ i, ∫ x, (3 * wickQuad (B i) x) ^ 2 ∂gaussLaw 0) ∧
      Complex.re ⟪coordinateCubicPhase B t, w⟫_ℂ =
        18 * t ^ 2 * (∑ i, ∑ j, ∑ k, B i j k ^ 2) := by
  let f := cubicSchwartz B t
  have h : Complex.re ⟪coordinateCubicPhase B t, coordL2 (numberAction f)⟫_ℂ =
      t ^ 2 * (∑ i, ∫ x, (3 * wickQuad (B i) x) ^ 2 ∂gaussLaw 0) := by
    change Complex.re ⟪coordL2 f, coordL2 (numberAction f)⟫_ℂ = _
    rw [numberAction_form]
    simp only [f, lower_cubicSchwartz_norm B hs, ← Finset.mul_sum]
    ring
  refine ⟨coordL2 (numberAction f), numberAction_graph f, h, ?_⟩
  rw [h, wickCubic_gradient_sq B hs]
  ring

/-- The cubic phase belongs to the first number form domain, with the exact
coefficient-mass value. -/
theorem coordinateCubicPhase_number_form (B : Fin n → Fin n → Fin n → ℝ)
    (hs : CubicSymmetric B) (t : ℝ) :
    let v := coordinateCubicPhase B t
    (number (H := oscillatorSpace n) one_pos (LinearIsometryEquiv.refl ℂ (oscillatorSpace n).E)).form
      v v ((18 * t ^ 2 * (∑ i, ∑ j, ∑ k, B i j k ^ 2) : ℝ) : ℂ) := by
  let v := coordinateCubicPhase B t
  let N := number (H := oscillatorSpace n) one_pos (coordinateId n)
  have hn : N.nonnegative := number_nonnegative _ _
  obtain ⟨w, hw, _, hvalue⟩ := coordinateCubicPhase_number B hs t
  obtain ⟨z, hz, _⟩ := (rootSquare hn v w).mp hw
  have hf : N.form v v ((‖z‖ ^ 2 : ℝ) : ℂ) :=
    ⟨z, z, hz, hz, (inner_self_eq_norm_sq_to_K _).trans (Complex.ofReal_pow _ _).symm⟩
  have he := congrArg Complex.re ((formOperatorPair hn hz.choose hw).mp hf)
  simp only [Complex.ofReal_re] at he
  rw [he.symm.trans hvalue] at hf
  exact hf

/-- Any bound on the finite coefficient mass gives a uniform number-form bound. -/
theorem coordinateCubicPhase_number_bound (B : Fin n → Fin n → Fin n → ℝ)
    (hs : CubicSymmetric B) (t C : ℝ) (hC : (∑ i, ∑ j, ∑ k, B i j k ^ 2) ≤ C) :
    ∃ E : ℝ, E ≤ 18 * t ^ 2 * C ∧
      let v := coordinateCubicPhase B t
      (number (H := oscillatorSpace n) one_pos (LinearIsometryEquiv.refl ℂ (oscillatorSpace n).E)).form
        v v (E : ℂ) :=
  ⟨_, mul_le_mul_of_nonneg_left hC (by positivity), coordinateCubicPhase_number_form B hs t⟩

end QG.Scalar.Laboratory
