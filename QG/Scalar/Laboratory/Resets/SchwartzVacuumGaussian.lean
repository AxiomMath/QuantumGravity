import QG.Scalar.Laboratory.Resets.ResetNumber
import QG.Scalar.Laboratory.Paths.PathCoordinateJoin
import QG.Scalar.Laboratory.Resets.CubicGaussianFinite

/-! The normalized ordinary oscillator vacuum induces the variance-one product law
after the coordinate rescaling by the square root of two. -/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate InnerProductSpace ENNReal NNReal

namespace QG.Scalar.Laboratory
open ScalarModel Oscillator Approximation Recognition Boson

open private coordinateId coordL2 from QG.Scalar.Laboratory.Resets.ResetNumber
open private coordinateVacuum_spec from QG.Scalar.Laboratory.Paths.PathCoordinateJoin
open private coordinateAction from QG.Scalar.Laboratory.Paths.PathMemoryComplete

variable {n : ℕ}

private def vacuumSchwartz (n : ℕ) : SchwartzMap (Coord n) ℂ :=
  schwartzRealize one_pos (unitPoly one_pos (coordinateId n) 0)

private theorem vacuumSchwartz_toLp (n : ℕ) :
    coordL2 (vacuumSchwartz n) = coordinateVacuum n := by
  change coordL2 (vacuumSchwartz n) = occupationBasis one_pos (coordinateId n) 0
  rw [occupationBasis_apply]
  rfl

private theorem vacuumSchwartz_apply (x : Coord n) :
    vacuumSchwartz n x =
      (‖core one_pos (coordinateId n) (packet 1 0)‖ : ℂ)⁻¹ * gaussian 1 x := by
  rw [vacuumSchwartz, schwartzRealize_apply, unitPoly, map_smul, packet_zero, realize_one]
  rfl

private def stdRead (n : ℕ) : Coord n →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi (fun i => Real.sqrt 2 • EuclideanSpace.proj i)

private theorem stdRead_apply (x : Coord n) (i : Fin n) :
    stdRead n x i = Real.sqrt 2 * x i := rfl

private def vacuumDensity (n : ℕ) (x : Coord n) : ℝ≥0 := ‖vacuumSchwartz n x‖₊ ^ 2

private theorem vacuumDensity_measurable (n : ℕ) : Measurable (vacuumDensity n) := by
  unfold vacuumDensity
  fun_prop

private def vacuumMeasure (n : ℕ) : Measure (Coord n) :=
  volume.withDensity (fun x => (vacuumDensity n x : ℝ≥0∞))

private instance vacuumMeasure_finite (n : ℕ) : IsFiniteMeasure (vacuumMeasure n) := by
  have hi := (memLp_two_iff_integrable_sq_norm
    (vacuumSchwartz n).continuous.aestronglyMeasurable).mp ((vacuumSchwartz n).memLp 2 volume)
  apply isFiniteMeasure_withDensity
  have h := (hasFiniteIntegral_iff_enorm.mp hi.2).ne
  simpa [vacuumDensity, Real.enorm_eq_ofReal (sq_nonneg _), ENNReal.ofReal_pow,
    norm_nonneg, enorm_eq_nnnorm] using h

private def characterMomentum (a : Fin n → ℝ) : Coord n :=
  (-Real.sqrt 2) • WithLp.toLp 2 a

private theorem characterMomentum_inner (a : Fin n → ℝ) (x : Coord n) :
    ⟪characterMomentum a, x⟫_ℝ = -(∑ i, a i * stdRead n x i) := by
  rw [characterMomentum, real_inner_smul_left, PiLp.inner_apply, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [RCLike.inner_apply, conj_trivial, stdRead_apply]
  ring

private theorem vacuumMeasure_char (a : Fin n → ℝ) :
    (∫ x, gaussChar a (stdRead n x) ∂vacuumMeasure n) =
      ⟪coordinateVacuum n, weylCoord 1 0 (characterMomentum a) (coordinateVacuum n)⟫_ℂ := by
  rw [vacuumMeasure, integral_withDensity_eq_integral_smul (vacuumDensity_measurable n)]
  let g : Osc n := coordinateVacuum n
  change _ = ⟪g, weylCoord 1 0 (characterMomentum a) g⟫_ℂ
  rw [L2.inner_def]
  have hg := (vacuumSchwartz n).coeFn_toLp 2 volume
  change ⇑(coordL2 (vacuumSchwartz n)) =ᵐ[volume] vacuumSchwartz n at hg
  rw [vacuumSchwartz_toLp] at hg
  apply integral_congr_ae
  change ⇑g =ᵐ[volume] vacuumSchwartz n at hg
  filter_upwards [hg, weylCoord_apply 1 0 (characterMomentum a) g]
    with x hx hw
  simp only [hw, smul_zero, sub_zero, hx, div_one, characterMomentum_inner,
    RCLike.inner_apply', Complex.ofReal_neg, gaussChar]
  rw [show Complex.I * -(↑(∑ i, a i * stdRead n x i) : ℂ) =
    -Complex.I * (↑(∑ i, a i * stdRead n x i) : ℂ) by ring]
  simp only [NNReal.smul_def, Complex.real_smul, vacuumDensity, NNReal.coe_pow, coe_nnnorm]
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  ring

private theorem characterMomentum_weight (a : Fin n → ℝ) :
    (weightG 1 (WithLp.toLp 2 (0, characterMomentum a)) : ℂ) =
      Complex.exp (-(↑(∑ i, a i ^ 2) : ℂ) / 2) := by
  have hnorm : ‖(WithLp.toLp 2 (0, characterMomentum a) : PhaseSpace n)‖ ^ 2 =
        2 * ∑ i, a i ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖(0 : Coord n)‖ ^ 2 + ‖characterMomentum a‖ ^ 2 = _
    rw [norm_zero, zero_pow (by decide), zero_add, characterMomentum, norm_smul, mul_pow,
      norm_neg, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num),
      EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  rw [weightG, hnorm, Complex.ofReal_exp]
  congr 1
  push_cast
  norm_num [temp]
  ring

/-- Under squared vacuum amplitude times Lebesgue measure, the rescaled coordinates
are independent, centered, variance-one real Gaussians. -/
private theorem stdRead_measurePreserving (n : ℕ) :
    MeasurePreserving (stdRead n) (vacuumMeasure n) (gaussLaw 0) := by
  refine ⟨(stdRead n).continuous.measurable, ?_⟩
  have : IsFiniteMeasure (Measure.map (stdRead n) (vacuumMeasure n)) := inferInstance
  apply gaussDetermines
  intro a
  rw [integral_map (stdRead n).continuous.measurable.aemeasurable (gaussBB a).1.aestronglyMeasurable,
    vacuumMeasure_char, gauss_integral]
  have h := (coordinateVacuum_spec n).1 (WithLp.toLp 2 (0, characterMomentum a))
  change ⟪coordinateVacuum n, weylCoord 1 0 (characterMomentum a) (coordinateVacuum n)⟫_ℂ = _ at h
  rw [h, characterMomentum_weight]
  simp [neg_div]

end QG.Scalar.Laboratory
