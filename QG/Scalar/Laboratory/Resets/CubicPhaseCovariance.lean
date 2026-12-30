import QG.Scalar.Laboratory.Resets.CubicPhaseNumber

/-! The full derivative covariance of a finite cubic phase in oscillator coordinates. -/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate InnerProductSpace NNReal

namespace QG.Scalar.Laboratory

open ScalarModel Oscillator Recognition Boson
open private schwartz_inner_eq_integral from QG.Oscillator.Schwartz
open private coordL2 from QG.Scalar.Laboratory.Resets.ResetNumber
open private schwartzLower from QG.Scalar.Laboratory.Resets.SchwartzNumberForm
open private cubicSchwartz lower_cubicSchwartz cubicSchwartz_apply phaseAt
  from QG.Scalar.Laboratory.Resets.CubicPhaseNumber
open private vacuumSchwartz vacuumDensity vacuumDensity_measurable vacuumMeasure stdRead
  stdRead_measurePreserving from QG.Scalar.Laboratory.Resets.SchwartzVacuumGaussian

variable {n : ℕ}

private theorem wickQuad_add' (A B : Fin n → Fin n → ℝ) (x : Fin n → ℝ) :
    wickQuad (A + B) x = wickQuad A x + wickQuad B x := by
  simp only [wickQuad, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Covariance of two symmetric quadratic Wick slices in the variance-one law. -/
theorem wickQuad_covariance (A B : Fin n → Fin n → ℝ) (hA : ∀ i j, A i j = A j i)
    (hB : ∀ i j, B i j = B j i) :
    (∫ x, wickQuad A x * wickQuad B x ∂gaussLaw 0) =
      2 * ∑ i, ∑ j, A i j * B i j := by
  have hAB : ∀ i j, (A + B) i j = (A + B) j i := by
    intro i j
    simp only [Pi.add_apply, hA i j, hB i j]
  have h := wickQuad_sq (A + B) hAB
  have ha := (wickQuad_mem A).integrable_mul (wickQuad_mem A)
  have hb := (wickQuad_mem B).integrable_mul (wickQuad_mem B)
  have hab := (wickQuad_mem A).integrable_mul (wickQuad_mem B)
  simp_rw [wickQuad_add'] at h
  calc
    _ = (∫ x, (wickQuad A x + wickQuad B x)^2 ∂gaussLaw 0) / 2 -
        (∫ x, wickQuad A x ^ 2 ∂gaussLaw 0) / 2 -
        (∫ x, wickQuad B x ^ 2 ∂gaussLaw 0) / 2 := by
      have he (x : Fin n → ℝ) : (wickQuad A x + wickQuad B x)^2 =
          wickQuad A x * wickQuad A x + 2 * (wickQuad A x * wickQuad B x) +
            wickQuad B x * wickQuad B x := by ring
      simp_rw [he]
      have h₁ := integral_add (ha.add (hab.const_mul 2)) hb
      have h₂ := integral_add ha (hab.const_mul 2)
      simp only [Pi.add_apply, Pi.mul_apply] at h₁ h₂
      rw [h₁, h₂, integral_const_mul]
      simp only [pow_two]
      ring
    _ = _ := by
      rw [h, wickQuad_sq A hA, wickQuad_sq B hB]
      have he (i j : Fin n) : ((A + B) i j)^2 =
          A i j ^ 2 + 2 * (A i j * B i j) + B i j ^ 2 := by
        simp only [Pi.add_apply]
        ring
      simp_rw [he, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring

/-- The full covariance matrix of the unnormalized Schwartz lowering
outputs on the finite phase vacuum. The normalized oscillator annihilator
includes a factor of 1 / √2. -/
theorem cubicPhase_lower_covariance (B : Fin n → Fin n → Fin n → ℝ) (hs : CubicSymmetric B)
    (t : ℝ) (i j : Fin n) :
    ⟪coordL2 (schwartzLower i (cubicSchwartz B t)),
      coordL2 (schwartzLower j (cubicSchwartz B t))⟫_ℂ =
      ((36 * t ^ 2 * ∑ a, ∑ b, B i a b * B j a b : ℝ) : ℂ) := by
  let f (i : Fin n) (x : Fin n → ℝ) : ℝ := 3 * wickQuad (B i) x
  let g (x : Fin n → ℝ) : ℂ := (f i x * f j x : ℝ)
  have hmeas : Measurable g := by
    unfold g f wickQuad
    fun_prop
  have hmap := integral_map (μ := vacuumMeasure n) (stdRead n).continuous.measurable.aemeasurable
    hmeas.aestronglyMeasurable
  rw [(stdRead_measurePreserving n).map_eq] at hmap
  have hpair : (∫ x, g x ∂gaussLaw 0) =
      ((18 * ∑ a, ∑ b, B i a b * B j a b : ℝ) : ℂ) := by
    simp only [g, integral_complex_ofReal]
    congr 1
    have hcov := wickQuad_covariance (B i) (B j) (hs.2 i) (hs.2 j)
    change (∫ x, (3 * wickQuad (B i) x) * (3 * wickQuad (B j) x) ∂gaussLaw 0) = _
    simp_rw [show ∀ x : Fin n → ℝ, (3 * wickQuad (B i) x) * (3 * wickQuad (B j) x) =
      9 * (wickQuad (B i) x * wickQuad (B j) x) by intro x; ring]
    rw [integral_const_mul, hcov]
    ring
  rw [schwartz_inner_eq_integral, show ((36 * t ^ 2 * ∑ a, ∑ b, B i a b * B j a b : ℝ) : ℂ) =
    ((2 * t ^ 2 : ℝ) : ℂ) * ((18 * ∑ a, ∑ b, B i a b * B j a b : ℝ) : ℂ) by
      rw [← Complex.ofReal_mul]
      congr 1
      ring, ← hpair, hmap, vacuumMeasure,
    integral_withDensity_eq_integral_smul (vacuumDensity_measurable n), ← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  dsimp only
  rw [lower_cubicSchwartz B hs, lower_cubicSchwartz B hs,
    RCLike.inner_apply', cubicSchwartz_apply, phaseAt]
  let p := wave t (wickCubic B (stdRead n x))
  let v := vacuumSchwartz n x
  let a := f i (stdRead n x)
  let b := f j (stdRead n x)
  simp only [vacuumDensity, NNReal.smul_def, NNReal.coe_pow, coe_nnnorm, Complex.real_smul]
  change conj ((Complex.I * (↑(t * (Real.sqrt 2 * a)) : ℂ)) * (p * v)) *
    ((Complex.I * (↑(t * (Real.sqrt 2 * b)) : ℂ)) * (p * v)) =
      ((2 * t ^ 2 : ℝ) : ℂ) * (((‖v‖ ^ 2 : ℝ) : ℂ) * ((a * b : ℝ) : ℂ))
  have hw : conj p * p = 1 := by
    rw [Complex.conj_mul', show ‖p‖ = 1 from waveNorm _ _]
    norm_num
  have hsqrt : (Real.sqrt 2 : ℂ)^2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), Complex.ofReal_ofNat]
  calc
    _ = (Complex.I * Complex.I) * (-1) *
        ((t : ℂ)^2 * ((Real.sqrt 2 : ℂ)^2 * (a : ℂ) * (b : ℂ))) *
          (conj p * p) * (conj v * v) := by
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      push_cast
      ring
    _ = _ := by
      rw [Complex.I_mul_I, hw, Complex.conj_mul', hsqrt]
      push_cast
      ring

end QG.Scalar.Laboratory
