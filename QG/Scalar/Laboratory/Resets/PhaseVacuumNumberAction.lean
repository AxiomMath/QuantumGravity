import QG.Scalar.Laboratory.Resets.PhaseDifferentialRows

/-! Exact one-plus-number action on the actual finite cubic phase vacuum. -/

noncomputable section
open MeasureTheory
open scoped BigOperators ContDiff InnerProductSpace LineDeriv

namespace QG.Scalar.Laboratory
open ScalarModel hiding raise
open Oscillator Boson Recognition
open private coordL2 coordinateId numberAction from QG.Scalar.Laboratory.Resets.ResetNumber
open private schwartzLower raise Q Q_apply dir numberAction_factor from QG.Scalar.Laboratory.Resets.SchwartzNumberForm
open private scale_mul_raise_realize from QG.Scalar.Laboratory.Resets.CoordinateLowerSector
open private phaseAt phaseAt_dir phaseAt_temperate cubicSchwartz vacuumSchwartz_deriv
  from QG.Scalar.Laboratory.Resets.CubicPhaseNumber
open private stdRead vacuumSchwartz from QG.Scalar.Laboratory.Resets.SchwartzVacuumGaussian
open private wick_realize from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WickNumberMultiplier
open private scale_one_sqrt_two from QG.Scalar.Laboratory.Resets.PhaseDifferential
open private varianceOne_pair from QG.Scalar.Laboratory.Resets.PhaseDifferentialRows

variable {n : ℕ}

private abbrev pVac (n : ℕ) : CorePoly n := unitPoly one_pos (coordinateId n) 0

private def sliceKernel (B : CoordinateCubic n) (i : Fin n) : WickKernel n :=
  fun ad => B i ad.1 ad.2

private theorem sliceKernel_symm (B : CoordinateCubic n) (hB : CubicSymmetric B)
    (i a d : Fin n) : sliceKernel B i (a, d) = sliceKernel B i (d, a) := by
  exact congrArg Complex.ofReal (hB.2 i a d)

private theorem sliceRealize (B : CoordinateCubic n) (hB : CubicSymmetric B)
    (i : Fin n) (p : CorePoly n) (x : Coord n) :
    schwartzRealize one_pos (wickQuadratic 1 (sliceKernel B i) p) x =
      (wickQuad (B i) (stdRead n x) : ℂ) * schwartzRealize one_pos p x := by
  rw [schwartzRealize_apply, schwartzRealize_apply,
    wick_realize one_pos (sliceKernel B i) (sliceKernel_symm B hB i)]
  simp only [wickNumberSymbol, varianceOne_pair, sliceKernel, Fintype.sum_prod_type,
    wickQuad, Complex.ofReal_sum, Complex.ofReal_mul]

private def normalizedRaiseSchwartz (i : Fin n) (f : SchwartzMap (Coord n) ℂ) :
    SchwartzMap (Coord n) ℂ :=
  (scale 1 : ℂ) • raise i f

private theorem cubicRaise_apply (B : CoordinateCubic n) (hB : CubicSymmetric B) (t : ℝ)
    (i : Fin n) (f : SchwartzMap (Coord n) ℂ) (x : Coord n) :
    normalizedRaiseSchwartz i (cubicPhaseSchwartz B t f) x =
      phaseAt B t x * normalizedRaiseSchwartz i f x -
        (3 * Complex.I * (t : ℂ)) * phaseAt B t x * (wickQuad (B i) (stdRead n x) : ℂ) * f x := by
  simp only [normalizedRaiseSchwartz, smul_apply, smul_eq_mul, raise, sub_apply, Q_apply,
    SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hf : (cubicPhaseSchwartz B t f : Coord n → ℂ) = phaseAt B t * (f : Coord n → ℂ) :=
    funext (cubicPhaseSchwartz_apply B t f)
  rw [hf, fderiv_mul ((phaseAt_temperate B t).1.differentiable (by simp) x) (f.differentiable x)]
  simp only [Pi.mul_apply, add_apply, smul_apply, smul_eq_mul, phaseAt_dir B hB, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  have h := congrArg Complex.ofReal scale_one_sqrt_two
  simp only [Complex.ofReal_mul, Complex.ofReal_one] at h
  linear_combination -h * (3 * Complex.I * (t : ℂ) * phaseAt B t x *
    (wickQuad (B i) (stdRead n x) : ℂ) * f x)

private theorem coordinateLower_vac (i : Fin n) :
    coordinateLowerSchwartz i (vacuumSchwartz n) = 0 := by
  ext x
  simp [coordinateLowerSchwartz, schwartzLower, Q_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv,
    vacuumSchwartz_deriv]

private theorem lower_vac_phase (B : CoordinateCubic n) (hB : CubicSymmetric B) (t : ℝ)
    (i : Fin n) :
    coordinateLowerSchwartz i (cubicSchwartz B t) =
      (3 * Complex.I * (t : ℂ)) • cubicPhaseSchwartz B t
        (schwartzRealize one_pos (wickQuadratic 1 (sliceKernel B i) (pVac n))) := by
  ext x
  have hd := cubicLowerDifference_apply B hB t i (vacuumSchwartz n) x
  simp only [cubicLowerDifference, coordinateLower_vac, cubicPhaseSchwartz_apply, sub_apply,
    zero_apply, mul_zero, sub_zero] at hd
  change coordinateLowerSchwartz i (cubicPhaseSchwartz B t (vacuumSchwartz n)) x = _
  rw [hd, smul_apply, smul_eq_mul, cubicPhaseSchwartz_apply, sliceRealize B hB]
  change _ = (3 * Complex.I * (t : ℂ)) * (phaseAt B t x *
    ((wickQuad (B i) (stdRead n x) : ℂ) * (vacuumSchwartz n) x))
  ring

private theorem raise_smul (i : Fin n) (z : ℂ) (f : SchwartzMap (Coord n) ℂ) :
    raise i (z • f) = z • raise i f := by
  have hQ : Q i (z • f) = z • Q i f :=
    (SchwartzMap.smulLeftCLM ℂ _).map_smul _ _
  simp only [raise, LineDeriv.lineDerivOp_smul, hQ, smul_sub]

private theorem normalized_factor (f : SchwartzMap (Coord n) ℂ) :
    numberAction f = ∑ i, normalizedRaiseSchwartz i (coordinateLowerSchwartz i f) := by
  rw [numberAction_factor, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [normalizedRaiseSchwartz, coordinateLowerSchwartz, raise_smul, smul_smul]
  rw [← pow_two, scale_sq one_pos, Complex.ofReal_one, one_div]

/-- The polynomial before multiplication by the common phase of the number output. -/
def cubicVacuumNumberPolynomial (B : CoordinateCubic n) (t : ℝ) : CorePoly n :=
  let z := 3 * Complex.I * (t : ℂ)
  let q (i : Fin n) := wickQuadratic 1 (sliceKernel B i)
  pVac n + z • (∑ i, create 1 i (q i (pVac n))) - z ^ 2 • (∑ i, q i (q i (pVac n)))

/-- Exact actual number action on the phase vacuum with both Wick corrections. -/
theorem cubicVacuumNumberAction (B : CoordinateCubic n) (hB : CubicSymmetric B) (t : ℝ) :
    cubicSchwartz B t + numberAction (cubicSchwartz B t) =
      cubicPhaseSchwartz B t (schwartzRealize one_pos (cubicVacuumNumberPolynomial B t)) := by
  rw [normalized_factor]
  ext x
  let z : ℂ := 3 * Complex.I * (t : ℂ)
  let q (i : Fin n) := wickQuadratic 1 (sliceKernel B i)
  let g (i : Fin n) := schwartzRealize one_pos (q i (pVac n))
  have h (i : Fin n) :
      (normalizedRaiseSchwartz i (coordinateLowerSchwartz i (cubicSchwartz B t))) x =
        phaseAt B t x * (z * schwartzRealize one_pos (create 1 i (q i (pVac n))) x -
          z ^ 2 * schwartzRealize one_pos (q i (q i (pVac n))) x) := by
    rw [lower_vac_phase B hB, show (3 * Complex.I * (t : ℂ)) = z from rfl]
    change normalizedRaiseSchwartz i (z • cubicPhaseSchwartz B t (g i)) x = _
    have hm (f : SchwartzMap (Coord n) ℂ) :
        normalizedRaiseSchwartz i (z • f) = z • normalizedRaiseSchwartz i f := by
      simp only [normalizedRaiseSchwartz, raise_smul]
      exact smul_comm _ _ _
    rw [hm, smul_apply, smul_eq_mul, cubicRaise_apply B hB, show 3 * Complex.I * (t : ℂ) = z from rfl,
      show normalizedRaiseSchwartz i (g i) = schwartzRealize one_pos (create 1 i (q i (pVac n)))
        from scale_mul_raise_realize i (q i (pVac n))]
    simp only [g, q, sliceRealize B hB]
    ring
  have hc : cubicSchwartz B t x = phaseAt B t x * schwartzRealize one_pos (pVac n) x :=
    cubicPhaseSchwartz_apply B t (vacuumSchwartz n) x
  simp only [add_apply, sum_apply, h, hc, cubicPhaseSchwartz_apply]
  have he : schwartzRealize one_pos (cubicVacuumNumberPolynomial B t) =
      (schwartzEmbedding one_pos)
        (pVac n + z • (∑ i, create 1 i (q i (pVac n))) - z ^ 2 • (∑ i, q i (q i (pVac n)))) := rfl
  rw [he]
  simp only [map_sub, map_add, map_smul, map_sum, sub_apply, add_apply, smul_apply,
    smul_eq_mul, sum_apply, Finset.sum_sub_distrib, ← Finset.mul_sum]
  change _ = phaseAt B t x *
    (schwartzRealize one_pos (pVac n) x + z * (∑ i, schwartzRealize one_pos (create 1 i (q i (pVac n))) x) -
      z ^ 2 * ∑ i, schwartzRealize one_pos (q i (q i (pVac n))) x)
  ring

end QG.Scalar.Laboratory
