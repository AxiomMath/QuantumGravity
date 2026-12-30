import QG.Scalar.Laboratory.Resets.CoordinateLowerSector

/-! Lowering a cubic phase on an arbitrary Schwartz input in the variance-one chart. -/

noncomputable section
open MeasureTheory
open scoped BigOperators ContDiff LineDeriv

namespace QG.Scalar.Laboratory
open ScalarModel Oscillator Boson Approximation
open private coordL2 from QG.Scalar.Laboratory.Resets.ResetNumber
open private schwartzLower Q_apply dir from QG.Scalar.Laboratory.Resets.SchwartzNumberForm
open private normalizedLower from QG.Scalar.Laboratory.Resets.CoordinateLowerSector
open private phaseAt phaseAt_temperate phaseAt_dir from QG.Scalar.Laboratory.Resets.CubicPhaseNumber
open private stdRead from QG.Scalar.Laboratory.Resets.SchwartzVacuumGaussian

variable {n : ℕ}

abbrev CoordinateCubic (n : ℕ) := Fin n → Fin n → Fin n → ℝ

/-- Apply the original cubic multiplication to an arbitrary coordinate Schwartz function. -/
def cubicPhaseSchwartz (B : CoordinateCubic n) (t : ℝ) (f : SchwartzMap (Coord n) ℂ) :
    SchwartzMap (Coord n) ℂ :=
  SchwartzMap.smulLeftCLM ℂ (phaseAt B t) f

theorem cubicPhaseSchwartz_apply (B : CoordinateCubic n) (t : ℝ)
    (f : SchwartzMap (Coord n) ℂ) (x : Coord n) :
    cubicPhaseSchwartz B t f x = phaseAt B t x * f x :=
  SchwartzMap.smulLeftCLM_apply_apply (phaseAt_temperate B t) _ _

/-- The normalized lowering differential expression before passing to Lebesgue L². -/
def coordinateLowerSchwartz (i : Fin n) (f : SchwartzMap (Coord n) ℂ) :
    SchwartzMap (Coord n) ℂ :=
  (Oscillator.scale 1 : ℂ) • schwartzLower i f

theorem coordinateLowerSchwartz_toLp (i : Fin n) (f : SchwartzMap (Coord n) ℂ) :
    coordL2 (coordinateLowerSchwartz i f) = normalizedLower i f := by
  change SchwartzMap.toLpCLM ℂ (E := Coord n) (F := ℂ) 2 volume _ = _
  exact (SchwartzMap.toLpCLM ℂ (E := Coord n) (F := ℂ) 2 volume).map_smul _ _

/-- The commutator with normalized lowering, in the coordinate Schwartz chart. -/
def cubicLowerDifference (B : CoordinateCubic n) (t : ℝ) (i : Fin n)
    (f : SchwartzMap (Coord n) ℂ) : SchwartzMap (Coord n) ℂ :=
  coordinateLowerSchwartz i (cubicPhaseSchwartz B t f) -
    cubicPhaseSchwartz B t (coordinateLowerSchwartz i f)

private theorem scale_one_sqrt_two :
    Oscillator.scale 1 * Real.sqrt 2 = 1 := by
  rw [Oscillator.scale, ← Real.sqrt_mul (by positivity)]
  norm_num

/-- Exact normalized chain rule. The variance-one change of coordinates cancels
the scalar in the normalized annihilation operator. -/
theorem cubicLowerDifference_apply (B : CoordinateCubic n) (hB : CubicSymmetric B)
    (t : ℝ) (i : Fin n) (f : SchwartzMap (Coord n) ℂ) (x : Coord n) :
    cubicLowerDifference B t i f x =
      (3 * Complex.I * (t : ℂ)) * phaseAt B t x * (wickQuad (B i) (stdRead n x) : ℂ) * f x := by
  simp only [cubicLowerDifference, sub_apply, cubicPhaseSchwartz_apply,
    coordinateLowerSchwartz, smul_apply, smul_eq_mul, schwartzLower,
    add_apply, Q_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hf : (cubicPhaseSchwartz B t f : Coord n → ℂ) = phaseAt B t * (f : Coord n → ℂ) :=
    funext (cubicPhaseSchwartz_apply B t f)
  rw [hf, fderiv_mul ((phaseAt_temperate B t).1.differentiable (by simp) x) (f.differentiable x)]
  simp only [add_apply, smul_apply, smul_eq_mul, phaseAt_dir B hB,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  have h := congrArg Complex.ofReal scale_one_sqrt_two
  simp only [Complex.ofReal_mul, Complex.ofReal_one] at h
  linear_combination h * (3 * Complex.I * (t : ℂ) * phaseAt B t x *
    (wickQuad (B i) (stdRead n x) : ℂ) * f x)

theorem cubicLowerDifference_toLp (B : CoordinateCubic n) (t : ℝ) (i : Fin n)
    (f : SchwartzMap (Coord n) ℂ) :
    coordL2 (cubicLowerDifference B t i f) =
      (show Osc n from normalizedLower i (cubicPhaseSchwartz B t f)) -
        coordL2 (cubicPhaseSchwartz B t (coordinateLowerSchwartz i f)) := by
  change (SchwartzMap.toLpCLM ℂ (E := Coord n) (F := ℂ) 2 volume) (_ - _) = _
  rw [map_sub]
  exact congrArg (fun v : Osc n => v - coordL2 (cubicPhaseSchwartz B t (coordinateLowerSchwartz i f)))
    (coordinateLowerSchwartz_toLp i (cubicPhaseSchwartz B t f))

end QG.Scalar.Laboratory
