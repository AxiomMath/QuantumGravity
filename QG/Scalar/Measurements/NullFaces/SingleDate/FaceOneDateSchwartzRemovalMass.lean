import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateRemovalCount
import QG.Scalar.Laboratory.Resets.PhaseDifferentialRows

/-! Full Schwartz occupation sums for the ordered normalized removal words. -/

noncomputable section

open QG.ScalarModel QG.Oscillator QG.Spectral
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Laboratory

open private coordL2 coordinateId from QG.Scalar.Laboratory.Resets.ResetNumber
open private occupationGrid normalizedLower_coeff from QG.Scalar.Laboratory.Resets.CoordinateLowerSector

variable {n : ℕ}

private def occupationCoeff (f : SchwartzMap (Coord n) ℂ) (v : Occupation n) : ℂ :=
  ⟪occupationGrid n v, (show (QG.Approximation.oscillatorSpace n).E from coordL2 f)⟫_ℂ

/-- The full diagonal moment in the coordinate occupation basis. -/
def oneDateSchwartzOccupationMass (a : Occupation n → ℝ) (f : SchwartzMap (Coord n) ℂ) : ℝ≥0∞ :=
  ∑' v : Occupation n, ENNReal.ofReal (a v) *
    ENNReal.ofReal (‖occupationCoeff f v‖^2)

/-- The squared norms of all Schwartz removal words with the given slot weights. -/
def oneDateSchwartzRemovalWordsSq (a : List (Fin n → ℝ))
    (f : SchwartzMap (Coord n) ℂ) : ℝ≥0∞ :=
  match a with
  | [] => ENNReal.ofReal (‖coordL2 f‖^2)
  | w :: rest => ∑ i, ENNReal.ofReal ((w i)^2) *
    oneDateSchwartzRemovalWordsSq rest (coordinateLowerSchwartz i f)

private theorem occupationMass_one (f : SchwartzMap (Coord n) ℂ) :
    oneDateSchwartzOccupationMass (fun _ => 1) f = ENNReal.ofReal (‖coordL2 f‖^2) := by
  have hId : Graph (numberOp one_pos (coordinateId n) 0) (coordL2 f) (coordL2 f) :=
    (numberOp_zero one_pos (coordinateId n) _ _).mpr rfl
  rw [numberOp_eq] at hId
  have hs := basisMoment (occupationGrid n) (powerWeight 0) QG.Recognition.freqMeas hId
  simp only [QG.Recognition.freq, powerWeight, pow_zero, Complex.ofReal_one, one_mul] at hs
  have hsum : HasSum (fun v => ‖occupationCoeff f v‖^2) (‖coordL2 f‖^2) := by
    refine hs.congr_fun fun v => ?_
    exact congrArg (fun z : ℂ => ‖z‖^2) ((occupationGrid n).repr_apply_apply (coordL2 f) v).symm
  calc
    _ = ∑' v : Occupation n, ENNReal.ofReal (‖occupationCoeff f v‖^2) := by
      simp [oneDateSchwartzOccupationMass]
    _ = ENNReal.ofReal (∑' v : Occupation n, ‖occupationCoeff f v‖^2) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hsum.summable).symm
    _ = _ := congrArg ENNReal.ofReal hsum.tsum_eq

private theorem occupationMass_lower (f : SchwartzMap (Coord n) ℂ)
    (a : Occupation n → ℝ) (i : Fin n) :
    oneDateSchwartzOccupationMass a (coordinateLowerSchwartz i f) =
      oneDateSchwartzOccupationMass (fun v => (v i : ℝ) * a (v - step i)) f := by
  let g (v : Occupation n) :=
    ENNReal.ofReal ((v i : ℝ) * a (v - step i)) * ENNReal.ofReal (‖occupationCoeff f v‖^2)
  have hg : Function.support g ⊆ Set.range (fun v : Occupation n => v + step i) := by
    intro v hv
    have hi : 0 < v i := by
      by_contra! h
      exact hv (by simp [g, Nat.eq_zero_of_le_zero h])
    exact ⟨v - step i, tsub_add_cancel_of_le (step_le hi)⟩
  have hinj : Function.Injective (fun v : Occupation n => v + step i) :=
    fun _ _ h => add_right_cancel h
  change _ = ∑' v, g v
  rw [← hinj.tsum_eq hg]
  unfold oneDateSchwartzOccupationMass
  apply tsum_congr
  intro v
  have hCoeff : occupationCoeff (coordinateLowerSchwartz i f) v =
      (Real.sqrt (v i + 1 : ℝ) : ℂ) * occupationCoeff f (v + step i) := by
    unfold occupationCoeff
    rw [coordinateLowerSchwartz_toLp]
    exact normalizedLower_coeff i v f
  simp only [hCoeff, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity : 0 ≤ (v i : ℝ) + 1)]
  simp only [g, Pi.add_apply, step_self, Nat.cast_add, Nat.cast_one, add_tsub_cancel_right]
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (v i : ℝ) + 1),
    ENNReal.ofReal_mul (by positivity : 0 ≤ (v i : ℝ) + 1)]
  ac_rfl

private theorem removalSymbol_nonneg (a : List (Fin n → ℝ))
    (f : Occupation n → ℝ) (v : Occupation n) :
    0 ≤ oneDateRemovalWordsSymbol a f v := by
  induction a generalizing v with
  | nil => exact sq_nonneg _
  | cons w rest ih =>
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (ih _)

/-- The same diagonal formula as on the Hermite polynomial core holds
on every coordinate Schwartz vector, including a multiplied phase. -/
theorem oneDateSchwartzRemovalWordsSq_eq (a : List (Fin n → ℝ))
    (f : SchwartzMap (Coord n) ℂ) :
    oneDateSchwartzRemovalWordsSq a f =
      oneDateSchwartzOccupationMass (oneDateRemovalWordsSymbol a (fun _ => 1)) f := by
  induction a generalizing f with
  | nil =>
    simpa [oneDateSchwartzRemovalWordsSq, oneDateRemovalWordsSymbol] using (occupationMass_one f).symm
  | cons w a ih =>
    simp only [oneDateSchwartzRemovalWordsSq, ih, occupationMass_lower]
    unfold oneDateSchwartzOccupationMass
    simp_rw [← ENNReal.tsum_mul_left]
    rw [← Summable.tsum_finsetSum]
    · apply tsum_congr
      intro v
      simp only [oneDateRemovalWordsSymbol]
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ =>
        mul_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (removalSymbol_nonneg a _ _)),
        Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)),
        ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_mul (Nat.cast_nonneg (v i))]
      simp only [mul_assoc]
    · intro i _
      exact ENNReal.summable

end QG.Scalar.Laboratory
