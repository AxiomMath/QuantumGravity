import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateSchwartzEnergyWords
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMixedJetPower

/-! Number-order prices for the original words left in the jet expansion. -/

noncomputable section

open QG.ScalarModel QG.Oscillator QG.Spectral
open QG.Recognition (freq freqMeas)
open scoped ENNReal

namespace QG.Scalar.Laboratory

open private coordL2 coordinateId from QG.Scalar.Laboratory.Resets.ResetNumber
open private occupationGrid from QG.Scalar.Laboratory.Resets.CoordinateLowerSector
open private occupationCoeff occupationMass_lower removalSymbol_nonneg
  from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateSchwartzRemovalMass
open private weightedOccupation_le from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateSchwartzEnergyWords

variable {n : ℕ}

/-- Count moments use the exact Lebesgue number-graph norm. -/
theorem oneDateSchwartzNumberPower_mass (s : ℕ) (f : SchwartzMap (Coord n) ℂ) :
    oneDateSchwartzOccupationMass (fun v => (powerWeight s v)^2) f =
      ENNReal.ofReal (‖coordL2 (oneDateSchwartzNumberPower s f)‖^2) := by
  have hg := oneDateSchwartzNumberPower_graph s f
  rw [numberOp_eq] at hg
  have hNorm := basisMoment (occupationGrid n) (powerWeight s) freqMeas hg
  have hCoeff (v : Occupation n) :
      ‖freq (powerWeight s v) * (occupationGrid n).repr (coordL2 f) v‖^2 =
        (powerWeight s v)^2 * ‖occupationCoeff f v‖^2 := by
    have hE := congrArg (fun a : ℂ => ‖freq (powerWeight s v) * a‖^2)
      ((occupationGrid n).repr_apply_apply (coordL2 f) v)
    exact hE.trans (by simp [occupationCoeff, freq, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs])
  have hN := hNorm.congr_fun (fun v => (hCoeff v).symm)
  calc
    _ = ∑' v : Occupation n, ENNReal.ofReal ((powerWeight s v)^2 * ‖occupationCoeff f v‖^2) := by
      simp only [oneDateSchwartzOccupationMass, ENNReal.ofReal_mul (sq_nonneg _)]
    _ = ENNReal.ofReal (∑' v : Occupation n, (powerWeight s v)^2 * ‖occupationCoeff f v‖^2) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) hN.summable).symm
    _ = _ := congrArg ENNReal.ofReal hN.tsum_eq

/-- A word sum whose terminal norm includes the indicated power of one
plus the original total number. -/
def oneDateSchwartzRemovalWordsPowerSq (s : ℕ)
    (a : List (Fin n → ℝ)) (f : SchwartzMap (Coord n) ℂ) : ℝ≥0∞ :=
  match a with
  | [] => ENNReal.ofReal (‖coordL2 (oneDateSchwartzNumberPower s f)‖^2)
  | w :: rest => ∑ i, ENNReal.ofReal ((w i)^2) *
      oneDateSchwartzRemovalWordsPowerSq s rest (coordinateLowerSchwartz i f)

/-- The number-weighted word mass is a diagonal occupation moment. -/
theorem oneDateSchwartzRemovalWordsPowerSq_eq (s : ℕ) (a : List (Fin n → ℝ))
    (f : SchwartzMap (Coord n) ℂ) :
    oneDateSchwartzRemovalWordsPowerSq s a f =
      oneDateSchwartzOccupationMass (oneDateRemovalWordsSymbol a (powerWeight s)) f := by
  induction a generalizing f with
  | nil =>
    simpa only [oneDateSchwartzRemovalWordsPowerSq, oneDateRemovalWordsSymbol] using
      (oneDateSchwartzNumberPower_mass s f).symm
  | cons w a ih =>
    simp only [oneDateSchwartzRemovalWordsPowerSq, ih, occupationMass_lower]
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

private theorem powerSymbol_le (s : ℕ) (a : List (Fin n → ℝ)) (v : Occupation n) :
    oneDateRemovalWordsSymbol a (powerWeight s) v ≤
      (powerWeight s v)^2 * oneDateRemovalWordsSymbol a (fun _ => 1) v := by
  induction a generalizing v with
  | nil => simp [oneDateRemovalWordsSymbol]
  | cons w a ih =>
    simp only [oneDateRemovalWordsSymbol, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hN : ((level (v - step i)) : ℝ) ≤ (level v : ℝ) := by
      exact_mod_cast (Finset.sum_le_sum fun j _ => Nat.sub_le (v j) ((step i) j) :
        level (v - step i) ≤ level v)
    have hWeight : (powerWeight s (v - step i))^2 ≤ (powerWeight s v)^2 :=
      pow_le_pow_left₀ (powerWeight_pos s _).le
        (pow_le_pow_left₀ (by positivity) (by linarith) _) _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((ih _).trans (mul_le_mul_of_nonneg_right hWeight
      (removalSymbol_nonneg a _ _))) (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))

private theorem occupationCount_le (w : Fin n → ℝ) (hw : ∀ i, 1 ≤ w i) (v : Occupation n) :
    (level v : ℝ) ≤ ∑ i, w i * (v i : ℝ) := by
  rw [level, Nat.cast_sum]
  exact Finset.sum_le_sum (fun i _ => le_mul_of_one_le_left (Nat.cast_nonneg _) (hw i))

private theorem wordMoment_bound (s : ℕ) (a : List (Fin n → ℝ))
    (f : SchwartzMap (Coord n) ℂ) (w : Fin n → ℝ) (hw : ∀ i, 1 ≤ w i) (r : ℕ)
    (hSymbol : ∀ v, oneDateRemovalWordsSymbol a (fun _ => 1) v ≤
      (1 + ∑ i, w i * (v i : ℝ))^r) :
    oneDateSchwartzRemovalWordsPowerSq s a f ≤
      oneDateSchwartzOccupationMass (fun v => (1 + ∑ i, w i * (v i : ℝ))^(2*s+r)) f := by
  rw [oneDateSchwartzRemovalWordsPowerSq_eq]
  unfold oneDateSchwartzOccupationMass
  apply ENNReal.tsum_le_tsum
  intro v
  apply mul_le_mul' ?_ le_rfl
  apply ENNReal.ofReal_le_ofReal
  refine (powerSymbol_le s a v).trans ?_
  let A := ∑ i, w i * (v i : ℝ)
  have hv : (level v : ℝ) ≤ A := occupationCount_le w hw v
  have hA : 0 ≤ A := (Nat.cast_nonneg _).trans hv
  simp only [powerWeight, ← pow_mul, Nat.mul_comm s 2, pow_add]
  have hs : (1 + (level v : ℝ))^(2*s) ≤ (1 + A)^(2*s) :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  exact mul_le_mul hs (hSymbol v) (removalSymbol_nonneg a _ _) (pow_nonneg (by linarith) _)

/-- With no marked slot, the residual word pays only the ordinary count. -/
theorem oneDateSchwartzRemovalWordsPower_unweighted_le (s r : ℕ) (w : Fin n → ℝ)
    (hw : ∀ i, 1 ≤ w i) (f : SchwartzMap (Coord n) ℂ) :
    oneDateSchwartzRemovalWordsPowerSq s (List.replicate r (fun _ => 1)) f ≤
      oneDateSchwartzOccupationMass (fun v => (1 + ∑ i, w i * (v i : ℝ))^(2*s+r)) f := by
  apply wordMoment_bound s _ f w hw r
  intro v
  exact (oneDateRemovalWordsSymbol_unweighted r v).trans
    (pow_le_pow_left₀ (Nat.cast_nonneg _) ((occupationCount_le w hw v).trans
      (le_add_of_nonneg_left zero_le_one)) _)

/-- With one marked slot, the residual word pays the same count and the
single designated momentum weight, even at an interior position. -/
theorem oneDateSchwartzRemovalWordsPower_marked_le (s l r m : ℕ) (hm : 0 < m)
    (w : Fin n → ℝ) (hw : ∀ i, 1 ≤ w i) (f : SchwartzMap (Coord n) ℂ) :
    oneDateSchwartzRemovalWordsPowerSq s
      (List.replicate l (fun _ => 1) ++ ((fun i => (w i)^m) :: List.replicate r (fun _ => 1))) f ≤
      oneDateSchwartzOccupationMass (fun v =>
        (1 + ∑ i, w i * (v i : ℝ))^(2*s+(2*m+(l+r)))) f := by
  apply wordMoment_bound s _ f w hw (2*m+(l+r))
  intro v
  let A := ∑ i, w i * (v i : ℝ)
  have hv : (level v : ℝ) ≤ A := occupationCount_le w hw v
  have hA : 0 ≤ A := (Nat.cast_nonneg _).trans hv
  have h := oneDateRemovalWordsSymbol_marked_at l r (fun i => (w i)^m) v
  simp only [← pow_mul, Nat.mul_comm m 2] at h
  refine h.trans ?_
  change (∑ i, (w i)^(2*m) * (v i : ℝ)) * (level v : ℝ)^(l+r) ≤
    (1 + A)^(2*m+(l+r))
  rw [pow_add (1 + A) (2*m) (l+r)]
  exact mul_le_mul ((weightedOccupation_le w hw v (2*m) (by omega)).trans
    (pow_le_pow_left₀ hA (le_add_of_nonneg_left zero_le_one) _))
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (hv.trans (le_add_of_nonneg_left zero_le_one)) _)
    (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (by linarith) _)

end QG.Scalar.Laboratory
