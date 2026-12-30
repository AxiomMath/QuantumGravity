import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularProjections
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialDividedLadders
import QG.Boson.GraphCore
import QG.Spectral.Powers

/-! Joint-energy control of the two normalization factors on a spin input. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering QG.Spectral
open private factorial_ratio_desc from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialDividedLadders

set_option autoImplicit false

/-- The joint energy graph of order `l+k` controls both falling-factorial
normalizations on the input count projection `(s+k,d)`. -/
theorem newton_spin_weight {H : Hilbert} (S : Sectors H) {h t : ℝ} (ht : 0 < t)
    {V : Set Space3} (hV : MeasurableSet V) (s d l k : ℕ) {v y : H.E}
    (hy : Graph ((S.jointEnergy t 1).power ((l+k : ℕ) : ℝ)) v y) :
    Real.sqrt (((s+l).factorial : ℝ) / s.factorial) *
      Real.sqrt (((s+k).factorial : ℝ) / s.factorial) *
      ‖trialAnnularProjection (S.fock h) hV (s+k) d v‖ ≤
      (1 + (l : ℝ)) ^ l * ‖trialAnnularProjection (S.fock h) hV (s+k) d y‖ := by
  let n := s + k + d
  let A := trialActiveCountEvent V n (s + k)
  let a (r : ℕ) : ℝ := ((s+r).factorial : ℝ) / s.factorial
  let C := (1 + (l : ℝ)) ^ l
  have hA : MeasurableSet A := trialActiveCountEvent_measurable hV n (s + k)
  have ha (r : ℕ) : 0 ≤ a r := by dsimp only [a]; positivity
  have hC : 1 ≤ C := one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg l))
  have hRatio (r : ℕ) : a r ≤ ((s + r : ℕ) : ℝ) ^ r := by
    dsimp only [a]
    rw [factorial_ratio_desc]
    exact_mod_cast Nat.descFactorial_le_pow (s + r) r
  have hWave := (((shellEnergy t 1).spectral_graph S (powerMeas ((l+k : ℕ) : ℝ)) v y).mp hy) n
  change Real.sqrt (a l) * Real.sqrt (a k) * ‖trialAnnularProjection (S.fock h) hV (s+k) d v‖ ≤
    C * ‖trialAnnularProjection (S.fock h) hV (s+k) d y‖
  apply (sq_le_sq₀ (by positivity) (mul_nonneg (zero_le_one.trans hC) (norm_nonneg _))).mp
  simp only [mul_pow, Real.sq_sqrt (ha l), Real.sq_sqrt (ha k),
    trialAnnularProjection_norm_sq (S.fock h) hV]
  change a l * a k * (sectorMass (S.wave n v)).real A ≤ C ^ 2 * (sectorMass (S.wave n y)).real A
  rw [sectorMass_real (S.valid n v) hA, sectorMass_real (S.valid n y) hA,
    ← integral_const_mul, ← integral_const_mul]
  refine integral_mono_ae ((sectorMass_integrable (S.valid n v)).integrableOn.const_mul _)
    ((sectorMass_integrable (S.valid n y)).integrableOn.const_mul _) ?_
  filter_upwards [ae_restrict_of_ae (s := A) hWave] with q hq
  let e := (shellEnergy t 1).value n q
  have hCount : ((s + k : ℕ) : ℝ) ≤ e := by
    have hN : ((s + k : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_add_right (s + k) d
    have hEnergy : 0 ≤ (freeTotal t q).1 := by
      rw [freeTotal_time]
      exact Finset.sum_nonneg fun j _ => mul_nonneg ht.le (norm_nonneg (q j))
    dsimp only [e]
    rw [shellEnergy_value, mul_one]
    exact hN.trans (le_add_of_nonneg_left hEnergy)
  have he : 0 ≤ e := (Nat.cast_nonneg _).trans hCount
  have hs : (s : ℝ) ≤ e := (Nat.cast_le.mpr (Nat.le_add_right s k)).trans hCount
  have hLeft : a l ≤ C * (1 + e) ^ l := by
    rw [show C * (1 + e) ^ l = ((1 + (l : ℝ)) * (1 + e)) ^ l from (mul_pow _ _ _).symm]
    apply (hRatio l).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ l)
    rw [Nat.cast_add]
    nlinarith only [hs, he, mul_nonneg (Nat.cast_nonneg l) he]
  have hRight : a k ≤ (1 + e) ^ k :=
    (hRatio k).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith only [hCount]) k)
  let b := (1 + e) ^ (l + k)
  have hb : 1 ≤ b := one_le_pow₀ (le_add_of_nonneg_right he)
  have hWeight : a l * a k ≤ (C * b) ^ 2 := calc
    _ ≤ (C * (1 + e) ^ l) * (1 + e) ^ k :=
      mul_le_mul hLeft hRight (ha k) (by positivity)
    _ = C * b := by
      change _ = C * (1 + e) ^ (l + k)
      rw [pow_add, mul_assoc]
    _ ≤ (C * b) ^ 2 := by
      rw [pow_two]
      exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hC hb)
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hSpin : S.wave n y q i = (b : ℂ) * S.wave n v q i := by
    simpa only [powerSymbol, Real.rpow_natCast, Pi.smul_apply, smul_eq_mul, e, b] using congrFun hq i
  rw [hSpin, norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hb), mul_pow]
  calc
    _ ≤ (C * b) ^ 2 * ‖S.wave n v q i‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hWeight (sq_nonneg _)
    _ = _ := by rw [mul_pow C b, mul_assoc]

end QG.Scalar.Fields
