import QG.Scalar.Geometry.Flow.CommutatorTerms
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

/-! Weighted energy and spatial word estimates at a common momentum scale. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering Canonical.BH.RegularFlow
open QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Geometry (lower_X weighted_amplitude_of_X)
open private weakNorm weakNorm_physical from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- Split the bracket weight at `R` and estimate the two pieces in the
zeroth and highest weighted norms over momentum Lebesgue measure. -/
private theorem xNorm_split_at_scale {y : Amp} (hy : SmoothEnergy y) {i m : ℕ}
    (hi : i ≤ m) {R : ℝ} (hR : 0 < R) :
    xNorm i y ≤ R ^ i * xNorm 0 y + (R ^ (m - i))⁻¹ * xNorm m y := by
  let low (k : Space3) := if bracket k ≤ R then bracket k ^ i else 0
  let high (k : Space3) := if bracket k ≤ R then 0 else bracket k ^ i
  have hb : Continuous bracket := by unfold bracket; fun_prop
  have hset : MeasurableSet {k | bracket k ≤ R} :=
    measurableSet_le hb.measurable measurable_const
  have hb₀ (k : Space3) : 0 ≤ bracket k := Real.sqrt_nonneg _
  have hlo : Measurable low := Measurable.ite hset (hb.measurable.pow_const _) measurable_const
  have hhi : Measurable high := Measurable.ite hset measurable_const (hb.measurable.pow_const _)
  have hLow (k : Space3) : |low k| ≤ R ^ i * bracket k ^ 0 := by
    by_cases hk : bracket k ≤ R
    · simpa only [low, ite_eq_left hk, abs_of_nonneg (pow_nonneg (hb₀ k) _), pow_zero, mul_one]
        using pow_le_pow_left₀ (hb₀ k) hk i
    · dsimp only [low]
      rw [ite_eq_right hk, abs_zero, pow_zero, mul_one]
      exact pow_nonneg hR.le _
  have hHigh (k : Space3) : |high k| ≤ (R ^ (m - i))⁻¹ * bracket k ^ m := by
    by_cases hk : bracket k ≤ R
    · dsimp only [high]
      rw [ite_eq_left hk, abs_zero]
      exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hR.le _)) (pow_nonneg (hb₀ k) _)
    · dsimp only [high]
      rw [ite_eq_right hk, abs_of_nonneg (pow_nonneg (hb₀ k) _), ← div_eq_inv_mul,
        le_div_iff₀ (pow_pos hR _)]
      calc
        _ ≤ bracket k ^ i * bracket k ^ (m - i) := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hR.le (le_of_not_ge hk) _) (pow_nonneg (hb₀ k) _)
        _ = _ := by rw [← pow_add, Nat.add_sub_of_le hi]
  obtain ⟨hl, hlb⟩ := weighted_amplitude_of_X (hy 0) hlo hLow
  obtain ⟨hh, hhb⟩ := weighted_amplitude_of_X (hy m) hhi hHigh
  have he : xWeight i y = weightedAmp y low + weightedAmp y high := by
    funext k
    by_cases hk : bracket k ≤ R <;> simp [xWeight, weightedAmp, low, high, hk]
  rw [xNorm, ← ampLp_norm (hy i), he, ampLp_add hl hh]
  exact (norm_add_le _ _).trans (by rw [ampLp_norm hl, ampLp_norm hh]; exact add_le_add hlb hhb)

/-- A positive zeroth energy norm and a positive top order determine a
single scale. It bounds every intermediate weighted energy norm and
every spatial word of the corresponding weak or strong order. -/
theorem high_word_scale {y : Amp} (hy : SmoothEnergy y) {m : ℕ} (hm : 1 ≤ m)
    (hd : 0 < xNorm 0 y) :
    let d := xNorm 0 y
    ∃ R : ℝ, 1 ≤ R ∧ d * R ^ m = xNorm m y ∧
      (∀ i ≤ m, xNorm i y ≤ 2 * d * R ^ i) ∧
      ∀ n ≤ m, ∀ a : Fin n → Axis,
        let v := trialStrongPoint (spatialWord_iteratedFDeriv (m := 2) hy a).1
        weakNorm v ≤ 2 * d * R ^ n ∧ (n + 2 ≤ m → ‖v‖ ≤ 2 * d * R ^ (n + 2)) := by
  intro d
  let R := (xNorm m y / d) ^ ((m : ℝ)⁻¹)
  have hRatio : 1 ≤ xNorm m y / d :=
    (le_div_iff₀ hd).mpr (by simpa only [one_mul] using (lower_X (Nat.zero_le m) (hy m)).2)
  have hR : 1 ≤ R := Real.one_le_rpow hRatio (inv_nonneg.mpr (Nat.cast_nonneg m))
  have hRpow : R ^ m = xNorm m y / d :=
    Real.rpow_inv_natCast_pow (zero_le_one.trans hRatio) (by omega)
  have hEq : d * R ^ m = xNorm m y := by
    rw [hRpow]
    field_simp [ne_of_gt (show 0 < d from hd)]
  have hNorm (i : ℕ) (hi : i ≤ m) : xNorm i y ≤ 2 * d * R ^ i := by
    have hR₀ : 0 < R := zero_lt_one.trans_le hR
    have hFactor : R ^ m = R ^ i * R ^ (m - i) := by
      rw [← pow_add, Nat.add_sub_of_le hi]
    calc
      _ ≤ R ^ i * d + (R ^ (m - i))⁻¹ * xNorm m y := xNorm_split_at_scale hy hi hR₀
      _ = _ := by
        rw [← hEq, hFactor]
        field_simp [pow_ne_zero _ hR₀.ne']
        ring
  refine ⟨R, hR, hEq, hNorm, ?_⟩
  intro n hn a v
  constructor
  · dsimp only [v]
    rw [weakNorm_physical]
    exact (spatialWord_norm_le hy le_rfl a).trans (hNorm n hn)
  · intro h
    change ‖coordinates 2 (spatialWord a y)‖ ≤ _
    exact (spatialWord_coordinates_le hy (by omega : 2 + n ≤ n + 2) a).trans (hNorm (n + 2) h)

end QG.Scalar.Fields
