import QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude

/-! Bare and first-order energy bounds from a weighted amplitude budget. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open QG.ScalarModel QG.Boson
open private weighted_amp_of_bound normAmp_weighted_le normAmp_add_le
  from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude

set_option autoImplicit false

private theorem frame_orders_split {z : Amp} (hz : Amplitude z) {w s : Space3 → ℝ}
    (hw : Measurable w) (hs : Measurable s) (hw_pos : ∀ k, 0 < w k)
    (hzw : Amplitude (weightedAmp z w)) (ρ : ℝ) {L H : ℝ} (hL : 0 ≤ L) (hH : 0 ≤ H)
    (hlo : ∀ k, ‖k‖ ≤ ρ → |s k| ≤ L)
    (hhi : ∀ k, ρ < ‖k‖ → |s k| ≤ H * w k) :
    Amplitude (weightedAmp z s) ∧
      normAmp (weightedAmp z s) ≤ L * normAmp z + H * normAmp (weightedAmp z w) := by
  let u (k : Space3) := if ‖k‖ ≤ ρ then s k else 0
  let v (k : Space3) := if ‖k‖ ≤ ρ then 0 else s k / w k
  have hcut : MeasurableSet {k : Space3 | ‖k‖ ≤ ρ} :=
    measurableSet_le measurable_norm measurable_const
  have hu : Measurable u := Measurable.ite hcut hs measurable_const
  have hv : Measurable v := Measurable.ite hcut measurable_const (hs.div hw)
  have hu_bound (k : Space3) : |u k| ≤ L := by
    by_cases hk : ‖k‖ ≤ ρ
    · simpa only [u, ite_eq_left hk] using hlo k hk
    · simp only [u, ite_eq_right hk, abs_zero]
      exact hL
  have hv_bound (k : Space3) : |v k| ≤ H := by
    by_cases hk : ‖k‖ ≤ ρ
    · simp only [v, ite_eq_left hk, abs_zero]
      exact hH
    · simp only [v, ite_eq_right hk, abs_div, abs_of_pos (hw_pos k), div_le_iff₀ (hw_pos k)]
      exact hhi k (lt_of_not_ge hk)
  have hsplit : weightedAmp z s =
      weightedAmp z u + weightedAmp (weightedAmp z w) v := by
    funext k
    by_cases hk : ‖k‖ ≤ ρ
    · simp [u, v, weightedAmp, hk]
    · simp [u, v, weightedAmp, hk, smul_smul, div_mul_cancel₀ _ (hw_pos k).ne']
  have huA := weighted_amp_of_bound hz hu hL hu_bound
  have hvA := weighted_amp_of_bound hzw hv hH hv_bound
  rw [hsplit]
  exact ⟨amplitude_add huA hvA, (normAmp_add_le huA hvA).trans
    (add_le_add (normAmp_weighted_le hz hu hL hu_bound)
      (normAmp_weighted_le hzw hv hH hv_bound))⟩

private theorem frame_orders_tail {b l q : ℝ} (hb : 0 < b) (hl : 0 < l) (hq : l ^ 2 ≤ q)
    (p n : ℕ) (hpn : p + n = 8) :
    q ^ p / l ≤ ((b ^ 8)⁻¹ / (l * (l ^ 2) ^ n)) * (1 + b * q) ^ 8 := by
  have hq₀ := (sq_nonneg l).trans hq
  have hq_pow : q ^ p * (l ^ 2) ^ n ≤ q ^ 8 := by
    rw [← hpn, pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg l) hq n) (pow_nonneg hq₀ _)
  have hweight : q ^ 8 ≤ (b ^ 8)⁻¹ * (1 + b * q) ^ 8 := by
    rw [← div_eq_inv_mul, le_div_iff₀ (pow_pos hb _), mul_comm, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hb.le hq₀) (by linarith only : b * q ≤ 1 + b * q) 8
  apply (div_le_iff₀ hl).2
  calc
    q ^ p ≤ ((b ^ 8)⁻¹ * (1 + b * q) ^ 8) / (l ^ 2) ^ n :=
      (le_div_iff₀ (pow_pos (pow_pos hl _) _)).2 (hq_pow.trans hweight)
    _ = _ := by field_simp

theorem flight_frame_orders (c : Constants) {b : ℝ} (hb : 0 < b) :
    ∃ D ≥ (1:ℝ), ∀ {l R : ℝ} {z : Amp}, 1 ≤ l → 1 ≤ R →
      Amplitude z → normAmp z ≤ R →
      let w := fun k : Space3 => (1+b*‖k‖)^8
      Amplitude (weightedAmp z w) → normAmp (weightedAmp z w) ≤ R*l^16 →
      X 1 (toEnergy c z) ∧ normAmp (toEnergy c z) ≤ D*R*l ∧
        xNorm 1 (toEnergy c z) ≤ D*R*l^3 := by

  let A := Real.sqrt c.hbar
  let I := (b ^ 8)⁻¹
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hI : 0 ≤ I := inv_nonneg.mpr (pow_nonneg hb.le _)
  refine ⟨1 + 2 * (A + A * I), le_add_of_nonneg_right (by positivity), ?_⟩
  intro l R z hl hR hz hzNorm w hzw hzwNorm
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  let s (k : Space3) := A * Real.sqrt ‖k‖
  let t (k : Space3) := bracket k * s k
  have hw : Measurable w := by dsimp [w]; fun_prop
  have hw_pos (k : Space3) : 0 < w k := by dsimp [w]; positivity
  have hs : Measurable s := by dsimp [s]; fun_prop
  have ht : Measurable t := by dsimp [t, bracket]; fun_prop
  have hs_pos (k : Space3) : 0 ≤ s k := mul_nonneg hA (Real.sqrt_nonneg _)
  have ht_pos (k : Space3) : 0 ≤ t k := mul_nonneg (Real.sqrt_nonneg _) (hs_pos k)
  have hBracket (k : Space3) : bracket k ≤ 1 + ‖k‖ := by
    unfold bracket
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith [norm_nonneg k]
  have hLo (k : Space3) (hk : ‖k‖ ≤ l ^ 2) : |s k| ≤ A * l := by
    simp only [abs_of_nonneg (hs_pos k), s]
    exact mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hk).trans_eq (Real.sqrt_sq hl₀.le)) hA
  have hLo₁ (k : Space3) (hk : ‖k‖ ≤ l ^ 2) : |t k| ≤ 2 * A * l ^ 3 := by
    have hk' : bracket k ≤ 2 * l ^ 2 := (hBracket k).trans (by nlinarith)
    have hsk := hLo k hk
    rw [abs_of_nonneg (hs_pos k)] at hsk
    simp only [abs_of_nonneg (ht_pos k), t]
    calc
      _ ≤ (2 * l ^ 2) * (A * l) := mul_le_mul hk' hsk (hs_pos k) (by positivity)
      _ = _ := by ring
  have hHiRoot (k : Space3) (hk : l ^ 2 < ‖k‖) : Real.sqrt ‖k‖ ≤ ‖k‖ / l := by
    have hkl : l ≤ Real.sqrt ‖k‖ := Real.le_sqrt_of_sq_le hk.le
    apply (le_div_iff₀ hl₀).2
    calc
      _ ≤ Real.sqrt ‖k‖ * Real.sqrt ‖k‖ :=
        mul_le_mul_of_nonneg_left hkl (Real.sqrt_nonneg _)
      _ = ‖k‖ := Real.mul_self_sqrt (norm_nonneg k)
  have hHi (k : Space3) (hk : l ^ 2 < ‖k‖) : |s k| ≤ (A * I / l ^ 15) * w k := by
    have htail : ‖k‖ / l ≤ (I / l ^ 15) * w k := by
      simpa only [pow_one, ← pow_mul, ← pow_succ'] using
        (frame_orders_tail hb hl₀ hk.le 1 7 (by decide))
    simp only [abs_of_nonneg (hs_pos k), s]
    calc
      _ ≤ A * (‖k‖ / l) := mul_le_mul_of_nonneg_left (hHiRoot k hk) hA
      _ ≤ A * ((I / l ^ 15) * w k) := mul_le_mul_of_nonneg_left htail hA
      _ = _ := by ring
  have hHi₁ (k : Space3) (hk : l ^ 2 < ‖k‖) : |t k| ≤ (2 * A * I / l ^ 13) * w k := by
    have hk' : bracket k ≤ 2 * ‖k‖ := (hBracket k).trans (by nlinarith)
    have htail : ‖k‖ ^ 2 / l ≤ (I / l ^ 13) * w k := by
      simpa only [← pow_mul, ← pow_succ'] using
        (frame_orders_tail hb hl₀ hk.le 2 6 (by decide))
    simp only [abs_of_nonneg (ht_pos k), t, s]
    calc
      _ ≤ (2 * ‖k‖) * (A * (‖k‖ / l)) :=
        mul_le_mul hk' (mul_le_mul_of_nonneg_left (hHiRoot k hk) hA)
          (by positivity) (by positivity)
      _ = (2 * A) * (‖k‖ ^ 2 / l) := by ring
      _ ≤ (2 * A) * ((I / l ^ 13) * w k) := mul_le_mul_of_nonneg_left htail (by positivity)
      _ = _ := by ring
  have hEnergy : toEnergy c z = weightedAmp z s := by
    funext k
    simp only [toEnergy, weightedAmp, s, A, Real.sqrt_mul c.quantum.le]
  have hWeight : xWeight 1 (toEnergy c z) = weightedAmp z t := by
    rw [hEnergy]
    funext k
    simp only [xWeight, weightedAmp, pow_one, smul_smul, t]
  obtain ⟨_, hE⟩ := frame_orders_split hz hw hs hw_pos hzw (l ^ 2)
    (by positivity) (by positivity) hLo hHi
  obtain ⟨hX, hW⟩ := frame_orders_split hz hw ht hw_pos hzw (l ^ 2)
    (by positivity) (by positivity) hLo₁ hHi₁
  have hD : A + A * I ≤ 1 + 2 * (A + A * I) := by nlinarith only [hA, mul_nonneg hA hI]
  refine ⟨by simpa only [X, hWeight] using hX, ?_, ?_⟩
  · rw [hEnergy]
    calc
      _ ≤ (A * l) * normAmp z + (A * I / l ^ 15) * normAmp (weightedAmp z w) := hE
      _ ≤ (A * l) * R + (A * I / l ^ 15) * (R * l ^ 16) :=
        add_le_add (mul_le_mul_of_nonneg_left hzNorm (by positivity))
          (mul_le_mul_of_nonneg_left hzwNorm (by positivity))
      _ = (A + A * I) * R * l := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD
        (zero_le_one.trans hR)) hl₀.le
  · rw [xNorm, hWeight]
    calc
      _ ≤ (2 * A * l ^ 3) * normAmp z + (2 * A * I / l ^ 13) * normAmp (weightedAmp z w) := hW
      _ ≤ (2 * A * l ^ 3) * R + (2 * A * I / l ^ 13) * (R * l ^ 16) :=
        add_le_add (mul_le_mul_of_nonneg_left hzNorm (by positivity))
          (mul_le_mul_of_nonneg_left hzwNorm (by positivity))
      _ = (2 * (A + A * I)) * R * l ^ 3 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left zero_le_one) (zero_le_one.trans hR)) (by positivity)

end QG.Scalar.Fields
