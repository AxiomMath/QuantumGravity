import QG.Boson.GraphCore
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularProjections
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialDividedLadders

/-! The falling-factorial weight on an annular occupation of a capped state. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering
open private trialAnnularSectorEvent from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularProjections
open private factorial_ratio_desc from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialDividedLadders

set_option autoImplicit false

/-- The joint cap excludes a sector whenever its total occupation exceeds the cap. -/
theorem newton_spin_cap_zero {H : Hilbert} (S : Sectors H) {h t : ℝ} (ht : 0 < t)
    {V : Set Space3} (hV : MeasurableSet V) (s d k : ℕ) {b : ℝ} {v : H.E}
    (hv : (S.jointEnergy t 1).P (Set.Iic b) v = v) (hlt : b < ((s+k+d : ℕ) : ℝ)) :
    trialAnnularProjection (S.fock h) hV (s+k) d v = 0 := by
  apply wave_extensionality (S.fock h)
  intro n
  have hWave := (shellEnergy t 1).spectral_event S (Iic b) measurableSet_Iic n v
  change ∀ᵐ p ∂volume, S.wave n ((S.jointEnergy t 1).P (Iic b) v) p = _ at hWave
  rw [hv] at hWave
  have hZero : (S.fock h).wave n (0 : H.E) =ᵐ[volume] 0 := by
    simpa only [Sectors.fock, zero_smul] using S.wave_smul n (0 : ℂ) v
  filter_upwards [trialAnnularProjection_wave (S.fock h) hV (s+k) d n v, hWave, hZero]
    with p hAnn hCap hpZero
  rw [hAnn, hpZero]
  by_cases hp : p ∈ trialAnnularSectorEvent V (s+k) d n
  · rw [indicator_of_mem hp]
    change S.wave n v p = 0
    have hn : n = s+k+d := hp.1
    have hOcc : b < (n:ℝ) := by simpa only [hn] using hlt
    have hFree : 0 ≤ (freeTotal t p).1 := by
      rw [freeTotal_time]
      exact Finset.sum_nonneg fun i _ => mul_nonneg ht.le (norm_nonneg (p i))
    have hOutside : (shellEnergy t 1).value n p ∉ Iic b := by
      rw [mem_Iic, shellEnergy_value, mul_one]
      exact not_le.mpr (hOcc.trans_le (le_add_of_nonneg_left hFree))
    rw [hCap, ite_eq_right hOutside]
  · exact indicator_of_notMem hp _

/-- On a nonzero annular slice the input occupation is at most the cap.
The two falling factorials therefore cost half their total degree in the cap. -/
theorem newton_spin_cap_weight {H : Hilbert} (S : Sectors H) {h t : ℝ} (ht : 0 < t)
    {V : Set Space3} (hV : MeasurableSet V) (s d l k : ℕ) {b : ℝ}
    (hb : 0 ≤ b) {v : H.E} (hv : (S.jointEnergy t 1).P (Set.Iic b) v = v) :
    Real.sqrt (((s+l).factorial:ℝ)/s.factorial) *
      Real.sqrt (((s+k).factorial:ℝ)/s.factorial) *
        ‖trialAnnularProjection (S.fock h) hV (s+k) d v‖ ≤
      (1+(l:ℝ))^l * Real.sqrt ((1+b)^(l+k)) *
        ‖trialAnnularProjection (S.fock h) hV (s+k) d v‖ := by
  by_cases hlt : b < ((s+k+d : ℕ) : ℝ)
  · simp [newton_spin_cap_zero (h := h) S ht hV s d k hv hlt]
  simp only [Nat.cast_add] at hlt
  have hCount : (s:ℝ)+k ≤ b :=
    (le_add_of_nonneg_right (Nat.cast_nonneg d)).trans (le_of_not_gt hlt)
  have hs : (s:ℝ) ≤ b := (le_add_of_nonneg_right (Nat.cast_nonneg k)).trans hCount
  let A := 1+b
  let D := 1+(l:ℝ)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hD : 1 ≤ D := le_add_of_nonneg_right (Nat.cast_nonneg l)
  have hRatio (n : ℕ) : ((s+n).factorial:ℝ)/s.factorial ≤ ((s:ℝ)+n)^n := by
    rw [factorial_ratio_desc]
    exact_mod_cast Nat.descFactorial_le_pow (s+n) n
  have hBaseL : (s:ℝ)+l ≤ D*A := by
    have hbl := mul_nonneg (Nat.cast_nonneg (α := ℝ) l) hb
    dsimp only [D, A]
    linarith only [hs, hb, hbl]
  have hBaseK : (s:ℝ)+k ≤ A := hCount.trans (le_add_of_nonneg_left zero_le_one)
  have hL : ((s+l).factorial:ℝ)/s.factorial ≤ D^l*A^l :=
    (hRatio l).trans ((pow_le_pow_left₀ (by positivity) hBaseL l).trans_eq (mul_pow D A l))
  have hK : ((s+k).factorial:ℝ)/s.factorial ≤ A^k :=
    (hRatio k).trans (pow_le_pow_left₀ (by positivity) hBaseK k)
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    _ ≤ Real.sqrt (D^l*A^l) * Real.sqrt (A^k) :=
      mul_le_mul (Real.sqrt_le_sqrt hL) (Real.sqrt_le_sqrt hK)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = Real.sqrt (D^l) * Real.sqrt (A^(l+k)) := by
      rw [Real.sqrt_mul (pow_nonneg (zero_le_one.trans hD) _), mul_assoc,
        ← Real.sqrt_mul (pow_nonneg hA _), ← pow_add]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.sqrt_le_self_iff.mpr (Or.inr (one_le_pow₀ hD))) (Real.sqrt_nonneg _)

end QG.Scalar.Fields
