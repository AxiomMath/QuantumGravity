import QG.Scalar.BlackHoles.Records.Outgoing.HousingFourthPower
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFilling

/-! The unshifted hard-row seed with independently retuned filling and hard totals. -/

noncomputable section

open Filter Set
open scoped Classical BigOperators Topology

namespace QG.Scalar.Records

open ScalarModel hiding coefficient
open ScalarModel.BH
open QG.Canonical.BindingRanges (scale)
open QG.Scalar.Binding.CalibratedRowSeeds (seedSize)
open private PairIndex seedIndex hardPairs kappa_pos leg leg_frequency from QG.Scalar.BlackHoles.Binding.PrivateRegisters.CalibratedRowSeeds
open private coefficient coefficient_pos coefficient_mono scaled_lt from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFilling

variable {b : Radius} (p : Body.Calibration b) (c : Constants)

private def housingRetunedFillingLeg (m : ℕ) (s : ℝ) : ℝ :=
  (s / Body.kappa p true) ^ (8 / 3 : ℝ) / (scale m * (2 * (m : ℝ) ^ 8))

private def housingRetunedPairFrequency (m : ℕ) (s t : ℝ) : PairIndex m true → ℝ
  | .inl _ => housingRetunedFillingLeg p m s
  | .inr _ => t / 8

/-- The two independent totals use exactly `2*m^8` filling and eight hard
legs. The antipodal choices keep the total centre momentum identically zero. -/
def housingRetunedMomenta (m : ℕ) (s t : ℝ) : Shell (seedSize m true) :=
  fun j =>
    let i := (seedIndex m true).symm j
    leg c (housingRetunedPairFrequency p m s t i.1) i.2

private theorem housingRetunedFillingLeg_eq {m : ℕ} {s : ℝ} (ha : 0 < scale m) (hs : 0 ≤ s) :
    housingRetunedFillingLeg p m s = coefficient p (s / scale m) * (scale m) ^ (-1 / 3 : ℝ) := by
  let a := scale m
  have hk := kappa_pos p true
  have h8 : (m : ℝ) ^ 8 = a ^ 2 := by simp [a, scale, ← pow_mul]
  have hdecomp : s / Body.kappa p true = s / a / Body.kappa p true * a := by field_simp [show a ≠ 0 from ha.ne', hk.ne']
  have hpow : a ^ (8 / 3 : ℝ) = a ^ (-1 / 3 : ℝ) * a ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add ha]
    congr 1
    norm_num
  unfold housingRetunedFillingLeg coefficient
  change (s / Body.kappa p true) ^ (8 / 3 : ℝ) / (a * (2 * (m : ℝ) ^ 8)) = _
  rw [h8, hdecomp, Real.mul_rpow (div_nonneg (div_nonneg hs ha.le) hk.le) ha.le, hpow]
  field_simp [show a ≠ 0 from ha.ne']
  ring

/-- Band separation uniform over retunings within a factor two of the marker
scale. The first threshold depends only on the calibration. -/
structure HousingRetunedSeparation (m : ℕ) : Prop where
  positive : 0 < scale m
  filling : ∀ s ∈ Icc (scale m / 2) (2 * scale m),
    housingRetunedFillingLeg p m s ∈ Ioo ((scale m) ^ (-2 / 5 : ℝ)) ((scale m) ^ (-1 / 4 : ℝ))
  aboveLow : (scale m) ^ (-3 / 4 : ℝ) < (scale m) ^ (-2 / 5 : ℝ)
  aboveSecond : (31 / 30 : ℝ) * (scale m) ^ (-3 / 5 : ℝ) < (scale m) ^ (-2 / 5 : ℝ)
  fillingHard : (scale m) ^ (-1 / 4 : ℝ) < scale m / 25

theorem eventually_housingRetunedSeparation : ∀ᶠ m : ℕ in atTop, HousingRetunedSeparation p m := by
  let L := coefficient p (1 / 2)
  let U := coefficient p 2
  have hL : 0 < L := coefficient_pos p (by norm_num)
  have hscale : Tendsto scale atTop atTop :=
    (tendsto_pow_atTop (n := 4) (by decide)).comp tendsto_natCast_atTop_atTop
  have hlim (s : ℝ) (hs : 0 < s) (z : ℝ) : ∀ᶠ m : ℕ in atTop, z < (scale m) ^ s :=
    ((tendsto_rpow_atTop hs).comp hscale).eventually_gt_atTop z
  filter_upwards [hscale.eventually_gt_atTop (25 : ℝ), hlim (1 / 15) (by norm_num) L⁻¹,
    hlim (1 / 12) (by norm_num) U, hlim (1 / 5) (by norm_num) (31 / 30)] with m ha hLo hHi hSecond
  let a := scale m
  have hap : 0 < a := by linarith
  have ha₁ : 1 < a := by linarith
  have hbelow : a ^ (-1 / 4 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ha₁.le (by norm_num)
  refine ⟨hap, ?_, Real.rpow_lt_rpow_of_exponent_lt ha₁ (by norm_num), ?_, by linarith⟩
  · intro s hs
    have hs₀ : 0 ≤ s := (half_pos hap).le.trans hs.1
    have hlo : 1 / 2 ≤ s / a := (le_div_iff₀ hap).mpr (by linarith [hs.1])
    have hhi : s / a ≤ 2 := (div_le_iff₀ hap).mpr hs.2
    have hLc := coefficient_mono p (by norm_num : (0 : ℝ) ≤ 1 / 2) hlo
    have hUc := coefficient_mono p (div_nonneg hs₀ hap.le) hhi
    have hpowL : 1 < L * a ^ (1 / 15 : ℝ) := (inv_lt_iff_one_lt_mul₀' hL).mp hLo
    have hL' : (1 : ℝ) * a ^ (-2 / 5 : ℝ) < L * a ^ (-1 / 3 : ℝ) :=
      scaled_lt hap (by simpa only [show (-1 / 3 : ℝ) - (-2 / 5) = 1 / 15 by norm_num] using hpowL)
    have hU' : U * a ^ (-1 / 3 : ℝ) < 1 * a ^ (-1 / 4 : ℝ) :=
      scaled_lt hap (by simpa only [one_mul, show (-1 / 4 : ℝ) - (-1 / 3) = 1 / 12 by norm_num] using hHi)
    rw [housingRetunedFillingLeg_eq p hap hs₀]
    simp only [one_mul] at hL' hU'
    exact ⟨hL'.trans_le (mul_le_mul_of_nonneg_right hLc (Real.rpow_nonneg hap.le _)),
      (mul_le_mul_of_nonneg_right hUc (Real.rpow_nonneg hap.le _)).trans_lt hU'⟩
  · have h' : (31 / 30 : ℝ) * a ^ (-3 / 5 : ℝ) < 1 * a ^ (-2 / 5 : ℝ) :=
      scaled_lt hap (by simpa only [one_mul, show (-2 / 5 : ℝ) - (-3 / 5) = 1 / 5 by norm_num] using hSecond)
    rwa [one_mul] at h'

private theorem housingRetuned_frequency {m : ℕ} {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (i : PairIndex m true × Fin 2) :
    frequency c (housingRetunedMomenta p c m s t (seedIndex m true i)) =
      housingRetunedPairFrequency p m s t i.1 := by
  have hh : 0 ≤ housingRetunedPairFrequency p m s t i.1 := by
    cases i.1 with
    | inl _ =>
      change 0 ≤ (s / Body.kappa p true) ^ (8 / 3 : ℝ) / (scale m * (2 * (m : ℝ) ^ 8))
      exact div_nonneg (Real.rpow_nonneg (div_nonneg hs (kappa_pos p true).le) _) (by unfold scale; positivity)
    | inr _ => exact div_nonneg ht (by norm_num)
  simpa only [housingRetunedMomenta, Equiv.symm_apply_apply] using leg_frequency c hh i.2

private theorem housingRetuned_bandSum {m : ℕ} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (I : Set ℝ) :
    Body.bandSum c (housingRetunedMomenta p c m s t) I =
      (m : ℝ) ^ 8 * (if housingRetunedFillingLeg p m s ∈ I then 2 * housingRetunedFillingLeg p m s else 0) +
      4 * (if t / 8 ∈ I then 2 * (t / 8) else 0) := by
  unfold Body.bandSum
  rw [← (seedIndex m true).sum_comp, Fintype.sum_prod_type, Fintype.sum_sum_type]
  have hcard : (Finset.univ : Finset (Fin (hardPairs true))).card = 4 := Finset.card_fin _
  by_cases hf : housingRetunedFillingLeg p m s ∈ I <;> by_cases hh : t / 8 ∈ I <;>
    simp [housingRetuned_frequency p c hs ht, housingRetunedPairFrequency, hcard, hf, hh, nsmul_eq_mul]

private theorem housingRetuned_num {m : ℕ} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (I : Set ℝ) :
    Body.num c (housingRetunedMomenta p c m s t) I =
      m ^ 8 * (if housingRetunedFillingLeg p m s ∈ I then 2 else 0) +
      4 * (if t / 8 ∈ I then 2 else 0) := by
  unfold Body.num
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, ← (seedIndex m true).sum_comp,
    Fintype.sum_prod_type, Fintype.sum_sum_type]
  have hcard : (Finset.univ : Finset (Fin (hardPairs true))).card = 4 := Finset.card_fin _
  by_cases hf : housingRetunedFillingLeg p m s ∈ I <;> by_cases hh : t / 8 ∈ I <;>
    simp [housingRetuned_frequency p c hs ht, housingRetunedPairFrequency, hcard, hf, hh]

/-- Strict scalar reads for the retuned reference tuple. The hard total can
be the nominal centre even when the price is moved below the raised grid. -/
structure HousingRetunedReads (m : ℕ) (s t : ℝ) : Prop where
  momentum : ∑ i, housingRetunedMomenta p c m s t i = 0
  support : ∀ i, let h := frequency c (housingRetunedMomenta p c m s t i)
    (h ∈ Ioo ((scale m) ^ (-2 / 5 : ℝ)) ((scale m) ^ (-1 / 4 : ℝ)) ∧ h < scale m / 25) ∨
      (h ∈ Body.hardBand (scale m) ∧ (scale m) ^ (-1 / 4 : ℝ) < h)
  aboveLow : ∀ i, (scale m) ^ (-3 / 4 : ℝ) < frequency c (housingRetunedMomenta p c m s t i)
  aboveSecond : ∀ i, (31 / 30 : ℝ) * (scale m) ^ (-3 / 5 : ℝ) < frequency c (housingRetunedMomenta p c m s t i)
  hardCount : Body.num c (housingRetunedMomenta p c m s t) (Body.hardBand (scale m)) = 8
  hardTotal : Body.bandSum c (housingRetunedMomenta p c m s t) (Body.hardBand (scale m)) = t
  price : Body.price p c (scale m) true (housingRetunedMomenta p c m s t) = s

theorem housingRetunedMomenta_reads {m : ℕ} {s t : ℝ} (H : HousingRetunedSeparation p m)
    (hs : s ∈ Icc (scale m / 2) (2 * scale m)) (ht : t ∈ Icc (scale m / 2) (2 * scale m)) :
    HousingRetunedReads p c m s t := by
  let a := scale m
  let f := housingRetunedFillingLeg p m s
  let I := Body.filling a
  let J := Body.hardBand a
  let k := housingRetunedMomenta p c m s t
  have ha := H.positive
  have hs₀ : 0 ≤ s := (half_pos ha).le.trans hs.1
  have ht₀ : 0 ≤ t := (half_pos ha).le.trans ht.1
  have hf : f ∈ Ioo (a ^ (-2 / 5 : ℝ)) (a ^ (-1 / 4 : ℝ)) := H.filling s hs
  have hJ : t / 8 ∈ J := ⟨by linarith only [ht.1, ha], by linarith only [ht.2, ha]⟩
  have hfI : f ∈ I := Ioo_subset_Icc_self hf
  have hfJ : f ∉ J := fun h => (hf.2.trans H.fillingHard).not_ge h.1.le
  have hhI : t / 8 ∉ I := fun h => (H.fillingHard.trans hJ.1).not_ge h.2
  have hfreq (i : PairIndex m true × Fin 2) := housingRetuned_frequency p c hs₀ ht₀ i
  have hsupport (i : Fin (seedSize m true)) := by
    refine (show (frequency c (k i) ∈ Ioo (a ^ (-2 / 5 : ℝ)) (a ^ (-1 / 4 : ℝ)) ∧
      frequency c (k i) < a / 25) ∨ (frequency c (k i) ∈ J ∧ a ^ (-1 / 4 : ℝ) < frequency c (k i)) from ?_)
    rw [← (seedIndex m true).apply_symm_apply i, hfreq]
    cases ((seedIndex m true).symm i).1 with
    | inl _ => exact Or.inl ⟨hf, hf.2.trans H.fillingHard⟩
    | inr _ => exact Or.inr ⟨hJ, H.fillingHard.trans hJ.1⟩
  have hL (i : Fin (seedSize m true)) : a ^ (-3 / 4 : ℝ) < frequency c (k i) := by
    rcases hsupport i with h | h
    · exact H.aboveLow.trans h.1.1
    · have hbelow : a ^ (-2 / 5 : ℝ) < a ^ (-1 / 4 : ℝ) := hf.1.trans hf.2
      exact H.aboveLow.trans (hbelow.trans h.2)
  have hSecond (i : Fin (seedSize m true)) : (31 / 30 : ℝ) * a ^ (-3 / 5 : ℝ) < frequency c (k i) := by
    rcases hsupport i with h | h
    · exact H.aboveSecond.trans h.1.1
    · have hbelow : a ^ (-2 / 5 : ℝ) < a ^ (-1 / 4 : ℝ) := hf.1.trans hf.2
      exact H.aboveSecond.trans (hbelow.trans h.2)
  refine ⟨?_, hsupport, hL, hSecond, ?_, ?_, ?_⟩
  · rw [← (seedIndex m true).sum_comp, Fintype.sum_prod_type]
    simp [housingRetunedMomenta, leg, Fin.sum_univ_two]
  · rw [housingRetuned_num p c hs₀ ht₀, ite_eq_right hfJ, ite_eq_left hJ]
    simp
  · rw [housingRetuned_bandSum p c hs₀ ht₀, ite_eq_right hfJ, ite_eq_left hJ]
    ring
  · have hlow : Body.bandSum c k (Body.low a) = 0 := by
      have hn i : frequency c (k i) ∉ Body.low a := fun h => (hL i).not_ge h.2
      simp [Body.bandSum, hn]
    have hfilling : Body.bandSum c k I = (s / Body.kappa p true) ^ (8 / 3 : ℝ) / a := by
      rw [housingRetuned_bandSum p c hs₀ ht₀, ite_eq_left hfI, ite_eq_right hhI]
      have hm : (m : ℝ) ≠ 0 := by
        intro hm
        have hzero : a = 0 := by simp [a, scale, hm]
        exact ha.ne' hzero
      unfold housingRetunedFillingLeg
      change (m : ℝ) ^ 8 * (2 * ((s / Body.kappa p true) ^ (8 / 3 : ℝ) /
        (a * (2 * (m : ℝ) ^ 8)))) + 4 * 0 = _
      field_simp
      ring
    change Body.charge p true (a * Body.bandSum c k I) + Body.bandSum c k (Body.low a) = s
    rw [hfilling, hlow, add_zero, mul_div_cancel₀ _ ha.ne', Body.charge,
      ← Real.rpow_mul (div_nonneg hs₀ (kappa_pos p true).le),
      show (8 / 3 * (3 / 8 : ℝ)) = 1 by norm_num, Real.rpow_one, mul_div_cancel₀ _ (kappa_pos p true).ne']

end QG.Scalar.Records
