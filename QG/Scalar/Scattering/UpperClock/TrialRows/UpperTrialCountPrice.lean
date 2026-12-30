import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialStageCount
import QG.Scalar.Scattering.Collision.Generators.Core

/-! The frozen small-leg count gives the polynomial loss in the total
occupation on a bounded energy cell. -/

noncomputable section
open Set MeasureTheory QG.Recognition QG.ScalarModel
open scoped Classical

namespace QG.Scalar.Scattering
open Canonical.RadialDelay Canonical.CellRegion
open private shellLegCount from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianCount

private theorem energy_eq_sum_legEnergy (c : Constants) {n : ℕ} (k : Shell n) :
    energy c k = ∑ i, legEnergy c (k i) := by
  simp only [energy, Boson.freeTotal_time, legEnergy, Finset.sum_div]

/-- Every leg outside the frozen tiny region costs at least the inverse
fourth power of the dimensionless coarse energy. -/
theorem occupation_le_smallLegCount_add_energy (c : Constants) {n : ℕ} (k : Shell n)
    {d : ℝ} (hd : 0 < d) :
    (n : ℝ) ≤ (shellLegCount (trialSmallLegRegion c d) k : ℝ) + d^4 * energy c k := by
  rw [energy_eq_sum_legEnergy, shellLegCount, Finset.card_eq_sum_ones, Finset.sum_filter]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  have hh (i : Fin n) : (1 : ℝ) ≤
      (if k i ∈ trialSmallLegRegion c d then 1 else (0 : ℝ)) +
        d^4 * legEnergy c (k i) := by
    by_cases h : k i ∈ trialSmallLegRegion c d
    · simp only [h, ite_true, le_add_iff_nonneg_right]
      exact mul_nonneg (pow_nonneg hd.le _) (legEnergy_nonneg c (k i))
    · have he : d ^ (-4 : ℤ) ≤ legEnergy c (k i) := le_of_not_gt h
      rw [show (-4 : ℤ) = -(4 : ℤ) by rfl, zpow_neg,
        show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl, zpow_natCast, ← one_div] at he
      have hp := (div_le_iff₀ (pow_pos hd 4)).mp he
      simpa only [h, ite_false, zero_add, mul_comm] using hp
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] using
    (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hh i)

/-- On the low class with physical energy at most a fixed multiple of the
coarse edge, the total occupation is at most the eighth-power allowance
plus the energy cost. -/
theorem occupation_le_of_lowSmallLegClass (c : Constants) {n : ℕ} (k : Shell n)
    {d C : ℝ} (hd : 0 < d) (hE : energy c k ≤ C * d)
    (hLow : (shellLegCount (trialSmallLegRegion c d) k : ℝ) ≤ d^8) :
    (n : ℝ) ≤ d^8 + C*d^5 := by
  refine (occupation_le_smallLegCount_add_energy c k hd).trans ?_
  calc
    _ ≤ d^8 + d^4*(C*d) :=
      add_le_add hLow (mul_le_mul_of_nonneg_left hE (pow_nonneg hd.le _))
    _ = d^8 + C*d^5 := by ring

/-- In each fixed large class the same excess bound is measured above
its exact frozen count. -/
theorem occupation_le_of_exactSmallLegClass (c : Constants) {n m : ℕ} (k : Shell n)
    {d C : ℝ} (hd : 0 < d) (hE : energy c k ≤ C * d)
    (hCount : shellLegCount (trialSmallLegRegion c d) k = m) :
    (n : ℝ) ≤ (m : ℝ) + C*d^5 := by
  rw [← hCount]
  refine (occupation_le_smallLegCount_add_energy c k hd).trans ?_
  calc
    _ ≤ (shellLegCount (trialSmallLegRegion c d) k : ℝ) + d^4*(C*d) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hE (pow_nonneg hd.le _)) _
    _ = _ := by ring

private theorem occupation_supported_by_energy_and_smallLegClass {c : Constants}
    (x : Realized c) {d C K : ℝ} (hd : 0 < d) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (I : Set ℕ) (hI : ∀ m ∈ I, (m : ℝ) ≤ K) (v : x.H.E)
    (he : boundedEnergy x (c.mass * (C*d)) v)
    (hclass : shellLegCountProjection x (trialSmallLegRegion_measurable c d) I v = v) :
    finiteCount x ⌊K + C*d^5⌋₊ v := by
  apply (finiteCount_iff _ _).mpr
  intro n hn
  have hm : 0 < c.mass := Real.sqrt_pos.2 (div_pos c.quantum c.gravity)
  have hlocal := (boundedEnergy_iff _ _).mp he n
  have hw := shellLegCountProjection_wave x (trialSmallLegRegion_measurable c d) I n v
  rw [hclass] at hw
  filter_upwards [hlocal, hw] with k hk hh
  by_cases hE : energy c k ≤ C*d
  · by_cases hIn : shellLegCount (trialSmallLegRegion c d) k ∈ I
    · exfalso
      apply (not_le_of_gt hn)
      apply (Nat.le_floor_iff (by positivity : 0 ≤ K + C*d^5)).mpr
      refine (occupation_le_smallLegCount_add_energy c k hd).trans ?_
      calc
        _ ≤ K + d^4*(C*d) :=
          add_le_add (hI _ hIn) (mul_le_mul_of_nonneg_left hE (by positivity))
        _ = K + C*d^5 := by ring
    · simpa only [ite_eq_right hIn, Pi.zero_apply] using hh
  · exact hk (by
      have h := (lt_div_iff₀ hm).mp (lt_of_not_ge hE)
      simpa only [mul_comm (C*d) c.mass] using h)

/-- Every vector in the moderate-count class of a coarse block has a
finite ordinary count cap. The estimate applies to any reducing
subprojection in the block, whether it commutes with the ordinary
number operator or only the frozen small-leg decision. -/
theorem finiteCount_of_lowSmallLegClass {c : Constants} (x : Realized c)
    {d C : ℝ} (hd : 0 < d) (hC : 0 ≤ C) (v : x.H.E)
    (he : boundedEnergy x (c.mass * (C*d)) v)
    (hclass : shellLegCountProjection x (trialSmallLegRegion_measurable c d)
        {m | (m : ℝ) ≤ d^8} v = v) :
    finiteCount x ⌊d^8 + C*d^5⌋₊ v :=
  occupation_supported_by_energy_and_smallLegClass x hd hC (by positivity) _
    (fun _ h => h) v he hclass

/-- In a large class the input and output counts both lie in the same
finite interval, with lower endpoint the frozen spectator count. -/
theorem finiteCount_of_exactSmallLegClass {c : Constants} (x : Realized c)
    {d C : ℝ} (hd : 0 < d) (hC : 0 ≤ C) (m : ℕ) (v : x.H.E)
    (he : boundedEnergy x (c.mass * (C*d)) v)
    (hclass : shellLegCountProjection x (trialSmallLegRegion_measurable c d)
        {m} v = v) :
    finiteCount x ⌊(m : ℝ) + C*d^5⌋₊ v ∧ x.F.number.P (Ici (m : ℝ)) v = v := by
  refine ⟨occupation_supported_by_energy_and_smallLegClass x hd hC (Nat.cast_nonneg _) _
    (fun _ h => by simpa only [mem_singleton_iff.mp h] using le_rfl) v he hclass, ?_⟩
  apply wave_extensionality x.F
  intro n
  have hw := shellLegCountProjection_wave x (trialSmallLegRegion_measurable c d) {m} n v
  rw [hclass] at hw
  filter_upwards [hw, x.F.count _ measurableSet_Ici n v] with k hk hc
  rw [hc]
  by_cases h : m ≤ n
  · rw [ite_eq_left (show (n : ℝ) ∈ Ici (m : ℝ) from by simpa only [mem_Ici, Nat.cast_le] using h)]
  · rw [ite_eq_right (fun hh => h (by exact_mod_cast (show (m : ℝ) ≤ n from hh)))]
    symm
    apply hk.trans
    apply ite_eq_right
    intro hIn
    have hn : shellLegCount (trialSmallLegRegion c d) k ≤ n := by
      unfold shellLegCount
      exact (Finset.card_filter_le _ _).trans (Finset.card_fin _).le
    exact h ((mem_singleton_iff.mp hIn) ▸ hn)

end QG.Scalar.Scattering
