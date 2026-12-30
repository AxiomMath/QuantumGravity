import QG.Scalar.BlackHoles.Barriers.Apertures.ThermalHighPointwise
import QG.Scalar.BlackHoles.Barriers.Apertures.Modes
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Quantitative bounds for all three species on the high-frequency tail. -/

noncomputable section

open Filter Finset MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open scoped ENNReal Topology

namespace QG.Scalar.Barriers

private theorem sum_multiplet_sizes (N : ℕ) :
    (∑ l ∈ Finset.range N, (↑(2 * l + 1) : ℝ≥0∞)) = (N : ℝ≥0∞) ^ 2 := by
  induction N with
  | zero => simp
  | succ N h =>
    rw [Finset.sum_range_succ, h, Nat.cast_succ]
    push_cast
    ring

/-- Counting all components of all three species through degree `12*z`. -/
theorem thermal_high_mode_count {z : ℝ} (hz : 3 / 2 ≤ z) :
    (∑' i : ModeIndex, if (i.degree : ℝ) ≤ 12 * z then (1 : ℝ≥0∞) else 0) ≤
      ENNReal.ofReal (3 * (13 * z) ^ 2) := by
  let N := ⌊12 * z⌋₊ + 1
  have hz' : 0 ≤ 12 * z := by linarith
  have hdegree (l : ℕ) : ((l : ℝ) ≤ 12 * z) ↔ l < N :=
    (Nat.le_floor_iff hz').symm.trans Nat.lt_succ_iff.symm
  let a (l : ℕ) : ℝ≥0∞ := (↑(2 * l + 1) : ℝ≥0∞) * (if l < N then 1 else 0)
  have ha : (∑' l, a l) = (N : ℝ≥0∞) ^ 2 := by
    rw [tsum_eq_sum (s := Finset.range N) (fun l hl => by
      simp [a, show ¬l < N from fun he => hl (Finset.mem_range.mpr he)])]
    rw [← sum_multiplet_sizes N]
    exact Finset.sum_congr rfl fun l hl => by simp [a, Finset.mem_range.mp hl]
  have hrow (s : Species) : (∑' n : ℕ, (↑(2 * (n + start s) + 1) : ℝ≥0∞) *
      (if ((n + start s : ℕ) : ℝ) ≤ 12 * z then 1 else 0)) ≤ (N : ℝ≥0∞) ^ 2 := by
    have hi : (fun n : ℕ => n + start s).Injective := fun _ _ e => Nat.add_right_cancel e
    simpa only [a, Function.comp_apply, hdegree, ha] using ENNReal.tsum_comp_le_tsum_of_injective hi a
  have hN : (N : ℝ) ≤ 13 * z := by
    dsimp [N]
    push_cast
    linarith [Nat.floor_le hz']
  rw [tsum_multiplicities (fun _ l => if (l : ℝ) ≤ 12 * z then 1 else 0), tsum_species]
  calc
    _ ≤ (N : ℝ≥0∞) ^ 2 + (N : ℝ≥0∞) ^ 2 + (N : ℝ≥0∞) ^ 2 :=
      add_le_add (add_le_add (hrow .scalar) (hrow .odd)) (hrow .polar)
    _ = ENNReal.ofReal (3 * (N : ℝ) ^ 2) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3),
        ENNReal.ofReal_pow (Nat.cast_nonneg N) 2, ENNReal.ofReal_natCast]
      norm_cast
      ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by gcongr)

private theorem integrable_cubic_tail :
    IntegrableOn (fun z : ℝ => z ^ 3 * Real.exp (-25 * z)) (Ici (3 / 2)) ∧
    (∫ z : ℝ in Ici (3 / 2), z ^ 3 * Real.exp (-25 * z)) =
      (14639136 / 100000000) * Real.exp (-(75 / 2 : ℝ)) := by
  let P (z : ℝ) := z ^ 3 / 25 + 3 * z ^ 2 / 25 ^ 2 + 6 * z / 25 ^ 3 + 6 / 25 ^ 4
  let f (z : ℝ) := -Real.exp (-25 * z) * P z
  have hderiv (z : ℝ) : HasDerivAt f (z ^ 3 * Real.exp (-25 * z)) z := by
    have h1 := (hasDerivAt_pow 3 z).div_const 25
    have h2 := ((hasDerivAt_pow 2 z).const_mul 3).div_const ((25 : ℝ) ^ 2)
    have h3 := ((hasDerivAt_id z).const_mul 6).div_const ((25 : ℝ) ^ 3)
    have h4 : HasDerivAt (fun _ : ℝ => 6 / (25 : ℝ) ^ 4) 0 z := hasDerivAt_const _ _
    have he := ((hasDerivAt_id z).const_mul (-25 : ℝ)).exp
    convert he.neg.mul (((h1.add h2).add h3).add h4) using 1
    · rfl
    · norm_num [id, Pi.add_apply]
      ring
  have hpow (n : ℕ) : Tendsto (fun z : ℝ => z ^ n * Real.exp (-25 * z)) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) 25 (by norm_num)
  have hlim : Tendsto f atTop (𝓝 0) := by
    have h := (((hpow 3).const_mul (-1 / 25 : ℝ)).add
      ((hpow 2).const_mul (-3 / (25 : ℝ) ^ 2))).add
      (((hpow 1).const_mul (-6 / (25 : ℝ) ^ 3)).add ((hpow 0).const_mul (-6 / (25 : ℝ) ^ 4)))
    simp only [mul_zero, add_zero] at h
    apply h.congr (fun z => ?_)
    dsimp [f, P]
    ring
  have hnonneg (z : ℝ) (hz : z ∈ Ioi (3 / 2 : ℝ)) : 0 ≤ z ^ 3 * Real.exp (-25 * z) := by
    have hz0 : 0 ≤ z := by linarith [Set.mem_Ioi.mp hz]
    positivity
  have hi := integrableOn_Ioi_deriv_of_nonneg' (fun z (_ : z ∈ Ici (3 / 2 : ℝ)) => hderiv z) hnonneg hlim
  have hv := integral_Ioi_of_hasDerivAt_of_nonneg' (fun z (_ : z ∈ Ici (3 / 2 : ℝ)) => hderiv z) hnonneg hlim
  rw [integrableOn_Ici_iff_integrableOn_Ioi, integral_Ici_eq_integral_Ioi]
  refine ⟨hi, hv.trans ?_⟩
  dsimp [f, P]
  norm_num
  ring

private theorem integrated_high_le {B : ℝ} (hB : 0 ≤ B) {h : ModeIndex → ℝ → ℝ}
    (hb : ∀ i z, 3 / 2 ≤ z → h i z / (2 * Real.pi) ≤ B * z * Real.exp (-25 * z)) :
    integrated (fun i z => if 3 / 2 ≤ z ∧ (i.degree : ℝ) ≤ 12 * z then h i z else 0) ≤
      ENNReal.ofReal (507 * B * ((14639136 / 100000000) * Real.exp (-(75 / 2 : ℝ)))) := by
  let g (i : ModeIndex) (z : ℝ) : ℝ≥0∞ :=
    if 3 / 2 ≤ z ∧ (i.degree : ℝ) ≤ 12 * z then ENNReal.ofReal (B * z * Real.exp (-25 * z)) else 0
  have hg (i : ModeIndex) : Measurable (g i) := by
    unfold g
    have hs : MeasurableSet {z : ℝ | 3 / 2 ≤ z ∧ (i.degree : ℝ) ≤ 12 * z} :=
      measurableSet_Ici.inter (measurableSet_le
        (measurable_const : Measurable (fun _ : ℝ => (i.degree : ℝ)))
        (measurable_const.mul measurable_id : Measurable (fun z : ℝ => 12 * z)))
    exact Measurable.ite hs (by fun_prop) measurable_const
  let f (z : ℝ) : ℝ≥0∞ := ENNReal.ofReal (507 * B * (z ^ 3 * Real.exp (-25 * z)))
  have hpoint (z : ℝ) : (∑' i, g i z) ≤ (Ici (3 / 2 : ℝ)).indicator f z := by
    by_cases hz : 3 / 2 ≤ z
    · rw [Set.indicator_of_mem (show z ∈ Ici (3 / 2 : ℝ) from hz)]
      have he (i : ModeIndex) : g i z = (if (i.degree : ℝ) ≤ 12 * z then (1 : ℝ≥0∞) else 0) *
          ENNReal.ofReal (B * z * Real.exp (-25 * z)) := by
        by_cases hi : (i.degree : ℝ) ≤ 12 * z <;> simp [g, hz, hi]
      simp_rw [he, ENNReal.tsum_mul_right]
      calc
        _ ≤ ENNReal.ofReal (3 * (13 * z) ^ 2) * ENNReal.ofReal (B * z * Real.exp (-25 * z)) :=
          mul_le_mul_left (thermal_high_mode_count hz) _
        _ = _ := by
          rw [← ENNReal.ofReal_mul (show 0 ≤ 3 * (13 * z) ^ 2 by positivity)]
          unfold f
          congr 1
          ring
    · simp [g, hz]
  have hsub : Ici (3 / 2 : ℝ) ⊆ Ioi (0 : ℝ) := fun z hz => by
    change 0 < z
    linarith [Set.mem_Ici.mp hz]
  let countSpecies : Species → ℕ := fun s => match s with | .scalar => 0 | .odd => 1 | .polar => 2
  let : Countable Species := Function.Injective.countable (f := countSpecies)
    (fun {s t} hst => by cases s <;> cases t <;> simp_all [countSpecies])
  let : Countable ModeIndex := Countable.of_equiv _ modeEquiv
  calc
    integrated (fun i z => if 3 / 2 ≤ z ∧ (i.degree : ℝ) ≤ 12 * z then h i z else 0)
        ≤ ∑' i : ModeIndex, ∫⁻ z in Ioi (0 : ℝ), g i z := by
      unfold integrated
      exact ENNReal.tsum_le_tsum fun i => lintegral_mono fun z => by
        by_cases hz : 3 / 2 ≤ z ∧ (i.degree : ℝ) ≤ 12 * z
        · simpa [g, hz] using ENNReal.ofReal_le_ofReal (hb i z hz.1)
        · simp [g, hz]
    _ = ∫⁻ z in Ioi (0 : ℝ), ∑' i : ModeIndex, g i z := (lintegral_tsum fun i => (hg i).aemeasurable).symm
    _ ≤ ∫⁻ z in Ioi (0 : ℝ), (Ici (3 / 2 : ℝ)).indicator f z := lintegral_mono hpoint
    _ = ∫⁻ z in Ici (3 / 2 : ℝ), f z := by
      rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict_of_subset hsub]
    _ = _ := by
      have hi := integrable_cubic_tail.1.const_mul (507 * B)
      have hn : 0 ≤ᵐ[volume.restrict (Ici (3 / 2 : ℝ))]
          (fun z : ℝ => 507 * B * (z ^ 3 * Real.exp (-25 * z))) :=
        (ae_restrict_mem measurableSet_Ici).mono fun z hz => by
          have hz0 : 0 ≤ z := by linarith [Set.mem_Ici.mp hz]
          positivity
      unfold f
      rw [← ofReal_integral_eq_lintegral_ofReal hi hn, integral_const_mul, integrable_cubic_tail.2]

/-- The high-frequency part of the integrated power over all three species. -/
theorem integrated_high_power_lt (F : Barrier) :
    integrated (fun i z => if 3 / 2 ≤ z ∧ (i.degree : ℝ) ≤ 12 * z
      then z * occupation F i z else 0) < ENNReal.ofReal (8 / 10 ^ 16) := by
  refine (integrated_high_le (B := 17 / 100) (by norm_num)
    (fun i z hz => high_power_integrand_le F i hz)).trans_lt ?_
  apply (ENNReal.ofReal_lt_ofReal_iff (show (0 : ℝ) < 8 / 10 ^ 16 by norm_num)).mpr
  calc
    _ ≤ (507 : ℝ) * (17 / 100) * ((14639136 / 100000000) * (1 / 17000000000000000)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left exp_high_cutoff_lt.le (by norm_num)) (by norm_num)
    _ < _ := by norm_num

/-- The high-frequency part of the integrated entropy over all three species. -/
theorem integrated_high_entropy_lt (F : Barrier) :
    integrated (fun i z => if 3 / 2 ≤ z ∧ (i.degree : ℝ) ≤ 12 * z
      then boson (occupation F i z) else 0) < ENNReal.ofReal (2 / 10 ^ 14) := by
  refine (integrated_high_le (B := 221 / 50) (by norm_num)
    (fun i z hz => high_entropy_integrand_le F i hz)).trans_lt ?_
  apply (ENNReal.ofReal_lt_ofReal_iff (show (0 : ℝ) < 2 / 10 ^ 14 by norm_num)).mpr
  calc
    _ ≤ (507 : ℝ) * (221 / 50) * ((14639136 / 100000000) * (1 / 17000000000000000)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left exp_high_cutoff_lt.le (by norm_num)) (by norm_num)
    _ < _ := by norm_num

end QG.Scalar.Barriers
