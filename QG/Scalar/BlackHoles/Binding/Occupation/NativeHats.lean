import QG.Scalar.BlackHoles.Records.Release.ReleasedLowMass

/-! The mollified mass hats and folded fraction hats on their actual grids. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Recognition
open QG.Scalar.Microscopic.ClockAnalysisDilation (FractionCentre Keys tent_zero_of_abs_ge)
open scoped Classical ENNReal

namespace QG.Scalar.Binding.NativeHats

open private baseBump_contDiff baseBump_nonneg baseBump_zero baseBump_integrable
  from QG.Scalar.BlackHoles.Records.Release.Shell
open private tent_boundedBorel from QG.Scalar.BlackHoles.Records.Release.ReleasedLowMass

private def bumpWeight (u : ℝ) : ℝ := baseBump (4 * u)

private def hat (t : ℝ) : ℝ := max (1 - |t|) 0

private theorem weight_nonneg (u : ℝ) : 0 ≤ bumpWeight u := baseBump_nonneg _

private theorem weight_continuous : Continuous bumpWeight :=
  baseBump_contDiff.continuous.comp (by fun_prop)

private theorem weight_integrable : Integrable bumpWeight := by
  exact baseBump_integrable.comp_mul_left' (by norm_num : (4 : ℝ) ≠ 0)

private theorem weight_pos : 0 < ∫ u, bumpWeight u :=
  integral_pos_of_integrable_nonneg_nonzero weight_continuous weight_integrable weight_nonneg
    (show bumpWeight 0 ≠ 0 by norm_num [bumpWeight, baseBump])

private theorem weight_even (u : ℝ) : bumpWeight (-u) = bumpWeight u := by
  simp [bumpWeight, baseBump, mul_neg]

private theorem weight_support {u : ℝ} (hu : bumpWeight u ≠ 0) : |u| < 1 / 4 := by
  have h : |4 * u| < 1 := lt_of_not_ge fun h => hu (baseBump_zero h)
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)] at h
  linarith

private theorem hat_nonneg (t : ℝ) : 0 ≤ hat t := le_max_right _ _

private theorem hat_le_one (t : ℝ) : hat t ≤ 1 :=
  max_le (by linarith [abs_nonneg t]) zero_le_one

private theorem weighted_hat_integrable (x : ℝ) :
    Integrable (fun u => hat (x - u) * bumpWeight u) := by
  refine weight_integrable.mono' ((show Continuous (fun u => hat (x - u) * bumpWeight u) by
    unfold hat
    exact ((continuous_const.sub (continuous_const.sub continuous_id).abs).max continuous_const).mul
      weight_continuous).aestronglyMeasurable) (ae_of_all _ fun u => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hat_nonneg _) (weight_nonneg _))]
  exact mul_le_of_le_one_left (weight_nonneg _) (hat_le_one _)

private theorem tent_sq (x : ℝ) :
    tent x ^ 2 = (∫ u, hat (x - u) * bumpWeight u) / (∫ u, bumpWeight u) := by
  exact Real.sq_sqrt (div_nonneg
    (integral_nonneg fun u => mul_nonneg (hat_nonneg _) (weight_nonneg u)) weight_pos.le)

private theorem hat_reflect_le (x u : ℝ) (hu : |u| < 1 / 4) :
    hat (x - u) + hat (x - -u) ≤ 2 * hat (0 - u) := by
  have h0 : hat (0 - u) = 1 - |u| := by
    simp only [hat, zero_sub, abs_neg]
    exact max_eq_left (by linarith)
  rw [h0]
  by_cases ha : 0 ≤ 1 - |x - u|
  · by_cases hb : 0 ≤ 1 - |x - -u|
    · have hb' : 0 ≤ 1 - |x + u| := by simpa only [sub_neg_eq_add] using hb
      simp only [hat, sub_neg_eq_add, max_eq_left ha, max_eq_left hb']
      have htri := abs_sub (x + u) (x - u)
      rw [show x + u - (x - u) = 2 * u by ring, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at htri
      linarith
    · rw [show hat (x - -u) = 0 from max_eq_right (le_of_not_ge hb), add_zero]
      linarith [hat_le_one (x - u)]
  · rw [show hat (x - u) = 0 from max_eq_right (le_of_not_ge ha), zero_add]
    linarith [hat_le_one (x - -u)]

private theorem weighted_hat_le_zeroCentre (x : ℝ) :
    (∫ u, hat (x - u) * bumpWeight u) ≤ ∫ u, hat (0 - u) * bumpWeight u := by
  have hNegPres := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hNegInt : Integrable (fun u => hat (x - -u) * bumpWeight u) := by
    simpa only [Function.comp_def, weight_even] using
      hNegPres.integrable_comp_of_integrable (weighted_hat_integrable x)
  have hNeg : (∫ u, hat (x - -u) * bumpWeight u) = ∫ u, hat (x - u) * bumpWeight u := by
    simpa only [Function.comp_def, weight_even] using
      integral_neg_eq_self (fun u => hat (x - u) * bumpWeight u) (volume : Measure ℝ)
  have h : (∫ u, hat (x - u) * bumpWeight u + hat (x - -u) * bumpWeight u) ≤
      ∫ u, 2 * (hat (0 - u) * bumpWeight u) := by
    apply integral_mono ((weighted_hat_integrable x).add hNegInt)
      ((weighted_hat_integrable 0).const_mul 2)
    intro u
    by_cases hu : bumpWeight u = 0
    · simp [hu]
    · change hat (x - u) * bumpWeight u + hat (x - -u) * bumpWeight u ≤
        2 * (hat (0 - u) * bumpWeight u)
      rw [← add_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hat_reflect_le x u (weight_support hu)) (weight_nonneg u)
  rw [integral_add (weighted_hat_integrable x) hNegInt, hNeg, integral_const_mul] at h
  linarith

private theorem weighted_hat_strict :
    (∫ u, hat (0 - u) * bumpWeight u) < ∫ u, bumpWeight u := by
  let g (u : ℝ) := bumpWeight u - hat (0 - u) * bumpWeight u
  have hg : Continuous g := by
    unfold g hat
    exact weight_continuous.sub
      (((continuous_const.sub (continuous_const.sub continuous_id).abs).max continuous_const).mul
        weight_continuous)
  have h : 0 < ∫ u, g u := by
    apply integral_pos_of_integrable_nonneg_nonzero (x := (1 / 8 : ℝ)) hg
      (weight_integrable.sub (weighted_hat_integrable 0))
    · intro u
      exact sub_nonneg.mpr (mul_le_of_le_one_left (weight_nonneg u) (hat_le_one _))
    · have hp : 0 < bumpWeight (1 / 8) := by
        unfold bumpWeight baseBump
        rw [ite_eq_left (show |4 * (1 / 8 : ℝ)| < (1 : ℝ) by norm_num)]
        exact Real.exp_pos _
      have ha : hat (0 - 1 / 8) = 7 / 8 := by norm_num [hat, abs_of_nonpos]
      change bumpWeight (1 / 8) - hat (0 - 1 / 8) * bumpWeight (1 / 8) ≠ 0
      rw [ha]
      exact (by linarith : 0 < bumpWeight (1 / 8) - 7 / 8 * bumpWeight (1 / 8)).ne'
  change 0 < ∫ u, bumpWeight u - hat (0 - u) * bumpWeight u at h
  rw [integral_sub weight_integrable (weighted_hat_integrable 0)] at h
  exact sub_pos.mp h

/-- One uniform strict contraction controls the actual mollified mass hat. -/
theorem tent_strict_contraction :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ u, ‖(tent u : ℂ)‖ ≤ ρ := by
  have hNonneg (u : ℝ) : 0 ≤ tent u := Real.sqrt_nonneg _
  refine ⟨tent 0, hNonneg 0, ?_, ?_⟩
  · apply (sq_lt_sq₀ (hNonneg 0) zero_le_one).mp
    rw [tent_sq, one_pow]
    exact (div_lt_one weight_pos).mpr weighted_hat_strict
  · intro u
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hNonneg u)]
    apply (sq_le_sq₀ (hNonneg u) (hNonneg 0)).mp
    rw [tent_sq, tent_sq]
    exact div_le_div_of_nonneg_right (weighted_hat_le_zeroCentre u) weight_pos.le

/-- The translated and rescaled mass hat is bounded Borel. -/
theorem tent_affine_boundedBorel (b W : ℝ) :
    IsBoundedBorel (fun e => (tent ((e - b) / W) : ℂ)) :=
  tent_boundedBorel b W

private def indices (x : ℝ) : Finset ℤ := Finset.Icc (⌊x⌋ - 2) (⌊x⌋ + 2)

private theorem tent_zero_outside_indices (x : ℝ) {k : ℤ} (hk : k ∉ indices x) :
    tent (x - k) = 0 := by
  have hf := Int.floor_le x
  have hg := Int.lt_floor_add_one x
  have hcases : k ≤ ⌊x⌋ - 3 ∨ ⌊x⌋ + 3 ≤ k := by
    simp only [indices, Finset.mem_Icc] at hk
    omega
  apply tent_zero_of_abs_ge
  rcases hcases with h | h
  · have h' : (k : ℝ) ≤ (⌊x⌋ : ℝ) - 3 := by exact_mod_cast h
    exact (show (5 / 4 : ℝ) ≤ x - k by linarith).trans (le_abs_self _)
  · have h' : (⌊x⌋ : ℝ) + 3 ≤ (k : ℝ) := by exact_mod_cast h
    exact (show (5 / 4 : ℝ) ≤ -(x - k) by linarith).trans (neg_le_abs _)

private theorem hat_zero_off_floor_pair (x : ℝ) {k : ℤ} (hk : k ∉ ({⌊x⌋, ⌊x⌋ + 1} : Finset ℤ)) :
    hat (x - k) = 0 := by
  have hf := Int.floor_le x
  have hg := Int.lt_floor_add_one x
  have hcases : k ≤ ⌊x⌋ - 1 ∨ ⌊x⌋ + 2 ≤ k := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    omega
  apply max_eq_right
  apply sub_nonpos.mpr
  rcases hcases with h | h
  · have h' : (k : ℝ) ≤ (⌊x⌋ : ℝ) - 1 := by exact_mod_cast h
    exact (show (1 : ℝ) ≤ x - k by linarith).trans (le_abs_self _)
  · have h' : (⌊x⌋ : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast h
    exact (show (1 : ℝ) ≤ -(x - k) by linarith).trans (neg_le_abs _)

private theorem hat_sum_floor_pair (x : ℝ) :
    (∑ k ∈ ({⌊x⌋, ⌊x⌋ + 1} : Finset ℤ), hat (x - (k : ℝ))) = 1 := by
  have hf := Int.floor_le x
  have hg := Int.lt_floor_add_one x
  rw [Finset.sum_insert (by simp), Finset.sum_singleton, Int.cast_add, Int.cast_one]
  unfold hat
  rw [abs_of_nonneg (by linarith : 0 ≤ x - (⌊x⌋ : ℝ)),
    abs_of_nonpos (by linarith : x - ((⌊x⌋ : ℝ) + 1) ≤ 0),
    max_eq_left (by linarith : 0 ≤ 1 - (x - (⌊x⌋ : ℝ))),
    max_eq_left (by linarith : 0 ≤ 1 - -(x - ((⌊x⌋ : ℝ) + 1)))]
  ring

private theorem floor_pair_subset_indices (x u : ℝ) (hu : |u| < 1 / 4) :
    ({⌊x - u⌋, ⌊x - u⌋ + 1} : Finset ℤ) ⊆ indices x := by
  have hb := abs_lt.mp hu
  have hLo : ⌊x⌋ - 1 ≤ ⌊x - u⌋ := by
    apply Int.le_floor.mpr
    push_cast
    linarith [Int.floor_le x]
  have hHi : ⌊x - u⌋ < ⌊x⌋ + 2 := by
    exact_mod_cast (show (⌊x - u⌋ : ℝ) < (⌊x⌋ : ℝ) + 2 by
      linarith [Int.floor_le (x - u), Int.lt_floor_add_one x])
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  simp only [indices, Finset.mem_Icc]
  omega

private theorem weighted_hat_sum (x u : ℝ) :
    (∑ k ∈ indices x, hat ((x - (k : ℝ)) - u) * bumpWeight u) = bumpWeight u := by
  by_cases hu : bumpWeight u = 0
  · simp [hu]
  · have hs := floor_pair_subset_indices x u (weight_support hu)
    rw [← Finset.sum_mul]
    simp_rw [sub_right_comm x _ u]
    rw [← Finset.sum_subset hs (fun k _ hk => hat_zero_off_floor_pair (x - u) hk),
      hat_sum_floor_pair, one_mul]

private theorem tent_sq_finset_sum (x : ℝ) : (∑ k ∈ indices x, tent (x - (k : ℝ)) ^ 2) = 1 := by
  simp_rw [tent_sq]
  rw [← Finset.sum_div,
    ← integral_finsetSum (indices x) (fun k _ => weighted_hat_integrable (x - (k : ℝ))),
    integral_congr_ae (ae_of_all _ (weighted_hat_sum x)), div_self weight_pos.ne']

/-- The exact unit lattice partition for the mollified mass hats. -/
theorem tent_partition (x : ℝ) : (∑' k : ℤ, ENNReal.ofReal (tent (x - k) ^ 2)) = 1 := by
  rw [tsum_eq_sum (s := indices x) (fun k hk => by simp [tent_zero_outside_indices x hk]),
    ← ENNReal.ofReal_sum_of_nonneg (f := fun k : ℤ => tent (x - k) ^ 2)
      (fun k _ => sq_nonneg (tent (x - k))),
    tent_sq_finset_sum, ENNReal.ofReal_one]

private theorem folded_term_summable (w e z : ℝ) :
    Summable (fun k : ℤ => if min (max ((k : ℝ) * w) 0) (1 / 8) = z then tent (e / w - k) ^ 2 else 0) := by
  apply summable_of_ne_finset_zero (s := indices (e / w))
  intro k hk
  simp [tent_zero_outside_indices (e / w) hk]

private theorem folded_sq (w e z : ℝ) :
    ENNReal.ofReal (‖(folded w e z : ℂ)‖ ^ 2) =
      ∑' k : ℤ, if min (max ((k : ℝ) * w) 0) (1 / 8) = z then ENNReal.ofReal (tent (e / w - k) ^ 2) else 0 := by
  have hNonneg (k : ℤ) :
      0 ≤ if min (max ((k : ℝ) * w) 0) (1 / 8) = z then tent (e / w - k) ^ 2 else 0 := by
    split_ifs <;> positivity
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, folded, Real.sq_sqrt (tsum_nonneg hNonneg),
    ENNReal.ofReal_tsum_of_nonneg hNonneg (folded_term_summable w e z)]
  apply tsum_congr
  intro k
  split_ifs <;> simp

/-- Every folded fraction hat has modulus at most one. -/
theorem folded_norm_le_one (w e z : ℝ) : ‖(folded w e z : ℂ)‖ ≤ 1 := by
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg (1 : ℝ))).mp
  rw [folded_sq, one_pow, ENNReal.ofReal_one, ← tent_partition (e / w)]
  exact ENNReal.tsum_le_tsum fun k => by split_ifs <;> simp

/-- A folded fraction hat is bounded Borel in its spectral variable. -/
theorem folded_boundedBorel (w z : ℝ) : IsBoundedBorel (fun e => (folded w e z : ℂ)) := by
  have hTentC : Measurable (fun e => (tent e : ℂ)) := by
    simpa only [sub_zero, div_one] using (tent_affine_boundedBorel 0 1).1
  have hTentR : Measurable tent := by
    simpa only [Function.comp_def, Complex.ofReal_re] using Complex.measurable_re.comp hTentC
  refine ⟨Complex.continuous_ofReal.measurable.comp
    (Real.continuous_sqrt.measurable.comp (Measurable.tsum fun k : ℤ => ?_)), 1, fun e => folded_norm_le_one w e z⟩
  by_cases hk : min (max ((k : ℝ) * w) 0) (1 / 8) = z
  · simpa only [hk, ite_true, Function.comp_def] using (hTentR.comp (show Measurable (fun e : ℝ => e / w - k) by
      fun_prop)).pow_const 2
  · simp only [hk, ite_false]
    exact measurable_const

private theorem folded_centre_mem {w : ℝ} (hw : 0 < w) {N : ℕ} (hN : (N : ℝ) * w = 1 / 8)
    (k : ℤ) : ∃ n : ℕ, min (max ((k : ℝ) * w) 0) (1 / 8) = n * w ∧
      min (max ((k : ℝ) * w) 0) (1 / 8) ≤ 1 / 8 := by
  by_cases hk : (k : ℝ) * w ≤ 0
  · exact ⟨0, by simp [max_eq_right hk],
      min_le_right _ _⟩
  · rw [max_eq_left (lt_of_not_ge hk).le]
    by_cases hUpper : (1 / 8 : ℝ) ≤ (k : ℝ) * w
    · exact ⟨N, by rw [min_eq_right hUpper, hN], min_le_right _ _⟩
    · have hki : 0 ≤ k := by exact_mod_cast (pos_of_mul_pos_left (lt_of_not_ge hk) hw.le).le
      have hcast : (k.toNat : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hki
      exact ⟨k.toNat, by rw [min_eq_left (le_of_not_ge hUpper), hcast], min_le_right _ _⟩

/-- The exact folded partition includes both boundary centres when the
right boundary lies on the nonnegative fraction grid. -/
theorem folded_partition_of_mesh {w : ℝ} (hw : 0 < w) {N : ℕ} (hN : (N : ℝ) * w = 1 / 8)
    (e : ℝ) :
    (∑' z : {z : ℝ // ∃ n : ℕ, z = n * w ∧ z ≤ 1 / 8},
      ENNReal.ofReal (‖(folded w e z.val : ℂ)‖ ^ 2)) = 1 := by
  simp_rw [folded_sq]
  rw [ENNReal.tsum_comm, ← tent_partition (e / w)]
  apply tsum_congr
  intro k
  let centre : {z : ℝ // ∃ n : ℕ, z = n * w ∧ z ≤ 1 / 8} :=
    ⟨_, folded_centre_mem hw hN k⟩
  rw [tsum_eq_single centre (fun z hz => ?_)]
  · exact ite_eq_left rfl
  · have hne : min (max ((k : ℝ) * w) 0) (1 / 8) ≠ z.val :=
      fun h => hz (Subtype.ext h.symm)
    exact ite_eq_right hne

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} (B : QG.Canonical.BH.System w f J F)

/-- The installed fraction grid supplies the partition hypothesis of the
canonical clock analysis. -/
theorem folded_partition (j : ℕ) (e : ℝ) :
    (∑' z : FractionCentre B j, ENNReal.ofReal (‖(folded (B.clock.s.ζ j) e z.val : ℂ)‖ ^ 2)) = 1 := by
  obtain ⟨hw, N, hN⟩ := B.clock.scales.2.2 j
  exact folded_partition_of_mesh hw hN e

end QG.Scalar.Binding.NativeHats
