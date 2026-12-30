import QG.ScalarModel.WickField
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Smooth dyadic cutoffs and their weights on triples of momenta. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Boson
open ScalarModel

private def dyadicStep (t : ℝ) : ℝ := Real.smoothTransition (2 * (t - 5 / 4))

private def dyadicBump (t : ℝ) : ℝ := dyadicStep (2 * t) - dyadicStep t

private theorem step_zero {t : ℝ} (h : t ≤ 5 / 4) : dyadicStep t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem step_one {t : ℝ} (h : 7 / 4 ≤ t) : dyadicStep t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private theorem step_mono : Monotone dyadicStep := by
  intro a b hab
  exact Real.smoothTransition.monotone (by linarith)

private theorem smooth_step (n : ℕ) : ContDiff ℝ n dyadicStep := by
  unfold dyadicStep
  exact Real.smoothTransition.contDiff.comp (by fun_prop)

private theorem bump_support : tsupport dyadicBump ⊆ Set.Ioo (1 / 2 : ℝ) 2 := by
  have hs : Function.support dyadicBump ⊆ Set.Icc (5 / 8 : ℝ) (7 / 4) := by
    intro t ht
    rw [Function.mem_support] at ht
    refine ⟨le_of_not_gt fun h => ht ?_, le_of_not_gt fun h => ht ?_⟩
    · rw [dyadicBump, step_zero (by linarith : 2 * t ≤ 5 / 4),
        step_zero (by linarith : t ≤ 5 / 4), sub_zero]
    · rw [dyadicBump, step_one (by linarith : 7 / 4 ≤ 2 * t), step_one h.le, sub_self]
  intro t ht
  have h := closure_minimal hs isClosed_Icc ht
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

private theorem bump_partition (t : ℝ) (ht : 0 < t) :
    HasSum (fun j : ℤ => dyadicBump (2 ^ j * t)) 1 := by
  obtain ⟨a, ha⟩ := exists_pow_lt_of_lt_one (div_pos (by norm_num : (0 : ℝ) < 5 / 4) ht)
    (show (2 : ℝ)⁻¹ < 1 by norm_num)
  obtain ⟨b, hb⟩ := pow_unbounded_of_one_lt ((7 / 4) / t) (show (1 : ℝ) < 2 by norm_num)
  let R := max a b
  have hlo : (2 : ℝ) ^ (-(R : ℤ)) * t ≤ 5 / 4 := by
    have haR : (a : ℤ) ≤ (R : ℤ) := by exact_mod_cast (show a ≤ R from le_max_left a b)
    have hpow : (2 : ℝ) ^ (-(R : ℤ)) ≤ 2 ^ (-(a : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (neg_le_neg haR)
    apply (mul_le_mul_of_nonneg_right hpow ht.le).trans
    simpa only [zpow_neg, zpow_natCast, ← inv_pow] using (lt_div_iff₀ ht).mp ha |>.le
  have hhi : 7 / 4 ≤ (2 : ℝ) ^ (R : ℤ) * t := by
    rw [zpow_natCast]
    exact ((div_lt_iff₀ ht).mp hb).le.trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (le_max_right a b)) ht.le)
  have hdiff (j : ℤ) : dyadicBump (2 ^ j * t) =
      dyadicStep (2 ^ (j + 1) * t) - dyadicStep (2 ^ j * t) := by
    rw [dyadicBump, show 2 * (2 ^ j * t) = (2 : ℝ) ^ (j + 1) * t by
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
      ring]
  have hsum := congrArg Neg.neg (Finset.sum_Ico_int_sub R (fun j => dyadicStep (2 ^ j * t)))
  simp only [← Finset.sum_neg_distrib, neg_sub, step_one hhi, step_zero hlo, sub_zero] at hsum
  rw [← hsum]
  simp_rw [← hdiff]
  apply hasSum_sum_of_ne_finset_zero
  intro j hj
  rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hj
  rw [hdiff]
  rcases hj with hj | hj
  · have hsmall (i : ℤ) (hi : i ≤ -(R : ℤ)) : dyadicStep (2 ^ i * t) = 0 :=
      step_zero ((mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hi) ht.le).trans hlo)
    rw [hsmall (j + 1) (by omega), hsmall j (by omega), sub_self]
  · have hlarge (i : ℤ) (hi : (R : ℤ) ≤ i) : dyadicStep (2 ^ i * t) = 1 :=
      step_one (hhi.trans (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hi) ht.le))
    rw [hlarge (j + 1) (by omega), hlarge j hj, sub_self]

/-- A smooth partition of the positive radius into dyadic scales starting at `n` in the cutoff. -/
def dyadicCut (n : ℕ) : ShearCut where
  first := n
  rho := dyadicBump
  mu := dyadicStep
  smooth m := ⟨(smooth_step m).comp (by fun_prop) |>.sub (smooth_step m), smooth_step m⟩
  support := bump_support
  positive t := by
    change 0 ≤ dyadicStep (2 * t) - dyadicStep t
    by_cases ht : 0 ≤ t
    · exact sub_nonneg.mpr (step_mono (by linarith))
    · rw [step_zero (by linarith : 2 * t ≤ 5 / 4), step_zero (by linarith : t ≤ 5 / 4), sub_self]
  partition := bump_partition
  step := ⟨step_mono, fun _ h => step_zero (by linarith), fun _ h => step_one (by linarith)⟩

private def radius (k : Fin 3 → Space3) : ℝ := Real.sqrt (∑ i, ‖k i‖ ^ 2)

private def scale (cut : ShearCut) (j : ℕ) : ℝ := (2 : ℝ) ^ (j + cut.first)

private def radialTerm (cut : ShearCut) (t : ℝ) (j : ℕ) : ℝ := cut.rho (scale cut j * t)

private def weightTerm (cut : ShearCut) (k : Fin 3 → Space3) (j : ℕ) : ℝ :=
  radialTerm cut (radius k) j *
    ∏ i, cut.mu (scale cut j * Real.sqrt (Real.log (2 + scale cut j)) * ‖k i‖)

private theorem weight_eq (cut : ShearCut) (k : Fin 3 → Space3) :
    cut.weight k = ∑' j, weightTerm cut k j := rfl

private theorem rho_mem (cut : ShearCut) {t : ℝ} (h : cut.rho t ≠ 0) :
    t ∈ Set.Ioo (1 / 2 : ℝ) 2 :=
  cut.support (subset_tsupport cut.rho (Function.mem_support.mpr h))

private theorem rho_zero (cut : ShearCut) : cut.rho 0 = 0 := by
  by_contra h
  have := (rho_mem cut h).1
  norm_num at this

private theorem mu_bounds (cut : ShearCut) (t : ℝ) : 0 ≤ cut.mu t ∧ cut.mu t ≤ 1 := by
  have h₀ := cut.step.2.1 (min t 1) (min_le_right _ _)
  have h₁ := cut.step.2.2 (max t 2) (le_max_right _ _)
  exact ⟨h₀ ▸ cut.step.1 (min_le_left t 1), h₁ ▸ cut.step.1 (le_max_left t 2)⟩

private theorem weightTerm_bounds (cut : ShearCut) (k : Fin 3 → Space3) (j : ℕ) :
    0 ≤ weightTerm cut k j ∧ weightTerm cut k j ≤ radialTerm cut (radius k) j := by
  have hn := cut.positive (scale cut j * radius k)
  exact ⟨mul_nonneg hn (Finset.prod_nonneg fun i _ => (mu_bounds cut _).1),
    mul_le_of_le_one_right hn (Finset.prod_le_one₀ (fun i _ => (mu_bounds cut _).1)
      (fun i _ => (mu_bounds cut _).2))⟩

private def scaleIndex (cut : ShearCut) (j : ℕ) : ℤ := ((j + cut.first : ℕ) : ℤ)

private theorem scaleIndex_injective (cut : ShearCut) : Function.Injective (scaleIndex cut) := by
  intro a b hab
  exact Nat.add_right_cancel (Int.ofNat.inj hab)

private theorem summable_radialTerm (cut : ShearCut) {t : ℝ} (ht : 0 < t) :
    Summable (radialTerm cut t) := by
  have heq : ((fun j : ℤ => cut.rho (2 ^ j * t)) ∘ scaleIndex cut) = radialTerm cut t := by
    funext j
    simp only [radialTerm, scale, Function.comp_apply, scaleIndex, zpow_natCast]
  rw [← heq]
  exact (cut.partition t ht).summable.comp_injective (scaleIndex_injective cut)

theorem measurable_weight (cut : ShearCut) : Measurable cut.weight := by
  simp only [funext (weight_eq cut)]
  refine Measurable.tsum fun j => Continuous.measurable ?_
  have hρ := (cut.smooth 0).1.continuous
  have hμ := (cut.smooth 0).2.continuous
  have hr : Continuous radius := by
    unfold radius
    exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ => ((continuous_apply i).norm).pow 2)
  unfold weightTerm radialTerm
  refine (hρ.comp (continuous_const.mul hr)).mul (continuous_finsetProd _ fun i _ => ?_)
  exact hμ.comp (continuous_const.mul (continuous_apply i).norm)

theorem weight_bounds (cut : ShearCut) (k : Fin 3 → Space3) : 0 ≤ cut.weight k ∧ cut.weight k ≤ 1 := by
  rw [weight_eq]
  refine ⟨tsum_nonneg fun j => (weightTerm_bounds cut k j).1, ?_⟩
  rcases (Real.sqrt_nonneg (∑ i, ‖k i‖ ^ 2)).eq_or_lt with hz | hpos
  · have hw (j : ℕ) : weightTerm cut k j = 0 := by
      simp only [weightTerm, radialTerm, show radius k = 0 from hz.symm, mul_zero, rho_zero, zero_mul]
    simp only [hw, tsum_zero, zero_le_one]
  · have hs := summable_radialTerm cut hpos
    have hw := hs.of_nonneg_of_le (fun j => (weightTerm_bounds cut k j).1)
      (fun j => (weightTerm_bounds cut k j).2)
    refine (hw.tsum_le_tsum (fun j => (weightTerm_bounds cut k j).2) hs).trans ?_
    have hpart := cut.partition (radius k) hpos
    rw [← hpart.tsum_eq]
    refine Summable.tsum_le_tsum_of_inj (scaleIndex cut) (scaleIndex_injective cut)
      (fun j _ => cut.positive _) ?_ hs hpart.summable
    intro j
    simp only [radialTerm, scale, scaleIndex, zpow_natCast, le_refl]

theorem weight_small (cut : ShearCut) (k : Fin 3 → Space3) (h : cut.weight k ≠ 0) :
    (2 : ℝ) ^ cut.first * Real.sqrt (∑ i, ‖k i‖ ^ 2) < 2 ∧ ∀ i, k i ≠ 0 := by
  have he : ∃ j, weightTerm cut k j ≠ 0 := by
    by_contra! hz
    exact h (by simp only [weight_eq, hz, tsum_zero])
  obtain ⟨j, hj⟩ := he
  have hr : cut.rho (scale cut j * radius k) ≠ 0 := by
    intro hz
    exact hj (by simp only [weightTerm, radialTerm, hz, zero_mul])
  refine ⟨lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)) (rho_mem cut hr).2, ?_⟩
  · exact pow_le_pow_right₀ (by norm_num) (Nat.le_add_left cut.first j)
  · intro i hi
    have hprod : ∏ l, cut.mu (scale cut j * Real.sqrt (Real.log (2 + scale cut j)) * ‖k l‖) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp only [hi, norm_zero, mul_zero,
        cut.step.2.1 0 zero_le_one])
    exact hj (by simp only [weightTerm, hprod, mul_zero])

private theorem sqrt_log_scale (cut : ShearCut) (j : ℕ) (hn : 300 ≤ cut.first) :
    12 ≤ Real.sqrt (Real.log (2 + scale cut j)) := by
  have hlog₂ : (1 / 2 : ℝ) ≤ Real.log 2 := (by norm_num : (1 / 2 : ℝ) ≤ 0.6931471803).trans
    Real.log_two_gt_d9.le
  have hlog : (↑(j + cut.first) : ℝ) * Real.log 2 ≤ Real.log (2 + scale cut j) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by unfold scale; linarith)
  have he : (300 : ℝ) ≤ (↑(j + cut.first) : ℝ) := by exact_mod_cast (show 300 ≤ j + cut.first by omega)
  have h := mul_le_mul_of_nonneg_left hlog₂ (show 0 ≤ (↑(j + cut.first) : ℝ) by positivity)
  have hnonneg : 0 ≤ Real.log (2 + scale cut j) := by linarith
  apply (Real.le_sqrt (by norm_num) hnonneg).2
  norm_num
  linarith

private theorem radial_sum_plateau (cut : ShearCut) {t : ℝ} (ht : 0 < t)
    (hl : (2 : ℝ) ^ cut.first * t ≤ 1) : ∑' j, radialTerm cut t j = 1 := by
  rw [← (cut.partition t ht).tsum_eq]
  have h := (scaleIndex_injective cut).tsum_eq
    (f := fun j : ℤ => cut.rho (2 ^ j * t)) (show Function.support _ ⊆ Set.range (scaleIndex cut) from by
      intro j hj
      have hlow := (rho_mem cut (Function.mem_support.mp hj)).1
      have hfirst : (cut.first : ℤ) ≤ j := by
        by_contra! hjlt
        have hpow : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ ((cut.first : ℤ) - 1) :=
          zpow_le_zpow_right₀ (by norm_num) (Int.le_sub_one_of_lt hjlt)
        have hmul := mul_le_mul_of_nonneg_right hpow ht.le
        rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_one, div_mul_eq_mul_div] at hmul
        linarith
      refine ⟨(j - (cut.first : ℤ)).toNat, ?_⟩
      simp only [scaleIndex, Int.natCast_add, Int.toNat_of_nonneg (sub_nonneg.mpr hfirst)]
      omega)
  simpa only [radialTerm, scale, scaleIndex, zpow_natCast] using h

theorem weight_plateau (cut : ShearCut) (k : Fin 3 → Space3) (hn : 300 ≤ cut.first)
    (h : 0 < Real.sqrt (∑ i, ‖k i‖ ^ 2)) (hl : (2 : ℝ) ^ cut.first * Real.sqrt (∑ i, ‖k i‖ ^ 2) ≤ 1)
    (hc : ∀ i, Real.sqrt (∑ j, ‖k j‖ ^ 2) ≤ 3 * ‖k i‖) : cut.weight k = 1 := by
  rw [weight_eq, ← radial_sum_plateau cut h hl]
  congr 1
  funext j
  change weightTerm cut k j = radialTerm cut (radius k) j
  by_cases hj : radialTerm cut (radius k) j = 0
  · simp only [weightTerm, hj, zero_mul]
  · have hlow := (rho_mem cut hj).1
    have hr : 0 ≤ scale cut j := by unfold scale; positivity
    have hμ (i : Fin 3) : cut.mu (scale cut j * Real.sqrt (Real.log (2 + scale cut j)) * ‖k i‖) = 1 := by
      apply cut.step.2.2
      calc
        2 = 4 * (1 / 2 : ℝ) := by norm_num
        _ ≤ 4 * (scale cut j * radius k) := mul_le_mul_of_nonneg_left hlow.le (by norm_num)
        _ ≤ 4 * (scale cut j * (3 * ‖k i‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hc i) hr) (by norm_num)
        _ = (scale cut j * 12) * ‖k i‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sqrt_log_scale cut j hn) hr)
          (norm_nonneg _)
    simp only [weightTerm, hμ, Finset.prod_const_one, mul_one]

end QG.Boson
