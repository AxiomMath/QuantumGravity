import QG.Canonical.CellRegion
import QG.Scalar.Scattering.SoftLimits.Packets.Profiles

/-! Smooth cutoffs and a common decreasing tolerance for the upper trial. -/

noncomputable section
open Set Filter
open scoped Topology

namespace QG.Canonical.CellRegion
open QG.Scalar.Scattering

private def trialAngle (t : ℝ) : ℝ := (Real.pi/2) * Real.smoothTransition t

private def trialFilter (j : ℕ) (t : ℝ) : ℝ :=
  Real.smoothTransition (4 * (j : ℝ) * t - 3) * Real.smoothTransition (3 - 4 * t / j)

private theorem trialFilter_support (j : ℕ) (hj : 3 ≤ j) :
    tsupport (trialFilter j) ⊆ Ioo ((2 * (j : ℝ))⁻¹) j := by
  have hj₀ : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hJ : 0 < 4 * (j : ℝ) := by positivity
  have hs : tsupport (trialFilter j) ⊆ Icc (3 / (4 * (j : ℝ))) (3 * (j : ℝ) / 4) := by
    apply closure_minimal _ isClosed_Icc
    intro t ht
    change trialFilter j t ≠ 0 at ht
    constructor
    · by_contra! h
      have h' := (lt_div_iff₀ hJ).mp h
      rw [trialFilter, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul] at ht
      exact ht rfl
    · by_contra! h
      have h' : 3 * (j : ℝ) < 4 * t := by linarith
      have hh : 3 - 4 * t / (j : ℝ) ≤ 0 := by
        linarith [(le_div_iff₀ hj₀).mpr h'.le]
      rw [trialFilter, Real.smoothTransition.zero_of_nonpos hh, mul_zero] at ht
      exact ht rfl
  intro t ht
  obtain ⟨hl, hu⟩ := hs ht
  have hleft : (2*(j : ℝ))⁻¹ < 3 / (4*(j : ℝ)) := by
    rw [inv_eq_one_div]
    exact (div_lt_div_iff₀ (by positivity) hJ).mpr (by linarith)
  exact ⟨hleft.trans_le hl, hu.trans_lt (by linarith)⟩

private theorem trialFilter_core (j : ℕ) (hj : 3 ≤ j) (t : ℝ)
    (ht : t ∈ Icc (j : ℝ)⁻¹ ((j : ℝ) / 2)) : trialFilter j t = 1 := by
  have hj₀ : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hl := (div_le_iff₀ hj₀).mp (show 1 / (j : ℝ) ≤ t by simpa only [one_div] using ht.1)
  have hu := (div_le_iff₀ hj₀).mpr (show 4 * t ≤ 2 * (j : ℝ) by linarith [ht.2])
  rw [trialFilter, Real.smoothTransition.one_of_one_le (by nlinarith),
    Real.smoothTransition.one_of_one_le (by linarith), one_mul]

private def trialTolerance (j : ℕ) : ℝ := (8 * (1 + (j : ℝ))^2)⁻¹

/-- One simultaneous choice of all cutoff profiles required by the exact
upper active region. The support is strictly inside the prescribed open
annulus, and the same tolerance works for every stage. -/
def trialProfiles : Profiles where
  step := QG.Scalar.Scattering.step
  stepSmooth := step_smooth
  stepRange t := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  stepIncreasing := step_mono
  stepLower := step_zero
  stepUpper := step_one
  turn := trialAngle
  turnSmooth m := contDiff_const.mul Real.smoothTransition.contDiff
  turnRange t := ⟨mul_nonneg (by positivity) (Real.smoothTransition.nonneg _),
    mul_le_of_le_one_right (by positivity) (Real.smoothTransition.le_one _)⟩
  turnIncreasing := fun _ _ h => mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone h) (by positivity)
  turnLower t h := by simp [trialAngle, Real.smoothTransition.zero_of_nonpos h]
  turnUpper t h := by simp [trialAngle, Real.smoothTransition.one_of_one_le h]
  lambda := trialFilter
  lambdaSmooth j m := by
    unfold trialFilter
    exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
      (Real.smoothTransition.contDiff.comp (by fun_prop))
  lambdaRange j t := ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
      (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul _)⟩
  lambdaSupport := trialFilter_support
  lambdaCore := trialFilter_core
  epsilon := trialTolerance
  epsilon_pos j := by unfold trialTolerance; positivity
  epsilon_decreasing := by
    intro i j h
    unfold trialTolerance
    apply inv_anti₀ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_left h 1) 2
  epsilon_limit := by
    have hcast : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    refine tendsto_inv_atTop_zero.comp ?_
    apply tendsto_atTop.2
    intro b
    filter_upwards [hcast.eventually (eventually_ge_atTop (max b 1))] with j hj
    change b ≤ 8 * (1 + (j : ℝ))^2
    have hj₁ : 1 ≤ (j : ℝ) := (le_max_right b 1).trans hj
    exact ((le_max_left b 1).trans hj).trans (by
      nlinarith [sq_nonneg (j : ℝ)])
  epsilon_small j hj := by
    have hj₀ : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
    rw [trialTolerance, zpow_neg, zpow_ofNat]
    rw [← div_eq_mul_inv]
    have hp : 0 < (j : ℝ)^2 := by positivity
    have hq : 0 < 8 * (1 + (j : ℝ))^2 := by positivity
    rw [inv_eq_one_div, div_lt_div_iff₀ hq hp]
    nlinarith

end QG.Canonical.CellRegion
