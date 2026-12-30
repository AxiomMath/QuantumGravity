import QG.Scalar.Dynamics.Einstein.Fluctuations.FittedCentre
import QG.Scalar.Dynamics.Einstein.MarkedWords.CutKick
import QG.Scalar.Fields.Operators.MarkedPrefixPower
import QG.Canonical.CarrierLabels
import QG.Scalar.Geometry.Dirichlet.Agreement

/-! Fitted moment budgets persist across the selected kick at any mark. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson
open scoped Topology
open private kick_toAmp from QG.Scalar.Dynamics.Einstein.MarkedWords.CutKick
open private toAmp_add from QG.Scalar.Fields.Operators.Restart
open private prefixAt_eq from QG.Scalar.Geometry.Spacetime.Restart
open private marked_goodFamily_budgets from QG.Scalar.Fields.Operators.MarkedPrefixPower
open private weightAmp_budget labelWeight_ge_one labelWeight_nonneg
  from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

set_option autoImplicit false

private theorem fitted_label_budget (c : Constants) (m : ℕ) (z : Label) :
    normAmp (toAmp c (energyData c z)) + xNorm m (energyData c z) ≤
      (1 + Real.sqrt c.hbar) * normAmp (weightAmp (labelWeight (m + 1)) (amplitude c.hbar z)) := by
  have ha := amplitude_valid c.quantum z
  have hw := weighted_amplitude_valid (m + 1) c.quantum z
  have hA := (weightAmp_budget (w := fun _ => 1) ha measurable_const hw zero_le_one
    (fun k => by simpa [abs_of_nonneg (labelWeight_nonneg (m + 1) k)] using
      labelWeight_ge_one (m + 1) k)).2
  have hA' : normAmp (amplitude c.hbar z) ≤
      normAmp (weightAmp (labelWeight (m + 1)) (amplitude c.hbar z)) := by
    have hOne : weightAmp (fun _ => 1) (amplitude c.hbar z) = amplitude c.hbar z := by
      funext k
      simp [weightAmp]
    simpa only [hOne, one_mul] using hA
  let w (k : Space3) := bracket k ^ m * Real.sqrt (c.hbar * ‖k‖)
  have hm : Measurable w := (show Continuous w by unfold w bracket; fun_prop).measurable
  have hX := (weightAmp_budget ha hm hw (Real.sqrt_nonneg c.hbar) fun k => by
    rw [abs_of_nonneg (show 0 ≤ w k by unfold w bracket; positivity),
      abs_of_nonneg (labelWeight_nonneg (m + 1) k)]
    exact Canonical.CarrierLabels.phaseBound c m k).2
  have he : xWeight m (energyData c z) = weightAmp w (amplitude c.hbar z) := by
    funext k
    simp only [xWeight, energyData, toEnergy, weightedAmp, smul_smul, weightAmp, w,
      Complex.coe_smul]
  rw [kick_toAmp, xNorm, he, add_mul, one_mul]
  exact add_le_add hA' hX

/-- Adding the selected impulse preserves every fitted moment budget.
A mark only shortens a wait, and the default past the last wait adds zero. -/
theorem FittedCentre.kick {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {U : Set History} {L : ℕ → ℝ} {d h : ℕ → History} {y : ℕ → Amp}
    (hy : FittedCentre c L y) (hU : Canonical.GoodFamily e U) (hL : Tendsto L atTop atTop)
    (hd : ∀ n, d n ∈ U) (hm : ∀ n, Mark (d n) (h n)) (i : ℕ) :
    FittedCentre c L (fun n => y n + energyData c ((h n)[i]?.getD (0,0)).1) := by
  let z (n : ℕ) := ((h n)[i]?.getD (0,0)).1
  have hSmooth (n : ℕ) := Canonical.CarrierLabels.smoothLabels c (z n)
  have hAmp (n : ℕ) := Fields.energy_toAmp c (z n)
  refine ⟨fun n m => Geometry.x_add (hy.smooth n m) (hSmooth n m), fun n => ?_, fun m => ?_⟩
  · rw [toAmp_add]
    exact amplitude_add (hy.valid n) (hAmp n)
  obtain ⟨M, hBudget⟩ := marked_goodFamily_budgets e hU
  let R := max 0 (M (m + 1))
  have hR : 0 ≤ R := le_max_left _ _
  have hz (n : ℕ) :
      normAmp (weightAmp (labelWeight (m + 1)) (amplitude c.hbar (z n))) ≤ R := by
    by_cases hi : i < (h n).length
    · let p : Label × ℝ := (h n)[i]'hi
      have hp : p ∈ h n := List.getElem_mem hi
      have he : z n = p.1 := by simp [z, p, hi]
      rw [he]
      rcases hm n with hEmpty | ⟨j, hj, s, _, hMark⟩
      · simp [hEmpty] at hi
      rw [hMark, prefixAt_eq (d n) hj s] at hp
      rcases List.mem_append.mp hp with hTake | hLast
      · exact (hBudget _ (hd n) _ (List.mem_of_mem_take hTake) _).trans (le_max_right _ _)
      · have hLabel := congrArg Prod.fst (List.mem_singleton.mp hLast)
        rw [hLabel]
        exact (hBudget _ (hd n) _ (List.getElem_mem hj) _).trans (le_max_right _ _)
    · have hZero : weightAmp (labelWeight (m + 1)) (0 : Amp) = 0 := by
        funext k
        simp [weightAmp]
      simpa only [z, List.getElem?_eq_none (le_of_not_gt hi), Option.getD_none,
        amplitude_zero_label, hZero, normAmp_zero] using hR
  let K := (1 + Real.sqrt c.hbar) * R
  have hK : 0 ≤ K := by
    exact mul_nonneg (by positivity) hR
  have hKick (n : ℕ) : normAmp (toAmp c (energyData c (z n))) + xNorm m (energyData c (z n)) ≤ K :=
    (fitted_label_budget c m (z n)).trans (mul_le_mul_of_nonneg_left (hz n) (by positivity))
  intro ε hε
  have hHalf : 0 < ε / 2 := half_pos hε
  filter_upwards [hL.eventually_ge_atTop (1 : ℝ), hy.size m (ε / 2) hHalf,
    ((tendsto_rpow_atTop hHalf).comp hL).eventually_ge_atTop (1 + K)] with n hn hSize hLarge
  let F := normAmp (toAmp c (y n)) + xNorm m (y n)
  let G := normAmp (toAmp c (y n + energyData c (z n))) + xNorm m (y n + energyData c (z n))
  change |G| ≤ L n ^ (0 + ε)
  have hA : normAmp (toAmp c (y n + energyData c (z n))) ≤
      normAmp (toAmp c (y n)) + normAmp (toAmp c (energyData c (z n))) := by
    have hf := hy.valid n
    have hg := hAmp n
    rw [toAmp_add, ← ampLp_norm (amplitude_add hf hg), ampLp_add hf hg,
      ← ampLp_norm hf, ← ampLp_norm hg]
    exact norm_add_le _ _
  have hG : G ≤ F + K := by
    have hX := Geometry.xNorm_add_le (hy.smooth n m) (hSmooth n m)
    dsimp only [G, F]
    linarith [hKick n]
  have hG₀ : 0 ≤ G := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hPow : 1 ≤ L n ^ (ε / 2) := Real.one_le_rpow hn hHalf.le
  rw [zero_add] at hSize
  rw [abs_of_nonneg hG₀, zero_add]
  calc
    G ≤ F + K := hG
    _ ≤ L n ^ (ε / 2) + K := add_le_add ((le_abs_self _).trans hSize) le_rfl
    _ ≤ (1 + K) * L n ^ (ε / 2) := by
      nlinarith only [mul_nonneg hK (sub_nonneg.mpr hPow)]
    _ ≤ L n ^ (ε / 2) * L n ^ (ε / 2) :=
      mul_le_mul_of_nonneg_right hLarge (zero_le_one.trans hPow)
    _ = L n ^ ε := by rw [← Real.rpow_add (zero_lt_one.trans_le hn), add_halves]

end QG.Scalar.Dynamics.Einstein
