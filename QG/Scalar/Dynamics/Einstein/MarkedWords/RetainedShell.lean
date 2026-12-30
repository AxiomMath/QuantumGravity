import QG.Scalar.Dynamics.Einstein.MarkedWords.PropagatedCaps
import QG.Scalar.Fields.Probes.Moments.ResponseRetainedReturnSum

/-! The retained row tests imply the propagation-shell bounds at their original price. -/

noncomputable section

namespace QG.Scalar.Fields

open Set ScalarModel ScalarModel.BH Boson
open private centralBand filling from QG.Scalar.Fields.Probes.Moments.ResponsePhysicalShells
open private retained_row_energy_le from QG.Scalar.Fields.Probes.Moments.ResponseRetainedReturnSum
open private freeTotal_eq_mass_mul mass_pos from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph
open private r_one_le from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingShiftGraph

set_option autoImplicit false

/-- Each old or carrying retained row has one propagation-shell bound at
its original dyadic price, uniformly above the same starting threshold. -/
theorem response_retained_test_shell {c : Constants} {C : ℝ} (hC : 1 ≤ C) :
    ∃ D ≥ (1 : ℝ), ∀ {R₀ : ℝ}, Real.exp 1 ≤ R₀ →
      ∀ (patch : SpinShellObservable (ResponseRetainedRow → Prop)) (i : ResponseRetainedRow)
        {n : ℕ} (k : Shell n) (σ : Spins n),
        responseRetainedTest c C R₀ patch i k σ → ResponsePropagationShell c D (r i.2.1) k := by
  let D : ℝ := 2 + (16*C + 1)*C
  have hCpos := zero_lt_one.trans_le hC
  have hCD : C ≤ D := by dsimp only [D]; nlinarith only [sq_nonneg C]
  have hD := hC.trans hCD
  refine ⟨D, hD, ?_⟩
  intro R₀ hR₀ patch i n k σ hTest
  let a := r i.2.1
  let d : ℝ := 2 ^ i.2.2
  let e := max d 1
  have hd₀ : 0 ≤ d := by dsimp [d]; positivity
  have ha : 1 ≤ a := r_one_le _
  have ha₀ := zero_le_one.trans ha
  have he : 1 ≤ e := le_max_right _ _
  have hde : d ≤ e := le_max_left _ _
  have her (s : ℝ) (hs : 0 ≤ s) : d ^ s ≤ e ^ s := Real.rpow_le_rpow hd₀ hde hs
  have widen (s : ℝ) (hs : 0 ≤ s) : C * d ^ s ≤ D * e ^ s :=
    mul_le_mul hCD (her s hs) (Real.rpow_nonneg hd₀ _) (zero_le_one.trans hD)
  have hPrice (h : d ^ (3/5 : ℝ) ≤ C*a) : e ^ (3/5 : ℝ) ≤ D*a := by
    change (max d 1) ^ (3/5 : ℝ) ≤ D*a
    by_cases hd : d ≤ 1
    · rw [max_eq_right hd, Real.one_rpow]
      exact ha.trans (le_mul_of_one_le_left ha₀ hD)
    · rw [max_eq_left (le_of_not_ge hd)]
      exact h.trans (mul_le_mul_of_nonneg_right hCD ha₀)
  have hBand {I : Set ℝ} (h : filling C d (responseBandSums c I k)) :
      (responseBandSums c I k).1 ≤ D*e ^ (79/100 : ℝ) ∧
        (responseBandSums c I k).2 ≤ D*e ^ (17/20 : ℝ) :=
    ⟨h.1.trans (widen _ (by norm_num)), h.2.trans (widen _ (by norm_num))⟩
  have hCeiling := retained_row_energy_le C R₀ patch i k σ hTest
  unfold responseRetainedTest at hTest
  dsimp only at hTest
  by_cases hi : i.1 = 2
  · rw [ite_eq_left hi] at hTest
    obtain ⟨haThreshold, _, hRawPrice, hRel, _, _, _, hFill⟩ := hTest
    have hLog : 1 ≤ Real.log a := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (hR₀.trans haThreshold)
    have hDiv : a / Real.sqrt (Real.log a) ≤ a := div_le_self ha₀ (Real.one_le_sqrt.mpr hLog)
    have hScalar : a ^ (56/100 : ℝ) ≤ a := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le ha
        (by norm_num : (56/100 : ℝ) ≤ 1)
    have hSize : a ≤ C*e := by
      refine hRel.trans (mul_le_mul_of_nonneg_left ((her _ (by norm_num)).trans ?_) hCpos.le)
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le he
        (by norm_num : (2/3 : ℝ) ≤ 1)
    have hRow : 2*d + 16*(C*(a / Real.sqrt (Real.log a))) + a ^ (56/100 : ℝ) ≤ D*e := calc
      _ ≤ 2*e + 16*(C*a) + a := add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left hde (by norm_num))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDiv hCpos.le) (by norm_num))) hScalar
      _ = 2*e + (16*C + 1)*a := by ring
      _ ≤ 2*e + (16*C + 1)*(C*e) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hSize (by positivity : 0 ≤ 16*C + 1))
      _ = D*e := by dsimp only [D]; ring
    have hMass : 0 < c.mass := mass_pos
    simp only [freeTotal_eq_mass_mul, responseRetainedRowCeiling, hi, ite_true] at hCeiling
    have hEnergy : Body.energy c k ≤ D*e := (mul_le_mul_iff_right₀ hMass).mp
      (hCeiling.trans (max_le (by positivity) (mul_le_mul_of_nonneg_left hRow hMass.le)))
    exact ⟨e, he, hPrice hRawPrice, hEnergy, Or.inl ⟨centralBand C d, hBand hFill⟩⟩
  · rw [ite_eq_right hi] at hTest
    obtain ⟨_, hRaw, _, hOrd, _, hType⟩ := hTest
    have hdA : d ≤ C * a ^ (5/3 : ℝ) := by
      simpa only [mul_comm] using (div_le_iff₀ hCpos).mp hRaw
    have hRawPrice : d ^ (3/5 : ℝ) ≤ C*a := by
      have h := Real.rpow_le_rpow hd₀ hdA (by norm_num : (0 : ℝ) ≤ 3/5)
      rw [Real.mul_rpow hCpos.le (Real.rpow_nonneg ha₀ _), ← Real.rpow_mul ha₀,
        show (5/3 : ℝ)*(3/5) = 1 by norm_num, Real.rpow_one] at h
      have hCp : C ^ (3/5 : ℝ) ≤ C := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hC
          (by norm_num : (3/5 : ℝ) ≤ 1)
      exact h.trans (mul_le_mul_of_nonneg_right hCp ha₀)
    refine ⟨e, he, hPrice hRawPrice,
      hOrd.2.trans (mul_le_mul hCD hde hd₀ (zero_le_one.trans hD)), ?_⟩
    rcases hType with hFill | ⟨hHard, _⟩
    · exact Or.inl ⟨centralBand C d, hBand hFill⟩
    · obtain ⟨I, hCard, _, hRest⟩ := hHard
      exact Or.inr ⟨I, by rcases hCard with h | h <;> omega, hRest.trans (widen _ (by norm_num))⟩

end QG.Scalar.Fields
