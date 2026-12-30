import QG.Scalar.Dynamics.Einstein.Rotations.MiddleInput
import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadLabels
import QG.Scalar.Dynamics.Radiation.Profiles.BroadLowGraph
import QG.Scalar.Laboratory.Newton.Flow.NewtonInverseFrequency

/-! The weighted middle input supplies the broad centre and its infrared bound. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields QG.Geometry Radiation
open QG.Scalar.Laboratory (newton_energy_label)
open private amplitude_congr normAmp_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity
open private normAmp_le_of_component_le from QG.Scalar.Fields.Operators.Frequency
open private labelWeight_nonneg labelWeight_ge_one weightAmp_budget
  from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private inv_sqrt_le_labelWeight from QG.Scalar.Laboratory.Newton.Flow.NewtonInverseFrequency

set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- Along a vanishing opening strength, the reconstructed centre satisfies
the broad-label and inverse half-weight requirements on the same scale. -/
theorem MiddleInput.labels {c : Constants} {L b : ℕ → ℝ} {x : ℕ → Amp}
    (hx : MiddleInput b x) (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0)) :
    BroadLabels c L (fun n => toEnergy c (x n)) ∧
      (∀ᶠ n in atTop, BroadInfrared (L n) (toAmp c (toEnergy c (x n)))) ∧
      ∃ A ≥ (0 : ℝ), ∀ᶠ n in atTop, xNorm 1 (toEnergy c (x n)) ≤ A * b n := by
  let y (n : ℕ) := toEnergy c (x n)
  have hEnergy (n m : ℕ) := newton_energy_label c m (hx.valid n) (hx.weighted n (m + 1))
  have hRound (n : ℕ) := toAmp_toEnergy c (x n)
  have hSmooth (n : ℕ) : SmoothEnergy (y n) ∧ Amplitude (toAmp c (y n)) :=
    ⟨fun m => (hEnergy n m).1, (amplitude_congr (hRound n)).mpr (hx.valid n)⟩
  have hScaled (m : ℕ) : ∃ A ≥ (0 : ℝ), ∀ᶠ n in atTop, xNorm m (y n) ≤ A * b n := by
    obtain ⟨D, hD, hSize⟩ := hx.size (m + 1)
    refine ⟨Real.sqrt c.hbar * D, mul_nonneg (Real.sqrt_nonneg _) hD, ?_⟩
    filter_upwards [hSize] with n hn
    exact (hEnergy n m).2.trans ((mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg _)).trans_eq
      (mul_assoc _ _ _).symm)
  choose A hA hPrice using hScaled
  have hSmall (m : ℕ) : Tendsto (fun n => xNorm m (y n)) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun n => Real.sqrt_nonneg _) (hPrice m)
      (by simpa only [mul_zero] using hb.const_mul (A m))
  choose M hM using fun m => (hSmall m).bddAbove_range
  have hMom (n m : ℕ) : xNorm m (y n) ≤ M m := hM m (Set.mem_range_self n)
  have hBare (n : ℕ) : normAmp (x n) ≤ normAmp (weightAmp (labelWeight 0) (x n)) := by
    apply normAmp_le_of_component_le (hx.valid n) (hx.weighted n 0)
    intro k i
    simp only [weightAmp, Pi.smul_apply, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (labelWeight_nonneg 0 k)]
    exact le_mul_of_one_le_left (norm_nonneg _) (labelWeight_ge_one 0 k)
  have hInfrared (n : ℕ) :
      Amplitude (weightAmp (fun k => ‖k‖ ^ (-(1 / 2) : ℝ)) (toAmp c (y n))) ∧
      normAmp (weightAmp (fun k => ‖k‖ ^ (-(1 / 2) : ℝ)) (toAmp c (y n))) ≤
        normAmp (weightAmp (labelWeight 0) (x n)) := by
    let w (k : Space3) := ‖k‖ ^ (-(1 / 2) : ℝ)
    have hm : Measurable w := by unfold w; fun_prop
    have hDom (k : Space3) : |w k| ≤ (1 : ℝ) * |labelWeight 0 k| := by
      rw [one_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        abs_of_nonneg (labelWeight_nonneg 0 k)]
      simpa only [w, Real.sqrt_eq_rpow, Real.rpow_neg (norm_nonneg k)] using
        inv_sqrt_le_labelWeight k
    obtain ⟨hw, hBound⟩ := weightAmp_budget (hx.valid n) hm (hx.weighted n 0) zero_le_one hDom
    have hEq : weightAmp w (toAmp c (y n)) =ᵐ[volume] weightAmp w (x n) :=
      (hRound n).mono fun k hk => by simp only [weightAmp, y, hk]
    exact ⟨(amplitude_congr hEq).mpr hw,
      (normAmp_congr hEq).trans_le (by simpa only [one_mul] using hBound)⟩
  obtain ⟨D, hD, hSize⟩ := hx.size 0
  have hBound : ∀ᶠ n in atTop, normAmp (weightAmp (labelWeight 0) (x n)) ≤ D := by
    filter_upwards [hSize, hb.eventually_le_const zero_lt_one] with n hn hb₁
    exact hn.trans (mul_le_of_le_one_right hD hb₁)
  refine ⟨⟨Eventually.of_forall hSmooth,
    ⟨M, fun m => (Real.sqrt_nonneg _).trans (hMom 0 m), Eventually.of_forall hMom⟩,
    hSmall 1, ?_⟩, ?_, ⟨A 1, hA 1, hPrice 1⟩⟩
  · filter_upwards [hBound, ((tendsto_rpow_atTop
      (by norm_num : (0 : ℝ) < 1 / 20000)).comp hL).eventually_ge_atTop D] with n hn hPower
    exact (normAmp_congr (hRound n)).trans_le ((hBare n).trans (hn.trans hPower))
  · filter_upwards [hBound, ((tendsto_rpow_atTop
      (by norm_num : (0 : ℝ) < 1 / 2)).comp hL).eventually_ge_atTop D] with n hn hPower
    exact ⟨(hInfrared n).1, (hInfrared n).2.trans (hn.trans hPower)⟩

end QG.Scalar.Dynamics.Einstein
