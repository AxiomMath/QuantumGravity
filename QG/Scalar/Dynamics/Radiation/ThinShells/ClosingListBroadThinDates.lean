import QG.ScalarModel.Amplitudes
import QG.Boson.LabelBounds
import QG.Boson.Vacuum

/-! Extending valid label data to all indices of the clamped path. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson

set_option autoImplicit false

theorem broad_thin_dates {c : Constants} {z : ℕ → ℝ → Amp}
    (h : ∀ᶠ n in atTop, ∀ s, Amplitude (toAmp c (z n s)) ∧
      ∀ m, Amplitude (weightAmp (labelWeight m) (toAmp c (z n s)))) :
    ∃ w : ℕ → ℝ → Amp, w =ᶠ[atTop] z ∧ ∀ n s, Amplitude (toAmp c (w n s)) ∧
      ∀ m, Amplitude (weightAmp (labelWeight m) (toAmp c (w n s))) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  let w (n : ℕ) (s : ℝ) := if N ≤ n then z n s else 0
  refine ⟨w, eventually_atTop.mpr ⟨N, fun n hn => by simp only [w, ite_eq_left hn]⟩, ?_⟩
  intro n s
  by_cases hn : N ≤ n
  · simpa only [w, ite_eq_left hn] using hN n hn s
  · have hZero : toAmp c (0 : Amp) = 0 := by
      funext k
      simp only [toAmp, weightedAmp, Pi.zero_apply, smul_zero]
    simp only [w, ite_eq_right hn, hZero]
    refine ⟨zero_amplitude, fun m => ?_⟩
    have hWeightZero : weightAmp (labelWeight m) (0 : Amp) = 0 := by
      funext k
      simp only [weightAmp, Pi.zero_apply, smul_zero]
    rw [hWeightZero]
    exact zero_amplitude

end QG.Scalar.Dynamics.Radiation
