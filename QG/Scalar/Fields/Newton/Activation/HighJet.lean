import QG.Scalar.Fields.Newton.Readings.HighExpansion
import QG.Scalar.Fields.Newton.Spin.HighVariation
import QG.Scalar.Fields.Newton.Readings.HighSecond

/-! The signed rows have the physical variations of both coefficients
on the same dates as the all-orders column approximation. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- Choose the two coefficients before the graph orders, degrees,
dates and incident columns. The Weyl law and the scalar identity
refer to that very same quadratic coefficient. -/
def HighJet (c : Constants) (I : Set ℝ) (L : ℕ → ℝ) (y : ℕ → ℝ → Amp)
    (T : ℕ → Op completedHilbert) (t : ℕ → Amp → ℝ) : Prop :=
  ∃ B Q, (∀ᶠ n in atTop, HighVariation c I (B n) (Q n)) ∧
    (∀ᶠ n in atTop, ∀ s ∈ I, HighSecond c (toAmp c (y n s)) (t n) (Q n s)) ∧
    HighExpansion c I L y T t B Q

theorem HighJet.expansion {c : Constants} {I : Set ℝ} {L : ℕ → ℝ} {y : ℕ → ℝ → Amp}
    {T : ℕ → Op completedHilbert} {t : ℕ → Amp → ℝ} (h : HighJet c I L y T t) :
    ∃ B Q, HighExpansion c I L y T t B Q := by
  obtain ⟨B,Q,_,_,h⟩ := h
  exact ⟨B,Q,h⟩

end QG.Scalar.Fields
