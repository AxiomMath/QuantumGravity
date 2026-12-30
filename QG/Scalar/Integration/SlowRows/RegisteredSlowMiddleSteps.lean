import QG.Scalar.Integration.SlowRows.RegisteredSlowMiddle
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationCreator

/-! The corrected middle row is a product of three profiled creators. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Recognition Oscillator Fields
open private wickOccupation_total from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationCreator

set_option autoImplicit false

/-- The correction on the first creator restores the removed mode at the
original local occupation `n + 1`. -/
def slowMiddleFirstProfile (k M n : ℕ) : ℝ :=
  if n + 1 ≤ M then slowMultiplier k M (n + 1) / ((n : ℝ) + 1) else 0

/-- Unit profile through the enlarged cap used by the remaining creators. -/
def slowMiddleUnitProfile (M n : ℕ) : ℝ :=
  if n ≤ M + 2 then 1 else 0

theorem slowMiddleFirstProfile_above (k M n : ℕ) (hn : M + 2 < n) :
    slowMiddleFirstProfile k M n = 0 :=
  ite_eq_right (by omega)

theorem slowMiddleUnitProfile_above (M n : ℕ) (hn : M + 2 < n) :
    slowMiddleUnitProfile M n = 0 :=
  ite_eq_right (not_le.mpr hn)

/-- The creators act in order `q, l, j`, with the exact weights even when
some of the three mode labels coincide. -/
theorem slowMiddle_eq_steps {H : Hilbert} {d : ℕ} (T : Columns H (Occupation d))
    (k M : ℕ) (q j l : Fin d) :
    slowMiddle T k M q j l =
      (relativeEntry_countMiddle T (M+2) j (slowMiddleUnitProfile M)).comp
        ((relativeEntry_countMiddle T (M+2) l (slowMiddleUnitProfile M)).comp
          (relativeEntry_countMiddle T (M+2) q (slowMiddleFirstProfile k M))) := by
  apply onTotal (wickOccupation_total T)
  rintro ⟨a, w⟩
  simp only [ContinuousLinearMap.comp_apply]
  rw [slowMiddle_apply, relativeEntry_countMiddle_apply]
  by_cases h : level a + 1 ≤ M
  · have h₀ : level a ≤ M + 2 := by omega
    have h₁ : level (a + step q) ≤ M + 2 := by rw [level_add_step]; omega
    have h₂ : level (a + step q + step l) ≤ M + 2 := by rw [level_add_step, level_add_step]; omega
    rw [ite_eq_left h, ite_eq_left h₀, map_smul, relativeEntry_countMiddle_apply,
      ite_eq_left h₁]
    simp only [map_smul]
    rw [relativeEntry_countMiddle_apply, ite_eq_left h₂]
    simp only [slowMiddleFirstProfile, slowMiddleUnitProfile, ite_eq_left h, ite_eq_left h₁, ite_eq_left h₂,
      one_mul, smul_smul, ← Complex.ofReal_mul, slowMiddleWeight]
    congr 2
    ring
  · rw [ite_eq_right h]
    by_cases h₀ : level a ≤ M + 2
    · rw [ite_eq_left h₀]
      simp only [slowMiddleFirstProfile, ite_eq_right h, zero_mul, Complex.ofReal_zero, zero_smul,
        map_zero]
    · rw [ite_eq_right h₀, map_zero, map_zero]

end QG.Scalar.Integration.RegisteredSplitting
