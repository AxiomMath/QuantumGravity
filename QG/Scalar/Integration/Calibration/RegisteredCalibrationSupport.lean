import QG.Scalar.Integration.Calibration.RegisteredPrincipalCharge
import QG.Scalar.Integration.Calibration.RegisteredLateSupport

/-! Single-action support tests for a fixed stage of the signed comparison.
The two actual preparations are evaluated immediately before emission. -/

noncomputable section
open MeasureTheory

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Witness Recognition
open Canonical.BH.Calibration QG.Scalar.Geometry.PriorGaussian

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {w : Field x} {J : ℝ} {p : Prior}
    {S : ScalarModel.BH.Shape} {δ : ℝ} {g : ScalarModel.BH.Geometry S δ}
    {A : Canonical.BH.Continuation g J} {a : ℝ} {n : ℕ}
    (F : Factors x) (T : Control p w A a n) (E : Shear c) (sectors : Sectors x.H)
    (basis : WhiteBasis)

/-- The size of the active part of the moved density and the fresh vector.
For a projection, the first term is the square root of its probability. -/
def calibrationActiveRead (R : ℝ) (s₀ : Amp) (P : Op x.H) : ℝ :=
  let ρ := inFrame (calibrationMovedInput T E sectors basis R s₀) (calibrationUnloaded T R s₀)
  let v := calibrationFreshInput E sectors basis R (A.y a) x.F.o
  Real.sqrt (ρ.read (P.adjoint * P)).re + ‖P v‖

/-- At either preparation one can test each factor separately on the
original columns. In particular the inverse clock costs the same as the
forward rotation. The supporting operators can differ across actions. -/
theorem calibrationLateDefect_of_support {B ε : ℝ} (hB : 0 ≤ B) (R : ℝ) (s₀ : Amp)
    (h : ∀ U ∈ [F.emission, F.occupied, F.clockRotation, F.binding], ∃ P : Op x.H,
      (∀ w, U (w - P w) = w - P w) ∧ B * calibrationActiveRead T E sectors basis R s₀ P ≤ ε) :
    B * calibrationLateDefect F T E sectors basis R s₀ ≤ 8 * ε := by
  let ρ := inFrame (calibrationMovedInput T E sectors basis R s₀) (calibrationUnloaded T R s₀)
  let v := calibrationFreshInput E sectors basis R (A.y a) x.F.o
  have hPrice (U : Unitary x.H x.H) (hU : U ∈ [F.emission, F.occupied, F.clockRotation, F.binding]) :
      B * registeredInputDefect U ρ v ≤ 2 * ε := by
    obtain ⟨P, hP, hSmall⟩ := h U hU
    refine (mul_le_mul_of_nonneg_left (registeredInputDefect_of_support U ρ v P hP) hB).trans ?_
    rw [mul_left_comm B]
    exact mul_le_mul_of_nonneg_left hSmall (by norm_num)
  refine (mul_le_mul_of_nonneg_left (registeredLateProduct_telescope F ρ v) hB).trans ?_
  simp only [mul_add]
  linarith only [hPrice F.emission (by simp), hPrice F.occupied (by simp),
    hPrice F.clockRotation (by simp), hPrice F.binding (by simp)]

end QG.Scalar.Integration
