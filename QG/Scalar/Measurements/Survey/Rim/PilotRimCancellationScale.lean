import QG.Scalar.Measurements.Survey.Rim.PilotRimCancellation

/-! The impulse scale in resolution units, using the ordinary derivatives
of the physical orbit at every point of the switch. -/

noncomputable section
open Set MeasureTheory
open scoped Classical Interval

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Boson Canonical Canonical.Stations
open ScalarModel.Stations (gridScale Record)

set_option autoImplicit false

theorem pilotRimCancellation_gridScale_pow (N : ℕ) :
    (gridScale N)^48 = ((N : ℝ)^2)⁻¹ := by
  unfold gridScale
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
  norm_num [Real.rpow_neg (Nat.cast_nonneg N)]

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
  {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H} {N : ℕ} {L C : ℝ}

/-- The original inverse tangent amplitude, with ordinary derivatives
on the full closed switch interval, has signed impulse of order `N⁻²`. -/
theorem pilotRimCancellation_impulse_of_deriv (T : PilotPlan w P N L C)
    (S : History → Tangent) (β : Param) (i : Fin 6) (hi : i.val < 2)
    (r : Record) {M : ℝ} (hM : 0 ≤ M) :
    let a := T.arms i r
    let g := returnedAxis S P a β
    let f := fun t => ampLp (g t)
    (∀ t, Amplitude (g t)) →
    (∀ t ∈ Icc a.start a.stop, ContDiffAt ℝ 48 f t) →
    (∀ t ∈ Icc a.start a.stop, ‖iteratedDeriv 48 f t‖ ≤ M * (T.K i)^48) →
    impulseBound g a.h
      ((M * (T.design.rimX (decide (i ≠ 0)))^48 / (47 : ℕ).factorial) *
        (∫ t in (0 : ℝ)..1, |T.h₀ t|) * ((N : ℝ)^2)⁻¹) := by
  dsimp only
  intro hG hReg hDer
  have h := pilotRimCancellation_impulse T S β i hi r hM hG
    (fun t ht => (hReg t ht).contDiffWithinAt) fun t ht => by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (T.arms i r).forward) (hReg t ht) ht]
      exact hDer t ht
  simpa only [pilotRimCancellation_gridScale_pow] using h

end QG.Scalar.Measurements.Stations
