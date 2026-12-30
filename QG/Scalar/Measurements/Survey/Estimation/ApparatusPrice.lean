import QG.Scalar.Measurements.Survey.Estimation.ApparatusSwitch
import QG.Witness.Frames

/-! Lift the apparatus form estimate to arbitrary normal states in the actual frame. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal Interval

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Canonical.Stations QG.Witness
open private root_columns_of_finite_mean stateMean_eq_column_lintegrals rootMoment_eq_lintegral
  from QG.Scalar.Measurements.Survey.Apparatus.NativePilotZeroSector

set_option autoImplicit false

private theorem frame_mean_le_of_form_bound {K : Hilbert} (A : Spectrum K) (hA : A.nonnegative)
    (U : Unitary K K) (σ : State K) {M : ℝ} (hM : 0 ≤ M)
    (hForm : ∀ v p, Graph A.root v p → ∃ q, Graph A.root (U v) q ∧
      ‖q‖ ^ 2 ≤ ‖p‖ ^ 2 + M * ‖v‖ ^ 2) :
    (inFrame U σ).mean A ≤ σ.mean A + ENNReal.ofReal M := by
  by_cases hσ : σ.mean A = ⊤
  · simp [hσ]
  obtain ⟨p, hp, hSum⟩ := root_columns_of_finite_mean hA hσ
  have hTotal := hSum.add (σ.trace_one.mul_left M)
  rw [mul_one] at hTotal
  calc
    (inFrame U σ).mean A ≤ ENNReal.ofReal (stateMean σ A + M) := by
      rw [stateMean_eq_column_lintegrals, ← hTotal.tsum_eq,
        ENNReal.ofReal_tsum_of_nonneg (fun _ => add_nonneg (sq_nonneg _) (mul_nonneg hM (sq_nonneg _)))
          hTotal.summable]
      apply ENNReal.tsum_le_tsum
      intro n
      obtain ⟨q, hq, hqBound⟩ := hForm _ _ (hp n)
      change (∫⁻ e, ENNReal.ofReal e ∂A.law (U (σ.vec n))) ≤ _
      rw [rootMoment_eq_lintegral hA hq]
      exact ENNReal.ofReal_le_ofReal hqBound
    _ = σ.mean A + ENNReal.ofReal M := by
      rw [stateMean, ENNReal.ofReal_add ENNReal.toReal_nonneg hM, ENNReal.ofReal_toReal hσ]

variable {c : Constants} {x : Realized c} {P : Apparatus x}

/-- The actual driven apparatus increases the free mean by at most the
accrued norm variation, with arbitrary entrance states. -/
theorem apparatus_switch_mean (A : Spectrum P.H) (hA : A.nonnegative)
    (hFree : ∀ t, A.bounded (forward c.hbar t) = unitaryOp (P.free t))
    {F : ℝ → Op P.H} {Φ : ℝ → Unitary P.H P.H} {a b t : ℝ}
    (evolved : Evolved P F a b Φ) (trace : SwitchTrace F a b)
    (hPositive : ∀ r ∈ Icc a b, 0 ≤ F r) (ht : t ∈ Icc a b) (σ : State P.H) :
    (inFrame (Φ t) σ).mean A ≤ σ.mean A + ENNReal.ofReal (∫ s in a..t, ‖deriv F s‖) := by
  apply frame_mean_le_of_form_bound A hA (Φ t) σ
  · exact intervalIntegral.integral_nonneg ht.1 (fun _ _ => norm_nonneg _)
  · exact fun v p hp => apparatus_switch_energy A hA hFree evolved trace hPositive ht hp

end QG.Scalar.Measurements.Stations
