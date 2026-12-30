import QG.Scalar.Fields.Newton.Activation.NewtonMassSlope
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularCountWindow
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularEnergyWindow

/-! The shifted annular count window and its operator-norm comparison. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Recognition Scattering
open private boundedSub bbSub from QG.Spectral.Continuous
open private trialCountWindowValue trialCountWindow_bounded
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularCountWindow

set_option autoImplicit false

section Window

variable {H : Hilbert} {hbar : ℝ} (F : Fock H hbar) {V : Set Space3} (hV : MeasurableSet V)
variable (j : ℕ) (a r : ℝ) (i : ℕ)

/-- The physical count window evaluated with an active count offset. -/
def newtonCountWindow : Op H :=
  trialAnnularCountWindow F hV (fun y => trialAnnularEnergyWindow j a (y + (i : ℝ) / r ^ 2)) r

theorem newtonCountWindow_selfAdjoint : IsSelfAdjoint (newtonCountWindow F hV j a r i) :=
  trialAnnularCountWindow_selfAdjoint F hV _ r (fun y => trialAnnularEnergyWindow_bound j a (y + (i : ℝ) / r ^ 2))

theorem newtonCountWindow_norm_le : ‖newtonCountWindow F hV j a r i‖ ≤ 1 :=
  trialAnnularCountWindow_norm_le F hV _ r (fun y => trialAnnularEnergyWindow_bound j a (y + (i : ℝ) / r ^ 2))

/-- On the joint active and inactive count slice the offset is added to
the active count before division by the squared radius. -/
theorem newtonCountWindow_projection (s d : ℕ) (v : H.E) :
    newtonCountWindow F hV j a r i (trialAnnularProjection F hV s d v) =
      (trialAnnularEnergyWindow j a (((s + i : ℕ) : ℝ) / r ^ 2) : ℂ) •
        trialAnnularProjection F hV s d v := by
  rw [newtonCountWindow, trialAnnularCountWindow_projection F hV _ r
    (fun y => trialAnnularEnergyWindow_bound j a (y + (i : ℝ) / r ^ 2)) s d v]
  rw [Nat.cast_add, add_div]

end Window

/-- The count offset changes the operator by at most a universal constant
times the offset in scaled count. -/
theorem newtonCountWindow_sub_norm_le :
    ∃ K ≥ (1 : ℝ), ∀ {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)
      {V : Set Space3} (hV : MeasurableSet V) (j : ℕ) (a r : ℝ), 0 < r → ∀ i : ℕ,
      ‖newtonCountWindow F hV j a r i - newtonCountWindow F hV j a r 0‖ ≤ K * (i : ℝ) / r ^ 2 := by
  obtain ⟨T, _, hSlope⟩ := newton_transition_slope
  let K := max 1 T
  refine ⟨K, le_max_left _ _, ?_⟩
  intro H hbar F V hV j a r hr i
  let S := trialActiveCountSpectrum F hV
  let f (k : ℕ) (y : ℝ) := trialAnnularEnergyWindow j a (y + (k : ℝ) / r ^ 2)
  let g (k : ℕ) := trialCountWindowValue (f k) r
  have hg (k : ℕ) : IsBoundedBorel (g k) :=
    trialCountWindow_bounded (f k) r (fun y => trialAnnularEnergyWindow_bound j a (y + (k : ℝ) / r ^ 2))
  have hDiff : S.bounded (g i - g 0) = S.bounded (g i) - S.bounded (g 0) :=
    ContinuousLinearMap.ext fun v => boundedSub S (hg i) (hg 0) v
  have hOffset : 0 ≤ (i : ℝ) / r ^ 2 := div_nonneg (Nat.cast_nonneg i) (sq_pos_of_pos hr).le
  change ‖S.bounded (g i) - S.bounded (g 0)‖ ≤ _
  rw [← hDiff]
  apply boundedNorm S (bbSub (hg i) (hg 0)) (by positivity)
  intro s
  change ‖(f i ((s : ℝ) / r ^ 2) : ℂ) - (f 0 ((s : ℝ) / r ^ 2) : ℂ)‖ ≤ _
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  simp only [f, Nat.cast_zero, zero_div, add_zero, trialAnnularEnergyWindow]
  let x := 1 + trialAnnularEnergyBudget j a - (s : ℝ) / r ^ 2
  have hSub : x - (i : ℝ) / r ^ 2 =
      1 + trialAnnularEnergyBudget j a - ((s : ℝ) / r ^ 2 + (i : ℝ) / r ^ 2) := by
    dsimp only [x]
    ring
  rw [← hSub]
  calc
    _ ≤ T * |x - (i : ℝ) / r ^ 2 - x| := hSlope _ _
    _ = T * ((i : ℝ) / r ^ 2) := by
      rw [show x - (i : ℝ) / r ^ 2 - x = -((i : ℝ) / r ^ 2) by ring,
        abs_neg, abs_of_nonneg hOffset]
    _ ≤ K * ((i : ℝ) / r ^ 2) := mul_le_mul_of_nonneg_right (le_max_right _ _) hOffset
    _ = _ := by rw [mul_div_assoc]

end QG.Scalar.Fields
