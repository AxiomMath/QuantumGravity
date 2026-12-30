import QG.Scalar.Measurements.Survey.Apparatus.PilotSwitchPrice

/-! From authorized physical arm allowances to the original chronological budget. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ENNReal Interval

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel ScalarModel.Null Canonical Canonical.Stations Recognition Witness
open QG.Scalar.Laboratory.NativePilotTree (histories)
open private prior_squares from QG.Scalar.Measurements.Survey.Apparatus.PilotPriceChronology
open private prefixWeight_columns switchVariation_eq_integral from QG.Scalar.Measurements.Survey.Apparatus.PilotPriceEnergy

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {w : Field x} {L : ℝ}
  {e : Canonical.Background x} {H : Harmonics} {b : ℝ} {χ : Test}
  {P : Prior e χ b H} {N : ℕ} {C : ℝ} {T : PilotPlan w P N L C}

/-- The original padded chronological prefixes exhaust the entrance mass. -/
theorem pilotPrefixWeight_sum (ρ : State x.H) (i : Fin 6) :
    (∑ r : NativePilot.Prefix T i, PilotAdmission.prefixWeight T ρ i r.val) = 1 := by
  let mass := fun r : NativePilot.Prefix T i => PilotAdmission.prefixWeight T ρ i r.val
  have hSum := hasSum_sum (s := (Finset.univ : Finset (NativePilot.Prefix T i)))
    (fun r _ => prefixWeight_columns (T := T) ρ i r.val)
  have hTrace : HasSum (fun n => ∑ r : NativePilot.Prefix T i, ‖T.prior r.val i (ρ.vec n)‖ ^ 2) 1 := by
    convert ρ.trace_one using 1
    exact funext (fun n => prior_squares (T := T) i.val i.isLt (ρ.vec n))
  exact HasSum.unique (show HasSum _ (∑ r, mass r) from hSum) hTrace

/-- An arm allowance bounds the sum of physical variations weighted by the
squared phase amplitudes on that authorized arm. -/
def pilotArmVariation (T : PilotPlan w P N L C) (i : Fin 6) (r : NativePilot.Prefix T i) : ℝ≥0∞ :=
  ∑ j : Fin (T.arms i r.val).P, let a := T.arms i r.val
    ENNReal.ofReal (a.weights j ^ 2) *
      switchVariation (a.H j) (L * a.start) (L * a.stop) (L * a.stop)

/-- A uniform authorized arm allowance bounds the stage with the original
prefix masses, including the zero masses and the vetoed prefixes. -/
theorem pilotStageVariation_le_armAllowance (ρ : State x.H) (i : Fin 6) {A : ℝ≥0∞}
    (arms : ∀ r : NativePilot.Prefix T i, T.authorized i r.val → pilotArmVariation T i r ≤ A) :
    pilotStageVariation T ρ i ≤ A := by
  let mass := fun r : NativePilot.Prefix T i => ENNReal.ofReal (PilotAdmission.prefixWeight T ρ i r.val)
  have hMass : ∑ r, mass r = 1 := by
    unfold mass
    rw [← ENNReal.ofReal_sum_of_nonneg
      (fun r _ => (prefixWeight_columns (T := T) ρ i r.val).nonneg fun _ => sq_nonneg _),
      pilotPrefixWeight_sum, ENNReal.ofReal_one]
  unfold pilotStageVariation
  calc
    _ ≤ ∑ r, mass r * A := by
      apply Finset.sum_le_sum
      intro r _
      let p : NativePilot.Prefix T i := r
      let a := T.arms i p.val
      change (∑ j : Fin a.P, ENNReal.ofReal (a.weights j ^ 2) * (mass p *
        switchVariation (pilotDrive T i p.val j) (L * a.start) (L * a.stop) (L * a.stop))) ≤ mass p * A
      by_cases hr : T.authorized i p.val
      · simp only [pilotDrive, ite_eq_left hr]
        rw [show (∑ j : Fin a.P, ENNReal.ofReal (a.weights j ^ 2) * (mass p *
            switchVariation (a.H j) (L * a.start) (L * a.stop) (L * a.stop))) =
            mass p * pilotArmVariation T i p by
          unfold pilotArmVariation
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _]
        exact mul_le_mul' le_rfl (arms p hr)
      · simp only [pilotDrive, ite_eq_right hr, switchVariation, Pi.zero_def, deriv_const',
          norm_zero, ENNReal.ofReal_zero, lintegral_zero, mul_zero, Finset.sum_const_zero, zero_le]
    _ = A := by rw [← Finset.sum_mul, hMass, one_mul]

/-- A sector-independent integral bound for the complete drive also bounds
the squared-phase-weighted arm variation. -/
theorem pilotArmVariation_le_fullDriveIntegral (traces : AuthorizedSwitchTraces T)
    (i : Fin 6) (r : NativePilot.Prefix T i) (hr : T.authorized i r.val) {A : ℝ}
    (bound : ∀ j : Fin (T.arms i r.val).P, let a := T.arms i r.val
      (∫ t in (L * a.start)..(L * a.stop), ‖deriv (a.H j) t‖) ≤ A) :
    pilotArmVariation T i r ≤ ENNReal.ofReal A := by
  let a := T.arms i r.val
  unfold pilotArmVariation
  calc
    _ ≤ ∑ j : Fin a.P, ENNReal.ofReal (a.weights j ^ 2) * ENNReal.ofReal A := by
      apply Finset.sum_le_sum
      intro j _
      have ht := traces i r hr j
      dsimp only
      rw [switchVariation_eq_integral ht ⟨ht.ordered, le_rfl⟩]
      exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (bound j))
    _ = ENNReal.ofReal A := by
      rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun j _ => sq_nonneg _),
        a.normalized.1, ENNReal.ofReal_one, one_mul]

/-- The arm allowances feed the canonical price at its installed constant. -/
theorem pilotPrice_of_armVariationAllowances (traces : AuthorizedSwitchTraces T) (hL : 0 < L)
    (ρ : State x.H) {base : ℝ} (incoming : MeanBound ρ x.D.energy base)
    (allowance : Fin 6 → ℝ) (nonnegative : ∀ i, 0 ≤ allowance i)
    (total : ∑ i, allowance i ≤ C * c.hbar * (N : ℝ) ^ 4 / (L * b))
    (arms : ∀ i (r : NativePilot.Prefix T i), T.authorized i r.val →
      pilotArmVariation T i r ≤ ENNReal.ofReal (allowance i)) :
    PilotPrice T ρ base := by
  apply pilotPrice_of_switch_variation traces hL ρ incoming
  calc
    _ ≤ ∑ i, ENNReal.ofReal (allowance i) :=
      Finset.sum_le_sum fun i _ => pilotStageVariation_le_armAllowance ρ i (arms i)
    _ = ENNReal.ofReal (∑ i, allowance i) :=
      (ENNReal.ofReal_sum_of_nonneg (fun i _ => nonnegative i)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal total

end QG.Scalar.Laboratory.NativePilotAdmission
