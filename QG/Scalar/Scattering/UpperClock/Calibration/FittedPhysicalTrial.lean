import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinRoundedWitness
import QG.Scalar.Scattering.UpperClock.Operators.FittedUnitaryAssembly

/-! Pass the rounded cell limits and unchanged-leg decisions to the two
sides of the physical reserve fit. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology

namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical RadialDelay UpperClock
open QG.Scalar.Integration (upperCountClass)
open private smallLegCount countClass from QG.Scalar.Integration.SlowRows.RegisteredUpperFit
open private shellLegCount shellLegCountEvent from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianCount
open private strongFreeLimit strongFreeLimit.sub strongFreeLimit.zero_iff
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialSecondFree

variable {c : Constants} {x : Realized c} {M : RadialDelay.UpperMesh}

/-- The active cell itself supplies the two size tests for both the
four-leg and the high-count lanes. -/
theorem fitted_active_size (C : CellReserve.Blocks M) (hFloor : 16 ≤ C.Eres)
    (j : ℕ) (hj : C.active j) :
    4 ≤ (C.d j)^8 ∧ (C.d j)^(-4 : ℤ) ≤ M.edge j / 8 := by
  have he : 16 ≤ M.edge j := hFloor.trans hj
  have hd : M.edge j < C.d j :=
    (C.cellInBlock j (show M.edge j ∈ M.cell j from ⟨le_rfl, M.ordered (Nat.lt_succ_self j)⟩)).2
  have h : 1 ≤ C.d j := by linarith
  constructor
  · exact (show 4 ≤ C.d j by linarith).trans (le_self_pow₀ h (by decide))
  · rw [zpow_neg]
    exact (inv_le_one_of_one_le₀ (one_le_zpow₀ h (by decide))).trans (by linarith)

/-- The frozen-leg decision on the selected Taylor words is precisely the
count observable used in the registered upper fit. -/
theorem fitted_trial_count (C : CellReserve.Blocks M) (E : Spectral x.H Four)
    (hCount : ∀ j I, Commute (shellLegCountProjection x
        (trialSmallLegRegion_measurable c (C.d j)) I) (fittedCell E M j))
    (j : ℕ) (m : Option ℕ) : Commute (upperCountClass x C j m) (fittedCell E M j) := by
  let I : Set ℕ := match m with
    | none => {n | (n : ℝ) ≤ C.d j ^ 8}
    | some m => {n | C.d j ^ 8 < (m : ℝ) ∧ n = m}
  have h : upperCountClass x C j m =
      shellLegCountProjection x (trialSmallLegRegion_measurable c (C.d j)) I := by
    unfold upperCountClass shellLegCountProjection
    congr 1
    cases m <;> rfl
  rw [h]
  exact hCount j I

/-- No free-invariance assumption on the left multiplier is needed. -/
theorem fitted_trial_projected_decay (E : Spectral x.H Four) (j : ℕ) (P : Op x.H)
    (hEnds : ∀ (out : Bool) (v : x.H.E),
      Tendsto (fun t => delayFreeConjugate x (fittedCell E M j) t v)
        (times out) (𝓝 (cellProjection x M j v))) :
    CellFrame.decaysOnFree x (P * fittedCell E M j - P * cellProjection x M j) := by
  have hTarget (out : Bool) : strongFreeLimit x out (cellProjection x M j) (cellProjection x M j) := by
    intro v
    refine tendsto_const_nhds.congr fun t => ?_
    have h := delayFreeCommutation_of_energyProjection x (cellEvent_measurable c M j) t v
    change cellProjection x M j (x.F.free t v) = x.F.free t (cellProjection x M j v) at h
    rw [delayFreeConjugate_apply, h]
    simpa only [neg_neg] using (delay_free_cancel x (-t) (cellProjection x M j v)).symm
  have h : CellFrame.decaysOnFree x (fittedCell E M j - cellProjection x M j) := by
    apply (strongFreeLimit.zero_iff x).mp
    intro out
    simpa only [sub_self] using strongFreeLimit.sub (hEnds out) (hTarget out)
  rw [← mul_sub]
  intro out v
  simpa only [map_zero, Function.comp_def, mul_apply_eq_comp] using (P.continuous.tendsto 0).comp (h out v)

end QG.Scalar.Scattering
