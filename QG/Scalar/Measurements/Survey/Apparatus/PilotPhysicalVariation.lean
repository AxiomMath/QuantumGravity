import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingDriveVariation

/-! The physical rim and grazing variation suppliers feed the canonical price. -/

noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal Interval

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel ScalarModel.Null Canonical Canonical.Stations Canonical.StationSources Recognition Witness

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {w : Field x} {L : ℝ}
  {e : Canonical.Background x} {H : Harmonics} {b : ℝ} {χ : Test}
  {P : Prior e χ b H} {N : ℕ} {C : ℝ} {T : PilotPlan w P N L C}

/-- Price the unchanged installed pilot from the complete rim offset law
and jets of the actual grazing compressions. All authorizations are the
original ones and the allowances must fit the installed canonical budget. -/
theorem pilotPrice_of_physicalVariation (hL : 0 < L)
    (ρ : State x.H) {base : ℝ} (incoming : MeanBound ρ x.D.energy base)
    (allowance : Fin 6 → ℝ) (nonnegative : ∀ i, 0 ≤ allowance i)
    (total : ∑ i, allowance i ≤ C * c.hbar * (N : ℝ) ^ 4 / (L * b))
    (rim : ∀ i (r : NativePilot.Prefix T i), T.authorized i r.val →
      ∀ {f : TT} {y p : Space3}, T.sites i r.val = .rim f y p →
      let a := T.arms i r.val
      ∃ M : ℝ, (∀ s, |T.design.saturation s| ≤ M) ∧
        ContDiff ℝ 1 a.offset ∧ (a.offset (L * a.start) = 0 ∧ a.offset (L * a.stop) = 0) ∧
        (∫ s in (L * a.start)..(L * a.stop), |deriv a.offset s|) +
          (c.hbar / L * M * (∫ u in (0 : ℝ)..1, |deriv T.h₀ u|)) *
          ((N : ℝ) ^ 4 / T.design.rimX (decide (i ≠ 0))) ≤ allowance i)
    (grazing : ∀ i (r : NativePilot.Prefix T i), T.authorized i r.val →
      ∀ {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ} {F : Bool → BumpFrame w},
        T.sites i r.val = .grazing y p u date F →
      let a := T.arms i r.val
      let J := (N : ℝ) / T.design.width i * ∫ s, |deriv (T.design.bump i) s|
      ∃ M D : ℝ, 0 ≤ M ∧ 0 ≤ D ∧ Nonempty (GrazingCompressionJets a u date F C (T.K i) M D) ∧
        2 * (c.hbar / L * a.P) * ((T.design.offset i + M) * J + D * T.K i) ≤ allowance i) :
    PilotPrice T ρ base := by
  have full (i : Fin 6) (r : NativePilot.Prefix T i) (hr : T.authorized i r.val) :
      let a := T.arms i r.val
      (∀ j : Fin a.P, SwitchTrace (a.H j) (L * a.start) (L * a.stop)) ∧
      (∀ j : Fin a.P, (∫ t in (L * a.start)..(L * a.stop), ‖deriv (a.H j) t‖) ≤ allowance i) := by
    cases hs : T.sites i r.val with
    | rim f y p =>
      obtain ⟨M, hM, hOffset, hEnds, hBound⟩ := rim i r hr hs
      exact ⟨fun j => pilotRim_switchTrace hL i r.val hs j hOffset hEnds,
        fun j => (pilotRim_fullDriveVariation hL i r.val hs j hOffset hM).trans hBound⟩
    | grazing y p u date F =>
      obtain ⟨M, D, hM, hD, ⟨jet⟩, hBound⟩ := grazing i r hr hs
      exact ⟨fun j => pilotGrazing_switchTrace hL i r.val hs j jet,
        fun j => (pilotGrazing_fullDriveVariation hL i r.val hs j hM hD jet).trans hBound⟩
  have traces : AuthorizedSwitchTraces T := fun i r hr => (full i r hr).1
  exact pilotPrice_of_armVariationAllowances traces hL ρ incoming allowance nonnegative total
    (fun i r hr => pilotArmVariation_le_fullDriveIntegral traces i r hr (full i r hr).2)

end QG.Scalar.Laboratory.NativePilotAdmission
