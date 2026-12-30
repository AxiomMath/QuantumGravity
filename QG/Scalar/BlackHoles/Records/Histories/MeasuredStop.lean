import QG.Scalar.BlackHoles.Records.Histories.PoweredTerminalCrossing
import QG.Scalar.BlackHoles.Records.Histories.PoweredRetardedPrefix

/-! Stop-date inequalities for every installed run of a fixed plan. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven
open Canonical.BH.Driven

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System w f J F}
variable {i : Bool} {R : ℝ} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B} {h : R ≥ A.first}
variable {ε δ C : ℝ} {Q : Plan M A i h d ε C δ} {r : Q.Settings}

/-- The last scheduled port puts the thermal endpoint before the actual stop,
independently of the installed draw. -/
theorem run_stop_ge_thermalEnd (V : Run Q r) : Q.timing.endDate ≤ V.read.last := by
  have hR : 0 < R := (zero_lt_one.trans A.floor).trans_le h
  let n := Q.timing.slots * Q.timing.rounds
  have hdate : Q.timing.endDate ≤ thermalPrefixDate Q.timing n :=
    thermalPrefixDate_total_ge_endDate Q.timing hR
  have hn : 0 < n := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, thermalPrefixDate_eq_slotStep] at hdate
    simp at hdate
    exact Q.timing.solution.1.not_ge hdate
  let u : Q.timing.Port := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  have hu : u.val + 1 = n := Nat.sub_add_cancel hn
  have hport := thermalPrefixDate_port Q.timing hR u
  rw [hu, loadTime] at hport
  have huDate : Q.timing.endDate * R ^ 3 ≤ Q.timing.date u := by
    have hm := mul_le_mul_of_nonneg_right hdate (pow_nonneg hR.le 3)
    linarith only [hm, hport]
  have hflight : Q.timing.date u ≤ Q.route.recv u := by
    refine le_trans ?_ (Q.radiation.arrival u)
    unfold portTime
    have hw : 0 < Lw d R := Real.rpow_pos_of_pos hR _
    linarith only [hw]
  have hstop : Q.route.recv u ≤ V.engine.stop :=
    (V.commands.timing u).2.2.2.2.2.trans
      (V.commands.reset.inside.le.trans V.commands.final.2)
  rw [V.sameEnd]
  exact (le_div_iff₀ (pow_pos hR 3)).mpr (huDate.trans (hflight.trans hstop))

/-- The stop budget is a plan-level supplier. The installed readout converts
it into an upper date with the charged extra rounds and guide delay. -/
theorem run_stop_le_of_supportBudget (V : Run Q r) {slack : ℝ}
    (hstop : Q.stop ≤ poweredLastSupportDate Q.timing + slack * R ^ 3) :
    V.read.last ≤ max (120 + 1 / R)
      (Q.timing.endDate + C * d.θ ^ 3 + ε + (3 + 4 * Lw d R) / R ^ 3) + slack := by
  have hR : 0 < R := (zero_lt_one.trans A.floor).trans_le h
  rw [V.sameEnd, V.sameStop]
  calc
    _ ≤ (poweredLastSupportDate Q.timing + slack * R ^ 3) / R ^ 3 :=
      div_le_div_of_nonneg_right hstop (pow_nonneg hR.le 3)
    _ = max (120 + 1 / R)
        (Q.timing.endDate + Q.timing.duration + (3 + 4 * Lw d R) / R ^ 3) + slack := by
      rw [add_div, mul_div_cancel_right₀ _ (pow_ne_zero 3 hR.ne'),
        poweredLastSupportDate_rescaled Q.timing hR]
    _ ≤ _ := by
      refine add_le_add_left (max_le_max le_rfl ?_) slack
      linarith only [Q.ends]

/-- The two fixed-mesh support delays become smaller than any prescribed
positive margin at large radius. -/
theorem eventually_stop_support_delays (d : Mesh) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ R : ℝ in atTop, 1 / R < η ∧ (3 + 4 * Lw d R) / R ^ 3 < η := by
  have h₁ : Tendsto (fun R : ℝ => 1 / R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [h₁.eventually_lt_const hη, (poweredRetardedWindow_tendsto d).eventually_lt_const hη]
    with R hfirst hguide
  have hτ : 0 ≤ τ₀ d / R ^ 2 := div_nonneg (thermalTau_pos d).le (sq_nonneg R)
  exact ⟨hfirst, by linarith only [hguide, hτ]⟩

end QG.Scalar.Records
