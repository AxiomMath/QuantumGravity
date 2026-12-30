import QG.Scalar.Dynamics.Einstein.Response.ResponseEntry

/-! Zero, free flight and Schwartz addition for the weighted entry expansion. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Dynamics.Radiation
open Canonical.RadialDelay (Windows)
open private weighted_amp_add from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private softBall_weight_flight from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftBall
open private freeFlight_real_smul from QG.Scalar.Dynamics.Radiation.Counting.ClosingListNorm
open private freeFlight_add_amp from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListAlgebra
open private closingJet_flight_sub from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListJetCoefficient

set_option autoImplicit false

variable {c : Constants} {W : Windows} {L b : ℕ → ℝ}
  {x v : ℕ → Amp} {u : Amp}

/-- The zero entry has zero linear and quadratic coefficients. -/
theorem ResponseEntryJet.zero (c : Constants) (W : Windows) (L b : ℕ → ℝ) :
    ResponseEntryJet c W L b 0 0 0 := by
  have h := BroadFreeExpansion.zero c W L b
  refine ⟨h.entry, ⟨zero_amplitude, fun m => ?_⟩, h.quadratic, h.error⟩
  simpa only [Pi.zero_apply] using h.entry.input.weighted 0 m

/-- Free flight transports both coefficients and the weighted error by the same phase. -/
theorem ResponseEntryJet.flight (h : ResponseEntryJet c W L b x u v) (T : ℝ) :
    ResponseEntryJet c W L b (fun n => freeFlight T (x n)) (freeFlight T u)
      (fun n => freeFlight T (v n)) := by
  refine ⟨h.entry.flight T, ⟨freeFlight_valid T h.linear.1, fun m => ?_⟩,
    broad_input_flight h.quadratic T, ?_⟩
  · rw [softBall_weight_flight]
    exact freeFlight_valid T (h.linear.2 m)
  · simpa only [closingJet_flight_sub, freeFlight_add_amp, freeFlight_real_smul] using
      broad_input_flight h.error T

/-- An added Schwartz impulse shifts the linear coefficient and cancels
exactly in the expansion error. -/
theorem ResponseEntryJet.kick (h : ResponseEntryJet c W L b x u v) (hs : SmallSignal L b)
    (z : Label) :
    ResponseEntryJet c W L b (fun n => x n + b n • amplitude c.hbar z)
      (u + amplitude c.hbar z) v := by
  have hImpulse : BroadEntry c L b (fun n => b n • amplitude c.hbar z) :=
    ⟨broad_input_label c b z, broad_label_intervals c hs.1 (hs.2.mono_right nhdsWithin_le_nhds) z⟩
  refine ⟨h.entry.add hImpulse, ⟨amplitude_add h.linear.1 (amplitude_valid c.quantum z),
    fun m => ?_⟩, h.quadratic, ?_⟩
  · rw [weighted_amp_add]
    exact amplitude_add (h.linear.2 m) (weighted_amplitude_valid m c.quantum z)
  · have hError :
        (fun n => x n + b n • amplitude c.hbar z -
          (b n • (u + amplitude c.hbar z) + (b n)^2 • v n)) =
        (fun n => x n - (b n • u + (b n)^2 • v n)) := by
      funext n
      rw [smul_add]
      abel
    rw [hError]
    exact h.error

end QG.Scalar.Fields
