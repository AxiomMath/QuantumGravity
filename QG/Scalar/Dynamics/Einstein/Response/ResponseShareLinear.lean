import QG.Scalar.Dynamics.Einstein.Response.ResponseShareJet

/-! Linear operations and quadratic increments on the logarithmic share clock. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Dynamics.Einstein QG.Scalar.Dynamics.Radiation
open Canonical.RadialDelay (Windows)
open private weighted_amp_add from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private softBall_weight_flight from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftBall
open private freeFlight_real_smul from QG.Scalar.Dynamics.Radiation.Counting.ClosingListNorm
open private freeFlight_add_amp from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListAlgebra
open private closingJet_flight_sub from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListJetCoefficient

set_option autoImplicit false

variable {c : Constants} {W : Windows} {δ a : ℝ} {L b : ℕ → ℝ}
  {x y v : ℕ → Amp} {u : Amp}

/-- Removing only the linear term leaves a remainder at the quadratic share scale. -/
theorem ResponseShareJet.first (h : ResponseShareJet c W δ a L b x u v) :
    MiddleInput (fun n => broadShareCost W δ a L b n * (b n)^2) (fun n => x n - b n • u) := by
  let G := broadShareCost W δ a L b
  have hError : MiddleInput (fun n => G n * (b n)^2)
      (fun n => x n - (b n • u + (b n)^2 • v n)) :=
    broad_input_mono h.error.input (.of_forall fun n => le_mul_of_one_le_left (sq_nonneg _)
      (broad_share_cost W δ a L b n))
  have hQuadratic : MiddleInput (fun n => G n * (b n)^2) (fun n => (b n)^2 • v n) := by
    apply broad_input_mono (broad_input_smul h.quadratic (fun n => (b n)^2))
    exact .of_forall fun n => by rw [abs_of_nonneg (sq_nonneg _), mul_comm]
  simpa only [sub_add_eq_sub_sub, sub_add_cancel] using broad_input_add hError hQuadratic

/-- Add a quadratic increment to a reference propagation. -/
theorem ResponseShareJet.increment (h : ResponseShareJet c W δ a L b x u v)
    (hy : BroadEntry c L b y) {q : ℕ → Amp} (hq : MiddleInput (broadShareCost W δ a L b) q)
    (hStep : BroadSmall b (fun n => y n - x n - (b n)^2 • q n)) :
    ResponseShareJet c W δ a L b y u (fun n => v n + q n) := by
  refine ⟨hy, h.linear, broad_input_add h.quadratic hq, ?_⟩
  convert h.error.add hStep using 1
  funext n
  rw [smul_add]
  abel

/-- The zero entry has zero linear and quadratic coefficients. -/
theorem ResponseShareJet.zero (c : Constants) (W : Windows) (δ a : ℝ) (L b : ℕ → ℝ) :
    ResponseShareJet c W δ a L b 0 0 0 := by
  have h := BroadShareExpansion.zero c W δ a L b
  refine ⟨h.entry, ⟨zero_amplitude, fun m => ?_⟩, h.quadratic, h.error⟩
  simpa only [Pi.zero_apply] using h.entry.input.weighted 0 m

/-- Free flight transports both coefficients and the weighted remainder. -/
theorem ResponseShareJet.flight (h : ResponseShareJet c W δ a L b x u v) (T : ℝ) :
    ResponseShareJet c W δ a L b (fun n => freeFlight T (x n)) (freeFlight T u)
      (fun n => freeFlight T (v n)) := by
  refine ⟨h.entry.flight T, ⟨freeFlight_valid T h.linear.1, fun m => ?_⟩,
    broad_input_flight h.quadratic T, ?_⟩
  · rw [softBall_weight_flight]
    exact freeFlight_valid T (h.linear.2 m)
  · simpa only [closingJet_flight_sub, freeFlight_add_amp, freeFlight_real_smul] using h.error.flight T

/-- Add a Schwartz impulse to the entry and its linear coefficient. -/
theorem ResponseShareJet.kick (h : ResponseShareJet c W δ a L b x u v) (hs : SmallSignal L b)
    (z : Label) :
    ResponseShareJet c W δ a L b (fun n => x n + b n • amplitude c.hbar z)
      (u + amplitude c.hbar z) v := by
  have hImpulse : BroadEntry c L b (fun n => b n • amplitude c.hbar z) :=
    ⟨broad_input_label c b z, broad_label_intervals c hs.1 (hs.2.mono_right nhdsWithin_le_nhds) z⟩
  refine ⟨h.entry.add hImpulse, ⟨amplitude_add h.linear.1 (amplitude_valid c.quantum z),
    fun m => ?_⟩, h.quadratic, ?_⟩
  · rw [weighted_amp_add]
    exact amplitude_add (h.linear.2 m) (weighted_amplitude_valid m c.quantum z)
  · convert h.error using 1
    funext n
    rw [smul_add]
    abel

end QG.Scalar.Fields
