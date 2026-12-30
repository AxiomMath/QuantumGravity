import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorExitComparison
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorResidenceTransfer

/-! At a first-hit cutoff the native comparison uses the surviving
strict column and only the first-zero losses accumulated by that visit. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Classical Topology Matrix.Norms.L2Operator

namespace QG.Scalar.Microscopic.StationaryExterior

open private initial_past_level from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorTerminalBudget
open private Body U Past from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorTerminalTail
open private firstZero_sum_bound upperProjection_evolve from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorFirstZero

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
  {s : IdleLaw.Setting} {d : Mesh s} {μ : Measure Mat3} {D : PartnerFrame.Data s μ}
  {P : PartnerPorts.Data x H F d D}
variable (G : StationaryContactData d) (A : Allocation d) (K : StationaryPartnerDesign P)
  (E : ExteriorFallbackMargins d)
  (hmargin : 3 * (P.C * PartnerPorts.bandScale s) + (7 / 2 : ℝ) * spacing s ≤ threshold s)
  (decay : ∀ m > 0, Tendsto (fun n : ℕ =>
    ‖visitVacuumMatrix d (stationaryGates G A F) m ^ n‖) atTop (𝓝 0))

/-- At an arbitrary visit the strict survivor and the accumulated
first upper zeroes bound the original unthinned off-terminal column. -/
theorem cutoff_of_strictUpper {v : (Body (x := x) (d := d) (D := D)).E}
    (hv : v ∈ Past (H := H)) (N : ℕ) :
    let V := U G A K E hmargin decay
    ‖V^[N] v - terminalPart (V^[N] v)‖ ≤
      ‖strictUpper G A K E hmargin decay v N‖ +
        ∑ j ∈ Finset.range N, ‖firstUpperZero G A K E hmargin decay v j‖ := by
  have h := firstZero_sum_bound G A K E hmargin decay v N
  rw [← upperProjection_evolve G A K E hmargin decay hv] at h
  let V := U G A K E hmargin decay
  let a := V^[N] v - terminalPart (V^[N] v)
  let b := strictUpper G A K E hmargin decay v N
  change ‖a-b‖ ≤ _ at h
  calc
    ‖a‖ = ‖b + (a-b)‖ := by congr 1; abel
    _ ≤ ‖b‖ + ‖a-b‖ := norm_add_le _ _
    _ ≤ _ := add_le_add le_rfl h

/-- The residual after an earlier cutoff and extra terminal visits
is controlled on the full coherent initial ball in the physical norm. -/
theorem residual_of_strictUpper {ρ ε : ℝ} (hρ : 0 ≤ ρ) (hε : 0 ≤ ε)
    (hret : ∀ m (hm : boundary d m) j, terminalRetention G F hm j ≤ ρ)
    (m N k : ℕ) {v : (Body (x := x) (d := d) (D := D)).E}
    (hv : v ∈ PartnerComparison.initialBall (data G A K E hmargin decay) m)
    (hfirst : (N : ℝ) * (∑ j ∈ Finset.range N,
      ‖firstUpperZero G A K E hmargin decay v j‖ ^ 2) ≤ ε^2) :
    let V := U G A K E hmargin decay
    ‖(1 - projector (partnerEmpty x d D)) (V^[N+k] v)‖ ≤
      ‖strictUpper G A K E hmargin decay v N‖ + ε + ρ^k := by
  let b (j : ℕ) := ‖firstUpperZero G A K E hmargin decay v j‖
  have hsq : (∑ j ∈ Finset.range N, b j) ^ 2 ≤
      (N : ℝ) * (∑ j ∈ Finset.range N, (b j) ^ 2) := by
    simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) (fun _ => (1 : ℝ)) b
  have hsum : ∑ j ∈ Finset.range N, b j ≤ ε :=
    (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) hε).mp (hsq.trans hfirst)
  have hp := initial_past_level G A K E hmargin decay m hv.1
  exact (terminal_tail_after_cutoff G A K E hmargin decay hρ hret hp.1 N k).trans
    (add_le_add ((cutoff_of_strictUpper G A K E hmargin decay hp.1 N).trans (add_le_add le_rfl hsum))
      (mul_le_of_le_one_right (pow_nonneg hρ _) hv.2))

/-- Once the strict first-hit estimate and the physical prefix
comparison pass, both original strong exits are certified at the
same earlier visit and at every later visit. -/
theorem finished_of_strictUpper {ρ ε δ : ℝ} (hρ : 0 ≤ ρ) (hε : 0 ≤ ε)
    (hret : ∀ m (hm : boundary d m) j, terminalRetention G F hm j ≤ ρ)
    (m N k : ℕ) (hk : 0 < N+k) {v : (Body (x := x) (d := d) (D := D)).E}
    (hv : v ∈ PartnerComparison.initialBall (data G A K E hmargin decay) m)
    (hfirst : (N : ℝ) * (∑ j ∈ Finset.range N,
      ‖firstUpperZero G A K E hmargin decay v j‖ ^ 2) ≤ ε^2)
    (hprefix : let T := data G A K E hmargin decay
      ‖T.Uphys^[N+k] v - T.U^[N+k] v‖ ≤ δ) :
    PartnerComparison.Finished (data G A K E hmargin decay) (N+k)
      (2 * (δ + (‖strictUpper G A K E hmargin decay v N‖ + ε + ρ^k))) v :=
  finished_of_prefix G A K E hmargin decay m (N+k) hk v hv.1 hprefix
    (residual_of_strictUpper G A K E hmargin decay hρ hε hret m N k hv hfirst)

end QG.Scalar.Microscopic.StationaryExterior
