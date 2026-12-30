import QG.Scalar.Laboratory.Communication.Offers.PilotGatePath

/-! Uniform comparison of the same restarted trajectory at physical dates. -/

noncomputable section

open Set

namespace QG.Scalar.Measurements.Laboratory.PresetTable

open ScalarModel Canonical.Timing
open ScalarModel.Lab (Ordinary Program)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {j n : ℕ} {ε : ℝ}
  {E : Equipment w (physicalS j) n} {install : Program → State x.H} {s : Preset}
  {D : Ordinary E.modes}

local notation "S" => physicalS j

/-- The bounds on one actual preset circle and the normalization of its
gate path used by the incoming and outgoing comparisons. -/
structure PilotTrajectoryControl
    (C : Circle D S ε (means E install s) (gates E install s) (slots E install s))
    (G : ℝ → Unitary x.H x.H) (M R κ : ℝ) : Prop where
  cutoff_pos : 0 < M
  motion_pos : 0 < R
  allowance_nonneg : 0 ≤ κ
  cutoff : C.cutoff = QG.Scalar.Laboratory.labMomentumClip M
  allowance : ∀ u, 5 * C.Δ * ‖deriv C.B u‖ ≤ κ
  drive : uses C (StageParity.drive D S)
  rate : ∀ u ∈ Icc (-1 : ℝ) 4, ∑ i ∈ StageLayout.pilotModes n,
    |deriv (means E install s i) u| ≤ R
  derivative : GateDerivative C G
  initial : ∀ v, G (-1) v = v

private theorem normalized_mem {S₀ a : ℝ} (hS : 0 < S₀) (ha : a ∈ Icc (-S₀) (4 * S₀)) :
    a / S₀ ∈ Icc (-1 : ℝ) 4 := by
  constructor
  · exact (le_div_iff₀ hS).mpr (by simpa only [neg_mul, one_mul] using ha.1)
  · exact (div_le_iff₀ hS).mpr ha.2

variable {C : Circle D (physicalS j) ε (means E install s) (gates E install s) (slots E install s)}
  {G : ℝ → Unitary x.H x.H} {M R κ : ℝ}

/-- The restarted comparison is uniform over both physical dates and all
pulse offsets on the support for a column vacant on the preset pilot modes. -/
theorem pilot_restart_physical_le (h : PilotTrajectoryControl C G M R κ) (P : Trajectory C)
    (t a : Icc (-S) (4 * S)) (z : x.H.E)
    (hz : ∀ i ∈ StageLayout.pilotModes n, z ∈ zeroOccupation D.toColumns i)
    (θ : ℝ) (hθ : |θ| ≤ C.Δ) :
    ‖P.U θ a ((P.U θ t).symm (x.F.D (datedPilotLabel E.modes (means E install s) (t / S)) z)) -
      x.F.D (datedPilotLabel E.modes (means E install s) (a / S)) (G (a / S) ((G (t / S)).symm z))‖
      ≤ (R * (3 / M) * 5 + κ) * ‖z‖ := by
  have ht := normalized_mem E.hS t.property
  have ha := normalized_mem E.hS a.property
  have hSpan : |(a : ℝ) / S - (t : ℝ) / S| ≤ 5 := by
    exact abs_le.mpr ⟨by linarith [ha.1, ht.2], by linarith [ha.2, ht.1]⟩
  have hRestart := pilot_signed_compare_restarted E install s C P h.allowance h.cutoff_pos h.cutoff
    h.drive h.rate h.derivative (t / S) ht (a / S) ha z hz θ hθ
  rw [mul_div_cancel₀ _ E.hS.ne', mul_div_cancel₀ _ E.hS.ne', norm_sub_rev] at hRestart
  have hCoeff : 0 ≤ R * (3 / M) := by positivity [h.motion_pos, h.cutoff_pos]
  exact hRestart.trans (mul_le_mul_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left hSpan hCoeff) le_rfl) (norm_nonneg _))

end QG.Scalar.Measurements.Laboratory.PresetTable
