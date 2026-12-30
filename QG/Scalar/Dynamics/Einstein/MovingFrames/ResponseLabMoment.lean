import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleClockLoss
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListBroadTransfer
import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeMovingPowerCentre

/-! Laboratory energy moments of a scale column at a broad centre. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation
open private movingPowerCentre_lab from QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeMovingPowerCentre

set_option autoImplicit false

/-- Displacement and dilation give a fixed laboratory moment price
for normalized columns on the full response-scale range. -/
theorem ScaleColumn.lab_moment {c : Constants} {x : Realized c} (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) {s : ResponseScale} {v : ℕ → x.H.E} {a : ℕ → Amp}
    (ha : BroadCentre c s.L a) (h : ScaleColumn x.F.energy s 1 v) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ n in atTop,
      x.F.energy.graphBound m (pulseLabFrame x S (s.L n) (a n) (v n)) (C * s.L n * (s.L n)^m) := by
  obtain ⟨M, _, hCentre⟩ := ha
  obtain ⟨C, hC, hLab⟩ := movingPowerCentre_lab (c := c) S M m
  refine ⟨C, zero_le_one.trans hC, ?_⟩
  filter_upwards [h.unit_bound m one_pos, s.range, hCentre 1 one_pos] with n hn hr hc
  obtain ⟨y, hy, hyM, hyAmp, hySmall, haEq⟩ := hc
  have hl : 1 ≤ s.L n := hr.1.trans hr.2
  have hPoint : MovingPowerCentre c (s.L n) M 0 y :=
    ⟨hy, hyAmp, hyM, by simpa only [neg_zero, Real.rpow_zero] using hySmall⟩
  have hNorm : ‖v n‖ ≤ s.L n := by simpa only [Real.rpow_one] using hn.1
  have hGraph : (S.fock c.hbar).energy.graphBound m (v n) (s.L n * (s.L n)^m) := by
    rw [← hF]
    obtain ⟨z, hz, hzN⟩ := hn.2
    rw [Real.rpow_one] at hzN
    exact ⟨z, hz, hzN.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans hr.1) hr.2 _) (zero_le_one.trans hl))⟩
  have hScale : x.F.scaling (s.L n) = S.scaling (s.L n) := by rw [hF]; rfl
  rw [pulseLabFrame, LinearIsometryEquiv.trans_apply, hScale, haEq, hF,
    mul_right_comm C (s.L n)]
  exact hLab hl hPoint hNorm hGraph

end QG.Scalar.Fields
