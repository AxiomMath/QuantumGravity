import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseLabMoment
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadEnergyTail
import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadTailRates

/-! Rapid laboratory energy clipping of scale columns. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation

set_option autoImplicit false

/-- The laboratory cap removes a rapidly decaying tail uniformly over
operators of the prescribed degree on all larger caps. -/
theorem ScaleColumn.lab_clip {c : Constants} {x : Realized c} (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) {s : ResponseScale} {v : ℕ → x.H.E} {a : ℕ → Amp}
    (ha : BroadCentre c s.L a) (h : ScaleColumn x.F.energy s 1 v) (k : ℕ) {p : ℝ}
    (hp : 0 < p) :
    ∀ᶠ n in atTop,
      let B := s.L n^(201/200 : ℝ)
      let u := pulseLabFrame x S (s.L n) (a n) (v n)
      ∀ T : Op x.H, (∀ A ≥ B, ∀ w, x.F.energy.P (Iic A) w = w → ‖T w‖ ≤ A^k * ‖w‖) →
        ‖T u - T (x.F.energy.P (Iic B) u)‖ ≤ (s.L n)^(-p) := by
  obtain ⟨m, hkm, hRate⟩ := broad_energy_tail_rate (k := k) (p+1) (by linarith)
  obtain ⟨C, hC, hMoment⟩ := ScaleColumn.lab_moment S hF ha h m
  filter_upwards [s.large.eventually_ge_atTop 1, hMoment, s.large.eventually (hRate C hC)]
    with n hl hMoment hRate
  intro B u T hT
  obtain ⟨z, hz, hzN⟩ := hMoment
  have hB : 1 ≤ B := Real.one_le_rpow hl (by norm_num)
  calc
    _ ≤ (2 : ℝ)^(k+1) * B^k * (B^m)⁻¹ * ‖z‖ :=
      broad_energy_tail x.F.energy hkm hB T hT hz
    _ ≤ (2 : ℝ)^(k+1) * B^k * (B^m)⁻¹ * (C * s.L n * (s.L n)^m) :=
      mul_le_mul_of_nonneg_left hzN (by positivity [zero_le_one.trans hB])
    _ ≤ (s.L n)^(-(p+1)) * s.L n := hRate (zero_le_one.trans hl)
    _ = (s.L n)^(-(p+1)) * (s.L n)^(1 : ℝ) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add (zero_lt_one.trans_le hl)]; congr 1; ring

end QG.Scalar.Fields
