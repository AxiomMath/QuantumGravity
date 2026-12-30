import QG.Scalar.Dynamics.Einstein.MovingFrames.ComovingPrice
import QG.Scalar.Dynamics.Einstein.Fluctuations.JointColumns

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Spectral QG.Scalar.Dynamics.Einstein

set_option autoImplicit false

/-- Entering cut coordinates preserves all subpower ordinary-energy bounds. -/
theorem response_column_entry {c : Constants} {x : Realized c} {L : ℕ → ℝ}
    (hL : Tendsto L atTop atTop) (hJ : ComovingPrice x x.J.symm)
    {v : ℕ → x.H.E} (hv : JointColumn x.F.energy L v) :
    JointColumn x.F.energy L (fun n => (cutEntry x (L n)).symm (x.F.scaling (L n) (v n))) := by
  intro m p hp
  obtain ⟨k, _, C, hC, hPrice⟩ := hJ m
  obtain ⟨D, hD, hBound⟩ := hv k p hp
  refine ⟨C * D, mul_nonneg (zero_le_one.trans hC) hD, ?_⟩
  filter_upwards [hL.eventually_ge_atTop (1 : ℝ), hBound] with n hLn hn
  obtain ⟨z, hz, hzn⟩ := hn
  have hInput (j : ℕ) (hj : j ≤ k) :
      x.F.energy.graphBound j (v n) ((1 : ℝ)^j * (D * L n ^ p)) := by
    obtain ⟨y, hy, hyn⟩ := powerMono (freeOrbit x.F c.quantum).positive (Nat.cast_le.mpr hj) hz
    simpa only [one_pow, one_mul] using
      (show x.F.energy.graphBound j (v n) (D * L n ^ p) from ⟨y, hy, hyn.trans hzn⟩)
  have hM := mul_nonneg hD (Real.rpow_nonneg (zero_le_one.trans hLn) p)
  simpa only [QG.Scalar.Dynamics.Einstein.cutEntry, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply,
    one_pow, one_mul, mul_assoc] using hPrice (R := 1) (L := L n) le_rfl hLn hM hInput

end QG.Scalar.Fields
