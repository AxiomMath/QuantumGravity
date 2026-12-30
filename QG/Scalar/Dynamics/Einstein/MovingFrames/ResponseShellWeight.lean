import QG.Scalar.Dynamics.Einstein.Rotations.MiddlePolar

/-! Pricing a quadratic shell by a weighted comoving amplitude. -/

noncomputable section

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Radiation
open private middle_center from QG.Scalar.Dynamics.Einstein.Rotations.MiddlePolar

set_option autoImplicit false

/-- The weighted amplitude absorbs both scale ratios in the quadratic shell price. -/
theorem response_shell_weight {c : Constants} {N : ℕ} (w : SplittingWindows N c)
    (i m : ℕ) {l : ℝ} (hl : 0 < l) {f : Amp} (hf : Amplitude f)
    (hw : Amplitude (weightAmp (labelWeight (m+2)) f)) :
    let r := idealColourCutRadius w i
    let u := wickVertexDyadicStageLength (w.J i)
    pulseShellCost w i (dilate l (l • f)) * (1+l/r)^m * (1+r/l) ≤
      144^(m+2) * u^(122+(m+2)) * normAmp (weightAmp (labelWeight (m+2)) f) := by
  intro r u
  let x := normAmp (idealColourLocalCenter w i (dilate l (l • f)))
  let F := normAmp (weightAmp (labelWeight (m+2)) f)
  have hr : 0 < r := zero_lt_one.trans_le (idealColourCut_radius_one w i)
  have hu : 0 ≤ u := zero_le_one.trans (idealColourCut_stage w i).1
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hBase : 1+l/r ≤ 1+6*l/r := by
    have hRatio := div_nonneg hl.le hr.le
    rw [show 6*l/r = 6*(l/r) by ring]
    linarith
  have hPow : (1+l/r)^(m+1) ≤ (1+6*l/r)^(m+2) :=
    (pow_le_pow_left₀ (by positivity) hBase (m+1)).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) (Nat.le_succ _))
  have hCenter : (1+6*l/r)^(m+2)*x ≤ l*(144*u)^(m+2)*F := (middle_center w i (m+2) hl hf hw).1
  have hRatios : r⁻¹ * (1+r/l) = l⁻¹ * (1+l/r) := by
    field_simp [hr.ne', hl.ne']
    ring
  change u^122 * r⁻¹ * x * (1+l/r)^m * (1+r/l) ≤ 144^(m+2) * u^(122+(m+2)) * F
  calc
    _ = (u^122/l) * ((1+l/r)^(m+1)*x) := by
      rw [pow_succ (1+l/r) m, div_eq_mul_inv (u^122) l]
      calc
        _ = u^122 * (r⁻¹ * (1+r/l)) * ((1+l/r)^m*x) := by ring
        _ = _ := by rw [hRatios]; ring
    _ ≤ (u^122/l) * (l*(144*u)^(m+2)*F) := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hPow hx).trans hCenter) (by positivity)
    _ = _ := by
      rw [mul_pow, pow_add u 122 (m+2)]
      field_simp [hl.ne']

end QG.Scalar.Dynamics.Einstein
