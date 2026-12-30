import QG.Scalar.Measurements.Area.Exterior.ShellProfile

/-! Window support and the scalar factor in the rescaled mixed coefficient. -/

noncomputable section

open QG.ScalarModel QG.Boson QG.Boson.Removal QG.Scalar.Binding.ReceiptWickExteriorSlice
open QG.Scalar.Measurements.Area.LowBlock

namespace QG.Scalar.Measurements.Area.Exterior

open private screenedRatio_smul from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptWickExteriorSlice

private theorem otherShellLeg (k x : Space3) : -x-(-k-x) = k := by abel

private theorem shell_windows_radii {k x : Space3}
    (hx : firstWindow x ≠ 0) (hy : secondWindow (-k-x) ≠ 0) :
    1/4 < ‖k‖ ∧ ‖k‖ < 2 ∧ 0 < ‖x‖ ∧ 0 < ‖-k-x‖ := by
  have hk := windows_output_ring hx hy
  rw [otherShellLeg] at hk
  exact ⟨hk.1, hk.2, by linarith [(firstWindow_ring hx).1],
    by linarith [(secondWindow_ring hy).1]⟩

private theorem screenedRatio_otherLeg (k x : Space3) (i l : Axis) :
    screenedRatio x k i l = screenedRatio x (-k-x) i l := by
  unfold screenedRatio
  rw [otherShellLeg, show -x-k = -k-x by abel]
  congr 2 <;> ring

private theorem shellGenRadius {t : ℝ} (ht : 0 < t) (s : ℕ) (k : Space3) :
    ‖t • k‖^s / Real.sqrt ‖t • k‖ =
      (t^s / Real.sqrt t) * (‖k‖^s / Real.sqrt ‖k‖) := by
  rw [norm_smul_of_nonneg ht.le, mul_pow, Real.sqrt_mul ht.le, mul_div_mul_comm]

private theorem shellDirection {t : ℝ} (ht : 0 < t) (k : Space3) :
    ‖t • k‖⁻¹ • (t • k) = ‖k‖⁻¹ • k := by
  rw [norm_smul_of_nonneg ht.le, mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ ht.ne', mul_one]

private theorem shell_ratio_unit {k x : Space3} (hx : firstWindow x ≠ 0)
    (hy : secondWindow (-k-x) ≠ 0) (s : ℕ) (i l : Axis) :
    screenedRatio x (-k-x) i l * (‖k‖^s / Real.sqrt ‖k‖) *
      firstWindow x * secondWindow (-k-x) =
      -(pairWeight k x * (‖k‖^s / ‖k‖) * (x i * x l)) := by
  obtain ⟨hk,_,hx',hy'⟩ := shell_windows_radii hx hy
  have hk' : 0 < ‖k‖ := by linarith
  have hXY : 0 < Real.sqrt (‖x‖ * ‖-k-x‖) := Real.sqrt_pos.mpr (mul_pos hx' hy')
  have hK : 0 < Real.sqrt ‖k‖ := Real.sqrt_pos.mpr hk'
  have hSum : 0 < ‖x‖ + ‖-k-x‖ + ‖k‖ := by positivity
  rw [screenedRatio, otherShellLeg, Real.sqrt_mul (by positivity : 0 ≤ ‖x‖ * ‖-k-x‖),
    pairWeight]
  field_simp [hXY.ne', hK.ne', hk'.ne', hSum.ne']
  rw [Real.sq_sqrt (norm_nonneg k)]

private theorem shell_scale_factor {t : ℝ} (ht : 0 < t) (s : ℕ) :
    (Real.sqrt t)⁻¹ * ((t * Real.sqrt t)⁻¹ * (t * Real.sqrt t)⁻¹) *
      (t^s / Real.sqrt t) = t^s / t^4 := by
  rw [← mul_inv, ← pow_two]
  simp only [mul_pow, Real.sq_sqrt ht.le]
  calc
    _ = ((Real.sqrt t)^2)⁻¹ * (t^2*t)⁻¹ * t^s := by
      rw [div_eq_mul_inv, pow_two (Real.sqrt t), mul_inv_rev]
      ring
    _ = _ := by
      rw [Real.sq_sqrt ht.le, ← mul_inv, show t*(t^2*t) = t^4 by ring, div_eq_mul_inv, mul_comm]

private theorem shell_ratio_scaled {t : ℝ} (ht : 0 < t) {k x : Space3}
    (hx : firstWindow x ≠ 0) (hy : secondWindow (-k-x) ≠ 0) (s : ℕ) (i l : Axis) :
    screenedRatio (t • x) (t • (-k-x)) i l *
      (t * Real.sqrt t)⁻¹ * (t * Real.sqrt t)⁻¹ * (‖t • k‖^s / Real.sqrt ‖t • k‖) *
      firstWindow x * secondWindow (-k-x) =
      -(t^s / t^4) * (pairWeight k x * (‖k‖^s / ‖k‖)) * (x i * x l) := by
  rw [screenedRatio_smul ht, shellGenRadius ht]
  calc
    _ = ((Real.sqrt t)⁻¹ * ((t * Real.sqrt t)⁻¹ * (t * Real.sqrt t)⁻¹) *
      (t^s / Real.sqrt t)) *
      (screenedRatio x (-k-x) i l * (‖k‖^s / Real.sqrt ‖k‖) *
        firstWindow x * secondWindow (-k-x)) := by ring
    _ = _ := by rw [shell_scale_factor ht, shell_ratio_unit hx hy]; ring

end QG.Scalar.Measurements.Area.Exterior
