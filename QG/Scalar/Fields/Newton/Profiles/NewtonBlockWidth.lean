import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialShellCompression
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedTransfer

/-! Free-energy transfer of the compressed coarse trial perturbation. -/

noncomputable section

open Set

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Scattering
open private shell_mul_energyCut_zero from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialShellCompression
open private finsetSum from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedTransfer

set_option autoImplicit false

/-- Each contributing shell has dyadic scale at most (64 b / a).
The quadratic trial correction spends at most twice the resulting width. -/
theorem newton_block_width {c : Constants} (x : Realized c) {C : ℕ → Op x.H} {a ζ : ℝ}
    (D : TrialShellBounds x.F.energy C a ζ) {K : ℝ} (hK : 0 < K)
    (hTransfer : ∀ j, TrialTransferUp x.F.energy (C j) (K * Real.sqrt ((2 : ℝ) ^ j))) :
    ∃ R > (0 : ℝ), ∀ b > (0 : ℝ), ∀ s : ℝ,
      TrialTransferUp x.F.energy
        (coarseTrialEnergy x b (D.compression (32 * b)) s - coarseFreeEnergy x b)
        (R * Real.sqrt b) := by
  let R := 2 * K * Real.sqrt (64 / a)
  have hScale : 0 < 64 / a := div_pos (by norm_num) D.scale_pos
  have hR : 0 < R := mul_pos (mul_pos (by norm_num) hK) (Real.sqrt_pos.2 hScale)
  refine ⟨R, hR, ?_⟩
  intro b hb s
  let w := K * Real.sqrt (64 / a) * Real.sqrt b
  have hw : 0 ≤ w := mul_nonneg (mul_nonneg hK.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  let P := x.F.energy.P (Iic (32 * b))
  have hP : TrialTransferUp x.F.energy P 0 := by
    apply TrialTransferUp.of_commutes
    intro t
    change x.F.energy.P (Iic (32 * b)) * x.F.energy.P (Iic t) =
      x.F.energy.P (Iic t) * x.F.energy.P (Iic (32 * b))
    rw [← x.F.energy.inter _ _ measurableSet_Iic measurableSet_Iic,
      ← x.F.energy.inter _ _ measurableSet_Iic measurableSet_Iic, inter_comm]
  have hCompressed : TrialTransferUp x.F.energy (D.compression (32 * b)) w := by
    unfold TrialShellBounds.compression
    apply finsetSum
    intro j _
    change TrialTransferUp x.F.energy (P * C j * P) w
    by_cases hHigh : 32 * b < a * (2 : ℝ) ^ j / 2
    · have hZero : C j * P = 0 := shell_mul_energyCut_zero D hHigh
      rw [mul_assoc, hZero, mul_zero]
      exact TrialTransferUp.zero _ _
    · have hDyad : (2 : ℝ) ^ j ≤ (64 / a) * b := by
        rw [show 64 / a * b = 64 * b / a by ring, le_div_iff₀ D.scale_pos]
        linarith only [le_of_not_gt hHigh]
      have hWidth : K * Real.sqrt ((2 : ℝ) ^ j) ≤ w := by
        dsimp only [w]
        rw [mul_assoc, ← Real.sqrt_mul hScale.le]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hDyad) hK.le
      have hShell := (hTransfer j).mono hWidth
      simpa only [add_zero, zero_add] using (hP.mul hShell).mul hP
  let B := D.compression (32 * b)
  have hPerturbation : coarseTrialEnergy x b B s - coarseFreeEnergy x b =
      B + s • (B * B) := by
    unfold coarseTrialEnergy
    rw [← Complex.coe_smul]
    abel
  rw [hPerturbation]
  have hDouble : w + w = R * Real.sqrt b := by
    dsimp only [w, R]
    ring
  rw [← hDouble]
  exact (hCompressed.mono (le_add_of_nonneg_right hw)).add
    ((hCompressed.mul hCompressed).smulReal s)

end QG.Scalar.Fields
