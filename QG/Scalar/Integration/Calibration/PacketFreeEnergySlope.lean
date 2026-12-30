import QG.Scalar.Geometry.Flow.ScaleLimit
import QG.Scalar.Geometry.Normalization.DifferenceCalculus
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Free-energy regularity and relative slope along the physical packet. -/

noncomputable section

open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH Boson Canonical.BH.Calibration
open QG.Scalar.Geometry.Dirichlet QG.Scalar.Geometry.DifferenceProof

local instance : InnerProductSpace ℝ RealFrameAmbient :=
  InnerProductSpace.rclikeToReal ℂ RealFrameAmbient

/-- The scaled free energy has a uniform relative derivative bound on
every packet segment with a positive lower energy and bounded order-six
packet direction. The norm is the original Fourier Lebesgue norm. -/
theorem packetFreeEnergy_regular_relativeSlope {y v : Amp}
    (hy : SmoothEnergy y) (hv : SmoothEnergy (toEnergy units v))
    {B e R t : ℝ} (hB : xNorm 6 (toEnergy units v) ≤ B)
    (he : 0 < e) (hLow : e ≤ e₀ (packet y v t)) (hR : 0 < R) :
    ContDiff ℝ 2 (fun s => R * e₀ (packet y v s)) ∧
    |deriv (fun s => R * e₀ (packet y v s)) t| ≤
      (2 * B / Real.sqrt e) * (R * e₀ (packet y v t)) := by
  obtain ⟨hyAmp, _⟩ := amplitude_norm_of_order (hy 0)
  obtain ⟨hvAmp, hvSize⟩ := amplitude_norm_of_order (hv 6)
  let w := ampLp (toEnergy units v)
  let z (s : ℝ) := ampLp y + s • w
  have hE (s : ℝ) : e₀ (packet y v s) = ‖z s‖ ^ 2 := by
    rw [e₀, packet, ← ampLp_norm (amplitude_add hyAmp (amplitudeReal s hvAmp)),
      ampLp_add hyAmp (amplitudeReal s hvAmp), real_smul_amp s,
      ampLp_smul _ hvAmp]
    rfl
  have hZ : HasDerivAt z w t := by
    simpa only [z, id_eq, one_smul] using
      (((hasDerivAt_id t).smul_const w).const_add (ampLp y))
  have hCd : ContDiff ℝ 2 z := by
    dsimp [z]
    fun_prop
  have hW : ‖w‖ ≤ B := by
    rw [show ‖w‖ = normAmp (toEnergy units v) from ampLp_norm hvAmp]
    exact hvSize.trans hB
  have hLow' : Real.sqrt e ≤ ‖z t‖ := by
    rw [hE] at hLow
    simpa only [Real.sqrt_sq (norm_nonneg (z t))] using Real.sqrt_le_sqrt hLow
  have hS : 0 < Real.sqrt e := Real.sqrt_pos.2 he
  refine ⟨?_, ?_⟩
  · have hNorm : ContDiff ℝ 2 (fun s => ‖z s‖ ^ 2) :=
      (contDiff_norm_sq ℂ).comp hCd
    have hPath : (fun s => R * e₀ (packet y v s)) = (fun s => R • ‖z s‖ ^ 2) :=
      funext fun s => congrArg (R * ·) (hE s)
    rw [hPath]
    exact hNorm.const_smul R
  · simp only [hE]
    rw [(hZ.norm_sq.const_mul R).deriv, abs_mul, abs_of_pos hR, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ ≤ R * (2 * (‖z t‖ * ‖w‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (z t) w) (by norm_num)) hR.le
      _ ≤ R * (2 * (‖z t‖ * B)) := by gcongr
      _ ≤ (2 * B / Real.sqrt e) * (R * ‖z t‖ ^ 2) := by
        have hB₀ : 0 ≤ B := (norm_nonneg w).trans hW
        rw [div_mul_eq_mul_div]
        apply (le_div_iff₀ hS).2
        calc
          _ = (R * (2 * B) * ‖z t‖) * Real.sqrt e := by ring
          _ ≤ (R * (2 * B) * ‖z t‖) * ‖z t‖ := by gcongr
          _ = _ := by ring

end QG.Scalar.Integration
