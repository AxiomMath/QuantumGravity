import QG.Scalar.Integration.Propagation.RegisteredQuietExterior
import QG.Scalar.Integration.Propagation.RegisteredQuietTail
import QG.Scalar.Fields.Returns.Sharp.SharpReturnFixedScaleGraphs
import QG.Scalar.Integration.Calibration.SelectedCutGate

/-! V, comparison. Use the full scaled distribution on the threshold
read. Only the high comoving frequencies of the ordinary displacement
enter the graph bound at order three times the desired decay. -/

noncomputable section

open Filter Set MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace Classical Topology

namespace QG.Scalar.Integration.RegisteredQuiet

open ScalarModel ScalarModel.BH
open Boson Recognition Fields QG.Spectral
open private mass_pos from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph
open private length_pos from QG.Scalar.Integration.Propagation.RegisteredQuietExterior

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {R : ℝ}

private theorem threshold (hR : 0 ≤ R) (n : ℕ) (M B : ℝ) :
    ((c.mass * R ^ (1/3:ℝ)) ^ (3*n))⁻¹ * (M ^ (3*n) * B) =
      R⁻¹ ^ n * (M / c.mass) ^ (3*n) * B := by
  have h : (R ^ (1/3:ℝ)) ^ 3 = R := by
    rw [← Real.rpow_mul_natCast hR]
    norm_num
  rw [mul_pow, pow_mul (R ^ (1/3:ℝ)), h,
    div_pow, div_eq_mul_inv, mul_inv_rev, inv_pow R n]
  ring

variable (S : Sectors x.H) (hF : x.F = S.fock c.hbar)

include hF in
theorem scaled_band (n : ℕ) :
    ∃ D > (0:ℝ), ∀ {R : ℝ}, 1 ≤ R → 1 ≤ R * c.length → ∀ {f : Amp},
      Amplitude f → Amplitude (weightAmp (labelWeight (3*n+5)) f) →
      ∀ {v w : x.H.E}, Graph ((S.fock c.hbar).energy.power ((3*n:ℕ):ℝ)) v w →
        let L := R * c.length
        let F := c.length * normAmp (weightAmp (labelWeight (3*n+5)) f)
        let M := (1 + D * F + c.hbar * F ^ 2) / c.mass
        ‖bandCut c S R (S.scaling L (S.displacement (L • f) v))‖ ≤
          R⁻¹ ^ n * M ^ (3*n) * ‖w‖ := by
  obtain ⟨D, hD, hP⟩ := ordinaryDisplacement_powerPolynomial c.quantum S (3*n)
  refine ⟨D, hD, ?_⟩
  intro R hR hL f hf hw v w hv L F M
  let g := truncated c R f
  let Y := S.scaling L (S.displacement g v)
  let G := normAmp (weightAmp (labelWeight (3*n+2)) g)
  let q (z : ℝ) := 1 + D * z + c.hbar * z ^ 2
  have h₀ : 0 < L := zero_lt_one.trans_le hL
  have hR₀ := zero_lt_one.trans_le hR
  obtain ⟨ha, hsize⟩ := truncated_weight c hR hf (3*n+2) hw
  have hg := truncated_valid c R hf
  obtain ⟨u, hu, hup⟩ := hP hg ha hv
  obtain ⟨z, hz, hzp⟩ := sharpReturn_scaling_power c S h₀ (Nat.cast_nonneg _) hu
  rw [max_eq_left (inv_le_one_of_one_le₀ hL), Real.one_rpow, one_mul] at hzp
  have hG : 0 ≤ G := Real.sqrt_nonneg _
  have hGF : G ≤ F := hsize
  have hquant := c.quantum
  have hq : q G ≤ q F := by unfold q; gcongr
  have hs : ‖z‖ ≤ q F ^ (3*n) * ‖w‖ :=
    hzp.trans (hup.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (show 0 ≤ q G by unfold q; positivity) hq _) (norm_nonneg w)))
  have ht : 0 < c.mass * R ^ (1/3:ℝ) := mul_pos mass_pos (Real.rpow_pos_of_pos hR₀ _)
  rw [scaled_truncate c S hR hf v]
  calc
    _ ≤ ‖x.F.energy.P (Ici (c.mass * R ^ (1/3:ℝ))) Y‖ := high S hF R Y
    _ ≤ ((c.mass * R ^ (1/3:ℝ)) ^ (3*n))⁻¹ * ‖z‖ := by
      rw [hF]
      exact ordinary_tail (S.fock c.hbar).energy ht hz
    _ ≤ ((c.mass * R ^ (1/3:ℝ)) ^ (3*n))⁻¹ * (q F ^ (3*n) * ‖w‖) :=
      mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr (pow_nonneg ht.le _))
    _ = _ := threshold hR₀.le n (q F) ‖w‖

end QG.Scalar.Integration.RegisteredQuiet
