import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationMaskContraction

/-! Strong continuity of the masked Riesz vector on fixed inputs. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson
open private shearScale shear_scale_pos shear_frame_norm shear_norm_le from QG.Scalar.Laboratory.Newton.Shear.NewtonShearRiesz
open private orbitMaskedSymbol orbit_spin_sum_real_le from QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationMaskRiesz
open private orbit_mask_spin_contraction from QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationMaskContraction

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Pointwise convergence of bounded masks gives norm convergence of the contraction
on each fixed pair of real-frame inputs. -/
theorem orbit_mask_riesz_strong (c : Constants) (u v : realFrameSpace) {M : ℕ → OrbitMask} {N : OrbitMask}
    (h : ∀ k, Tendsto (fun n => (M n).value k) atTop (𝓝 (N.value k))) :
    Tendsto (fun n => orbitMaskRiesz c (M n) u v) atTop (𝓝 (orbitMaskRiesz c N u v)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let S : ℝ := Fintype.card (Spins 3)
  have hS : 0 ≤ S := Nat.cast_nonneg _
  let δ := (ε / 2) / (shearScale * (S + 1))
  have hDen : 0 < shearScale * (S + 1) := mul_pos shear_scale_pos (by linarith)
  have hδ : 0 < δ := div_pos (half_pos hε) hDen
  have hPrice : shearScale * (S * δ) ≤ ε / 2 := by
    calc
      _ ≤ shearScale * ((S + 1) * δ) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by linarith : S ≤ S + 1) hδ.le) shear_scale_pos.le
      _ = _ := by rw [← mul_assoc, mul_comm _ δ]; exact div_mul_cancel₀ _ hDen.ne'
  have hLimit (a : Spins 3) :=
    orbit_mask_spin_contraction c h a (frameRep_real u).1 (frameRep_real v).1 δ hδ
  filter_upwards [eventually_all.mpr hLimit] with n hn
  rw [dist_eq_norm]
  let x := orbitMaskRiesz c (M n) u v - orbitMaskRiesz c N u v
  let I (C : OrbitMask) (a : Spins 3) := ∫ p, spinTriple (a 0) (a 1) (a 2)
    (fun k => orbitMaskedSymbol c C k a) (frameRep u) (frameRep v) (frameRep x) p
  have hSpin (a : Spins 3) : ‖I (M n) a - I N a‖ ≤ δ * ‖x‖ := by
    simpa only [I, shear_frame_norm] using hn a (frameRep_real x).1
  have hInner : ⟪x, x⟫_ℝ = shearScale * (∑ a, (I (M n) a - I N a)).re := by
    change ⟪orbitMaskRiesz c (M n) u v - orbitMaskRiesz c N u v, x⟫_ℝ = _
    rw [inner_sub_left, orbit_mask_riesz_inner, orbit_mask_riesz_inner]
    change shearScale * (∑ a, I (M n) a).re - shearScale * (∑ a, I N a).re = _
    rw [← mul_sub, ← Complex.sub_re, ← Finset.sum_sub_distrib]
  have hNorm : ‖x‖ ≤ ε / 2 := by
    apply shear_norm_le (half_pos hε).le
    rw [hInner]
    calc
      _ ≤ shearScale * (S * (δ * ‖x‖)) :=
        mul_le_mul_of_nonneg_left (orbit_spin_sum_real_le hSpin) shear_scale_pos.le
      _ = (shearScale * (S * δ)) * ‖x‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hPrice (norm_nonneg _)
  exact hNorm.trans_lt (half_lt_self hε)

end QG.Scalar.Dynamics.Einstein
