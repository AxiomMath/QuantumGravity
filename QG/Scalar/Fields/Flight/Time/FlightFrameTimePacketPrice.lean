import QG.Scalar.Fields.Flight.Time.FlightFrameTimeMassPrice
import QG.Scalar.Fields.Flight.Time.FlightFrameTimePacket

/-! The mass-kernel test is bounded by the weighted Fourier gradient. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson MeasureTheory QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

open private radial_frequency_axis_sum from QG.Scalar.Geometry.Radial.Evolution.RadialHomogeneousSpectrumPrice

set_option autoImplicit false

theorem flight_frame_time_packet_price (n : ℕ) :
    ∃ p : ℕ, ∃ C ≥ (0:ℝ), ∀ (d : Space3 → ℂ) (g : Axis → FourierLp),
    (∀ i : Axis, ⇑(g i) =ᵐ[volume] fun k =>
      (((bracket k)^n)⁻¹ : ℝ) * derivWeight i d k) →
    ∀ (ξ : Space3) (f : Space3 → ℂ), (∀ k, ‖f k‖ ≤ (1+‖k‖) * ‖d k‖) →
      ‖flightFrameTimePacket f ξ‖ ≤ C * (1+‖ξ‖)^p * (∑ i, ‖g i‖) := by
  obtain ⟨p, C, hC, hMass⟩ := flight_frame_time_mass_price (n+1)
  refine ⟨p, 2*C, mul_nonneg (by norm_num) hC, ?_⟩
  intro d g hg ξ f hf
  let w (k : Space3) := (bracket k)^(n+1) * |flightFrameTimeMass k 1 ξ| * ‖k‖⁻¹
  have hw (k : Space3) : 0 ≤ w k := by dsimp only [w]; unfold bracket; positivity
  have hW : MemLp w 2 volume ∧ lpNorm w 2 volume ≤ C * (1+‖ξ‖)^p := hMass ξ
  let P (i : Axis) (k : Space3) := w k * ‖g i k‖
  have hP₀ (i : Axis) (k : Space3) : 0 ≤ P i k := mul_nonneg (hw k) (norm_nonneg _)
  have hG (i : Axis) : MemLp (fun k => ‖g i k‖) 2 volume := (Lp.memLp (g i)).norm
  have hP (i : Axis) : MemLp (P i) 1 volume := hW.1.smul (hG i)
  have hPrice (i : Axis) : (∫ k, P i k) ≤ lpNorm w 2 volume * ‖g i‖ := by
    have hInt : lpNorm (P i) 1 volume = ∫ k, P i k := by
      rw [lpNorm_one_eq_integral_norm (hP i).aestronglyMeasurable]
      simp_rw [Real.norm_of_nonneg (hP₀ i _)]
    have hNorm : lpNorm (fun k => ‖g i k‖) 2 volume = ‖g i‖ := by
      rw [lpNorm_norm (Lp.aestronglyMeasurable (g i)), ← toReal_eLpNorm, ← Lp.norm_def]
    rw [← hInt, ← hNorm, ← toReal_eLpNorm, ← toReal_eLpNorm, ← toReal_eLpNorm, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono
      (ENNReal.mul_ne_top hW.1.eLpNorm_ne_top (hG i).eLpNorm_ne_top)
      (eLpNorm_smul_le_mul_eLpNorm hW.1.aestronglyMeasurable (hG i).aestronglyMeasurable)
  have hInt (i : Axis) : Integrable (P i) := memLp_one_iff_integrable.mp (hP i)
  have hDom : ∀ᵐ k ∂volume, ‖(flightFrameTimeMass k 1 ξ : ℂ) * f k‖ ≤ 2 * ∑ i, P i k := by
    filter_upwards [ae_all_iff.mpr hg, Measure.ae_ne (volume : Measure Space3) (0 : Space3)]
      with k hk hne
    have hb (i : Axis) : (bracket k)^n * ‖g i k‖ = ‖derivWeight i d k‖ := by
      have hPower : 0 < (bracket k)^n := by unfold bracket; positivity
      rw [hk i, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hPower),
        ← mul_assoc, mul_inv_cancel₀ hPower.ne', one_mul]
    have hGrad : ‖k‖ * ‖d k‖ ≤ (bracket k)^n * ∑ i, ‖g i k‖ := by
      rw [Finset.mul_sum]
      simp_rw [hb]
      simp only [derivWeight, norm_mul, Complex.norm_I, Complex.norm_real, mul_one, ← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (radial_frequency_axis_sum k) (norm_nonneg _)
    have hKNorm : 0 < ‖k‖ := norm_pos_iff.mpr hne
    have hD : ‖d k‖ ≤ ‖k‖⁻¹ * ((bracket k)^n * ∑ i, ‖g i k‖) := by
      rw [← div_eq_inv_mul]
      exact (le_div_iff₀ hKNorm).mpr ((mul_comm _ _).trans_le hGrad)
    have hBracket : 1+‖k‖ ≤ 2 * bracket k := by
      have h₁ : 1 ≤ bracket k := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
      have h₂ : ‖k‖ ≤ bracket k := (Real.le_sqrt (norm_nonneg _) (by positivity)).2
        (le_add_of_nonneg_left zero_le_one)
      linarith only [h₁, h₂]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ |flightFrameTimeMass k 1 ξ| * ((1+‖k‖) * ‖d k‖) :=
        mul_le_mul_of_nonneg_left (hf k) (abs_nonneg _)
      _ ≤ |flightFrameTimeMass k 1 ξ| *
          ((2 * bracket k) * (‖k‖⁻¹ * ((bracket k)^n * ∑ i, ‖g i k‖))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hBracket hD (norm_nonneg _) (by unfold bracket; positivity)) (abs_nonneg _)
      _ = 2 * ∑ i, P i k := by
        simp only [P, ← Finset.mul_sum, w, pow_succ]
        ring
  have hMajor : Integrable (fun k => 2 * ∑ i, P i k) :=
    (integrable_finsetSum Finset.univ (fun i _ => hInt i)).const_mul 2
  rw [flightFrameTimePacket]
  calc
    _ ≤ ∫ k, 2 * ∑ i, P i k := norm_integral_le_of_norm_le hMajor hDom
    _ = 2 * ∑ i, ∫ k, P i k := by rw [integral_const_mul, integral_finsetSum _ (fun i _ => hInt i)]
    _ ≤ 2 * ∑ i, lpNorm w 2 volume * ‖g i‖ :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hPrice i) (by norm_num)
    _ = 2 * lpNorm w 2 volume * ∑ i, ‖g i‖ := by rw [← Finset.mul_sum, mul_assoc]
    _ ≤ 2*C * (1+‖ξ‖)^p * ∑ i, ‖g i‖ := by
      rw [mul_assoc 2 C]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hW.2 (by norm_num)) (Finset.sum_nonneg fun i _ => norm_nonneg _)

end QG.Scalar.Fields
