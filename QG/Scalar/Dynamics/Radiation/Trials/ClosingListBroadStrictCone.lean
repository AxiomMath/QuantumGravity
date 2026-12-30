import QG.Scalar.Fields.Newton.Activation.NewtonStrictCone
import QG.Scalar.Geometry.Flow.ScaleLimit
import QG.Scalar.Geometry.Flow.WordNorm
import QG.Scalar.Laboratory.Newton.Flow.NewtonOrderedPlateau
import QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalEndpointCentre

/-! Strictness of the free cone and its stability under normalized convergence. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields
open QG.Scalar.Geometry.Dirichlet (ae_of_ampLp_eq xNorm_zero_eq_normAmp)
open private flux_component from QG.Scalar.Laboratory.Newton.Flow.NewtonOrderedPlateau
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private endpoint_flux_smul endpoint_energy_charge_tendsto
  from QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalEndpointCentre

set_option autoImplicit false

/-- An amplitude with nonzero `L²` class lies strictly inside the free cone. -/
theorem broad_strict_cone {Y : Amp} (hY : Amplitude Y) (hne : ¬ Y =ᵐ[volume] 0) :
    ‖flux Y‖ < normAmp Y^2 := by
  have hPos : 0 < normAmp Y := by
    rw [← ampLp_norm hY]
    refine norm_pos_iff.mpr fun hz => hne ?_
    exact ae_of_ampLp_eq hY zero_amplitude (hz.trans ampLp_zero.symm)
  have hStrict := newton_strict_cone hY hPos
  dsimp only at hStrict
  rw [← flux_component hY 0, ← flux_component hY 1, ← flux_component hY 2,
    ← show ‖flux Y‖ ^ 2 = flux Y 0 ^ 2 + flux Y 1 ^ 2 + flux Y 2 ^ 2 by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]] at hStrict
  exact lt_of_not_ge fun hge =>
    (not_lt_of_ge (pow_le_pow_left₀ (sq_nonneg (normAmp Y)) hge 2)) hStrict

/-- A nonzero limit of the normalized amplitudes gives an eventual positive
cone defect at the square of the original strength. -/
theorem broad_strict_tail {b : ℕ → ℝ} {y : ℕ → Amp} {Y : Amp}
    (hb : ∀ᶠ n in atTop, b n ≠ 0) (hy : ∀ n, Amplitude (y n))
    (hY : Amplitude Y) (hne : ¬ Y =ᵐ[volume] 0)
    (h : Tendsto (fun n => normAmp ((b n)⁻¹ • y n - Y)) atTop (𝓝 0)) :
    ∃ η > (0 : ℝ), ∀ᶠ n in atTop, η * (b n)^2 ≤ xNorm 0 (y n)^2 - ‖flux (y n)‖ := by
  let z (n : ℕ) := (b n)⁻¹ • y n
  have hz (n : ℕ) : Amplitude (z n) := line_valid (hy n) _
  let δ := normAmp Y ^ 2 - ‖flux Y‖
  have hδ : 0 < δ := sub_pos.mpr (broad_strict_cone hY hne)
  let η := δ / 2
  refine ⟨η, half_pos hδ, ?_⟩
  have hCharge := endpoint_energy_charge_tendsto hz hY h
  have hLimit : Tendsto (fun n => normAmp (z n)^2 - ‖flux (z n)‖) atTop (𝓝 δ) :=
    hCharge.fst_nhds.sub hCharge.snd_nhds.norm
  have hBound := (tendsto_order.mp hLimit).1 η (half_lt_self hδ)
  filter_upwards [hb, hBound] with n hbn hn
  have hScale : y n = b n • z n := (smul_inv_smul₀ hbn _).symm
  rw [hScale, xNorm_zero_eq_normAmp, normAmp_real_smul _ (hz n), mul_pow, sq_abs,
    endpoint_flux_smul, norm_smul, Real.norm_of_nonneg (sq_nonneg (b n)), ← mul_sub]
  exact (mul_le_mul_of_nonneg_right hn.le (sq_nonneg _)).trans_eq (mul_comm _ _)

end QG.Scalar.Dynamics.Radiation
