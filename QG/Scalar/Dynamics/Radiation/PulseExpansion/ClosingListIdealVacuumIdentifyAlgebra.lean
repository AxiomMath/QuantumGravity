import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftRestore
import QG.Scalar.Fields.Returns.Closing.RareReturnChartTail

/-! A single positive-strength test recovers the transverse vacuum column. -/
noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields
open private coherent_vacuum_distance from QG.Scalar.Fields.Returns.Closing.RareReturnChartTail
open private softRestore_pair from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftRestore

set_option autoImplicit false

variable {H : Hilbert}

/-- The vacuum component determines the phase to the same absolute accuracy. -/
private theorem idealVacuumIdentify_phase
    {Ω a Y : H.E} (hΩ : ‖Ω‖ = 1) (ha : ⟪Ω,a⟫_ℂ = 0) (hY : ⟪Ω,Y⟫_ℂ = 0)
    {t e : ℝ} (ht : 0 < t) {q : ℂ}
    (h : ‖q • (Ω+(t:ℂ) • a) - (Ω+(t:ℂ) • Y)‖ ≤ e*t)
    (hSmall : t*‖a‖ ≤ 1) : ‖Y-a‖ ≤ 3*e := by
  have hself : ⟪Ω,Ω⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hΩ]; norm_num
  have hPhase : ‖q-1‖ ≤ e*t := by
    have hPair := norm_inner_le_norm (𝕜 := ℂ) Ω (q • (Ω+(t:ℂ) • a) - (Ω+(t:ℂ) • Y))
    simp only [inner_sub_right, inner_smul_right, inner_add_right, hself, ha, hY,
      mul_zero, add_zero, mul_one, hΩ, one_mul] at hPair
    exact hPair.trans h
  have hCol : ‖Ω+(t:ℂ) • a‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [hΩ, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.le]
    linarith
  have hDiff : ‖((t:ℂ) • (Y-a))‖ ≤ 3*e*t := by
    rw [show (t:ℂ) • (Y-a) =
        (Ω+(t:ℂ) • Y) - q • (Ω+(t:ℂ) • a) + (q-1) • (Ω+(t:ℂ) • a) by
      rw [sub_smul, one_smul, smul_sub]
      abel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_sub_rev (Ω+(t:ℂ) • Y), norm_smul]
    have hP : ‖q-1‖ * ‖Ω+(t:ℂ) • a‖ ≤ (e*t)*2 :=
      mul_le_mul hPhase hCol (norm_nonneg _) ((norm_nonneg _).trans hPhase)
    linarith
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.le] at hDiff
  exact le_of_mul_le_mul_left (hDiff.trans_eq (mul_comm _ _)) ht

/-- The true tangent is close to a two-particle column, so removing the
ordinary displacement only costs its size on the vacuum and that column. -/
private theorem idealVacuumIdentify_displacement (S : Sectors H) {g : Amp} (hg : Amplitude g)
    {v a : H.E} (hv : ∀ m ≠ 2, S.wave m v =ᵐ[volume] 0) {t : ℝ} (ht : 0 ≤ t) :
    ‖S.displacement g (S.vac+(t:ℂ) • a) - (S.vac+(t:ℂ) • a)‖ ≤
      normAmp g + t*(2*‖a-v‖ + 54*normAmp g*‖v‖) := by
  let D := S.displacement g
  have hPair : ‖D v-v‖ ≤ 54*normAmp g*‖v‖ := by
    simpa only [D, one_smul, mul_one] using softRestore_pair S hg hv (s := 1) zero_le_one
  have hMove : ‖D a-a‖ ≤ 2*‖a-v‖+54*normAmp g*‖v‖ := by
    rw [show D a-a = D (a-v) + (D v-v) - (a-v) by rw [map_sub]; abel]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    rw [D.norm_map]
    linarith
  change ‖D (S.vac+(t:ℂ) • a) - (S.vac+(t:ℂ) • a)‖ ≤ _
  rw [map_add, map_smul, show D S.vac+(t:ℂ) • D a - (S.vac+(t:ℂ) • a) =
      (D S.vac-S.vac)+(t:ℂ) • (D a-a) by rw [smul_sub]; abel]
  refine (norm_add_le _ _).trans (add_le_add (coherent_vacuum_distance S hg) ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht]
  exact mul_le_mul_of_nonneg_left hMove ht

end QG.Scalar.Dynamics.Radiation
