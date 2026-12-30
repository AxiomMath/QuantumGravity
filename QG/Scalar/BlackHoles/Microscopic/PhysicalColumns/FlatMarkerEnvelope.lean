import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkerComovingScales

/-! A fixed smooth radial plateau, normalized in the original centre law. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open scoped Classical ContDiff

namespace QG.Scalar.Microscopic.FlatMarkerEnvelope

open QG.Scalar.Laboratory

def plateau (z : Space3) : ℝ :=
  Real.smoothTransition ((1 - ‖z‖ ^ 2) / (3 / 4))

theorem plateau_smooth : ContDiff ℝ ∞ plateau :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)

theorem plateau_one {z : Space3} (hz : ‖z‖ ≤ 1 / 2) : plateau z = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have hSq := pow_le_pow_left₀ (norm_nonneg z) hz 2
  linarith

theorem plateau_zero {z : Space3} (hz : 1 ≤ ‖z‖) : plateau z = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have hSq := pow_le_pow_left₀ (zero_le_one : (0 : ℝ) ≤ 1) hz 2
  linarith

theorem plateau_compact : HasCompactSupport plateau := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space3) 1)
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  exact
    (le_of_not_ge fun hz' => hz (plateau_zero hz'))

private theorem plateau_sq_integrable :
    Integrable (fun z => plateau z ^ 2) :=
  (plateau_smooth.continuous.pow 2).integrable_of_hasCompactSupport
    (by simpa only [pow_two] using plateau_compact.mul_right (f := plateau))

def envelopeMass (ρ : ℝ) : ℝ := ∫ z : Space3, plateau (ρ⁻¹ • z) ^ 2

theorem envelopeMass_scale {ρ : ℝ} (hρ : 0 < ρ) :
    envelopeMass ρ = ρ ^ 3 * envelopeMass 1 := by
  let f (z : Space3) := plateau z ^ 2
  rw [show envelopeMass ρ = ∫ z, f (ρ⁻¹ • z) from rfl,
    Measure.integral_comp_smul_of_nonneg volume f (ρ⁻¹) (hR := inv_nonneg.mpr hρ.le)]
  simp [envelopeMass, f, Space3, finrank_euclideanSpace, inv_pow, smul_eq_mul]

theorem envelopeMass_one_pos : 0 < envelopeMass 1 := by
  have hZero : plateau (0 : Space3) ^ 2 ≠ 0 := by
    rw [plateau_one (by simp), one_pow]
    exact one_ne_zero
  have hC : Continuous (fun z : Space3 => plateau z ^ 2) := plateau_smooth.continuous.pow 2
  simpa only [envelopeMass, inv_one, one_smul] using
    integral_pos_of_integrable_nonneg_nonzero hC plateau_sq_integrable
      (fun _ => sq_nonneg _) hZero

theorem envelopeMass_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < envelopeMass ρ := by
  rw [envelopeMass_scale hρ]
  exact mul_pos (pow_pos hρ _) envelopeMass_one_pos

def flatEnvelope (ρ : ℝ) (z : Space3) : ℝ :=
  plateau (ρ⁻¹ • z) / Real.sqrt (envelopeMass ρ)

theorem flatEnvelope_smooth (ρ : ℝ) : ContDiff ℝ ∞ (flatEnvelope ρ) :=
  (plateau_smooth.comp (contDiff_id.const_smul _)).div_const _

theorem flatEnvelope_radius {ρ : ℝ} (hρ : 0 < ρ) {z : Space3}
    (hz : flatEnvelope ρ z ≠ 0) : ‖z‖ < ρ := by
  by_contra! h
  apply hz
  unfold flatEnvelope
  rw [plateau_zero, zero_div]
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), ← div_eq_inv_mul]
  exact (one_le_div hρ).mpr h

theorem flatEnvelope_plateau {ρ : ℝ} (hρ : 0 < ρ) {z : Space3} (hz : ‖z‖ ≤ ρ / 2) :
    flatEnvelope ρ z = (Real.sqrt (envelopeMass ρ))⁻¹ := by
  unfold flatEnvelope
  rw [plateau_one, one_div]
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), ← div_eq_inv_mul]
  exact (div_le_iff₀ hρ).mpr (hz.trans_eq (by ring))

theorem flatEnvelope_radial (ρ : ℝ) {z w : Space3} (h : ‖z‖ = ‖w‖) :
    flatEnvelope ρ z = flatEnvelope ρ w := by
  simp only [flatEnvelope, plateau, norm_smul, h]

theorem flatEnvelope_unit {ρ : ℝ} (hρ : 0 < ρ) :
    Integrable (fun z => flatEnvelope ρ z ^ 2) ∧ (∫ z, flatEnvelope ρ z ^ 2) = 1 := by
  have hM := envelopeMass_pos hρ
  simp only [flatEnvelope, div_pow, Real.sq_sqrt hM.le]
  refine ⟨(plateau_sq_integrable.comp_smul (inv_ne_zero hρ.ne')).div_const _, ?_⟩
  rw [integral_div]
  exact div_self hM.ne'

theorem flatWave_unit {a ρ : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    (hw : ρ ≤ (20 * a ^ (3 / 4 : ℝ))⁻¹) :
    Integrable (fun k => oneDateMarkerWave a (flatEnvelope ρ) k ^ 2) ∧
      (∫ k, oneDateMarkerWave a (flatEnvelope ρ) k ^ 2) = 1 := by
  obtain ⟨hInt, hNorm⟩ := flatEnvelope_unit hρ
  obtain ⟨hi, hn⟩ := oneDateMarkerWave_normSq ha (flatEnvelope_smooth ρ).continuous.measurable
    hInt (fun _ hz => (flatEnvelope_radius hρ hz).trans_le hw)
  exact ⟨hi, hn.trans hNorm⟩

end QG.Scalar.Microscopic.FlatMarkerEnvelope
