import QG.Scalar.BlackHoles.Records.OpticalTransport.ApertureProjectionError
import QG.Canonical.BlackHoles.RelayBank

/-! The compact positive operator for the sharp launch or receive window.
The smaller window acts inside the original full optical slit. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven QG.Canonical.RelayBank

local notation "WaveL2" => (ℝ →₂[volume] ℂ)

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ} {t : Schedule F d R s₀}

private theorem maskMemLp {S : Set ℝ} (hS : MeasurableSet S) (v : WaveL2) :
    MemLp (S.indicator v) 2 volume := (Lp.memLp v).indicator hS.nullMeasurableSet

private def radialMaskLinear (S : Set ℝ) (hS : MeasurableSet S) : WaveL2 →ₗ[ℂ] WaveL2 where
  toFun v := (maskMemLp hS v).toLp (S.indicator v)
  map_add' v w := by
    apply Lp.ext
    filter_upwards [(maskMemLp hS (v + w)).coeFn_toLp, (maskMemLp hS v).coeFn_toLp,
      (maskMemLp hS w).coeFn_toLp, Lp.coeFn_add v w,
      Lp.coeFn_add ((maskMemLp hS v).toLp _) ((maskMemLp hS w).toLp _)]
      with x hsum hv hw ha hb
    rw [hsum, hb, Pi.add_apply, hv, hw]
    by_cases hx : x ∈ S
    · simpa only [indicator_of_mem hx, Pi.add_apply, Pi.smul_apply] using ha
    · simp only [indicator_of_notMem hx, add_zero]
  map_smul' z v := by
    apply Lp.ext
    filter_upwards [(maskMemLp hS (z • v)).coeFn_toLp, (maskMemLp hS v).coeFn_toLp,
      Lp.coeFn_smul z v, Lp.coeFn_smul z ((maskMemLp hS v).toLp _)] with x hz hv ha hb
    change ((maskMemLp hS (z • v)).toLp _) x = (z • ((maskMemLp hS v).toLp _)) x
    rw [hz, hb, Pi.smul_apply, hv]
    by_cases hx : x ∈ S
    · simpa only [indicator_of_mem hx, Pi.add_apply, Pi.smul_apply] using ha
    · simp only [indicator_of_notMem hx, smul_zero]

private def radialMask (S : Set ℝ) (hS : MeasurableSet S) : WaveL2 →L[ℂ] WaveL2 :=
  (radialMaskLinear S hS).mkContinuous 1 fun v => by
    rw [one_mul]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [(maskMemLp hS v).coeFn_toLp] with x hx
    change ‖((maskMemLp hS v).toLp _) x‖ ≤ ‖v x‖
    rw [hx]
    by_cases hxS : x ∈ S
    · rw [indicator_of_mem hxS]
    · rw [indicator_of_notMem hxS, norm_zero]
      exact norm_nonneg _

private theorem radialMask_ae (S : Set ℝ) (hS : MeasurableSet S) (v : WaveL2) :
    ⇑(radialMask S hS v) =ᵐ[volume] S.indicator v :=
  (maskMemLp hS v).coeFn_toLp

/-- The spatial interval of the actual `RelayBank.window`. -/
def openingDistanceWindow (d : Mesh) (R y : ℝ) : Set ℝ :=
  Ioc ((y - 0.1) * Lw d R) ((y + 0.1) * Lw d R)

private theorem openingDistanceWindow_subset (hR : 0 < R) {y : ℝ} (hy : y ∈ Icc (1 : ℝ) 4) :
    openingDistanceWindow d R y ⊆ apertureSpatialWindow d R := by
  have hL : 0 < Lw d R := Real.rpow_pos_of_pos hR _
  intro x hx
  change Lw d R / 2 < x ∧ x ≤ 6 * Lw d R
  change (y - 0.1) * Lw d R < x ∧ x ≤ (y + 0.1) * Lw d R at hx
  exact ⟨lt_of_le_of_lt (by nlinarith [mul_le_mul_of_nonneg_right hy.1 hL.le]) hx.1,
    hx.2.trans (by nlinarith [mul_le_mul_of_nonneg_right hy.2 hL.le])⟩

private abbrev openingSpatial (L : Route t) (y : ℝ) : WaveL2 →L[ℂ] WaveL2 :=
  (radialMask (openingDistanceWindow d R y) measurableSet_Ioc).comp (apertureSpatialRestriction L.slit)

/-- The compact positive aperture on the exact moving opening window. -/
def openingWindowOperator (L : Route t) (y : ℝ) : WaveL2 →L[ℂ] WaveL2 :=
  (openingSpatial L y).adjoint.comp (openingSpatial L y)

theorem openingWindowOperator_compact (L : Route t) (y : ℝ) :
    IsCompactOperator (openingWindowOperator L y) := by
  have h := (apertureSpatialRestriction_isCompactOperator L.slit).clm_comp
    (radialMask (openingDistanceWindow d R y) measurableSet_Ioc)
  exact h.clm_comp (openingSpatial L y).adjoint

theorem openingWindowOperator_positive (L : Route t) (y : ℝ) :
    (openingWindowOperator L y).IsPositive := by
  apply ContinuousLinearMap.nonneg_iff_isPositive.mp
  change 0 ≤ star (openingSpatial L y) * openingSpatial L y
  exact star_mul_self_nonneg _

open private exists_orthonormal_threshold_basis from QG.Scalar.BlackHoles.Records.OpticalTransport.ApertureEigen
open private thresholdProjection_error from QG.Scalar.BlackHoles.Records.OpticalTransport.ApertureProjectionError

/-- The finite receiving and sending spectral space and its sharp
rejection bound, using the exact restricted slit kernel. -/
theorem openingWindow_eigenfamily (L : Route t) (y : ℝ) :
    ∃ (n : ℕ) (e : Fin n → WaveL2), Orthonormal ℂ e ∧
      (∀ j, ∃ r ≥ (1 : ℝ) / 2, openingWindowOperator L y (e j) = (r : ℂ) • e j) ∧
      (∀ (v : WaveL2) (r : ℝ), (1 : ℝ) / 2 ≤ r → openingWindowOperator L y v = (r : ℂ) • v →
        v ∈ Submodule.span ℂ (Set.range e)) ∧
      ∀ v, ‖v - apertureSpanProjection e v‖ ≤ 2 * ‖v - openingWindowOperator L y v‖ := by
  let T := openingWindowOperator L y
  have hC := openingWindowOperator_compact L y
  have hP := openingWindowOperator_positive L y
  obtain ⟨n, e, r, hOrtho, hEig, hFull⟩ := exists_orthonormal_threshold_basis T hC hP.isSymmetric
    (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨n, e, hOrtho, fun j => ⟨r j, hEig j⟩, hFull, ?_⟩
  intro v
  have h := thresholdProjection_error hC hP e (fun j => ⟨r j, (hEig j).2⟩)
    (by norm_num : (0 : ℝ) < 1 / 2) hFull v
  linarith

end QG.Scalar.Records
