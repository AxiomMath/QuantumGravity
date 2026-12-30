import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.SharpWaveCut
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! The line operator in Volume V, gates, in the Fourier normalization
of Mathlib. A positive physical time `t` corresponds to Fourier
coordinate `t / (2π)` for the inverse Fourier transform. -/

noncomputable section

open MeasureTheory Filter QG.ScalarModel
open scoped InnerProductSpace FourierTransform ENNReal

namespace QG.Scalar.Microscopic

abbrev LineL2 := Lp ℂ 2 (volume : Measure ℝ)

abbrev lineHilbert : Hilbert where
  E := LineL2
  separable := by
    let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
    infer_instance

private theorem taper_memLp {χ : ℝ → ℂ} (hχ : Measurable χ)
    (hbound : ∀ t, ‖χ t‖ ≤ 1) (u : LineL2) : MemLp (fun t => χ t * u t) 2 volume :=
  (memLp_top_of_bound hχ.aestronglyMeasurable 1 (Eventually.of_forall hbound)).smul (Lp.memLp u)

private def taperValue {χ : ℝ → ℂ} (hχ : Measurable χ)
    (hbound : ∀ t, ‖χ t‖ ≤ 1) (u : LineL2) : LineL2 :=
  (taper_memLp hχ hbound u).toLp (fun t => χ t * u t)

private theorem taperValue_ae {χ : ℝ → ℂ} (hχ : Measurable χ)
    (hbound : ∀ t, ‖χ t‖ ≤ 1) (u : LineL2) :
    taperValue hχ hbound u =ᵐ[volume] fun t => χ t * u t :=
  MemLp.coeFn_toLp _

/-- Multiplication by a measurable line taper of modulus at most one. -/
def lineTaper {χ : ℝ → ℂ} (hχ : Measurable χ)
    (hbound : ∀ t, ‖χ t‖ ≤ 1) : Op lineHilbert := by
  let T : LineL2 →ₗ[ℂ] LineL2 :=
    { toFun := taperValue hχ hbound
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [taperValue_ae hχ hbound (u + v), taperValue_ae hχ hbound u,
          taperValue_ae hχ hbound v, Lp.coeFn_add u v,
          Lp.coeFn_add (taperValue hχ hbound u) (taperValue hχ hbound v)] with t huv hu hv h₀ h₁
        rw [huv, h₀, h₁, Pi.add_apply, Pi.add_apply, hu, hv, mul_add]
      map_smul' := by
        intro a u
        apply Lp.ext
        filter_upwards [taperValue_ae hχ hbound (a • u), taperValue_ae hχ hbound u,
          Lp.coeFn_smul a u, Lp.coeFn_smul a (taperValue hχ hbound u)] with t hau hu h₀ h₁
        change taperValue hχ hbound (a • u) t = (a • taperValue hχ hbound u) t
        rw [hau, h₀, h₁, Pi.smul_apply, Pi.smul_apply, hu]
        exact mul_left_comm .. }
  exact T.mkContinuous 1 fun u => by
    rw [one_mul]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [taperValue_ae hχ hbound u] with t ht
    change ‖taperValue hχ hbound u t‖ ≤ ‖u t‖
    rw [ht, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hbound t)

theorem lineTaper_ae {χ : ℝ → ℂ} (hχ : Measurable χ)
    (hbound : ∀ t, ‖χ t‖ ≤ 1) (u : LineL2) :
    lineTaper hχ hbound u =ᵐ[volume] fun t => χ t * u t :=
  taperValue_ae hχ hbound u

private def window (t : ℝ) : ℝ → ℂ :=
  (Set.Ioi (t / (2 * Real.pi))).indicator 1

private theorem window_measurable (t : ℝ) : Measurable (window t) :=
  measurable_const.indicator measurableSet_Ioi

private theorem window_norm (t u : ℝ) : ‖window t u‖ ≤ 1 := by
  by_cases h : u ∈ Set.Ioi (t / (2 * Real.pi))
  · simp [window, h]
  · simp [window, h]

/-- The time-windowed amplitude after taper and the positive phase
Fourier transform. -/
def timeWindow {χ : ℝ → ℂ} (hχ : Measurable χ)
    (hbound : ∀ t, ‖χ t‖ ≤ 1) (t : ℝ) : Op lineHilbert :=
  (lineTaper (window_measurable t) (window_norm t)).comp
    (((Lp.fourierTransformₗᵢ ℝ ℂ).symm.toLinearIsometry.toContinuousLinearMap).comp
      (lineTaper hχ hbound))

def speedOperator {χ : ℝ → ℂ} (hχ : Measurable χ)
    (hbound : ∀ t, ‖χ t‖ ≤ 1) (t : ℝ) : Op lineHilbert :=
  let T := timeWindow hχ hbound t
  T.adjoint * T

theorem speedOperator_positive {χ : ℝ → ℂ} (hχ : Measurable χ)
    (hbound : ∀ t, ‖χ t‖ ≤ 1) (t : ℝ) : 0 ≤ speedOperator hχ hbound t :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr ((timeWindow hχ hbound t).isPositive_adjoint_comp_self)

/-- The exact half-threshold cut, retaining any component at equality. -/
def timeSelector {χ : ℝ → ℂ} (hχ : Measurable χ)
    (hbound : ∀ t, ‖χ t‖ ≤ 1) (t : ℝ) : Op lineHilbert :=
  sharpWaveCut (speedOperator hχ hbound t) (1 / 2)

theorem timeSelector_project {χ : ℝ → ℂ} (hχ : Measurable χ)
    (hbound : ∀ t, ‖χ t‖ ≤ 1) (t : ℝ) : IsStarProjection (timeSelector hχ hbound t) :=
  sharpWaveCut_project _ _

theorem timeSelector_commutes {χ : ℝ → ℂ} (hχ : Measurable χ)
    (hbound : ∀ t, ‖χ t‖ ≤ 1) (t : ℝ) :
    Commute (timeSelector hχ hbound t) (speedOperator hχ hbound t) :=
  sharpWaveCut_commutes (speedOperator_positive hχ hbound t).isSelfAdjoint _

theorem timeSelector_kept {χ : ℝ → ℂ} (hχ : Measurable χ)
    (hbound : ∀ t, ‖χ t‖ ≤ 1) (t : ℝ) (u : LineL2) :
    let v := timeSelector hχ hbound t u
    ‖v‖ ^ 2 ≤ 2 * ‖timeWindow hχ hbound t v‖ ^ 2 := by
  let v := timeSelector hχ hbound t u
  let T := timeWindow hχ hbound t
  have h := sharpWaveCut_right (speedOperator_positive hχ hbound t).isSelfAdjoint (1/2) u
  change 1 / 2 * ‖v‖ ^ 2 ≤ (⟪v, T.adjoint (T v)⟫_ℂ).re at h
  rw [T.adjoint_inner_right,
    show (⟪T v, T v⟫_ℂ).re = ‖T v‖ ^ 2 from (norm_sq_eq_re_inner (𝕜 := ℂ) (T v)).symm] at h
  change ‖v‖ ^ 2 ≤ 2 * ‖T v‖ ^ 2
  linarith

theorem timeSelector_rejected {χ : ℝ → ℂ} (hχ : Measurable χ)
    (hbound : ∀ t, ‖χ t‖ ≤ 1) (t : ℝ) (u : LineL2)
    (hn : u - timeSelector hχ hbound t u ≠ 0) :
    let v := u - timeSelector hχ hbound t u
    2 * ‖timeWindow hχ hbound t v‖ ^ 2 < ‖v‖ ^ 2 := by
  let v := u - timeSelector hχ hbound t u
  let T := timeWindow hχ hbound t
  have h := sharpWaveCut_left (speedOperator_positive hχ hbound t).isSelfAdjoint (1/2) u hn
  change (⟪v, T.adjoint (T v)⟫_ℂ).re < 1 / 2 * ‖v‖ ^ 2 at h
  rw [T.adjoint_inner_right,
    show (⟪T v, T v⟫_ℂ).re = ‖T v‖ ^ 2 from (norm_sq_eq_re_inner (𝕜 := ℂ) (T v)).symm] at h
  change 2 * ‖T v‖ ^ 2 < ‖v‖ ^ 2
  linarith

end QG.Scalar.Microscopic
