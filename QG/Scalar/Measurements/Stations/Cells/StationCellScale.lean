import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Affine placement of a smooth station cell and preservation of its skew pairing. -/

noncomputable section
open Function MeasureTheory Set
open scoped ContDiff Interval

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Place a unit cell at center `y` with scale `w`. -/
def stationCellScale (y w : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  u ((x - y) / w)

/-- Affine placement preserves smoothness. -/
theorem stationCellScale_smooth (y w : ℝ) {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (stationCellScale y w u) :=
  hu.comp (show ContDiff ℝ ∞ (fun x : ℝ => (x - y) / w) by fun_prop)

/-- A positive scale puts the topological support strictly inside the placed cell. -/
theorem stationCellScale_support {y w : ℝ} (hw : 0 < w) {u : ℝ → ℝ}
    (hu : tsupport u ⊆ Ioo (-(1 / 3 : ℝ)) (1 / 3)) :
    tsupport (stationCellScale y w u) ⊆ Ioo (y - w / 3) (y + w / 3) := by
  have hPreimage : tsupport (stationCellScale y w u) ⊆
      (fun x : ℝ => (x - y) / w) ⁻¹' tsupport u :=
    tsupport_comp_subset_preimage u (by fun_prop)
  intro x hx
  obtain ⟨hLower, hUpper⟩ := hu (hPreimage hx)
  have hLeft := (lt_div_iff₀ hw).mp hLower
  have hRight := (div_lt_iff₀ hw).mp hUpper
  exact ⟨by linarith, by linarith⟩

private theorem stationCellScale_deriv (y w x : ℝ) {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) :
    deriv (stationCellScale y w u) x = w⁻¹ * deriv u ((x - y) / w) := by
  have hSub : HasDerivAt (fun t : ℝ => t - y) 1 x :=
    (hasDerivAt_id x).sub_const y
  have hAffine : HasDerivAt (fun t : ℝ => (t - y) / w) (1 / w) x :=
    hSub.div_const w
  have hd := (hu.differentiable (by simp) ((x - y) / w)).hasDerivAt.comp x hAffine
  unfold stationCellScale
  simpa only [comp_def, one_div, mul_comm] using hd.deriv

/-- The interval skew pairing of the placed profiles equals their original
whole-line pairing with the station sign convention. -/
theorem stationCellScale_skew {y w B : ℝ} (hw : 0 < w)
    (hl : 0 < y - w / 3) (hr : y + w / 3 < B) {u v : ℝ → ℝ}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hs : tsupport u ⊆ Ioo (-(1 / 3 : ℝ)) (1 / 3))
    (hs' : tsupport v ⊆ Ioo (-(1 / 3 : ℝ)) (1 / 3)) :
    let f := stationCellScale y w u
    let g := stationCellScale y w v
    (-(∫ t in (0 : ℝ)..B, f t * deriv g t - deriv f t * g t)) =
      ∫ t : ℝ, deriv u t * v t - u t * deriv v t := by
  let K (t : ℝ) := deriv u t * v t - u t * deriv v t
  have hSupport : support K ⊆ Ioc ((0 - y) / w) ((B - y) / w) := by
    have hLower : (0 - y) / w < -(1 / 3 : ℝ) := (div_lt_iff₀ hw).2 (by linarith)
    have hUpper : (1 / 3 : ℝ) < (B - y) / w := (lt_div_iff₀ hw).2 (by linarith)
    intro t ht
    have hCell : t ∈ Ioo (-(1 / 3 : ℝ)) (1 / 3) := by
      by_contra hOutside
      have huZero := image_eq_zero_of_notMem_tsupport (fun h => hOutside (hs h))
      have hvZero := image_eq_zero_of_notMem_tsupport (fun h => hOutside (hs' h))
      exact ht (by simp [K, huZero, hvZero])
    exact ⟨hLower.trans hCell.1, (hCell.2.trans hUpper).le⟩
  dsimp only
  rw [← intervalIntegral.integral_neg]
  have hScale (t : ℝ) :
      -(stationCellScale y w u t * deriv (stationCellScale y w v) t -
        deriv (stationCellScale y w u) t * stationCellScale y w v t) =
          w⁻¹ * K ((t - y) / w) := by
    rw [stationCellScale_deriv y w t hu, stationCellScale_deriv y w t hv]
    unfold stationCellScale K
    ring
  simp_rw [hScale]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun t => K (t / w)) y,
    intervalIntegral.integral_comp_div K hw.ne', smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hw.ne', one_mul]
  exact intervalIntegral.integral_eq_integral_of_support_subset hSupport


end QG.Scalar.Measurements.Stations
