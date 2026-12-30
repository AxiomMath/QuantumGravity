import QG.Scalar.Geometry.CalibrationNative.NativeFractionWindowScale
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The frozen number-window spelling and its effect on coherent columns
with positive scaled mean occupation. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace NNReal

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open QG.Scalar.Geometry.NativeCountCutoff QG.Scalar.Geometry.NativeCountLaw
open QG.Scalar.Geometry.NativePoissonTail

open QG.Scalar.Geometry.NativeFractionWindowScale (squared_linearWindow_coherent_norm_sq)
open private dyadic_count_edge_le from QG.Scalar.Geometry.CalibrationNative.NativeFractionWindowScale
open private normalized_norm from QG.Scalar.Geometry.CalibrationNative.NativeCoherentPlane

/-- The frozen spelling takes the operator square at the linear scale. -/
theorem regularCountWindow_frozen_elab {H : Hilbert} (N : Spectrum H) (b : Plateau) (j : ℕ) :
    b.window N j (r j)^2 = (b.window N j (r j)) ^ 2 := rfl

private theorem countWindow_linear_edge_eventually_le (b : Plateau) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ j in atTop, r j * (2 * b.edge j) ≤ ρ * (r j) ^ 2 := by
  filter_upwards [dyadic_count_edge_le b (half_pos hρ)] with j hEdge
  have hr : 0 < r j := by unfold r; positivity
  calc
    _ ≤ r j * (2 * (ρ / 2 * r j)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hEdge (by norm_num)) hr.le
    _ = _ := by ring

/-- Every fixed positive fraction of the quadratic scale eventually
contains the full support of the frozen number window. -/
theorem regularCountWindow_frozen_eventually_supported {H : Hilbert} (N : Spectrum H)
    (b : Plateau) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ j in atTop,
      let P := N.P (Iic (ρ * (r j) ^ 2))
      let T := (b.window N j (r j)) ^ 2
      P * T = T ∧ T * P = T := by
  filter_upwards [countWindow_linear_edge_eventually_le b hρ] with j hj
  have hr : 0 < r j := by unfold r; positivity
  obtain ⟨hLeft, hRight⟩ := plateau_supported_below N b j hr hj
  let P := N.P (Iic (ρ * (r j) ^ 2))
  let W := b.window N j (r j)
  change P * W = W at hLeft
  change W * P = W at hRight
  change P * W ^ 2 = W ^ 2 ∧ W ^ 2 * P = W ^ 2
  rw [pow_two W]
  constructor
  · rw [← mul_assoc, hLeft]
  · rw [mul_assoc, hRight]

/-- Uniformly over valid coherent displacements with the stated lower
bound on the full occupation mean, the frozen square has exponentially
small retained norm and a loss tending to one. -/
theorem regularCountWindow_frozen_coherent_loss {H : Hilbert} {h : ℝ} (F : Fock H h)
    (b : Plateau) {α : ℝ} (hα : 0 < α) :
    ∀ᶠ j in atTop, ∀ z : Amp, Amplitude z →
      let u := F.D z F.o
      let T := (b.window F.number j (r j)) ^ 2
      α * (r j) ^ 2 ≤ rawMean F.number u →
        ‖T u‖ ≤ Real.exp (-(α * (r j) ^ 2 / 8)) ∧
        1 - Real.exp (-(α * (r j) ^ 2 / 8)) ≤ ‖T u - u‖ := by
  filter_upwards [countWindow_linear_edge_eventually_le b (show 0 < α / 4 by positivity)]
    with j hEdge z hz
  intro u T hMean
  have hRate : rawMean F.number u = (countRate z : ℝ) := by
    unfold rawMean ScalarModel.firstMoment
    rw [coherent_count_law F hz]
    exact poisson_count_mean (countRate z)
  have hExp :
      (countRate z : ℝ) * (Real.exp (-1) - 1) + r j * (2 * b.edge j) ≤
        -(α * (r j) ^ 2 / 4) := by
    rw [hRate] at hMean
    have hExpRate := mul_le_mul_of_nonneg_left (sub_le_sub_right Real.exp_neg_one_lt_half.le 1)
      (countRate z).coe_nonneg
    linarith
  have hNormSq : ‖T u‖ ^ 2 ≤ Real.exp (-(α * (r j) ^ 2 / 4)) :=
    (squared_linearWindow_coherent_norm_sq F b j hz).trans (Real.exp_le_exp.mpr hExp)
  have hRetained : ‖T u‖ ≤ Real.exp (-(α * (r j) ^ 2 / 8)) := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.exp_nonneg _)).mp
    refine hNormSq.trans_eq ?_
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hUnit : ‖u‖ = 1 := normalized_norm F z
  refine ⟨hRetained, ?_⟩
  have hTriangle := norm_sub_le (T u) (T u - u)
  rw [sub_sub_cancel, hUnit] at hTriangle
  linarith

/-- The loss bound on the actual native coherent column. Its occupation
lower bound is a premise at each tested date and displacement. -/
theorem regularCountWindow_frozen_native_loss {c : Constants} {x : Realized c}
    (b : Plateau) {α : ℝ} (hα : 0 < α) :
    ∀ᶠ j in atTop, ∀ z : Amp, Amplitude (r j • dilate (length c (r j)) z) →
      let u := nativeVector (x := x) j z
      let T := (b.window x.F.number j (r j)) ^ 2
      α * (r j) ^ 2 ≤ rawMean x.F.number u →
        1 - Real.exp (-(α * (r j) ^ 2 / 8)) ≤ ‖T u - u‖ := by
  filter_upwards [regularCountWindow_frozen_coherent_loss x.F b hα] with j h z hz _ _ hMean
  exact (h (r j • dilate (length c (r j)) z) hz hMean).2

end QG.Scalar.Fields
