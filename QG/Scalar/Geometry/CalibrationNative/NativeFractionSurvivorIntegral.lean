import QG.Scalar.Geometry.CalibrationNative.NativeFractionParametricIntegral
import QG.Scalar.Geometry.CalibrationNative.NativeFractionSurvivorPairing

/-! Integration of the surviving sharp-count comparison in active-dyad coordinates. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Geometry.NativeFractionSurvivorJets

open ScalarModel NativeStageDifferentiation

set_option maxHeartbeats 900000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The native spatial label is L times the active-dyad label. The exact
change of integration variable divides the native Lebesgue integral by L³. -/
theorem volume_dilation (f : Space3 → ℝ) {L : ℝ} (hL : 0 < L) :
    (∫ y : Space3, f (L • y)) = (L ^ 3)⁻¹ * ∫ y : Space3, f y := by
  rw [Measure.integral_comp_smul_of_nonneg volume f L (hR := hL.le),
    finrank_euclideanSpace_fin, smul_eq_mul]

/-- The finite derivative comparison with the exact Lebesgue cost of the
probe. The local price is only used to differentiate under the integral.
The smaller centre price, which can carry the sharp-cap exponential, sets
the final bound. -/
theorem normalized_weighted_jet_le {L : ℝ} (hL : 0 < L) (k : ℕ)
    {weight error : E × Space3 → ℝ}
    (hw : ContDiff ℝ k weight)
    (he : ∀ y, ContDiff ℝ k (fun t : E => error (t, y)))
    (heMeas : ∀ p, Measurable (fun y : Space3 => error (p, y)))
    {U : Set E} (hU : IsOpen U) {p : E} (hp : p ∈ U)
    {W : ℕ → Space3 → ℝ} {D D₀ : ℕ → ℝ}
    (hW : ∀ i ≤ k, Integrable (W i))
    (hWbound : ∀ i ≤ k, ∀ b ∈ U, ∀ y,
      ‖iteratedFDeriv ℝ i (fun t : E => weight (t, y)) b‖ ≤ W i y)
    (hDbound : ∀ i ≤ k, ∀ b ∈ U, ∀ y,
      ‖iteratedFDeriv ℝ i (fun t : E => error (t, y)) b‖ ≤ D i)
    (hD₀bound : ∀ i ≤ k, ∀ y,
      ‖iteratedFDeriv ℝ i (fun t : E => error (t, y)) p‖ ≤ D₀ i) :
    ‖iteratedFDeriv ℝ k (fun t => ∫ y : Space3, weight (t, L • y) * error (t, L • y)) p‖ ≤
      (L ^ 3)⁻¹ * (∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * ((∫ y, W i y) * D₀ (k - i))) := by
  let product (a : E × Space3) := weight a * error a
  let price (A : ℕ → ℝ) (j : ℕ) (y : Space3) :=
    ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (W i y * A (j - i))
  have hpriceInt (A : ℕ → ℝ) (j : ℕ) (hj : j ≤ k) : Integrable (price A j) := by
    apply integrable_finsetSum
    intro i hi
    have hk : i ≤ k := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hj
    exact ((hW i hk).mul_const (A (j - i))).const_mul _
  have hbound (A : ℕ → ℝ) {b : E} (hb : b ∈ U)
      (hA : ∀ i ≤ k, ∀ y, ‖iteratedFDeriv ℝ i (fun t : E => error (t, y)) b‖ ≤ A i)
      (j : ℕ) (hj : j ≤ k) (y : Space3) :
      ‖iteratedFDeriv ℝ j (fun t : E => product (t, y)) b‖ ≤ price A j y := by
    have hMap : ContDiff ℝ k (fun t : E => (t, y)) := contDiff_id.prodMk contDiff_const
    refine (norm_iteratedFDeriv_mul_le (hw.comp hMap) (he y) b (by exact_mod_cast hj)).trans ?_
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' : i ≤ k := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hj
    have hj' : j - i ≤ k := (Nat.sub_le _ _).trans hj
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul (hWbound i hi' b hb y) (hA (j - i) hj' y) (norm_nonneg _)
      ((norm_nonneg _).trans (hWbound i hi' b hb y))
  let scale : ℝ := (L ^ 3)⁻¹
  have hScale : 0 ≤ scale := by dsimp only [scale]; positivity
  have hIntegral (t : E) :
      (∫ y : Space3, weight (t, L • y) * error (t, L • y)) =
        ∫ y, scale • product (t, y) := by
    rw [integral_smul]
    exact volume_dilation (fun y => product (t, y)) hL
  have hProduct (y : Space3) : ContDiff ℝ k (fun t : E => product (t, y)) :=
    (hw.comp (contDiff_id.prodMk contDiff_const)).mul (he y)
  have hMeas (b : E) : Measurable (fun y : Space3 => scale • product (b, y)) :=
    (((hw.continuous.comp (continuous_const.prodMk continuous_id)).measurable).mul
      (heMeas b)).const_smul scale
  have hSlice (i : ℕ) (hi : i ≤ k) (b : E) (y : Space3) :
      iteratedFDeriv ℝ i (fun t : E => scale • product (t, y)) b =
        scale • iteratedFDeriv ℝ i (fun t : E => product (t, y)) b := by
    exact iteratedFDeriv_const_smul_apply'
      (((hProduct y).of_le (by exact_mod_cast hi)).contDiffAt)
  have hLocal := iteratedFDeriv_integral_of_sections (μ := volume) k hU
    (fun y => (hProduct y).const_smul scale) (fun b _ => hMeas b)
    (W := fun i y => scale * price D i y)
    (fun j hj => (hpriceInt D j hj).const_mul scale) (fun j hj b hb y => by
      rw [hSlice j hj b y, norm_smul, Real.norm_of_nonneg hScale]
      exact mul_le_mul_of_nonneg_left
        (hbound D hb (fun i hi y => hDbound i hi b hb y) j hj y) hScale) p hp
  rw [show (fun t => ∫ y : Space3, weight (t, L • y) * error (t, L • y)) =
      fun t => ∫ y, scale • product (t, y) from funext hIntegral, hLocal]
  simp_rw [hSlice k le_rfl p, integral_smul, norm_smul, Real.norm_of_nonneg hScale]
  refine mul_le_mul_of_nonneg_left ((norm_integral_le_of_norm_le (hpriceInt D₀ k le_rfl)
    (Eventually.of_forall (hbound D₀ hp hD₀bound k le_rfl))).trans_eq ?_) (by positivity)
  dsimp only [price]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, integral_mul_const]
  · intro i hi
    have hi' : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    exact ((hW i hi').mul_const (D₀ (k - i))).const_mul _

end QG.Scalar.Geometry.NativeFractionSurvivorJets
