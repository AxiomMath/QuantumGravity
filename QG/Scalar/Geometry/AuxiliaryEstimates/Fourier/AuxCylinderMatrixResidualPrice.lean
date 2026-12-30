import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCutoffStability
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUndividedForcingSum

/-! Residual control in a rescaled Fourier norm for the exact projected matrix equation. -/

noncomputable section
open MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private matrixTime_apply_of_fixed from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderMatrixDifference
open private carrierRescaledNorm_add_le carrierRescaledNorm_neg from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledTimeBlock
open private carrierRescaledNorm_sum_le from QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUndividedForcingSum
open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private carrierCutRescaledNorm_lt_top from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierProductParseval

/-- The weighted Fourier L¹ multiplier price for an undivided row. -/
def cylinderRescaledL1Price (ε : ℝ) (r : ℕ) (a : CylinderL1) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 : ℝ)^r) *
    eLpNorm (cylinderRescaledMode ε r (fun l ξ => a (l,ξ))) 1 phaseFrequencyMeasure

theorem carrierRescaledNorm_convolution_le_price (ε : ℝ) (r : ℕ)
    (a : CylinderL1) (u : CylinderL2) :
    carrierRescaledNorm ε r (fun l ξ => cylinderConvolution a u (l,ξ)) ≤
      cylinderRescaledL1Price ε r a * carrierRescaledNorm ε r (fun l ξ => u (l,ξ)) := by
  simpa only [cylinderRescaledL1Price, mul_assoc] using
    eLpNorm_cylinderRescaledMode_convolution_le ε r a u

set_option maxHeartbeats 3000000 in
/-- The complete time perturbation is absorbed in the full unprojected
residual norm. The projected rate itself then has the same reserve,
uniformly in the Fourier cutoff. -/
theorem carrierRescaledNorm_matrixCutoffResidual_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε Q : ℝ) (r n : ℕ) (K : Axis → ι → ι → ℝ) (A : Axis → ι → ι → CylinderL1)
    (B : ι → ι → CylinderL1) (u v f : ι → CylinderL2)
    (hv : ∀ a, cylinderCut n (v a) = v a)
    (hB : (∑ a, ∑ b, cylinderRescaledL1Price ε r (B a b)) ≤ 1/2)
    (hFlow : ∀ a, (∑ b, cylinderMatrixTimeBlock n B a b (v b)) =
      cylinderCut n (cylinderMatrixRow K A (fun i b => cylinderCutDerivative Q n i (u b)) a + f a))
    {H : ℝ} (hH : 0 ≤ H)
    (hRhs : ∀ a, carrierRescaledNorm ε r (fun l ξ =>
      (cylinderMatrixRow K A (fun i b => cylinderCutDerivative Q n i (u b)) a + f a) (l,ξ)) ≤
      ENNReal.ofReal H) :
    (∀ a, carrierRescaledNorm ε r (fun l ξ => cylinderMatrixCutoffResidual Q n K A B u v f a (l,ξ)) ≤
      ENNReal.ofReal ((1 + (Fintype.card ι : ℝ)) * H)) ∧
    (∀ a, carrierRescaledNorm ε r (fun l ξ => v a (l,ξ)) ≤
      ENNReal.ofReal (2 * (Fintype.card ι : ℝ) * H)) := by
  let N (w : CylinderL2) := carrierRescaledNorm ε r (fun l ξ => w (l,ξ))
  let C a b := cylinderRescaledL1Price ε r (B a b)
  let V := ∑ b, N (v b)
  let P := ∑ a, ∑ b, C a b
  let R a := cylinderMatrixCutoffResidual Q n K A B u v f a
  let W := cylinderMatrixTimeVariable B v
  let J a := cylinderMatrixRow K A (fun i b => cylinderCutDerivative Q n i (u b)) a + f a
  have hVfin : V < ∞ := ENNReal.sum_lt_top.mpr fun b _ => by
    change carrierRescaledNorm ε r (fun l ξ => v b (l,ξ)) < ∞
    rw [← hv b]
    exact carrierCutRescaledNorm_lt_top n (v b) ε r
  have hNleV a : N (v a) ≤ V :=
    Finset.single_le_sum (f := fun b => N (v b)) (fun _ _ => zero_le) (Finset.mem_univ a)
  have hProw a : (∑ b, C a b) ≤ P :=
    Finset.single_le_sum (f := fun a => ∑ b, C a b) (fun _ _ => zero_le) (Finset.mem_univ a)
  have hTime a : N (W a) ≤ (∑ b, C a b) * V := calc
    _ ≤ ∑ b, N (cylinderConvolution (B a b) (v b)) := carrierRescaledNorm_sum_le ε r _ _
    _ ≤ ∑ b, C a b * V := Finset.sum_le_sum fun b _ =>
      (carrierRescaledNorm_convolution_le_price ε r (B a b) (v b)).trans
        (mul_le_mul_right (hNleV b) _)
    _ = _ := (Finset.sum_mul ..).symm
  have hVeq a : cylinderCut n (R a) = v a := by
    have he := hFlow a
    rw [matrixTime_apply_of_fixed n B v hv] at he
    change cylinderCut n (J a - W a) = v a
    rw [map_sub, ← he]
    abel
  have hR a : N (R a) ≤ ENNReal.ofReal H + (∑ b, C a b) * V := calc
    _ ≤ N (J a) + N (-(W a)) := by
      change N (J a - W a) ≤ _
      rw [sub_eq_add_neg]
      exact carrierRescaledNorm_add_le ε r _ _
    _ = N (J a) + N (W a) := by rw [show N (-(W a)) = N (W a) from carrierRescaledNorm_neg ε r _]
    _ ≤ _ := add_le_add (hRhs a) (hTime a)
  have hVsum : V ≤ ENNReal.ofReal ((Fintype.card ι : ℝ) * H) + (1/2 : ℝ≥0∞) * V := calc
    _ ≤ ∑ a, (ENNReal.ofReal H + (∑ b, C a b) * V) :=
      Finset.sum_le_sum fun a _ =>
        (by rw [← hVeq a]; exact carrierRescaledNorm_cut_le ε r n (R a) :
          N (v a) ≤ N (R a)).trans (hR a)
    _ = ENNReal.ofReal ((Fintype.card ι : ℝ) * H) + P * V := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_left hB _)
  have hRhsFin : ENNReal.ofReal ((Fintype.card ι : ℝ) * H) ≠ ∞ := ENNReal.ofReal_ne_top
  have hHalfFin : (1/2 : ℝ≥0∞) * V ≠ ∞ := ENNReal.mul_ne_top (by norm_num) hVfin.ne
  have hReal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hRhsFin,hHalfFin⟩) hVsum
  rw [ENNReal.toReal_add hRhsFin hHalfFin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) hH), ENNReal.toReal_div] at hReal
  norm_num at hReal
  have hVal : V ≤ ENNReal.ofReal (2 * (Fintype.card ι : ℝ) * H) := by
    rw [← ENNReal.ofReal_toReal hVfin.ne]
    apply ENNReal.ofReal_le_ofReal
    linarith
  refine ⟨fun a => (hR a).trans ?_,fun a => (hNleV a).trans hVal⟩
  calc
    _ ≤ ENNReal.ofReal H + (1/2 : ℝ≥0∞) * ENNReal.ofReal (2 * (Fintype.card ι : ℝ) * H) :=
      add_le_add le_rfl (mul_le_mul' ((hProw a).trans hB) hVal)
    _ = _ := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat (n := 2),
        ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1/2),
        ← ENNReal.ofReal_add hH (by positivity)]
      norm_num [add_mul]
      congr 1
      ring

end QG.Scalar.Geometry.AuxiliaryPrice
