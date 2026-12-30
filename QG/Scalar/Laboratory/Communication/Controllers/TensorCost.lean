import QG.Scalar.Laboratory.Communication.Probes.CutPrice
import QG.Scalar.Fields.SplitStress.LabSplitTensor

/-! Pointwise cut prices pass through the physical laboratory frame row. -/

noncomputable section

open Filter
open scoped BigOperators Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Fields Canonical.AppliedStress

set_option autoImplicit false

/-- A single entry bound controls every component of the trace-adjusted row. -/
private theorem tensor_norm_le {c : Constants} {x : Realized c}
    (A : Index → Index → fifth x →ₗ[ℂ] x.H.E) (v : fifth x)
    {C : ℝ} (hC : 0 ≤ C) (hEntry : ∀ k l, ‖A k l v‖ ≤ C) (i j : Index) :
    ‖labSplitTensor A i j v‖ ≤ 8 * C := by
  have hTrace : ‖∑ k : Axis, A k.succ k.succ v‖ ≤ 3 * C := calc
    _ ≤ ∑ k : Axis, ‖A k.succ k.succ v‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Axis, C := Finset.sum_le_sum fun k _ => hEntry k.succ k.succ
    _ = _ := by
      norm_num [Axis, Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero =>
      simp only [labSplitTensor, Fin.cases_zero, LinearMap.smul_apply,
        LinearMap.add_apply, LinearMap.sum_apply]
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
      exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)).trans
        (by linarith [hEntry 0 0])
    | succ l =>
      exact (hEntry 0 l.succ).trans (by linarith)
  | succ k =>
    cases j using Fin.cases with
    | zero =>
      exact (hEntry 0 k.succ).trans (by linarith)
    | succ l =>
      simp only [labSplitTensor, Fin.cases_succ, LinearMap.smul_apply,
        LinearMap.add_apply, LinearMap.sub_apply, LinearMap.sum_apply]
      have hKr : ‖kr k l / 2‖ ≤ (1 / 2 : ℝ) := by
        by_cases hkl : k = l <;> norm_num [kr, hkl, Real.norm_eq_abs]
      calc
        _ ≤ ‖A k.succ l.succ v‖ + ‖(kr k l / 2) • (A 0 0 v - ∑ a : Axis, A a.succ a.succ v)‖ :=
          norm_add_le _ _
        _ ≤ C + (1 / 2) * (C + 3 * C) := by
          rw [norm_smul]
          refine add_le_add (hEntry k.succ l.succ) (mul_le_mul hKr ?_ (norm_nonneg _) (by norm_num))
          exact (norm_sub_le _ _).trans (add_le_add (hEntry 0 0) hTrace)
        _ ≤ 8 * C := by linarith

/-- The finite-cut, wide-scale and graph bounds hold for the physical tensor
row after allowing a common factor of eight in their constants. -/
theorem tensor_cost {c : Constants} {x : Realized c}
    {ρ B M K : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (A : ℕ → Index → Index → fifth x →ₗ[ℂ] x.H.E)
    (price : ∀ i j, CutPrice (x := x) ρ B M K (fun n => A n i j)) (i j : Index) :
    CutPrice (x := x) ρ (8 * B) (8 * M) (8 * K) (fun n => labSplitTensor (A n) i j) := by
  choose L hL using fun k l => (price k l).linear
  intro v
  have hWeight : 0 ≤ weight x v := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hEntry (k l : Index) : Tendsto (fun n => A n k l v) atTop (𝓝 (L k l v)) :=
    (hL k l v).1
  have hTrace : Tendsto (fun n => ∑ k : Axis, A n k.succ k.succ v) atTop
      (𝓝 (∑ k : Axis, L k.succ k.succ v)) :=
    tendsto_finsetSum Finset.univ fun k _ => hEntry k.succ k.succ
  have hLimit : Tendsto (fun n => labSplitTensor (A n) i j v) atTop
      (𝓝 (labSplitTensor L i j v)) := by
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero =>
        simpa only [labSplitTensor, Fin.cases_zero, LinearMap.smul_apply,
          LinearMap.add_apply, LinearMap.sum_apply] using
          ((hEntry 0 0).add hTrace).const_smul (1 / 2 : ℝ)
      | succ l => exact hEntry 0 l.succ
    | succ k =>
      cases j using Fin.cases with
      | zero => exact hEntry 0 k.succ
      | succ l =>
        simpa only [labSplitTensor, Fin.cases_succ, LinearMap.smul_apply,
          LinearMap.add_apply, LinearMap.sub_apply, LinearMap.sum_apply] using
          (hEntry k.succ l.succ).add (((hEntry 0 0).sub hTrace).const_smul (kr k l / 2))
  refine ⟨labSplitTensor L i j v, hLimit, ?_, ?_, ?_⟩
  · intro n
    rw [mul_assoc]
    exact tensor_norm_le (A n) v (mul_nonneg hM hWeight) (fun k l => (hL k l v).2.1 n) i j
  · intro hρ
    have hρ₁ : 1 ≤ ρ := (by norm_num : (1 : ℝ) ≤ 2).trans hρ
    have hWidth : 0 ≤ ρ ^ (-3 : ℤ) := zpow_nonneg (zero_le_one.trans hρ₁) _
    have hLog : 1 ≤ 1 + Real.log ρ := le_add_of_nonneg_right (Real.log_nonneg hρ₁)
    have hCost : 0 ≤ B * ρ ^ (-3 : ℤ) * (1 + Real.log ρ) ^ B * weight x v :=
      mul_nonneg (mul_nonneg (mul_nonneg hB hWidth) (Real.rpow_nonneg (zero_le_one.trans hLog) _))
        hWeight
    calc
      _ ≤ 8 * (B * ρ ^ (-3 : ℤ) * (1 + Real.log ρ) ^ B * weight x v) :=
        tensor_norm_le L v hCost (fun k l => (hL k l v).2.2.1 hρ) i j
      _ = (8 * B) * ρ ^ (-3 : ℤ) * (1 + Real.log ρ) ^ B * weight x v := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hLog (by linarith))
          (mul_nonneg (by positivity) hWidth)) hWeight
  · intro y hy
    rw [mul_assoc]
    exact tensor_norm_le L v (mul_nonneg hK (norm_nonneg _)) (fun k l => (hL k l v).2.2.2 y hy) i j

end QG.Scalar.Measurements.Laboratory
