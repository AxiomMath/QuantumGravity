import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCarrierProjectedMatrixCommutation
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCutLimit
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCarrierTopTimeSplit

/-! The exact equation for the difference of two projected symmetric
carrier trajectories. The residual from the outer cutoff is separated
from each coefficient difference in the smaller trajectory. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private cylinderCut_cut_of_le from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCarrierTopTimeSplit

private theorem cylinderCutSet_subset {m n : ℕ} (hmn : m ≤ n) :
    cylinderCutSet m ⊆ cylinderCutSet n := by
  intro p hp
  have hn : (m : ℝ) ≤ n := by exact_mod_cast hmn
  exact ⟨hp.1.trans hn, Metric.closedBall_subset_closedBall hn hp.2⟩

private theorem cylinderCutDerivative_eq_of_fixed {m n : ℕ} (hmn : m ≤ n)
    (Q : ℝ) (i : Axis) (u : CylinderL2) (hu : cylinderCut m u = u) :
    cylinderCutDerivative Q n i u = cylinderCutDerivative Q m i u := by
  apply Lp.ext
  have hProj : ⇑u =ᵐ[phaseFrequencyMeasure] (cylinderCutSet m).indicator (⇑u) := by
    simpa only [hu] using cylinderCut_ae m u
  filter_upwards [hProj, cylinderCutDerivative_ae Q n i u,
    cylinderCutDerivative_ae Q m i u] with p hp hn' hm'
  by_cases hm : p ∈ cylinderCutSet m
  · simp [hn',hm',hm,cylinderCutSet_subset hmn hm]
  · have hz : u p = 0 := hp.trans (indicator_of_notMem hm _)
    by_cases hN : p ∈ cylinderCutSet n <;> simp [hn',hm',hm,hN,hz]

/-- Off the smaller cut the actual cylinder tail is controlled by the
order-(2s) norm on the original product measure. -/
theorem enorm_cylinderCut_sub_cylinderCut_le {m n : ℕ} (hmn : m ≤ n) (s : ℕ)
    (w : CylinderL2) : ‖cylinderCut n w - cylinderCut m w‖ₑ ≤
    ENNReal.ofReal (((1 + (m : ℝ)^2)^s)⁻¹) *
      eLpNorm (cylinderWeightedMode s (fun l k => w (l,k))) 2 phaseFrequencyMeasure := by
  have h := (cylinderCut n).le_opNorm (w - cylinderCut m w)
  have h₁ : ‖cylinderCut n w - cylinderCut m w‖ ≤ ‖w - cylinderCut m w‖ := by
    rw [map_sub, cylinderCut_cut_of_le hmn] at h
    exact h.trans (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (cylinderCut_norm n) (norm_nonneg (w - cylinderCut m w)))
  have hb : ‖cylinderCut n w - cylinderCut m w‖ₑ ≤ ‖w - cylinderCut m w‖ₑ := by
    simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal h₁
  refine hb.trans ?_
  rw [← enorm_neg, neg_sub, Lp.enorm_def, eLpNorm_congr_ae (Lp.coeFn_sub _ _)]
  exact eLpNorm_cylinderCut_sub_le m s w

def cylinderMatrixRow {ι : Type*} [Fintype ι]
    (K : Axis → ι → ι → ℝ) (A : Axis → ι → ι → CylinderL1)
    (d : Axis → ι → CylinderL2) (a : ι) : CylinderL2 :=
  ∑ i, ∑ b, ((K i a b : ℂ) • d i b + cylinderConvolution (A i a b) (d i b))

def cylinderMatrixTimeVariable {ι : Type*} [Fintype ι]
    (B : ι → ι → CylinderL1) (v : ι → CylinderL2) (a : ι) : CylinderL2 :=
  ∑ b, cylinderConvolution (B a b) (v b)

private theorem matrixTime_apply_of_fixed {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (B : ι → ι → CylinderL1) (v : ι → CylinderL2)
    (hv : ∀ b, cylinderCut n (v b) = v b) (a : ι) :
    (∑ b, cylinderMatrixTimeBlock n B a b (v b)) =
      v a + cylinderCut n (cylinderMatrixTimeVariable B v a) := by
  simp only [cylinderMatrixTimeBlock, add_apply, Finset.sum_add_distrib,
    cylinderMatrixTimeVariable, map_sum, cylinderTimePerturbation, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply, hv]
  rw [Finset.sum_eq_single a]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

private theorem matrixRow_sub {ι : Type*} [Fintype ι]
    (K : Axis → ι → ι → ℝ) (A : Axis → ι → ι → CylinderL1)
    (d e : Axis → ι → CylinderL2) (a : ι) :
    cylinderMatrixRow K A (fun i b => d i b - e i b) a =
      cylinderMatrixRow K A d a - cylinderMatrixRow K A e a := by
  simp only [cylinderMatrixRow, smul_sub, map_sub, sub_add_sub_comm, Finset.sum_sub_distrib]

private theorem matrixTime_sub {ι : Type*} [Fintype ι]
    (B : ι → ι → CylinderL1) (v w : ι → CylinderL2) (a : ι) :
    cylinderMatrixTimeVariable B (fun b => v b - w b) a =
      cylinderMatrixTimeVariable B v a - cylinderMatrixTimeVariable B w a := by
  simp only [cylinderMatrixTimeVariable, map_sub, Finset.sum_sub_distrib]

/-- Moving the smaller-cut solution to the larger cutoff costs the
discarded tail of its own undivided row. In the difference equation the
principal matrices are those of the larger-cut solution. -/
theorem cylinderMatrixFlow_difference {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m n : ℕ} (hmn : m ≤ n) (Q : ℝ) (K : Axis → ι → ι → ℝ)
    (Aₙ Aₘ : Axis → ι → ι → CylinderL1) (Bₙ Bₘ : ι → ι → CylinderL1)
    (uₙ uₘ vₙ vₘ fₙ fₘ : ι → CylinderL2)
    (huₘ : ∀ b, cylinderCut m (uₘ b) = uₘ b)
    (hvₙ : ∀ b, cylinderCut n (vₙ b) = vₙ b) (hvₘ : ∀ b, cylinderCut m (vₘ b) = vₘ b)
    (hₙ : ∀ a, (∑ b, cylinderMatrixTimeBlock n Bₙ a b (vₙ b)) =
      cylinderCut n (cylinderMatrixRow K Aₙ (fun i b => cylinderCutDerivative Q n i (uₙ b)) a + fₙ a))
    (hₘ : ∀ a, (∑ b, cylinderMatrixTimeBlock m Bₘ a b (vₘ b)) =
      cylinderCut m (cylinderMatrixRow K Aₘ (fun i b => cylinderCutDerivative Q m i (uₘ b)) a + fₘ a))
    (a : ι) :
    let dₘ i b := cylinderCutDerivative Q m i (uₘ b)
    let F := fₙ a - fₘ a +
      (cylinderMatrixRow K Aₙ dₘ a - cylinderMatrixRow K Aₘ dₘ a) +
      (cylinderMatrixTimeVariable Bₘ vₘ a - cylinderMatrixTimeVariable Bₙ vₘ a)
    let S := cylinderMatrixRow K Aₘ dₘ a + fₘ a - cylinderMatrixTimeVariable Bₘ vₘ a
    (∑ b, cylinderMatrixTimeBlock n Bₙ a b (vₙ b - vₘ b)) =
      cylinderCut n (cylinderMatrixRow K Aₙ (fun i b => cylinderCutDerivative Q n i (uₙ b - uₘ b)) a) +
        cylinderCut n F + (cylinderCut n S - cylinderCut m S) := by
  intro dₘ F S
  have hVm (b : ι) : cylinderCut n (vₘ b) = vₘ b := by
    rw [← hvₘ b, cylinderCut_cut_of_le hmn, hvₘ]
  have hV (b : ι) : cylinderCut n (vₙ b - vₘ b) = vₙ b - vₘ b := by
    rw [map_sub, hvₙ, hVm]
  have hD (i : Axis) (b : ι) := cylinderCutDerivative_eq_of_fixed hmn Q i (uₘ b) (huₘ b)
  have En := hₙ a
  have Em := hₘ a
  rw [matrixTime_apply_of_fixed n Bₙ vₙ hvₙ, map_add] at En
  rw [matrixTime_apply_of_fixed m Bₘ vₘ hvₘ] at Em
  have hMS : cylinderCut m S = vₘ a := by
    dsimp only [S, dₘ]
    rw [map_sub, ← Em]
    abel
  rw [matrixTime_apply_of_fixed n Bₙ _ hV, matrixTime_sub, map_sub, hMS]
  simp only [map_sub, hD, matrixRow_sub]
  dsimp only [F,S,dₘ]
  simp only [map_sub, map_add]
  calc
    _ = (vₙ a + cylinderCut n (cylinderMatrixTimeVariable Bₙ vₙ a)) -
        cylinderCut n (cylinderMatrixTimeVariable Bₙ vₘ a) - vₘ a := by abel
    _ = _ := by rw [En]; abel

end QG.Scalar.Geometry.AuxiliaryPrice
