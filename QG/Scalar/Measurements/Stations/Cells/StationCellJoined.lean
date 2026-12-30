import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import QG.Scalar.Measurements.Stations.Cells.StationCellEnergy

/-! Additivity of the derivative energy and the skew pairing over separated cells. -/

open MeasureTheory
open scoped BigOperators ContDiff Interval

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

variable {ι : Type} [Fintype ι] {u v : ι → ℝ → ℝ}

private theorem stationCellDerivSum (hu : ∀ i, ContDiff ℝ ∞ (u i)) (t : ℝ) :
    deriv (fun z => ∑ i, u i z) t = ∑ i, deriv (u i) t :=
  deriv_fun_sum fun i _ => (hu i).differentiable (by simp) t

private theorem stationCellIntegralDiagonal (B : ℝ) (K : ι → ι → ℝ → ℝ)
    (hK : ∀ i j, Continuous (K i j))
    (hOff : ∀ i j, i ≠ j → (∫ t in (0 : ℝ)..B, K i j t) = 0) :
    (∫ t in (0 : ℝ)..B, ∑ i, ∑ j, K i j t) = ∑ i, ∫ t in (0 : ℝ)..B, K i i t := by
  classical
  have hRows (i : ι) : Continuous (fun t => ∑ j, K i j t) :=
    continuous_finsetSum _ fun j _ => hK i j
  rw [intervalIntegral.integral_finsetSum (fun i _ => (hRows i).intervalIntegrable 0 B)]
  apply Finset.sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_finsetSum (fun j _ => (hK i j).intervalIntegrable 0 B)]
  exact Finset.sum_eq_single i (fun j _ hji => hOff i j hji.symm)
    (fun hi => (hi (Finset.mem_univ i)).elim)

/-- The derivative energy of a finite sum of separated cells is the sum of
their individual energies on the same oriented interval. -/
theorem stationCellJoined_energy (B : ℝ) (hu : ∀ i, ContDiff ℝ ∞ (u i))
    (h : ∀ i j, i ≠ j → Disjoint (tsupport (u i)) (tsupport (u j))) :
    (∫ t in (0 : ℝ)..B, (deriv (fun z => ∑ i, u i z) t) ^ 2) =
      ∑ i, ∫ t in (0 : ℝ)..B, (deriv (u i) t) ^ 2 := by
  calc
    (∫ t in (0 : ℝ)..B, (deriv (fun z => ∑ i, u i z) t) ^ 2) =
        ∫ t in (0 : ℝ)..B, ∑ i, ∑ j, deriv (u i) t * deriv (u j) t := by
      simp only [stationCellDerivSum hu, pow_two, Finset.sum_mul_sum]
    _ = ∑ i, ∫ t in (0 : ℝ)..B, (deriv (u i) t) ^ 2 := by
      simp only [pow_two]
      exact stationCellIntegralDiagonal B (fun i j t => deriv (u i) t * deriv (u j) t)
        (fun i j => ((hu i).continuous_deriv (by simp)).mul ((hu j).continuous_deriv (by simp)))
        (fun i j hij => (stationCell_cross (h i j hij) B).1)

/-- Only the corresponding cells contribute to the skew pairing of the
two joined profiles. -/
theorem stationCellJoined_skew (B : ℝ) (hu : ∀ i, ContDiff ℝ ∞ (u i))
    (hv : ∀ i, ContDiff ℝ ∞ (v i))
    (h : ∀ i j, i ≠ j → Disjoint (tsupport (u i)) (tsupport (v j))) :
    let f := fun z => ∑ i, u i z
    let g := fun z => ∑ i, v i z
    (-(∫ t in (0 : ℝ)..B, f t * deriv g t - deriv f t * g t)) =
      ∑ i, -(∫ t in (0 : ℝ)..B, u i t * deriv (v i) t - deriv (u i) t * v i t) := by
  let K (i j : ι) (t : ℝ) := u i t * deriv (v j) t - deriv (u i) t * v j t
  have hExpand (t : ℝ) :
      (∑ i, u i t) * (∑ j, deriv (v j) t) - (∑ i, deriv (u i) t) * (∑ j, v j t) =
        ∑ i, ∑ j, K i j t := by
    simp only [Finset.sum_mul_sum, ← Finset.sum_sub_distrib, K]
  have hDiag := stationCellIntegralDiagonal B K
    (fun i j => ((hu i).continuous.mul ((hv j).continuous_deriv (by simp))).sub
      (((hu i).continuous_deriv (by simp)).mul (hv j).continuous))
    (fun i j hij => (stationCell_cross (h i j hij) B).2)
  dsimp only
  simp_rw [stationCellDerivSum hu, stationCellDerivSum hv, hExpand]
  rw [hDiag, Finset.sum_neg_distrib]


end QG.Scalar.Measurements.Stations
