import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators

/-! Finite mixtures of a skew-paired family on the station cell. -/

open MeasureTheory
open scoped BigOperators ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Rotate each pair of coefficients by a quarter turn. -/
def stationCellQuarter {n : ℕ} (a : Fin n × Bool → ℝ) (i : Fin n × Bool) : ℝ :=
  if i.2 then a (i.1, false) else -a (i.1, true)

/-- The finite linear combination with coefficients `a`. -/
noncomputable def stationCellMix {n : ℕ}
    (f : Fin n × Bool → ℝ → ℝ) (a : Fin n × Bool → ℝ) (t : ℝ) : ℝ :=
  ∑ i, a i * f i t

theorem stationCellMix_smooth {n : ℕ} (f : Fin n × Bool → ℝ → ℝ)
    (hf : ∀ i, ContDiff ℝ ∞ (f i) ∧ tsupport (f i) ⊆ Set.Ioo (-(1/3:ℝ)) (1/3))
    (a : Fin n × Bool → ℝ) :
    ContDiff ℝ ∞ (stationCellMix f a) ∧
      tsupport (stationCellMix f a) ⊆ Set.Ioo (-(1/3:ℝ)) (1/3) := by
  constructor
  · exact ContDiff.sum fun i _ => ContDiff.const_smul (a i) (hf i).1
  · have hs : tsupport (stationCellMix f a) ⊆ ⋃ i, tsupport (f i) := by
      refine closure_minimal (fun x hx => ?_) (isClosed_iUnion_of_finite fun _ => isClosed_closure)
      by_contra h
      apply hx
      exact Finset.sum_eq_zero fun i _ =>
        mul_eq_zero_of_right (a i) (image_eq_zero_of_notMem_tsupport
          (fun hi => h (Set.mem_iUnion.mpr ⟨i, hi⟩)))
    exact hs.trans (Set.iUnion_subset fun i => (hf i).2)

/-- The mixture and its quarter turn have unit skew pairing for unit coefficients. -/
theorem stationCellMix_skew {n : ℕ} (f : Fin n × Bool → ℝ → ℝ)
    (hf : ∀ i, ContDiff ℝ ∞ (f i) ∧ tsupport (f i) ⊆ Set.Ioo (-(1/3:ℝ)) (1/3))
    (hPair : ∀ i j, (∫ t : ℝ, deriv (f i) t * f j t - f i t * deriv (f j) t) =
      if i.1 = j.1 then (if i.2 = j.2 then 0 else if i.2 then -1 else 1) else 0)
    (a : Fin n × Bool → ℝ) (ha : ∑ i, (a i)^2 = 1) :
    let u := stationCellMix f a
    let v := stationCellMix f (stationCellQuarter a)
    (∫ t : ℝ, deriv u t * v t - u t * deriv v t) = 1 := by
  classical
  let b := stationCellQuarter a
  change (∫ t : ℝ, deriv (stationCellMix f a) t * stationCellMix f b t -
    stationCellMix f a t * deriv (stationCellMix f b) t) = 1
  let K (i j : Fin n × Bool) (t : ℝ) :=
    deriv (f i) t * f j t - f i t * deriv (f j) t
  have hcompact (i : Fin n × Bool) : HasCompactSupport (f i) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure ((hf i).2.trans Set.Ioo_subset_Icc_self)
  have hterm (i j : Fin n × Bool) : Integrable (fun t : ℝ => (a i * b j) * K i j t) := by
    have hi := ((hf i).1.continuous_deriv (by simp)).mul (hf j).1.continuous
    have hj := (hf i).1.continuous.mul ((hf j).1.continuous_deriv (by simp))
    have hs₁ : HasCompactSupport (fun t => deriv (f i) t * f j t) :=
      (hcompact i).deriv.mul_right
    have hs₂ : HasCompactSupport (fun t => f i t * deriv (f j) t) :=
      (hcompact i).mul_right
    exact ((hi.sub hj).integrable_of_hasCompactSupport (hs₁.sub hs₂)).const_mul _
  have hderiv (c : Fin n × Bool → ℝ) (t : ℝ) :
      deriv (stationCellMix f c) t = ∑ i, c i * deriv (f i) t := by
    unfold stationCellMix
    rw [deriv_fun_sum (fun i _ => (((hf i).1.differentiable (by simp)).differentiableAt).const_mul _)]
    simp only [deriv_const_mul_field]
  calc
    _ = ∫ t : ℝ, ∑ i, ∑ j, (a i * b j) * K i j t := by
      congr with t
      simp only [hderiv, stationCellMix]
      simp only [Finset.sum_mul]
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl fun j _ => ?_)
      dsimp [K]
      ring
    _ = ∑ i, ∑ j, (a i * b j) * ∫ t : ℝ, K i j t := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hterm i j))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ (fun j _ => hterm i j)]
      simp only [integral_const_mul]
    _ = ∑ i, (a i)^2 := by
      refine Finset.sum_congr rfl ?_
      rintro ⟨k, u⟩ _
      cases u <;>
        simp [K, hPair, b, stationCellQuarter, Fintype.sum_prod_type, pow_two]
    _ = 1 := ha

end QG.Scalar.Measurements.Stations
