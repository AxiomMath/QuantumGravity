import QG.Scalar.Measurements.Stations.Cells.StationCellPotential
import QG.Scalar.Measurements.Stations.Cells.StationCellSmooth

/-! Physical conformal loads and transverse jets of one affine profile. -/

noncomputable section

open Set
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

def stationCellForce (V F : ℕ → ℝ → ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  ∑ i : Fin (j+1), (j.choose i.val : ℝ) * (V (j-i.val) x * F i.val x)

/-- The actual relations of `sp:III:jetcell`, on the closed conformal cell. The same affine
trace f is used for every angular eigenvalue. -/
structure StationCellJets (C : StationCellCore) (p : StationCellPoint)
    (f : ℝ → ℝ) (a : ℝ) (d : ℕ) (F : ℕ → ℝ → ℝ) : Prop where
  smooth : ∀ j ≤ d, ContDiff ℝ ∞ (F j)
  support : ∀ j ≤ d, tsupport (F j) ⊆ Ioo (C.coordinate p (-(1/2))) (C.coordinate p (1/2))
  read : ∀ j ≤ d, ∀ ξ ∈ StationCellInterval,
    F j (C.coordinate p ξ) = (C.wave p).transverse f a j ξ
  step : ∀ j < d, ∀ x ∈ Icc (C.coordinate p (-(1/2))) (C.coordinate p (1/2)),
    F (j+1) x = -(1/2:ℝ) * deriv (F j) x +
      (1/2:ℝ) * ∫ y in (C.coordinate p (-(1/2)))..x, stationCellForce (C.potential p a) F j y
  whole : ∀ j < d, (∫ y in (C.coordinate p (-(1/2)))..(C.coordinate p (1/2)),
    stationCellForce (C.potential p a) F j y) = 0

variable {C : StationCellCore} {p : StationCellPoint} {a : ℝ} {d : ℕ}
  {f : ℝ → ℝ} {F : ℕ → ℝ → ℝ} {U : Set StationCellPoint}

theorem StationCellJets.trace (h : StationCellJets C p f a d F) :
    ∀ ξ ∈ StationCellInterval, F 0 (C.coordinate p ξ) = f ξ := by
  intro ξ hξ
  rw [h.read _ (Nat.zero_le _) _ hξ,StationCellWave.transverse_zero]

theorem StationCellCore.Analytic.force_continuous (h : C.Analytic U) (hp : p ∈ U)
    (a : ℝ) {j : ℕ} (hF : ∀ i ≤ j, ContDiff ℝ ∞ (F i)) :
    ContinuousOn (stationCellForce (C.potential p a) F j)
      (C.coordinate p '' StationCellInterval) := by
  unfold stationCellForce
  exact continuousOn_finsetSum _ fun i _ => continuousOn_const.mul
    ((h.potential_continuous hp a _).mul (hF _ (Nat.le_of_lt_succ i.isLt)).continuous.continuousOn)

theorem StationCellCore.Analytic.force_eq (h : C.Analytic U) (hp : p ∈ U)
    {j : ℕ} (hF : ∀ i ≤ j, ∀ ξ ∈ StationCellInterval,
      F i (C.coordinate p ξ) = (C.wave p).transverse f a i ξ)
    (ξ : ℝ) (hξ : ξ ∈ StationCellInterval) :
    (C.wave p).potentialLoad f a j ξ =
      (C.wave p).jac ξ * stationCellForce (C.potential p a) F j (C.coordinate p ξ) := by
  unfold StationCellWave.potentialLoad stationCellForce
  apply congrArg ((C.wave p).jac ξ * ·)
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [hF _ (Nat.le_of_lt_succ i.isLt) _ hξ,h.potential hp a _ ξ hξ]

end QG.Scalar.Measurements.Stations
