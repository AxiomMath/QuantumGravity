import QG.Scalar.Measurements.Stations.Cells.StationCellResidual
import QG.Scalar.Measurements.Stations.Cells.StationCellRowJets

/-! Physical transverse jets for an arbitrary pair of row coefficients. -/

noncomputable section

open Set QG.ScalarModel.Null QG.Canonical.StationPlacement
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

variable {C : StationCellCore} {U : Set StationCellPoint} {G b y r : ℝ}
  {u : ℝ × ℝ} {n d : ℕ} {B : StationCellBasis n} {I : Band}
  (T : StationCellChoice (stationCellMatrix d C.wave B) U G b u y r)

/-- The unit-row estimates extend to all pairs by homogeneity, carrying
the norm of the coefficient pair in each jet bound. -/
theorem StationCellChoice.scaled_jets (h : C.Analytic U)
    (hI : StationCellPatch b y r I) {w : ℝ} (hw : 0 < w) :
    ∃ A : Fin (d+1) → ℕ → ℝ, (∀ j l, 0 < A j l) ∧
    ∀ {N : ℕ}, 0 < N → ∀ θ ∈ Metric.closedBall u r, ∀ J : Cell,
      J.range ⊆ I.range → J.upper - J.lower = w * (b/N) →
    ∀ v : Bool → ℝ, ∀ m ≥ (0:ℝ),
      let p := stationCellParam G b (stationCellCoord b θ J)
      ∃ F : ℕ → ℝ → ℝ, (∀ j ≤ d, ContDiff ℝ ∞ (F j)) ∧
        (∀ j ≤ d, tsupport (F j) ⊆ Set.Ioo (C.coordinate p (-(1/2))) (C.coordinate p (1/2))) ∧
        (∀ ξ ∈ StationCellInterval, F 0 (C.coordinate p ξ) =
          T.row B θ J v (J.center + (J.upper - J.lower)*ξ)) ∧
        (∀ j < d, ∀ x : ℝ, 2 * deriv (F (j+1)) x + deriv (deriv (F j)) x =
          stationCellForce (C.potential p (m*(m+1))) F j x) ∧
        ∀ j : Fin (d+1), ∀ l x, |iteratedDeriv l (F j.val) x| ≤
          A j l * (N:ℝ)^(j.val+l) * (1+m/N)^(2*j.val) *
            Real.sqrt ((v false)^2+(v true)^2) := by
  obtain ⟨A, hA, hUniform⟩ := T.row_jets h hI hw
  refine ⟨A, hA, ?_⟩
  intro N hN θ hθ J hJ hWidth v m hm p
  let t := Real.sqrt ((v false)^2+(v true)^2)
  let vUnit : Bool → ℝ := fun s => if t = 0 then (if s then 0 else 1) else v s / t
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have htSq : t^2 = (v false)^2 + (v true)^2 := Real.sq_sqrt (by positivity)
  have hUnit : (vUnit false)^2 + (vUnit true)^2 = 1 := by
    by_cases hZero : t = 0
    · norm_num [vUnit, hZero]
    · simp only [vUnit, hZero, ↓reduceIte, div_pow, ← add_div, ← htSq]
      exact div_self (pow_ne_zero _ hZero)
  have hScale (s : Bool) : t * vUnit s = v s := by
    by_cases hZero : t = 0
    · have hSq : (v false)^2 + (v true)^2 = 0 := by simpa [hZero] using htSq.symm
      rw [hZero, zero_mul]
      cases s
      · nlinarith [sq_nonneg (v true)]
      · nlinarith [sq_nonneg (v false)]
    · simp only [vUnit, hZero, ↓reduceIte]
      field_simp [hZero]
  obtain ⟨F, hJets, hTrace, hBound⟩ := hUniform hN θ hθ J hJ hWidth vUnit hUnit m hm
  have hp := T.inside (hI.coord hθ hJ)
  have hWidthPos : 0 < p.2 := by
    change 0 < (J.upper-J.lower)/b
    exact div_pos (sub_pos.mpr (J.ordered.1.trans J.ordered.2)) hI.positive
  refine ⟨fun j x => t * F j x, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun j hj => contDiff_const.mul (hJets.smooth j hj)
  · exact fun j hj => tsupport_mul_subset_right.trans (hJets.support j hj)
  · intro ξ hξ
    change t * F 0 (C.coordinate p ξ) = _
    rw [hTrace ξ hξ]
    unfold StationCellChoice.row
    simp only [mul_add, ← mul_assoc, hScale]
  · intro j hj x
    rw [deriv_const_mul_field, deriv_const_mul_field', deriv_const_mul_field]
    have hForce : stationCellForce (C.potential p (m*(m+1))) (fun i y => t * F i y) j x =
        t * stationCellForce (C.potential p (m*(m+1))) F j x := by
      unfold stationCellForce
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hForce, ← mul_left_comm (a := t) (b := 2), ← mul_add, hJets.wave h hp hWidthPos hj x]
  · intro j l x
    rw [iteratedDeriv_const_mul_field, abs_mul, abs_of_nonneg ht, mul_comm t]
    exact mul_le_mul_of_nonneg_right (hBound j l x) ht

end QG.Scalar.Measurements.Stations
