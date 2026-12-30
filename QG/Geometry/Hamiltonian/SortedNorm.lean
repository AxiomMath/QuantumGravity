import QG.Geometry.Constraints.NormComparison

/-! The norm obtained by summing the sorted derivatives of a weighted datum. -/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace QG.Geometry
open ScalarModel

def sobSum {n d : ℕ} (u : Sob n d) : ℝ := by
  classical
  exact ∑ a : Orders n, if Monotone a.2 then ‖u.val a‖ else 0

theorem sobSum_nonneg {n d : ℕ} (u : Sob n d) : 0 ≤ sobSum u := by
  classical
  exact Finset.sum_nonneg fun a _ => by split <;> positivity

theorem continuous_sobSum (n d : ℕ) : Continuous (@sobSum n d) := by
  classical
  unfold sobSum
  refine continuous_finsetSum _ fun a _ => ?_
  by_cases ha : Monotone a.2
  · simp only [ite_eq_left ha]
    exact ((continuous_apply a).comp continuous_subtype_val).norm
  · simp only [ite_eq_right ha]
    exact continuous_const

private theorem sobSum_eq {n d : ℕ} {u : Sob n d} {f : Function3}
    (h : ∀ a : Orders n, ⇑(u.val a) =ᵐ[volume] fun x =>
      bracket x ^ (d+a.1.val) * spatialDerivative f (List.ofFn a.2) x) :
    ENNReal.ofReal (sobSum u) = weightedNorm n (-3/4 - (d : ℝ)) f := by
  classical
  unfold sobSum weightedNorm
  rw [ENNReal.ofReal_sum_of_nonneg (fun a _ => by split <;> positivity), Fintype.sum_sigma]
  rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ =>
    ∑ a : Fin k → Axis, if Monotone a then
      eLpNorm (fun x => Real.sqrt (1 + ‖x‖ ^ 2) ^ ((k : ℝ) - (-3/4 - (d : ℝ)) - 3/4) *
        spatialDerivative f (List.ofFn a) x) 4 volume else 0)]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : Monotone a
  · simp only [ite_eq_left ha]
    have hexp : (k.val : ℝ) - (-3/4 - (d : ℝ)) - 3/4 = ((d + k.val : ℕ) : ℝ) := by
      push_cast
      ring
    simp only [ofReal_norm, hexp, Real.rpow_natCast]
    exact (Lp.enorm_def _).trans (eLpNorm_congr_ae (h ⟨k, a⟩))
  · simp only [ite_eq_right ha, ENNReal.ofReal_zero]

theorem sobSum_test (n d : ℕ) (f : Test) :
    ENNReal.ofReal (sobSum (includeTest n d f)) = weightedNorm n (-3/4 - (d : ℝ)) f := by
  apply sobSum_eq
  intro a
  rw [← testDerivatives_apply]
  exact weightedL4_ae _ _

theorem sobSum_smooth {n d : ℕ} (u : Sob (n+1) d)
    (hs : ∀ m : ℕ, ContDiff ℝ m (⇑(sobValue n d u))) :
    ENNReal.ofReal (sobSum u) = weightedNorm (n+1) (-3/4 - (d : ℝ)) (sobValue n d u) :=
  sobSum_eq (sob_coordinate hs)

theorem sobSum_neg {n d : ℕ} (u : Sob n d) : sobSum (-u) = sobSum u := by
  classical
  unfold sobSum
  exact Finset.sum_congr rfl fun a _ => by rw [show (-u).val a = -(u.val a) from rfl, norm_neg]

theorem norm_le_sobSum {n d : ℕ} (u : Sob n d) : ‖u‖ ≤ sobSum u := by
  refine (dense_tests n d).induction_on u (isClosed_le continuous_norm (continuous_sobSum n d))
    fun f => ?_
  have h := norm_includeTest_le n d f
  rw [← sobSum_test, ENNReal.toReal_ofReal (sobSum_nonneg _)] at h
  exact h

theorem sobSum_le {n d : ℕ} (u : Sob n d) : sobSum u ≤ orderCount n * ‖u‖ := by
  classical
  calc
    sobSum u ≤ ∑ _ : Orders n, ‖u‖ := by
      apply Finset.sum_le_sum
      intro a _
      split
      · exact norm_le_pi_norm u.val a
      · exact norm_nonneg _
    _ = orderCount n * ‖u‖ := by
      unfold orderCount
      simp only [Finset.sum_mul, one_mul, Fintype.sum_sigma]
      exact Fin.sum_univ_eq_sum_range (fun k => ∑ _ : Fin k → Axis, ‖u‖) (n + 1)

end QG.Geometry
