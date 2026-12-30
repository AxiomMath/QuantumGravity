import QG.Scalar.Dynamics.Einstein.MarkedWords.UpperSeries
import QG.Scalar.Dynamics.Einstein.MarkedWords.UpperMixed

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private response_moment_graph_spectral from QG.Scalar.Fields.Probes.Moments.ResponseMomentGraphCut

set_option autoImplicit false

/-- The mixed graph of an exact cut vector gives a one-row return series
on the whole spectral space with zero first-graph residual. -/
theorem response_series_of_mixed {c : Constants} {x : Realized c}
    {S : Sectors x.H} {u : x.H.E} {P : ℝ}
    (h : ResponseCutMixedBound x S (x.J u) P) : ResponseReturnSeries x S u (2 * P) := by
  have hNorm : ‖u‖ ≤ P := by
    simpa only [LinearIsometryEquiv.norm_map] using ResponseCutMixedBound.norm_le h
  let v (i : ℕ) : x.H.E := if i = 0 then u else 0
  let D (i : ℕ) : Set ℝ := if i = 0 then Set.univ else ∅
  let price : ℝ := if ‖u‖ = 0 then 1 else P / ‖u‖
  have hPrice : 1 ≤ price := by
    by_cases hu : ‖u‖ = 0
    · simp [price, hu]
    · have hPositive : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu)
      simpa only [price, ite_eq_right hu, le_div_iff₀ hPositive, one_mul] using hNorm
  have hPriceMul (hu : ‖u‖ ≠ 0) : price * ‖u‖ = P := by
    simp only [price, ite_eq_right hu, div_mul_cancel₀ _ hu]
  have hv0 : v 0 = u := by simp [v]
  have hSum : HasSum v u := by
    simpa only [hv0] using (hasSum_single (f := v) 0 fun i hi => by simp [v, hi])
  have hSquare : HasSum (fun i => (price * ‖v i‖)^2) ((price * ‖u‖)^2) := by
    simpa only [hv0] using
      (hasSum_single (f := fun i => (price * ‖v i‖)^2) 0 fun i hi => by simp [v, hi])
  refine ⟨1, zero_le_one, v, fun _ => responseMomentObservable, D, fun _ => price, 0, le_rfl,
    ?_, ?_, ?_, fun _ => hPrice, hSquare.summable, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i = 0 <;> simp [D, hi]
  · intro I n k
    have hInd (i : ℕ) : ‖ind (D i) (responseMomentObservable.value n k)‖^2 =
        if i = 0 then (1 : ℝ) else 0 := by
      by_cases hi : i = 0 <;> simp [D, hi, ind]
    simp only [hInd, Finset.sum_ite_eq']
    split <;> norm_num
  · intro i
    by_cases hi : i = 0
    · simp [D, hi, (responseMomentObservable.spectral S).unit]
    · simp [v, hi]
  · intro i
    by_cases hv : v i = 0
    · rw [hv]
      refine ⟨0, 0, graphMem.mpr (Submodule.zero_mem _), ?_, by simp, by simp⟩
      exact (response_moment_graph_spectral S 2 0 0).mpr (graphMem.mpr (Submodule.zero_mem _))
    · have hi : i = 0 := by
        by_contra hne
        exact hv (by simp [v, hne])
      subst i
      rw [hv0] at hv ⊢
      rw [hPriceMul (mt norm_eq_zero.mp hv)]
      obtain ⟨z, y, hz, hy, hBound⟩ := h
      rw [x.J.symm_apply_apply] at hz hy
      exact ⟨z, y, hz, hy, (le_add_of_nonneg_right (norm_nonneg y)).trans hBound,
        (le_add_of_nonneg_left (norm_nonneg z)).trans hBound⟩
  · rw [hSum.tsum_eq, sub_self]
    exact ⟨0, graphMem.mpr (Submodule.zero_mem _), norm_zero.le⟩
  · rw [hSquare.tsum_eq, Real.sqrt_sq (mul_nonneg (zero_le_one.trans hPrice) (norm_nonneg u))]
    have hBudget : price * ‖u‖ ≤ P := by
      by_cases hu : ‖u‖ = 0
      · rw [hu, mul_zero]
        exact (norm_nonneg u).trans hNorm
      · exact (hPriceMul hu).le
    simpa using mul_le_mul_of_nonneg_left hBudget (by norm_num : 0 ≤ (2 : ℝ))

end QG.Scalar.Fields
