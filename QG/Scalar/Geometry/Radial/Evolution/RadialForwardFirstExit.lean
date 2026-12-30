import QG.Scalar.Geometry.Radial.Evolution.RadialForwardEnergyComparison
import QG.Scalar.Geometry.Flow.CutContinue

/-! Signed continuation of the order-five chart tests using the
order-four energy and only the original order-six buffer. -/

noncomputable section
open Set

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH
open private stay_below_level from QG.Scalar.Geometry.Flow.CutContinue

/-- A continuous chart test that improves on every accepted
signed subslab stays below its threshold on the full signed interval. -/
theorem radial_forward_stay_below_level {T r : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-T) T)) (hInitial : f 0 < r)
    (hImprove : ∀ t ∈ Ioc 0 T, (∀ s ∈ Icc (-t) t, f s ≤ r) →
      f t < r ∧ f (-t) < r) :
    ∀ s ∈ Icc (-T) T, f s < r := by
  let g (t : ℝ) := max (f t) (f (-t))
  have hPos : MapsTo (fun t : ℝ => t) (Icc 0 T) (Icc (-T) T) :=
    fun t ht => ⟨by linarith [ht.1, ht.2], ht.2⟩
  have hNeg : MapsTo (fun t : ℝ => -t) (Icc 0 T) (Icc (-T) T) :=
    fun t ht => ⟨by linarith [ht.2], by linarith [ht.1, ht.2]⟩
  have hg : ContinuousOn g (Icc 0 T) := by
    intro t ht
    exact continuous_max.continuousAt.comp_continuousWithinAt
      (((hf.comp continuousOn_id hPos) t ht).prodMk
        ((hf.comp continuous_neg.continuousOn hNeg) t ht))
  have hg0 : g 0 < r := by simpa only [g, neg_zero, max_self] using hInitial
  have hle (s : ℝ) : f s ≤ g |s| := by
    change f s ≤ max (f |s|) (f (-|s|))
    by_cases hs : 0 ≤ s
    · rw [abs_of_nonneg hs]
      exact le_max_left _ _
    · rw [abs_of_neg (lt_of_not_ge hs), neg_neg]
      exact le_max_right _ _
  have hBelow := stay_below_level hg hg0 (fun t ht hInside => by
    have ht' := hImprove t ht (fun s hs => (hle s).trans (hInside |s| ⟨abs_nonneg _, abs_le.mpr hs⟩))
    exact max_lt_iff.mpr ht')
  intro s hs
  exact (hle s).trans_lt (hBelow |s| ⟨abs_nonneg _, abs_le.mpr hs⟩)

set_option maxHeartbeats 1200000 in
/-- The order-four energy on accepted subslabs strictly improves a chart
test bounded by the order-five norm. The initial gap is an explicit
condition on the original entrance increment, the buffered order-six
radius and the common energy constants. -/
theorem radial_forward_first_exit_of_order_four {T K ρ D r : ℝ}
    (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (_hD : 0 ≤ D) (hr : 0 < r)
    {u : ℝ → Amp} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-T) T)) (hInitial : f 0 < r)
    (hSmooth : ∀ s ∈ Icc (-T) T, SmoothEnergy (u s))
    (hBuffer : ∀ s ∈ Icc (-T) T, xNorm 6 (u s) ≤ ρ)
    (hLocal : ∀ t ∈ Ioc 0 T, (∀ s ∈ Icc (-t) t, f s ≤ r) →
      ∃ E : ℝ → ℝ, RadialForwardEnergyOn 4 t K u E (fun s => xNorm 5 (u s) ^ 4) ∧
        ∀ s ∈ Icc (-t) t, f s ≤ D * xNorm 5 (u s))
    (hGap : D ^ 2 * ρ * Real.sqrt
      (K * (K * xNorm 4 (u 0) ^ 2) * Real.exp ((1 + K * (1 + ρ ^ 2 * K)) * T)) < r ^ 2) :
    ∀ s ∈ Icc (-T) T, f s < r := by
  apply radial_forward_stay_below_level hf hInitial
  intro t ht hTests
  obtain ⟨E, hEnergy, hTest⟩ := hLocal t ht hTests
  have hsub : Icc (-t) t ⊆ Icc (-T) T := Icc_subset_Icc (neg_le_neg ht.2) ht.2
  let V := 1 + K * (1 + ρ ^ 2 * K)
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have hPrice (s : ℝ) (hs : s ∈ Icc (-t) t) : f s < r := by
    have hFour := radial_forward_order_four_energy_bound ht.1.le hK hρ
      (fun l hl => hSmooth l (hsub hl)) (fun l hl => hBuffer l (hsub hl)) hEnergy s hs
    have hExp : Real.exp (V * t) ≤ Real.exp (V * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hV)
    have hFour' : xNorm 4 (u s) ^ 2 ≤
        K * (K * xNorm 4 (u 0) ^ 2) * Real.exp (V * T) :=
      hFour.trans (mul_le_mul_of_nonneg_left hExp (by positivity))
    have hNorm := Real.le_sqrt_of_sq_le hFour'
    have hFive : xNorm 5 (u s) ^ 2 ≤
        ρ * Real.sqrt (K * (K * xNorm 4 (u 0) ^ 2) * Real.exp (V * T)) := by
      refine (radial_forward_xNorm_adjacent 4 (hSmooth s (hsub hs))).trans ?_
      rw [mul_comm ρ]
      exact mul_le_mul hNorm (hBuffer s (hsub hs)) (xNorm_nonneg _ _) (Real.sqrt_nonneg _)
    apply (hTest s hs).trans_lt
    apply lt_of_pow_lt_pow_left₀ 2 hr.le
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left hFive (sq_nonneg D)).trans_lt (by
      simpa only [mul_assoc, V] using hGap)
  exact ⟨hPrice t ⟨by linarith [ht.1], le_rfl⟩, hPrice (-t) ⟨le_rfl, by linarith [ht.1]⟩⟩

end QG.Scalar.Geometry.Dirichlet
