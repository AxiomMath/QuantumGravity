import QG.Scalar.Fields.Returns.Laws.ScalarParity
import QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
import QG.Scalar.Fields.Returns.Laws.ScaledHistory

/-! Tensor parity of the quadratic return of a scalar history. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields.ScalarParity

open ScalarModel

/-- Every scalar history has scalar sign symmetry on a common
neighbourhood of zero kick size. -/
theorem follow_scaled_reflect_near {c : Constants} {C : Chart c} (e : Canonical.Evolution C)
    {d : History} (hd : scalarList c d) :
    ∃ ε > 0, ∀ b ∈ Metric.ball (0 : ℝ) ε,
      Canonical.follow e (scaled (-b) d) =ᵐ[volume] reflect (Canonical.follow e (scaled b d)) := by
  obtain ⟨ε, hε, hreg, _, _⟩ := Fields.scaled_history_smooth e d
  exact ⟨ε, hε, fun b hb => follow_scaled_reflect e d b hd (hreg b hb)⟩

private theorem tendsto_neg_punctured :
    Tendsto (fun b : ℝ => -b) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa only [neg_zero] using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with b hb
    exact neg_ne_zero.mpr hb

private theorem l2Limit_neg {f : ℝ → Amp} {r : Amp}
    (h : L2Limit (𝓝[≠] (0 : ℝ)) f r) : L2Limit (𝓝[≠] (0 : ℝ)) (fun b => f (-b)) r :=
  ⟨h.1, tendsto_neg_punctured.eventually h.2.1, h.2.2.comp tendsto_neg_punctured⟩

/-- An actual quadratic return of scalar kicks has vanishing scalar
component Lebesgue almost everywhere. -/
theorem return_wave_tensorOnly {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {d : History} {r : Amp} (hd : scalarList c d) (hr : Canonical.ReturnWave e d r) :
    TensorOnly r := by
  let f (b : ℝ) := (b ^ 2)⁻¹ • toAmp c (Canonical.follow e (scaled b d))
  have hl : L2Limit (𝓝[≠] (0 : ℝ)) f r := Fields.return_amplitude_l2 hr
  have hpar : ∀ᶠ b in 𝓝[≠] (0 : ℝ), f (-b) =ᵐ[volume] reflect (f b) := by
    obtain ⟨B, hB⟩ := hr.2.2 0
    filter_upwards [hB] with b hb
    have he := follow_scaled_reflect e d b hd hb.1
    dsimp only [f]
    rw [show (-b) ^ 2 = b ^ 2 by ring, reflect_smul, reflect_toAmp]
    filter_upwards [he] with k hk
    change Canonical.follow e (scaled (-b) d) 0 k =
      reflect (Canonical.follow e (scaled b d)) k at hk
    simp only [toAmp, weightedAmp, Pi.smul_apply, hk]
  have hlim : L2Limit (𝓝[≠] (0 : ℝ)) f (reflect r) := by
    refine l2Limit_congr (l2Limit_reflect (l2Limit_neg hl)) ?_ EventuallyEq.rfl
    filter_upwards [hpar] with b hb
    simpa only [reflect_involutive] using reflect_congr hb
  have he := Fields.return_coefficient_unique hr hlim
  filter_upwards [he] with k hk
  have hs : r k sc = -r k sc := congrFun hk sc
  linear_combination (1 / 2 : ℂ) * hs

end QG.Scalar.Fields.ScalarParity
