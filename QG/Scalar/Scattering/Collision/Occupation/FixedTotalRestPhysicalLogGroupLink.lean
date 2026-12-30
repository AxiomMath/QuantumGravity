import QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestSignedGroupLogDerivative
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestWeightedGroupLink

/-! The propagated physical count cut and actual group provide the
weighted log-chart links with time continuity. -/

noncomputable section
open Filter NormedSpace Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

local notation "H₀" => fixedTotalOccupationSumHilbert (1,0) unitOccupationTotal_future
local notation "Fibre" => FixedTotalOccupationSum (1,0) unitOccupationTotal_future
local notation "Op₀" => Op H₀

open private continuous_exp_time from QG.Scalar.Scattering.Collision.Mixed.MixedDuhamel

/-- An extra strictly larger output weight gives time continuity of the
represented physical group and its cutoffs on the smaller output weight. -/
def fixedTotalRestLogGroupLink_of_propagation
    {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hbd : b < d)
    (T : ℕ → ℝ → Op₀) (D : Set ℝ) (G : ℝ → BoundedInteraction.Group H₀)
    (E E' : ℕ → ℝ → ℝ → Op₀) (U U' : ℝ → ℝ → Op₀)
    (h : ∀ y ∈ D, ∀ s, |s| ≤ 1 →
      (∀ N u, fixedTotalWeightDecode b hb (E N y s u) =
        exp (s • (Complex.I • T N y)) (fixedTotalWeightDecode a ha u)) ∧
      (∀ u, fixedTotalWeightDecode b hb (U y s u) =
        (G y).U s (fixedTotalWeightDecode a ha u)) ∧
      (∀ N, ‖E N y s‖ ≤ 2) ∧ ‖U y s‖ ≤ 2 ∧
      (∀ u, Tendsto (fun N => E N y s u) atTop (𝓝 (U y s u))))
    (h' : ∀ y ∈ D, ∀ s, |s| ≤ 1 →
      (∀ N u, fixedTotalWeightDecode d (hb.trans hbd.le) (E' N y s u) =
        exp (s • (Complex.I • T N y)) (fixedTotalWeightDecode a ha u)) ∧
      (∀ u, fixedTotalWeightDecode d (hb.trans hbd.le) (U' y s u) =
        (G y).U s (fixedTotalWeightDecode a ha u)) ∧
      (∀ N, ‖E' N y s‖ ≤ 2) ∧ ‖U' y s‖ ≤ 2) :
    FixedTotalRestLogGroupLink T D ha hb where
  cut := E
  group := U
  decode := fun y hy s hs => (h y hy s hs).1
  bound := fun y hy s hs => (h y hy s hs).2.2.1
  group_bound := fun y hy s hs => (h y hy s hs).2.2.2.1
  limit := fun y hy s hs => (h y hy s hs).2.2.2.2
  cut_continuous := by
    intro y hy N u
    let f (s : ℝ) := exp (s • (Complex.I • T N y)) (fixedTotalWeightDecode a ha u)
    have hf : Continuous f :=
      (ContinuousLinearMap.apply ℂ Fibre (fixedTotalWeightDecode a ha u)).continuous.comp
        (continuous_exp_time (Complex.I • T N y))
    refine continuousOn_fixedTotalWeightedOrbit_of_higher hb hbd f (fun s => E' N y s u)
      (fun s => E N y s u) hf.continuousOn (2*‖u‖) ?_ ?_
    · intro s hs
      obtain ⟨hDecode, _, hNorm, _⟩ := h' y hy s (abs_le.mpr hs)
      exact ⟨hDecode N u, (E' N y s).le_of_opNorm_le (hNorm N) u⟩
    · exact fun s hs => (h y hy s (abs_le.mpr hs)).1 N u
  group_continuous := by
    intro y hy u
    let f (s : ℝ) := (G y).U s (fixedTotalWeightDecode a ha u)
    refine continuousOn_fixedTotalWeightedOrbit_of_higher hb hbd f (fun s => U' y s u)
      (fun s => U y s u) ((G y).continuous _).continuousOn (2*‖u‖) ?_ ?_
    · intro s hs
      obtain ⟨_, hDecode, _, hNorm⟩ := h' y hy s (abs_le.mpr hs)
      exact ⟨hDecode u, (U' y s).le_of_opNorm_le hNorm u⟩
    · exact fun s hs => (h y hy s (abs_le.mpr hs)).2.1 u

end QG.Scalar.Scattering
