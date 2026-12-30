import QG.Scalar.Fields.Operators.LabelDual
import Mathlib.Analysis.ODE.ExistUnique

/-! Picard existence on the closed ball of screened increments. -/

noncomputable section

open Metric Set
open scoped NNReal Topology

namespace QG.Scalar.Fields

set_option autoImplicit false

/-- Solve the autonomous equation on the screened increment ball.
The Picard interval is twice as long in each direction as the requested
interval, so the derivative at each requested endpoint is two-sided. -/
theorem newton_arc_picard {ε K : ℝ} (hε : 0 < ε) (hK : 0 ≤ K) (F : screenSpace → screenSpace)
    (hF : ∀ u, ‖u‖ ≤ ε → ‖F u‖ ≤ ε/2)
    (hLip : ∀ u v, ‖u‖ ≤ ε → ‖v‖ ≤ ε → ‖F u - F v‖ ≤ K * ‖u - v‖) :
    ∃ α : ℝ → screenSpace, α 0 = 0 ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, ‖α t‖ ≤ ε ∧ HasDerivAt α (F (α t)) t := by
  let t₀ : Icc (-2 : ℝ) 2 := ⟨0, by norm_num⟩
  let radius : ℝ≥0 := ⟨ε, hε.le⟩
  let speed : ℝ≥0 := ⟨ε/2, div_nonneg hε.le (by norm_num)⟩
  let lip : ℝ≥0 := ⟨K, hK⟩
  have hNorm {u : screenSpace} : u ∈ closedBall (0 : screenSpace) radius ↔ ‖u‖ ≤ ε := by
    rw [mem_closedBall_iff_norm, sub_zero]
    rfl
  have hPicard : IsPicardLindelof (fun _ => F) t₀ 0 radius 0 speed lip := by
    apply IsPicardLindelof.of_time_independent
    · exact fun u hu => hF u (hNorm.mp hu)
    · apply LipschitzOnWith.of_dist_le_mul
      intro u hu v hv
      rw [dist_eq_norm, dist_eq_norm]
      exact hLip u v (hNorm.mp hu) (hNorm.mp hv)
    · change ε/2 * max ((2 : ℝ) - 0) (0 - -2) ≤ ε - 0
      simp only [sub_zero, zero_sub, neg_neg, max_self]
      linarith
  have hZero : (0 : screenSpace) ∈ closedBall 0 (0 : ℝ) := mem_closedBall_self le_rfl
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hPicard hZero
  have hBall (t : ℝ) : α.compProj t ∈ closedBall (0 : screenSpace) radius :=
    α.compProj_mem_closedBall hPicard.mul_max_le
  have hEq : EqOn α.compProj (ODE.picard (fun _ => F) 0 0 α.compProj) (Icc (-2 : ℝ) 2) := by
    intro t ht
    rw [ODE.FunSpace.compProj_of_mem ht]
    exact (ODE.FunSpace.isFixedPt_next_iff hPicard hZero).mp hα ⟨t, ht⟩
  refine ⟨α.compProj, ?_, fun t ht => ⟨hNorm.mp (hBall t), ?_⟩⟩
  · change α.compProj (t₀ : ℝ) = 0
    rw [ODE.FunSpace.compProj_val, ODE.FunSpace.apply_of_zero]
  · have ht' : t ∈ Ioo (-2 : ℝ) 2 :=
      ⟨lt_of_lt_of_le (by norm_num) ht.1, lt_of_le_of_lt ht.2 (by norm_num)⟩
    have ht'' := Ioo_subset_Icc_self ht'
    have hd := ODE.hasDerivWithinAt_picard_Icc t₀.property hPicard.continuousOn_uncurry
      α.continuous_compProj.continuousOn (fun t _ => hBall t) (0 : screenSpace) ht''
    exact (hd.congr_of_mem hEq ht'').hasDerivAt (Icc_mem_nhds ht'.1 ht'.2)

end QG.Scalar.Fields
