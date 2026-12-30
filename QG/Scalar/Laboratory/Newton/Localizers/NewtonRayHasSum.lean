import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicBlockWindows

/-! Convergence of the literal ray prefixes after vanishing shells are restored. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Fields

set_option autoImplicit false

/-- The literal square-block prefixes have the same limit as the retained shells
when every omitted shell of the selected colour vanishes. -/
theorem newton_ray_hasSum (d : ℕ) (i : Fin 2) (x : ℕ → completedHilbert.E)
    (y : completedHilbert.E) (keep : ℕ → Prop) [DecidablePred keep]
    (hSum : HasSum (fun n => if Nat.sqrt (d+n) % 2 = i.val ∧ keep n then x n else 0) y)
    (hZero : ∀ n, Nat.sqrt (d+n) % 2 = i.val → ¬ keep n → x n = 0) :
    Tendsto (fun k => ∑ n ∈ wickVertexDyadic_colourBlockPrefix d i k, x n) atTop (𝓝 y) := by
  have hPrefix (k : ℕ) : wickVertexDyadic_colourBlockPrefix d i k =
      (Finset.range (k^2-d)).filter (fun n => Nat.sqrt (d+n) % 2 = i.val) := by
    ext n
    rw [wickVertexDyadic_mem_colourBlockPrefix, Finset.mem_filter, Finset.mem_range,
      Nat.sqrt_lt']
    exact and_congr_left (fun _ => by omega)
  have hTop : Tendsto (fun k : ℕ => k^2-d) atTop atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [eventually_ge_atTop (m+d+1)] with k hk
    have hPow : k ≤ k^2 := le_self_pow₀ (by omega) (by decide)
    change m ≤ k^2-d
    omega
  refine (hSum.tendsto_sum_nat.comp hTop).congr fun k => ?_
  change (∑ n ∈ Finset.range (k^2-d),
    if Nat.sqrt (d+n) % 2 = i.val ∧ keep n then x n else 0) = _
  rw [hPrefix, Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hColour : Nat.sqrt (d+n) % 2 = i.val
  · by_cases hKeep : keep n
    · simp [hColour, hKeep]
    · simp [hColour, hKeep, hZero n hColour hKeep]
  · simp [hColour]

end QG.Scalar.Laboratory
