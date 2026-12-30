import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleColumn

/-! Reindexing and propagating normalized energy graph bounds. -/

noncomputable section

open Filter
open scoped BigOperators

namespace QG.Scalar.Fields

open ScalarModel QG.Spectral
open QG.Scalar.Measurements.Laboratory.PlanePrice (bound_enlarge)

set_option autoImplicit false

/-- An eventually large choice of index carries the original scale band. -/
def ResponseScale.reindex (s : ResponseScale) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    ResponseScale :=
  ⟨s.L ∘ φ, s.R ∘ φ, s.large.comp hφ, hφ.eventually s.band⟩

variable {H : Hilbert} {E : Spectrum H} {s : ResponseScale}
    {p : ℕ → ℝ} {u : ℕ → H.E}

theorem ScaleColumn.reindex (h : ScaleColumn E s p u) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) : ScaleColumn E (s.reindex hφ) (p ∘ φ) (u ∘ φ) := by
  refine ⟨hφ.eventually h.1, fun m ε hε => ?_⟩
  obtain ⟨C, hC, hGraph⟩ := h.2 m ε hε
  exact ⟨C, hC, hφ.eventually hGraph⟩

/-- Orderwise graph bounds for a family of unitaries preserve the column price. -/
theorem ScaleColumn.propagate (h : ScaleColumn E s p u) {U : ℕ → Unitary H H}
    (hU : ∀ m : ℕ, ∃ C ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ v y,
      Graph (E.power m) v y → E.graphBound m (U n v) (C*‖y‖)) :
    ScaleColumn E s p (fun n => U n (u n)) := by
  choose K hK hPropagate using hU
  refine ⟨h.1, fun m ε hε => ?_⟩
  obtain ⟨C, hC, hGraph⟩ := h.2 m ε hε
  let orders := Finset.range (m+1)
  let total := ∑ j ∈ orders, K j
  have hTotal : 0 ≤ total := Finset.sum_nonneg fun j _ => hK j
  refine ⟨total*C, mul_nonneg hTotal hC, ?_⟩
  filter_upwards [hGraph, (orders.eventually_all).mpr (fun j _ => hPropagate j)]
    with n hn hOut j hj
  have hj' : j ∈ orders := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  have hKj : K j ≤ total := Finset.single_le_sum (f := K) (fun i _ => hK i) hj'
  obtain ⟨y, hy, hyNorm⟩ := hn j hj
  refine bound_enlarge (hOut j hj' _ _ hy) ?_
  exact (mul_le_mul hKj hyNorm (norm_nonneg _) hTotal).trans_eq (by ring)

/-- Rapid comparison of the forward values transfers to the inverses on
columns whose pullback by the comparison unitary also has unit price. -/
theorem response_inverse_rapid (U V : ℕ → Unitary H H)
    (hV : ∀ {u}, ScaleColumn E s 1 u → ScaleColumn E s 1 (fun n => (V n).symm (u n)))
    (h : ∀ {u}, ScaleColumn E s 1 u → ∀ p > (0 : ℝ), ∀ᶠ n in atTop,
      ‖U n (u n) - V n (u n)‖ ≤ (s.L n)^(-p)) :
    ∀ {u}, ScaleColumn E s 1 u → ∀ p > (0 : ℝ), ∀ᶠ n in atTop,
      ‖(U n).symm (u n) - (V n).symm (u n)‖ ≤ (s.L n)^(-p) := by
  intro u hu p hp
  filter_upwards [h (hV hu) p hp] with n hn
  rw [← (U n).norm_map (_ - _), map_sub, (U n).apply_symm_apply, norm_sub_rev]
  simpa only [(V n).apply_symm_apply] using hn

end QG.Scalar.Fields
