import QG.Scalar.Scattering.LowerClock.LowerClockBandOperators

/-! Removal of a cutoff when its error bound is uniform along the free orbit. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c}

private theorem lowerClock_free_tendsto_of_cutoff {l : Filter ℝ} {u y : x.H.E}
    (G : Op x.H) (C : ℕ → Op x.H) (v : ℕ → x.H.E) (b : ℕ → ℝ)
    (hb : Tendsto b atTop (𝓝 0)) (hv : Tendsto v atTop (𝓝 y))
    (hC : ∀ N, Tendsto (fun t => delayFreeConjugate x (C N) t u) l (𝓝 (v N)))
    (herror : ∀ N t, ‖delayFreeConjugate x G t u - delayFreeConjugate x (C N) t u‖ ≤ b N) :
    Tendsto (fun t => delayFreeConjugate x G t u) l (𝓝 y) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h₁ := Metric.tendsto_atTop.mp hb (ε/3) (by positivity)
  have h₂ := Metric.tendsto_atTop.mp hv (ε/3) (by positivity)
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨a', ha'⟩ := h₂
  let N := max a a'
  have hN₁ : b N < ε/3 := (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using ha N (le_max_left _ _))
  have hN₂ := ha' N (le_max_right _ _)
  filter_upwards [Metric.tendsto_nhds.mp (hC N) (ε/3) (by positivity)] with t ht
  have hE : dist (delayFreeConjugate x G t u) (delayFreeConjugate x (C N) t u) ≤ b N := by
    rw [dist_eq_norm]
    exact herror N t
  calc
    _ ≤ dist (delayFreeConjugate x G t u) (delayFreeConjugate x (C N) t u) +
        (dist (delayFreeConjugate x (C N) t u) (v N) + dist (v N) y) :=
      (dist_triangle _ _ _).trans (add_le_add_right (dist_triangle _ _ _) _)
    _ < ε := by linarith

end QG.Scalar.Scattering
