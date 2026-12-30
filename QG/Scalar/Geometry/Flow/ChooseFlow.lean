import QG.Scalar.Geometry.Normalization.VacuumFlow

/-! A single flow selected from the solutions for all admissible sizes. -/

noncomputable section
open MeasureTheory Set

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Boson QG.Canonical.BH.RegularFlow Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1500000

namespace HamiltonianBranch
variable {c : Constants} (H : HamiltonianBranch c)

/-- Selecting at the norm of each nonzero datum gives one trajectory
valid for every larger advertised initial size. -/
theorem choose_flow {δ₀ τ K : ℝ} (hτ : 0 < τ) (hK : 1 ≤ K)
    (h : ∀ y, SmoothEnergy y → ∀ δ : ℝ, xNorm 6 y ≤ δ → δ ∈ Ioc 0 δ₀ →
      ∃ f, solves H.radius H.gradient.grad y f (τ / δ) ∧
        ∀ t, |t| ≤ τ / δ → xNorm 6 (f t) ≤ K * δ) :
    ∃ flow : Amp → ℝ → Amp, ∀ y, SmoothEnergy y → ∀ δ : ℝ,
      xNorm 6 y ≤ δ → δ ∈ Ioc 0 δ₀ →
        solves H.radius H.gradient.grad y (flow y) (τ / δ) ∧
        ∀ t, |t| ≤ τ / δ → xNorm 6 (flow y t) ≤ K * δ := by
  classical
  let admissible (y : Amp) := SmoothEnergy y ∧ xNorm 6 y ∈ Ioc 0 δ₀
  have hchosen (y : Amp) (hy : admissible y) :=
    h y hy.1 (xNorm 6 y) le_rfl hy.2
  let flow (y : Amp) := if hy : admissible y then (hchosen y hy).choose else (fun _ => 0)
  refine ⟨flow, ?_⟩
  intro y hy δ hd hδ
  have hKn : 0 ≤ K := zero_le_one.trans hK
  by_cases hz : xNorm 6 y = 0
  · have hnot : ¬ admissible y := fun h => (lt_irrefl (0 : ℝ)) (hz ▸ h.2.1)
    have hf : flow y = fun _ => (0 : Amp) := dite_eq_right hnot
    have hy₂ := (lower_X (n := 2) (by decide) (hy 6)).1
    have hy₆ := (lower_X (n := 2) (by decide) (hy 6)).2
    have hy0 : normAmp y = 0 := (le_antisymm
      (((amplitude_norm_of_X hy₂).2.trans hy₆).trans_eq hz) (Real.sqrt_nonneg _))
    have ha := norm_eq_zero_ae (amplitude_norm_of_X hy₂).1 hy0
    rw [hf]
    exact ⟨H.solves_vacuum ha, fun _ _ => by
      rw [xNorm_zero]
      exact mul_nonneg hKn hδ.1.le⟩
  · have hp : 0 < xNorm 6 y := lt_of_le_of_ne (xNorm_nonneg _ _) (Ne.symm hz)
    have hk : admissible y := ⟨hy, hp, hd.trans hδ.2⟩
    have hf : flow y = (hchosen y hk).choose := dite_eq_left hk
    have ht : τ / δ ≤ τ / xNorm 6 y := div_le_div_of_nonneg_left hτ.le hp hd
    have hb := (hchosen y hk).choose_spec
    rw [hf]
    exact ⟨⟨hb.1.1, fun t ht' => hb.1.2 t (Icc_subset_Icc (neg_le_neg ht) ht ht')⟩,
      fun t ht' => (hb.2 t (ht'.trans ht)).trans (mul_le_mul_of_nonneg_left hd hKn)⟩

end HamiltonianBranch
end QG.Scalar.Geometry
