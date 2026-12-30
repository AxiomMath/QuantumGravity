import QG.Scalar.Laboratory.Newton.Flow.NewtonFreeFlight

/-! The high complement of the spectral cutoff rotates independently. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields Geometry.Dirichlet

set_option autoImplicit false

/-- The complement of a finite spectral band remains a smooth amplitude. -/
theorem newton_complement_smooth (N : ℕ) {y : Amp} (hy : SmoothEnergy y) :
    SmoothEnergy (y - energyCutoff N y) :=
  fun m => x_sub (hy m) (energyCutoff_smooth (hy 2) N m)

/-- The freely rotating high complement stays smooth and outside the cutoff,
with its weighted norms constant at every order. -/
theorem newton_free_flight_complement (N : ℕ) {y : Amp} (hy : SmoothEnergy y) (t : ℝ) :
    SmoothEnergy (freeFlight t (y - energyCutoff N y)) ∧
      energyCutoff N (freeFlight t (y - energyCutoff N y)) = 0 ∧
      ∀ m, xNorm m (freeFlight t (y - energyCutoff N y)) =
        xNorm m (y - energyCutoff N y) := by
  refine ⟨fun m => freeFlight_X t (newton_complement_smooth N hy m), ?_,
    fun m => newton_free_flight_xNorm m t _⟩
  have hcut : energyCutoff N (y - energyCutoff N y) = 0 := by
    funext k
    by_cases hk : k ∈ Metric.ball (0 : Space3) (N : ℝ) <;> simp [energyCutoff, hk]
  rw [← freeFlight_cutoff, hcut]
  funext k i
  simp [freeFlight]

end QG.Scalar.Laboratory
