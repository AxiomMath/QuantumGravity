import QG.Scalar.Integration.LocalTests.RegisteredHitAccuracy
import QG.Scalar.Integration.LocalTests.RegisteredTransferNewton
import QG.Scalar.Integration.LocalTests.RegisteredNearbyOuter

/-! Fix both distances on the full compact menu. These choices work
for all continuations and may still be increased at each dyad. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Integration.RegisteredNearby

open ScalarModel ScalarModel.BH Fields
open RegisteredSplitting.ColourSeries
open Canonical.RadialDelay (Bump)

set_option autoImplicit false

/-- A single pair of lower bounds for all the listed frames, both
bands, all counts through B⁵, and the commutator widths requested
after the four middle-row bounds. -/
theorem exists_position_distances (c : Constants) (g : Bump)
    (K : ℕ → Set HitLeg) (hK : ∀ j, IsCompact (K j)) (dim : ℕ → ℕ)
    (ε w : ℕ → ℝ) (hε : ∀ j, 0 < ε j) (hw : ∀ j, 0 < w j) :
    ∃ space species : ℕ → ℝ, (∀ j, r j ^ 1000 ≤ space j) ∧ (∀ j, r j ^ 210 ≤ species j) ∧
      ∀ (D D' : ℕ → ℝ), space ≤ D → species ≤ D' → ∀ j,
        Captures c (nearBand_measurable c j) (nearTest c g D j) (K j) (dim j) (r j) (ε j) ∧
        Captures c (speciesBand_measurable c j) (speciesTest c g D' j) (K j) (dim j) (r j) (ε j) ∧
        NewtonPositionTransfer c j (nearTest c g D j) (w j) := by
  choose X hX using fun j =>
    eventually_atTop.mp (nearbyLift_captures c g (hK j) (dim j) (r j) (hε j))
  choose Y hY using fun j => eventually_atTop.mp (nearbyLift_transfer c g j (hw j))
  refine ⟨fun j => max (r j ^ 1000) (max (X j) (Y j)), fun j => max (r j ^ 210) (X j),
    fun _ => le_max_left _ _, fun _ => le_max_left _ _, ?_⟩
  intro D D' hD hD' j
  obtain ⟨hx, hy⟩ := max_le_iff.mp (max_le_iff.mp (hD j)).2
  exact ⟨hX j _ hx _, hX j _ (max_le_iff.mp (hD' j)).2 _, hY j _ hy⟩

end QG.Scalar.Integration.RegisteredNearby
