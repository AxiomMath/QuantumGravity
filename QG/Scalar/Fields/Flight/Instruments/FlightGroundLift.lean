import QG.Scalar.Laboratory.Paths.PathFactor

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Approximation Oscillator Witness

open private split_copy from QG.Scalar.Laboratory.Paths.PathFactor

set_option autoImplicit false

/-- A bounded spectator operator lifts to the physical carrier with the
same action on each displaced ground vector and with no norm increase. -/
theorem flight_ground_lift {H : Hilbert} {n : ℕ} (A : PlaneAction H n)
    (T : Op A.spectator) :
    ∃ V : Op H, ‖V‖ ≤ ‖T‖ ∧ ∀ z u,
      V (A.W z (A.includeGround u)) = A.W z (A.includeGround (T u)) := by
  obtain ⟨m, hm⟩ := dense_axes
  let B := splitResolution m hm n 0
  let U : (oscillatorSpace n).E ≃ₗᵢ[ℂ] Osc (n+0) := LinearIsometryEquiv.refl ℂ _
  have ht := hermiteKet_total one_pos B U
  obtain ⟨J, _, hPair⟩ := split_copy (K := oscillatorSpace n) (g := n) (s := 0) A B U ht
  refine ⟨J.right.pull T, pullNorm J.right.toOperation T, ?_⟩
  intro z u
  obtain ⟨w, rfl⟩ := PlaneAction.point_onto B z
  have hOrbit (v : A.spectator.E) :
      A.W (PlaneAction.point B w) (A.includeGround v) = J.pair (ket one_pos B U w) v := by
    rw [hPair]
    exact (A.copy_ket (g := n) (s := 0) B U ht v w).symm
  exact (congrArg (J.right.pull T) (hOrbit u)).trans
    ((J.second T (ket one_pos B U w) u).trans (hOrbit (T u)).symm)


end QG.Scalar.Fields
