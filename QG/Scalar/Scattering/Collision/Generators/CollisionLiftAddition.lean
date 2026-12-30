import QG.Scalar.Scattering.Collision.Generators.LiftCoreClosure

/-! Additivity in the block kernel on the finite energy and occupation core. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c} {p : Packets x} {M L : BlockLaw}

theorem symmetricBlocks_add (hM : SymmetricBlocks M) (hL : SymmetricBlocks L) :
    SymmetricBlocks (M + L) := by
  intro r s q q' i j h
  simp only [Pi.add_apply, hM r s q q' i j h, hL r s q q' i j h, map_add]

private theorem spectatorColumn_add_blocks (r s n : ℕ) (u v : x.H.E) (β : Spins n)
    (k : Shell n) :
    spectatorColumn (M + L) r s n u v β k =
      spectatorColumn M r s n u v β k + spectatorColumn L r s n u v β k := by
  funext z
  simp only [spectatorColumn, contraction, Pi.add_apply, mul_add, add_mul,
    Finset.sum_add_distrib]

theorem collisionLiftIntegrable_add (hM : CollisionLiftIntegrable p M)
    (hL : CollisionLiftIntegrable p L) : CollisionLiftIntegrable p (M + L) := by
  intro r s n hr hs u v β
  obtain ⟨hMinner, hMouter⟩ := hM r s n hr hs u v β
  obtain ⟨hLinner, hLouter⟩ := hL r s n hr hs u v β
  constructor
  · filter_upwards [hMinner, hLinner] with k hkM hkL
    rw [spectatorColumn_add_blocks]
    exact hkM.add hkL
  · apply (hMouter.add hLouter).congr
    filter_upwards [hMinner, hLinner] with k hkM hkL
    rw [spectatorColumn_add_blocks]
    exact (integral_add hkM hkL).symm

private theorem lifted_add_blocks (hM : CollisionLiftIntegrable p M)
    (hL : CollisionLiftIntegrable p L) (r s n : ℕ) (u v : collisionCoreSubmodule x) :
    lifted p (M + L) r s n u v = lifted p M r s n u v + lifted p L r s n u v := by
  by_cases hrs : 2 ≤ r ∧ 2 ≤ s
  · simp only [lifted, ite_eq_left hrs, ← mul_add, ← Finset.sum_add_distrib]
    apply congrArg (_ * ·)
    apply Finset.sum_congr rfl
    intro β _
    change (∫ k, ∫ z, spectatorColumn (x := x) (M + L) r s n u v β k z ∂p.measure r s) =
      (∫ k, ∫ z, spectatorColumn (x := x) M r s n u v β k z ∂p.measure r s) +
        (∫ k, ∫ z, spectatorColumn (x := x) L r s n u v β k z ∂p.measure r s)
    obtain ⟨hMinner, hMouter⟩ := hM r s n hrs.1 hrs.2 u v β
    obtain ⟨hLinner, hLouter⟩ := hL r s n hrs.1 hrs.2 u v β
    rw [← integral_add hMouter hLouter]
    apply integral_congr_ae
    filter_upwards [hMinner, hLinner] with k hkM hkL
    rw [spectatorColumn_add_blocks]
    exact integral_add hkM hkL
  · simp [lifted, hrs]

theorem collisionCoreElement_add_blocks (hM : CollisionLiftIntegrable p M)
    (hL : CollisionLiftIntegrable p L) (u v : collisionCoreSubmodule x) :
    collisionCoreElement p (M + L) u v =
      collisionCoreElement p M u v + collisionCoreElement p L u v := by
  simp only [collisionCoreElement, liftElement, lifted_add_blocks hM hL,
    Finset.sum_add_distrib]

theorem collisionLiftBoundAt_add (hM : CollisionLiftIntegrable p M)
    (hL : CollisionLiftIntegrable p L) {D C K : ℝ}
    (hCM : CollisionLiftBoundAt p M D C) (hKL : CollisionLiftBoundAt p L D K) :
    CollisionLiftBoundAt p (M + L) D (C + K) := by
  intro N u v hu hv hNu
  rw [collisionCoreElement_add_blocks hM hL]
  calc
    _ ≤ ‖collisionCoreElement p M u v‖ + ‖collisionCoreElement p L u v‖ := norm_add_le _ _
    _ ≤ C * ((N : ℝ)+1) * ‖u‖ * ‖v‖ + K * ((N : ℝ)+1) * ‖u‖ * ‖v‖ :=
      add_le_add (hCM N u v hu hv hNu) (hKL N u v hu hv hNu)
    _ = _ := by ring

theorem collisionLiftCountBound_add (hM : CollisionLiftIntegrable p M)
    (hL : CollisionLiftIntegrable p L) (hCM : CollisionLiftCountBound p M)
    (hKL : CollisionLiftCountBound p L) : CollisionLiftCountBound p (M + L) := by
  intro D
  obtain ⟨C, hC, hCD⟩ := hCM D
  obtain ⟨K, hK, hKD⟩ := hKL D
  exact ⟨C + K, add_nonneg hC hK, collisionLiftBoundAt_add hM hL hCD hKD⟩

/-- Blocks with an active arity below two do not enter the spectator lift. -/
theorem collisionLiftIntegrable_congr_active
    (h : ∀ r s, 2 ≤ r → 2 ≤ s → M r s = L r s) (hL : CollisionLiftIntegrable p L) :
    CollisionLiftIntegrable p M := by
  intro r s n hr hs u v β
  have hColumn (k : Shell n) : spectatorColumn (x := x) M r s n u v β k =
      spectatorColumn (x := x) L r s n u v β k := by
    funext z
    simp only [spectatorColumn, h r s hr hs]
  simpa only [hColumn] using hL r s n hr hs u v β

theorem collisionCoreElement_congr_active
    (h : ∀ r s, 2 ≤ r → 2 ≤ s → M r s = L r s) (u v : collisionCoreSubmodule x) :
    collisionCoreElement p M u v = collisionCoreElement p L u v := by
  unfold collisionCoreElement liftElement
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun n _ => ?_
  by_cases ha : 2 ≤ a-n ∧ 2 ≤ b-n
  · simp only [lifted, ite_eq_left ha, h (a-n) (b-n) ha.1 ha.2]
  · simp only [lifted, ite_eq_right ha]

end QG.Scalar.Scattering
