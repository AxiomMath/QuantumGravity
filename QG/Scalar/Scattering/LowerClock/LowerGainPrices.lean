import QG.Scalar.Scattering.LowerClock.LowerClockGatedTotal

/-! Collision graph estimates on the given realization with its full generator law. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Recognition QG.Spectral

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}

/-- The full generator law identifies the graph value on the collision core
with the prescribed full collision lift. -/
theorem lowerGain_generator_eq (h : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true)
    (u : collisionCoreSubmodule x) {v : x.H.E}
    (hv : Graph x.K.operator (u : x.H.E) v) : v = h.fullCoreOperator u := by
  apply (dense_collisionCore x).denseRange_val.eq_of_inner_right ℂ
  intro w
  obtain ⟨N₁, D₁, huE, huN⟩ := u.property
  obtain ⟨N₂, D₂, hwE, hwN⟩ := w.property
  have huN' := finiteCount_mono (le_max_left N₁ N₂) huN
  have hwN' := finiteCount_mono (le_max_right N₁ N₂) hwN
  change ⟪(w : x.H.E), v⟫_ℂ = ⟪(w : x.H.E), h.fullCoreOperator u⟫_ℂ
  calc
    _ = liftElement p (prescribedBlock A c true) (max N₁ N₂) u w :=
      g.2.1 (max N₁ N₂) (max D₁ D₂) u w v
        (boundedEnergy_mono (le_max_left D₁ D₂) huE)
        (boundedEnergy_mono (le_max_right D₁ D₂) hwE) huN' hwN' hv
    _ = collisionCoreElement p (prescribedBlock A c true) u w :=
      (collisionCoreElement_eq p _ u w huN' hwN').symm
    _ = _ := (collisionLiftCoreOperator_inner _ _ _ u w).symm

/-- The small-energy full collision graph estimate holds for the installed
generator with the prescribed full law. -/
theorem lowerGain_small_graph (h : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true)
    (hr : OrdinaryBandReserve p A) :
    ∃ δ > (0 : ℝ), ∃ C ≥ (0 : ℝ), LowerClockSmallGraph x δ C := by
  obtain ⟨δ, hδ, C, hC, hbound⟩ := h.exists_small_graph_bound hr
  refine ⟨δ, hδ, C, hC, ?_⟩
  intro D hD N u v huE huN hv
  let w : collisionCoreSubmodule x := ⟨u, N, D, huE, huN⟩
  have hw : Graph h.fullSignedRealization.K.operator u (h.fullCoreOperator w) := by
    change Graph h.fullSignedSpectrum.operator (w : x.H.E) (h.fullCoreOperator w)
    rw [h.fullSignedSpectrum_operator]
    exact graphMem.mpr (LinearPMap.le_graph_of_le h.fullCoreOperator.le_closure
      (h.fullCoreOperator.mem_graph w))
  rw [lowerGain_generator_eq h g w hv]
  exact hbound D hD N u (h.fullCoreOperator w) huE huN hw

/-- At every fixed lab-energy ceiling, the full collision graph has a
linear input occupation price. -/
theorem lowerGain_band_price (h : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true)
    (B : ℝ) :
    ∃ M ≥ (0 : ℝ), ∀ n (u : collisionCoreSubmodule x) z,
      boundedEnergy x B u → finiteCount x n u → Graph x.K.operator u z →
        ‖z‖ ≤ M * ((n : ℝ)+1) * ‖(u : x.H.E)‖ := by
  obtain ⟨M, hM, hbound⟩ := collisionLiftCoreOperator_norm_le
    (symmetric_prescription A c true)
    (prescribedBlock_true_liftIntegrable p A h.ratio_eq h.mark_radius h.integrable_ordinary)
    (prescribedBlock_true_count_bound p A h.ratio_eq h.mark_radius h.integrable_ordinary h.ordinary_bound) B
  refine ⟨M, hM, fun n u z huE huN hz => ?_⟩
  rw [lowerGain_generator_eq h g u hz]
  exact hbound n u huE huN

end QG.Scalar.Scattering
