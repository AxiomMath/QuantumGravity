import QG.Scalar.Integration.Splitting.RegisteredSplittingSelection
import QG.Scalar.Dynamics.Einstein.Rotations.TinyRotation

noncomputable section

open Set

namespace QG.Scalar.Integration.RegisteredImpulse

open ScalarModel Boson Fields
open RegisteredSplitting (profile_spec profile_edges ramp)
open Scattering.RadialRegistration (base)

set_option autoImplicit false

/-- The selected inner rotation and its inverse preserve each positive
shifted free-energy graph, uniformly over the incident scale. -/
theorem rotation {c : Constants} {N j₀ : ℕ} {η : ℝ} {cube : WickVertexCubeFamily N}
    {W : Canonical.RadialDelay.Windows} (Z : RegisteredSplitting.Choice c cube 25 η j₀ W) :
    let E := (base c).F.energy
    ∀ U ∈ ({Z.inner.map, Z.inner.map.symm} : Set (Unitary completedHilbert completedHilbert)),
      ∀ k : ℕ, 0 < k → ∃ C ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L →
        ∀ {v z : completedHilbert.E}, Graph (E.power k) v z →
          E.graphBound k ((completedSectors.scaling L).symm (U (completedSectors.scaling L v)))
            (C * ‖z‖) := by
  intro E U hU k _
  rcases Set.mem_insert_iff.mp hU with rfl | hU
  · exact QG.Scalar.Dynamics.Einstein.tiny_rotation_energy (x := base c) cube (ramp c)
      (profile_spec c).1 (profile_edges c).1 (profile_edges c).2
      Z.window Z.start Z.scheduled.cap_bound completedSectors rfl Z.inner.map Z.rotation k
  · have hU' : U = Z.inner.map.symm := Set.mem_singleton_iff.mp hU
    subst U
    let inner : Unitary completedHilbert completedHilbert := Z.inner.map
    obtain ⟨V, hProd, hInv, hFlow⟩ := rareReturn_splittingWindow_scaledFlows
      cube (ramp c) (profile_spec c).1 (profile_edges c).1 (profile_edges c).2
      Z.window Z.start Z.scheduled.cap_bound completedSectors inner Z.rotation
    obtain ⟨K, hK, hRun⟩ := hFlow k (Nat.cast_nonneg k)
    refine ⟨K * K, mul_nonneg hK.le hK.le, ?_⟩
    intro L hL v z hz
    change Graph ((completedSectors.fock c.hbar).energy.power k) v z at hz
    change (completedSectors.fock c.hbar).energy.graphBound k
      ((completedSectors.scaling L).symm (inner.symm (completedSectors.scaling L v))) _
    have hL₀ := zero_lt_one.trans_le hL
    have hLab :
        Graph ((completedSectors.fock (L * c.hbar)).energy.power k)
          (completedSectors.scaling L v) (completedSectors.scaling L z) :=
      (rareReturn_ordered_scaledGraph completedSectors c hL₀ k _ _).mpr
        (by simpa only [LinearIsometryEquiv.symm_apply_apply] using hz)
    have hDate : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
    obtain ⟨u, hu, huN⟩ := hRun hL 1 (-1) hDate hLab
    obtain ⟨y, hy, hyN⟩ := hRun hL 0 (-1) hDate hu
    rw [hProd, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply, hInv, hInv]
    refine rareReturn_ordered_scaledPrice completedSectors c hL₀ ⟨y, hy, hyN.trans ?_⟩
    rw [LinearIsometryEquiv.norm_map] at huN
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left huN hK.le

end QG.Scalar.Integration.RegisteredImpulse
