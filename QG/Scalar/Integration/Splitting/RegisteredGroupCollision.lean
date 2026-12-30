import QG.Scalar.Integration.Splitting.RegisteredGroupPorts
import QG.Scalar.Integration.Splitting.RegisteredGroupSingleton
import QG.Scalar.Integration.Splitting.RegisteredGroups

/-! Lift decay and phase transport of labelled packets through the physical Fock columns. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Removal Fields Scattering

set_option autoImplicit false

/-- A labelled row acting on split packets by decay or positive group transport
carries physical field families into the closure of the group families. -/
theorem groupCollision_field {c : Constants} (x : Realized c) {a b : ℕ}
    (T : Lp ℂ 2 (dm a) →L[ℂ] Lp ℂ 2 (dm b)) (out : Bool)
    (h : ∀ π : SignedPhasePartition a, FieldMany π →
      (∀ u, Tendsto (fun t => T (fieldPacketPhase (dm a) c measurable_fst π t u))
        (times out) (𝓝 0)) ∨
      ∃ ρ : SignedPhasePartition b, (∃ g, FieldBlocks g ρ ∧ 2 ≤ g) ∧
        ∀ t u, T (fieldPacketPhase (dm a) c measurable_fst π t u) =
          fieldPacketPhase (dm b) c measurable_fst ρ t (T u)) :
    FieldAction out (fieldFamilies x) (groupFamilies x) (hardFockCollision x.F T) := by
  let A := (hardFockColumn x.F b).adjoint
  have hA : FieldAction out (fieldTrialPackets (dm a) c measurable_fst)
      (groupFamilies x) (A.comp T) := by
    apply FieldAction.span
    rintro _ ⟨π, hπ, u, rfl⟩
    change (fun t => A (T (fieldPacketPhase (dm a) c measurable_fst π t u))) ∈
      fieldClose out (groupFamilies x)
    rcases h π hπ with hDecay | ⟨ρ, ⟨g, hBlocks, hg⟩, hTransport⟩
    · apply fieldClose_zero
      simpa only [Function.comp_def, map_zero] using (A.continuous.tendsto 0).comp (hDecay u)
    · simp only [hTransport]
      rcases lt_or_eq_of_le hBlocks.le with hSplit | hAll
      · have hρ : FieldMany ρ := ⟨g, hBlocks, hg, hSplit⟩
        have hOut := (hardFockColumn_actions x b out).2 _
          (fieldTrialPackets_mem (dm b) c measurable_fst hρ (T u))
        intro ε hε
        obtain ⟨v, hv, hvε⟩ := hOut ε hε
        exact ⟨v, groupFamilies_field x hv, hvε⟩
      · subst g
        simpa only [A, groupSingleton_packet c hBlocks, hardFockColumn_adjoint_free] using
          fieldClose_base out (groupFamilies_free x (A (T u)))
  simpa only [hardFockCollision, A, ContinuousLinearMap.comp_assoc] using
    hA.comp (hardFockColumn_actions x a out).1


end QG.Scalar.Integration.RegisteredSplitting
