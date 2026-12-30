import QG.Scalar.Integration.Splitting.RegisteredGroupCollision
import QG.Scalar.Integration.Splitting.RegisteredGroupFreeInput

/-! A labelled collision row on at least two incoming legs acts on the
split field generators and on the singleton free orbit. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Removal Fields Scattering
open private groupInput_singleton_blocks from QG.Scalar.Integration.Splitting.RegisteredGroupFreeInput

set_option autoImplicit false

theorem groupCollision_action {c : Constants} (x : Realized c) {a b : ℕ}
    (T : Lp ℂ 2 (dm a) →L[ℂ] Lp ℂ 2 (dm b)) (out : Bool) (ha : 2 ≤ a)
    (h : ∀ π : SignedPhasePartition a, (∃ g, FieldBlocks g π ∧ 2 ≤ g) →
      (∀ u, Tendsto (fun t => T (fieldPacketPhase (dm a) c measurable_fst π t u))
        (times out) (𝓝 0)) ∨
      ∃ ρ : SignedPhasePartition b, (∃ g, FieldBlocks g ρ ∧ 2 ≤ g) ∧
        ∀ t u, T (fieldPacketPhase (dm a) c measurable_fst π t u) =
          fieldPacketPhase (dm b) c measurable_fst ρ t (T u)) :
    FieldAction out (groupFamilies x) (groupFamilies x) (hardFockCollision x.F T) := by
  apply groupFamilies_action
  · apply groupCollision_field
    rintro π ⟨g, hπ, hg, _⟩
    exact h π ⟨g, hπ, hg⟩
  · intro v
    obtain ⟨π, hπ⟩ := groupInput_singleton_blocks a
    let A := (hardFockColumn x.F b).adjoint
    let u := hardFockColumn x.F a v
    have hRead (t : ℝ) : hardFockCollision x.F T (x.F.free t v) =
        A (T (fieldPacketPhase (dm a) c measurable_fst π t u)) := by
      change A (T (hardFockColumn x.F a (x.F.free t v))) = _
      rw [hardFockColumn_free, groupSingleton_packet c hπ]
    rw [funext hRead]
    rcases h π ⟨a, hπ, ha⟩ with hDecay | ⟨ρ, ⟨g, hBlocks, hg⟩, hTransport⟩
    · apply fieldClose_zero
      simpa only [Function.comp_def, map_zero] using (A.continuous.tendsto 0).comp (hDecay u)
    · simp only [hTransport]
      rcases lt_or_eq_of_le hBlocks.le with hSplit | hAll
      · have hρ : FieldMany ρ := ⟨g, hBlocks, hg, hSplit⟩
        have hOut := (hardFockColumn_actions x b out).2 _
          (fieldTrialPackets_mem (dm b) c measurable_fst hρ (T u))
        intro ε hε
        obtain ⟨w, hw, hwε⟩ := hOut ε hε
        exact ⟨w, groupFamilies_field x hw, hwε⟩
      · subst g
        simpa only [A, groupSingleton_packet c hBlocks, hardFockColumn_adjoint_free] using
          fieldClose_base out (groupFamilies_free x (A (T u)))

end QG.Scalar.Integration.RegisteredSplitting
