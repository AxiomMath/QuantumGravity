import QG.Scalar.Scattering.Products.FieldSpatialTransport

/-! Phase transport for rows with any positive number of active legs on each side. -/

noncomputable section

open MeasureTheory
open scoped Classical

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Scattering

open private fieldAssembleBlock fieldGlueBlocks fieldOverlap_eq fieldGlue_card fieldGlue_spectators
  fieldGlue_blocks fieldGlue_energy from QG.Scalar.Scattering.Products.FieldBlockTransportAssembly
open private fieldRightPart fieldAllRecover fieldSpectatorData fieldGlue_decompose fieldActiveOne
  fieldActiveOne_blocks fieldActiveOne_card fieldActiveOne_energy
  from QG.Scalar.Scattering.Products.FieldBlockTransportPatterns
open private fieldMember_positive from QG.Scalar.Scattering.Products.FieldBlockTransport

/-- A row whose incoming active legs occupy one block transports the phase and
preserves the group count under equality of spatial totals. -/
theorem groupOneTransport (c : Constants) {g a b n : ℕ} (ha : 0 < a) (hb : 0 < b)
    {p : SignedPhasePartition (a+n)} (hp : FieldBlocks g p) (X : Finset (Fin (a+n)) × Bool)
    (hX : X ∈ p) (hXall : ∀ j : Fin a, j.castAdd n ∈ X.1) :
    ∃ p' : SignedPhasePartition (b+n), FieldBlocks g p' ∧
      ∀ (u : Shell a) (v : Shell b) (w : Shell n), (total u).2 = (total v).2 →
        signedPhaseEnergy c p (Fin.append (c.hbar⁻¹ • u) w) =
          signedPhaseEnergy c p' (Fin.append (c.hbar⁻¹ • v) w) := by
  let S := fieldSpectatorData (m := a) (n := n) p
  let D := fieldRightPart (m := a) (n := n) X.1
  let i₀ : Fin a := ⟨0, ha⟩
  have hXform : (fieldAssembleBlock (Finset.univ : Finset (Fin a)) D, false) = X :=
    Prod.ext (fieldAllRecover X.1 hXall) (hp.2.1 X hX).symm
  have hEq : fieldGlueBlocks (fieldActiveOne a D) S = p := by
    refine fieldGlue_decompose hp fun Y => ?_
    constructor
    · intro hY
      rw [Finset.mem_singleton.mp hY, hXform]
      exact ⟨hX, i₀, hXall i₀⟩
    · rintro ⟨hY, j, hj⟩
      exact Finset.mem_singleton.mpr ((fieldOverlap_eq hp hY hX hj (hXall j)).trans hXform.symm)
  have hOldAct := fieldActiveOne_blocks a ha D
  have hNewAct := fieldActiveOne_blocks b hb D
  have hOld : FieldBlocks g (fieldGlueBlocks (fieldActiveOne a D) S) := hEq.symm ▸ hp
  have hS := fieldGlue_spectators hOldAct hOld
  have hgEq : g = 1 + S.card := by
    rw [← hOld.2.2, fieldGlue_card hOldAct, fieldActiveOne_card]
  refine ⟨fieldGlueBlocks (fieldActiveOne b D) S, ?_, ?_⟩
  · rw [hgEq]
    simpa only [fieldActiveOne_card] using fieldGlue_blocks hNewAct hS
  · intro u v w h
    rw [← hEq, fieldGlue_energy c hOldAct, fieldGlue_energy c hNewAct,
      fieldActiveOne_energy, fieldActiveOne_energy, h]

/-- Separate incoming active blocks give a jointly absolutely continuous law.
With one active block, transport preserves the group count, including when
the outgoing partition consists entirely of singletons. -/
theorem groupSpatialPartition (c : Constants) {a b n : ℕ} (ha : 0 < a) (hb : 0 < b)
    {π : SignedPhasePartition (a+n)} (hp : ∃ g, FieldBlocks g π ∧ 2 ≤ g) :
    (∀ w : Shell n, (volume : Measure (Shell a)).map (fun u =>
      ((total u).2, signedPhaseEnergy c π (Fin.append (c.hbar⁻¹ • u) w))) ≪
        (volume : Measure Space3).prod (volume : Measure ℝ)) ∨
    ∃ ρ : SignedPhasePartition (b+n), (∃ g, FieldBlocks g ρ ∧ 2 ≤ g) ∧
      ∀ (u : Shell a) (v : Shell b) (w : Shell n), (total u).2 = (total v).2 →
        signedPhaseEnergy c π (Fin.append (c.hbar⁻¹ • u) w) =
          signedPhaseEnergy c ρ (Fin.append (c.hbar⁻¹ • v) w) := by
  obtain ⟨g, hBlocks, hg⟩ := hp
  let i₀ : Fin a := ⟨0, ha⟩
  obtain ⟨X, ⟨hX, hi⟩, _⟩ := hBlocks.1.2.1 (i₀.castAdd n)
  by_cases hall : ∀ j : Fin a, j.castAdd n ∈ X.1
  · obtain ⟨ρ, hρ, he⟩ := groupOneTransport c ha hb hBlocks X hX hall
    exact Or.inr ⟨ρ, ⟨g, hρ, hg⟩, he⟩
  obtain ⟨j, hj⟩ := not_forall.mp hall
  obtain ⟨Y, ⟨hY, hj'⟩, _⟩ := hBlocks.1.2.1 (j.castAdd n)
  have hne : X.1 ≠ Y.1 := fun h => hj (h.symm ▸ hj')
  exact Or.inl (fieldSpatialPhase_ac c hBlocks (fieldMember_positive hBlocks X hX)
    (fieldMember_positive hBlocks Y hY) hne i₀ j hi hj')

/-- The original split inputs form the subcase with fewer groups than legs. -/
theorem groupSpatialTransport (c : Constants) {a b n : ℕ} (ha : 0 < a) (hb : 0 < b)
    {π : SignedPhasePartition (a+n)} (hp : FieldMany π) :
    (∀ w : Shell n, (volume : Measure (Shell a)).map (fun u =>
      ((total u).2, signedPhaseEnergy c π (Fin.append (c.hbar⁻¹ • u) w))) ≪
        (volume : Measure Space3).prod (volume : Measure ℝ)) ∨
    ∃ ρ : SignedPhasePartition (b+n), (∃ g, FieldBlocks g ρ ∧ 2 ≤ g) ∧
      ∀ (u : Shell a) (v : Shell b) (w : Shell n), (total u).2 = (total v).2 →
        signedPhaseEnergy c π (Fin.append (c.hbar⁻¹ • u) w) =
          signedPhaseEnergy c ρ (Fin.append (c.hbar⁻¹ • v) w) := by
  obtain ⟨g, hBlocks, hg, _⟩ := hp
  exact groupSpatialPartition c ha hb ⟨g, hBlocks, hg⟩

end QG.Scalar.Integration.RegisteredSplitting
