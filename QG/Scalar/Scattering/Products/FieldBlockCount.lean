import QG.Scalar.Scattering.Products.FieldPhaseProduct

/-! Every block of a product of two-occupation cut columns has at most two legs. -/

noncomputable section
open Filter MeasureTheory

namespace QG.Scalar.Scattering
open ScalarModel Boson Recognition

open private spectatorPhaseGroupEmbedding attachedPhaseGroup
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSignedPhaseSector

/-- The positive phases of a cut product are supported on partitions
whose blocks each have at most two legs. -/
def FieldCutPhase (c : Constants) {k : ℕ} (g : ℕ) (u : ℝ → Sector k) : Prop :=
  FieldPhaseOn c (fun p => FieldBlocks g p ∧ ∀ a ∈ p, a.1.card ≤ 2) u

private theorem cutBlocks_append {g i j : ℕ} {p : SignedPhasePartition i}
    (hj : 0 < j) (hj₂ : j ≤ 2) (hp : FieldBlocks g p ∧ ∀ a ∈ p, a.1.card ≤ 2) :
    let q := signedPhaseAttachChanged p ∅ false j
    FieldBlocks (g+1) q ∧ ∀ a ∈ q, a.1.card ≤ 2 := by
  refine ⟨hp.1.append hj, ?_⟩
  intro a ha
  change a ∈ insert (attachedPhaseGroup (∅ : Finset (Fin i)) false j)
    (p.map (spectatorPhaseGroupEmbedding i j)) at ha
  rcases Finset.mem_insert.mp ha with rfl | ha
  · change ((∅ : Finset (Fin i)).map (Fin.castAddEmb j) ∪
      (Finset.univ : Finset (Fin j)).map (Fin.natAddEmb i)).card ≤ 2
    simpa only [Finset.map_empty, Finset.empty_union, Finset.card_map, Finset.card_univ,
      Fintype.card_fin] using hj₂
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp ha
    change (b.1.map (Fin.castAddEmb j)).card ≤ 2
    rw [Finset.card_map]
    exact hp.2 b hb

private theorem cutBlocks_relabel {g k : ℕ} {p : SignedPhasePartition k}
    (σ : Equiv.Perm (Fin k)) (hp : FieldBlocks g p ∧ ∀ a ∈ p, a.1.card ≤ 2) :
    FieldBlocks g (signedPhaseRelabel σ p) ∧ ∀ a ∈ signedPhaseRelabel σ p, a.1.card ≤ 2 := by
  refine ⟨hp.1.relabel σ, ?_⟩
  let e := (σ.symm.finsetCongr).prodCongr (Equiv.refl Bool)
  intro a ha
  change a ∈ p.map e.toEmbedding at ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp ha
  change (σ.symm.finsetCongr b.1).card ≤ 2
  rw [Equiv.finsetCongr_apply, Finset.card_map]
  exact hp.2 b hb

/-- Each selected factor contributes a positive block with one or two legs
in every occupation of the dated cut product. -/
theorem fieldProduct_cutPhase {c : Constants} {x : Realized c} (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) {n : ℕ} {v : Fin n → x.H.E}
    (hv : ∀ i, v i ∈ orderedLow S 2) (h0 : ∀ i, x.F.wave 0 (v i) =ᵐ[volume] 0)
    (A : Finset (Fin n)) (k : ℕ) :
    FieldCutPhase c A.card
      (fun t => x.F.wave k (fieldProduct S 2 (fun i => fieldFlight x t (v i)) A)) :=
  fieldProduct_phaseOn S hF hv h0 (P := fun g _ p => FieldBlocks g p ∧ ∀ a ∈ p, a.1.card ≤ 2)
    ⟨FieldBlocks.empty, by simp⟩
    (fun _ _ _ hj hj₂ _ hp => cutBlocks_append hj hj₂ hp)
    (fun _ _ _ σ hp => cutBlocks_relabel σ hp) A k

end QG.Scalar.Scattering
