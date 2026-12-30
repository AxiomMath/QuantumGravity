import QG.Scalar.Scattering.PhaseSpace.Conservation

/-! Almost-everywhere projection from local marginal bounds on the regular shells. -/

noncomputable section
open Filter MeasureTheory Set

namespace QG.Scalar.Scattering
open ScalarModel

/-- On compact rectangles in the regular mass shells, both marginals are bounded
by finite multiples of the corresponding shell volume. -/
def LocalMarginals {r s : ℕ} (μ : Measure (Shell r × Shell s)) : Prop :=
  ∀ (P : Set (Shell r)) (Q : Set (Shell s)), IsCompact P → IsCompact Q →
    (∀ p ∈ P, massShell p) → (∀ q ∈ Q, massShell q) →
      ∃ C D : ℝ, (μ.restrict (P ×ˢ Q)).map Prod.fst ≤ ENNReal.ofReal C • volume ∧
        (μ.restrict (P ×ˢ Q)).map Prod.snd ≤ ENNReal.ofReal D • volume

private theorem massShell_compact_cover (n : ℕ) :
    ∃ K : ℕ → Set (Shell n), (∀ i, IsCompact (K i)) ∧
      (∀ i, K i ⊆ {p | massShell p}) ∧ (⋃ i, K i) = {p | massShell p} := by
  let S : Set (Shell n) := {p | massShell p}
  let : LocallyCompactSpace S := (isOpen_massShell (n := n)).locallyCompactSpace
  let K (i : ℕ) : Set (Shell n) := Subtype.val '' compactCovering S i
  refine ⟨K, fun i => (isCompact_compactCovering S i).image continuous_subtype_val, ?_, ?_⟩
  · rintro i p ⟨q, _, rfl⟩
    exact q.property
  · change (⋃ i, Subtype.val '' compactCovering S i) = S
    rw [← image_iUnion, iUnion_compactCovering, image_univ, Subtype.range_coe]

private theorem quasiMeasurePreserving_of_ae_countable_cover
    {X Y I : Type} [MeasurableSpace X] [MeasurableSpace Y] [Countable I]
    {μ : Measure X} {ν : Measure Y} {p : X → Y} (hp : Measurable p)
    (K : I → Set X) (hK : ∀ᵐ x ∂μ, x ∈ ⋃ i, K i)
    (hloc : ∀ i, Measure.QuasiMeasurePreserving p (μ.restrict (K i)) ν) :
    Measure.QuasiMeasurePreserving p μ ν := by
  refine ⟨hp, Measure.AbsolutelyContinuous.mk fun t ht hν => ?_⟩
  rw [Measure.map_apply hp ht]
  have ha : ∀ᵐ y ∂ν, y ∉ t := by simpa only [ae_iff, not_not, ofPred_mem_eq] using hν
  have hb : ∀ᵐ x ∂μ, p x ∉ t := by
    rw [← Measure.restrict_eq_self_of_ae_mem hK]
    exact (ae_restrict_iUnion_iff K (fun x => p x ∉ t)).mpr fun i => (hloc i).ae ha
  simpa only [ae_iff, not_not, preimage] using hb

/-- Each regular shell projection pulls back volume-almost-everywhere statements
to statements that hold almost everywhere for the conserving measure. -/
theorem ae_shell_projections {r s : ℕ} {μ : Measure (Shell r × Shell s)}
    (hμ : Conservation μ) (hm : LocalMarginals μ) :
    Measure.QuasiMeasurePreserving Prod.fst μ volume ∧
      Measure.QuasiMeasurePreserving Prod.snd μ volume := by
  obtain ⟨P, hPc, hPs, hPu⟩ := massShell_compact_cover r
  obtain ⟨Q, hQc, hQs, hQu⟩ := massShell_compact_cover s
  let K (i : ℕ × ℕ) := P i.1 ×ˢ Q i.2
  have hK : ∀ᵐ z ∂μ, z ∈ ⋃ i, K i := by
    change ∀ᵐ z ∂μ, z ∈ ⋃ i : ℕ × ℕ, P i.1 ×ˢ Q i.2
    rw [iUnion_prod, hPu, hQu]
    exact hμ.1.mono fun _ hz => ⟨hz.1, hz.2.1⟩
  have hloc (i : ℕ × ℕ) :
      Measure.QuasiMeasurePreserving Prod.fst (μ.restrict (K i)) volume ∧
        Measure.QuasiMeasurePreserving Prod.snd (μ.restrict (K i)) volume := by
    obtain ⟨C, D, hC, hD⟩ := hm (P i.1) (Q i.2) (hPc i.1) (hQc i.2) (hPs i.1) (hQs i.2)
    exact ⟨⟨measurable_fst, Measure.absolutelyContinuous_of_le_smul hC⟩,
      ⟨measurable_snd, Measure.absolutelyContinuous_of_le_smul hD⟩⟩
  exact ⟨quasiMeasurePreserving_of_ae_countable_cover measurable_fst K hK fun i => (hloc i).1,
    quasiMeasurePreserving_of_ae_countable_cover measurable_snd K hK fun i => (hloc i).2⟩

end QG.Scalar.Scattering
