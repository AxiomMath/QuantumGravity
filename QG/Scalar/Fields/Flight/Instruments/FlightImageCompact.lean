import QG.Boson.AmpSpace

/-! Compactness of a jointly sequentially continuous amplitude image. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson

set_option autoImplicit false

/-- Compact parameters and a compact family of amplitude classes give a
compact image under the stated joint sequential continuity. -/
theorem flight_image_compact {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [FirstCountableTopology α] {K : Set Amp} (hK : IsCompact (ampLp '' K))
    (A : α → Amp → Amp)
    (hA : ∀ {i : ℕ → α} {j : α}, Tendsto i atTop (𝓝 j) →
      ∀ {f : ℕ → Amp} {g : Amp}, (∀ n, f n ∈ K) → g ∈ K →
        Tendsto (fun n => ampLp (f n)) atTop (𝓝 (ampLp g)) →
        Tendsto (fun n => ampLp (A (i n) (f n))) atTop (𝓝 (ampLp (A j g)))) :
    IsCompact (ampLp '' {a : Amp | ∃ i f, f ∈ K ∧ a = A i f}) := by
  apply isCompact_iff_isSeqCompact.mpr
  intro u hu
  have hRep (n : ℕ) : ∃ (i : α) (f : Amp), f ∈ K ∧ ampLp (A i f) = u n := by
    obtain ⟨a, ⟨i, f, hf, rfl⟩, ha⟩ := hu n
    exact ⟨i, f, hf, ha⟩
  choose i f hf hLift using hRep
  obtain ⟨j, φ, hφ, hi⟩ := CompactSpace.tendsto_subseq i
  obtain ⟨_, ⟨g, hg, rfl⟩, ψ, hψ, hAmp⟩ :=
    hK.tendsto_subseq (x := fun n => ampLp (f (φ n)))
      (fun n => Set.mem_image_of_mem ampLp (hf (φ n)))
  refine ⟨ampLp (A j g), ⟨A j g, ⟨j, g, hg, rfl⟩, rfl⟩, φ ∘ ψ, hφ.comp hψ, ?_⟩
  exact (hA (hi.comp hψ.tendsto_atTop) (fun n => hf (φ (ψ n))) hg hAmp).congr
    fun n => hLift (φ (ψ n))

end QG.Scalar.Fields
