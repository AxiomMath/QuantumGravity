import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkerSection
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingBlockSymmetrization

/-! Exact normalized attachment of two separated sectors, with the
three scalar marker legs kept in the original physical Fock carrier. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open scoped BigOperators Classical

namespace QG.Scalar.Laboratory

open QG.Scalar.Binding.MovingBlockSymmetrization
open private appendShellEquiv appendShell_preserving addSlot_ordered
  from QG.Scalar.Laboratory.Controls.LabFrameInsertion
open private index label sumBlockPerm from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingBlockSymmetrization

private def oneDateSeparateBands (S : Set Space3) : Block → Set Space3
  | .travel => S
  | .hard => ∅
  | .filling => Sᶜ

private theorem oneDateSeparateBands_disjoint (S : Set Space3) :
    Pairwise (fun i j => Disjoint (oneDateSeparateBands S i) (oneDateSeparateBands S j)) := by
  intro i j hij
  cases i <;> cases j <;> simp_all [oneDateSeparateBands, disjoint_compl_right, disjoint_compl_left]

private theorem oneDate_addSlot_mass {n : ℕ} (f : Sector n) (g : Sector 3) :
    (sectorInner (addSlot f g) (addSlot f g)).re =
      (sectorInner f f).re * (sectorInner g g).re := by
  let e := appendShellEquiv n 3
  rw [QG.Scalar.Scattering.sectorInner_diag_re, QG.Scalar.Scattering.sectorInner_diag_re,
    QG.Scalar.Scattering.sectorInner_diag_re, ← (appendShell_preserving n 3).integral_comp',
    ← integral_prod_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun k => by
    change (∑ s, ‖addSlot f g (e k) s‖ ^ 2) =
      (∑ t, ‖f k.1 t‖ ^ 2) * ∑ u, ‖g k.2 u‖ ^ 2
    rw [← (Fin.appendEquiv (α := Component) n 3).sum_comp]
    simp only [Fintype.sum_prod_type, addSlot, e, appendShellEquiv, MeasurableEquiv.coe_mk,
      Fin.appendEquiv, Equiv.coe_fn_mk, Fin.append_left, Fin.append_right, norm_mul, mul_pow,
      Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm

private theorem oneDate_addSlot_blocks {n : ℕ} {S : Set Space3} {f : Sector n} {g : Sector 3}
    (hf : SymmetricSector f) (hg : SymmetricSector g)
    (hfS : ∀ᵐ p ∂volume, ∀ σ, f p σ ≠ 0 → ∀ i, p i ∈ S)
    (hgS : ∀ᵐ p ∂volume, ∀ σ, g p σ ≠ 0 → ∀ i, p i ∉ S) :
    OrderedBlocks (n := n) (h := 0) (l := 3) (oneDateSeparateBands S) (addSlot f g) := by
  let e := appendShellEquiv n 3
  have hmap := (appendShell_preserving n 3).map_eq
  have hHard (σ : Spins (n+3)) : HardScalar (n := n) (h := 0) (l := 3) σ := by
    intro i hi
    obtain ⟨j, rfl⟩ := (index n 0 3).surjective i
    rcases j with j | (j | j)
    · simp [QG.Scalar.Binding.MovingBlockSymmetrization.block, label] at hi
    · exact Fin.elim0 j
    · simp [QG.Scalar.Binding.MovingBlockSymmetrization.block, label] at hi
  refine ⟨addSlot_ordered ⟨hf.1,hf.2.2⟩ ⟨hg.1,hg.2.2⟩, ?_, ?_⟩
  · change Measure.map e _ = volume at hmap
    rw [← hmap, e.measurableEmbedding.ae_map_iff]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hfS,
      Measure.quasiMeasurePreserving_snd.ae hgS] with k hfK hgK σ hn
    change addSlot f g (Fin.append k.1 k.2) σ ≠ 0 at hn
    simp only [addSlot, Fin.append_left, Fin.append_right] at hn
    have hp := hfK _ (mul_ne_zero_iff.mp hn).1
    have hq := hgK _ (mul_ne_zero_iff.mp hn).2
    have hAdm := admitted_append (band := oneDateSeparateBands S) k.1 (Fin.elim0 : Shell 0) k.2 hp
      (fun i => Fin.elim0 i) hq
    have hEmpty : Fin.append (Fin.elim0 : Shell 0) k.2 = k.2 := by
      funext i
      cases i using Fin.addCases with
      | left i => exact Fin.elim0 i
      | right i => simp [Fin.natAdd]
    rw [hEmpty] at hAdm
    exact ⟨hAdm,hHard σ⟩
  · intro τ b ρ
    let π := blockPerm τ b ρ
    have hp₁ (i : Fin n) : π (Fin.castAdd 3 i) = Fin.castAdd 3 (τ i) := by
      have E (j : Fin n) : index n 0 3 (.inl j) = Fin.castAdd 3 j := by simp [index]
      rw [← E i, ← E (τ i)]
      simp [π, blockPerm, sumBlockPerm]
    have hp₂ (i : Fin 3) : π (Fin.natAdd n i) = Fin.natAdd n (ρ i) := by
      have E (j : Fin 3) : index n 0 3 (.inr (.inr j)) = Fin.natAdd n j := by
        simp only [index, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right]
        congr 1
        ext
        simp [Fin.natAdd]
      rw [← E i, ← E (ρ i)]
      simp [π, blockPerm, sumBlockPerm]
    change Measure.map e _ = volume at hmap
    rw [← hmap, e.measurableEmbedding.ae_map_iff]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hf.2.1 τ),
      Measure.quasiMeasurePreserving_snd.ae (hg.2.1 ρ)] with k hfK hgK σ
    change addSlot f g (Fin.append k.1 k.2 ∘ π) (σ ∘ π) = addSlot f g (Fin.append k.1 k.2) σ
    simp only [addSlot, Function.comp_apply, hp₁, hp₂, Fin.append_left, Fin.append_right]
    exact congrArg₂ (· * ·) (hfK (fun i => σ (Fin.castAdd 3 i)))
      (hgK (fun i => σ (Fin.natAdd n i)))

/-- The same disjoint-band coefficient has its exact norm after attaching
and symmetrizing the three marker legs. The separator acts on physical
momenta and the product uses their actual Lebesgue measure. -/
theorem oneDate_markedSector_mass {n : ℕ} {S : Set Space3} {f : Sector n} {g : Sector 3}
    (hf : SymmetricSector f) (hg : SymmetricSector g)
    (hfS : ∀ᵐ p ∂volume, ∀ σ, f p σ ≠ 0 → ∀ i, p i ∈ S)
    (hgS : ∀ᵐ p ∂volume, ∀ σ, g p σ ≠ 0 → ∀ i, p i ∉ S) :
    let u := assemble (n := n) (h := 0) (l := 3) (addSlot f g)
    SymmetricSector u ∧ (sectorInner u u).re = (sectorInner f f).re * (sectorInner g g).re := by
  intro u
  have h := oneDate_addSlot_blocks hf hg hfS hgS
  exact ⟨assemble_valid h, (assemble_mass (oneDateSeparateBands_disjoint S) h).trans (oneDate_addSlot_mass f g)⟩

end QG.Scalar.Laboratory
