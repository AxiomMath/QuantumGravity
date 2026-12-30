import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateCellHard
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingOccupationAssembly

/-! Cross-cell separation by the hard momenta above unit frequency. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.Canonical.MovingProduct (Cell)
open QG.Canonical.ReserveFibre
open QG.Canonical.BindingRanges (shape)
open scoped Classical InnerProductSpace

namespace QG.Scalar.Binding.PrivateOuterApart

open MovingCellApart (Partition hardTuple fillingTuple)
open MovingBlockSymmetrization (OccupationCoefficients AdmissibleOccupations Counts orderedCoefficient
  occupationSector attachOccupations attachOccupations_wave movingBands movingBands_disjoint)
open private appendBlocks appendBlocks_preserving appendMeasurableEquiv appendBlocks_at index
  from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingBlockSymmetrization
open private piece from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingOccupationAssembly

/-- Precisely the legs above unit frequency carry a nonzero profile of the cell. -/
def event (c : Constants) (a : Cell) (L : ℕ) : Set (Shell L) := {k |
  ∃ (n l : ℕ) (parts : Partition n a.hardCount l L),
    (∀ i, frequency c (k (parts (.inl i))) ≤ 1) ∧
    (∀ i, 1 < frequency c (hardTuple parts k i)) ∧
    (∀ i, frequency c (fillingTuple parts k i) ≤ 1) ∧
    ∃ q J i, PrivateCellHard.hard c a q J i (shape (hardTuple parts k)) ≠ 0}

private def hardSlots {c : Constants} {n h l L : ℕ}
    {parts : Partition n h l L} {k : Shell L}
    (ht : ∀ i, frequency c (k (parts (.inl i))) ≤ 1)
    (hh : ∀ i, 1 < frequency c (hardTuple parts k i))
    (hf : ∀ i, frequency c (fillingTuple parts k i) ≤ 1) :
    Fin h ≃ {i : Fin L // 1 < frequency c (k i)} :=
  Equiv.ofBijective (fun i => ⟨parts (.inr (.inl i)), hh i⟩)
    ⟨fun _ _ he => Sum.inl.inj (Sum.inr.inj (parts.injective (congrArg Subtype.val he))), by
      rintro ⟨i, hi⟩
      obtain ⟨j, rfl⟩ := parts.surjective i
      rcases j with j | (j | j)
      · exact ((ht j).not_gt hi).elim
      · exact ⟨j, rfl⟩
      · exact ((hf j).not_gt hi).elim⟩

private theorem shape_cast {h h' : ℕ} (he : h = h') (y : Shell h) :
    shape (y ∘ Fin.cast he.symm) = fun i => shape y (Fin.cast he.symm i) := by
  cases he
  rfl

/-- The frequency threshold determines the hard slots, so two distinct
cells have disjoint events in every shell. -/
theorem event_disjoint (c : Constants) {a b : Cell} (hne : a ≠ b) (L : ℕ) :
    Disjoint (event c a L) (event c b L) := by
  apply Set.disjoint_left.mpr
  intro k hk hk'
  obtain ⟨n, l, parts, ht, hh, hf, q, J, i, hprofile⟩ := hk
  obtain ⟨n', l', other, ht', hh', hf', q', J', i', hprofile'⟩ := hk'
  let A := hardSlots (parts := parts) ht hh hf
  let B := hardSlots (parts := other) ht' hh' hf'
  have hcount : a.hardCount = b.hardCount := by
    simpa only [Fintype.card_fin] using Fintype.card_congr (A.trans B.symm)
  let π : Equiv.Perm (Fin b.hardCount) := (B.trans A.symm).trans (finCongr hcount)
  have htuple : hardTuple other k = (hardTuple parts k ∘ Fin.cast hcount.symm) ∘ π := by
    funext j
    change hardTuple other k j =
      hardTuple parts k (Fin.cast hcount.symm (Fin.cast hcount (A.symm (B j))))
    simp only [Fin.cast_cast, Fin.cast_eq_self]
    exact congrArg (fun i : {i : Fin L // 1 < frequency c (k i)} => k i.val)
      (A.apply_symm_apply (B j)).symm
  rw [htuple, vacancyShape_perm, PrivateCellHard.hard_perm, shape_cast hcount] at hprofile'
  exact PrivateCellHard.hard_apart c hcount (Or.inl hne) hprofile hprofile'

/-- All nonzero Fock wave coefficients are supported on the cell event. -/
def OnCell {c : Constants} (x : Realized c) (a : Cell) (v : x.H.E) : Prop :=
  ∀ L, ∀ᵐ k : Shell L ∂volume, ∀ σ, x.F.wave L v k σ ≠ 0 → k ∈ event c a L

theorem inner_eq_zero {c : Constants} {x : Realized c} {a b : Cell} {u v : x.H.E}
    (hne : a ≠ b) (hu : OnCell x a u) (hv : OnCell x b v) : ⟪u, v⟫_ℂ = 0 := by
  rw [← (x.F.inner u v).tsum_eq]
  have hz (L : ℕ) : sectorInner (x.F.wave L u) (x.F.wave L v) = 0 := by
    rw [sectorInner, ← integral_zero (α := Shell L) (G := ℂ)]
    apply integral_congr_ae
    filter_upwards [hu L, hv L] with k hku hkv
    apply Finset.sum_eq_zero
    intro σ _
    by_cases hs : x.F.wave L u k σ = 0
    · simp [hs]
    · have ht : x.F.wave L v k σ = 0 := by
        by_contra ht
        exact Set.disjoint_left.mp (event_disjoint c hne L) (hku σ hs) (hkv σ ht)
      simp [ht]
  simp [hz]

private theorem event_unpermute {c : Constants} {a : Cell} {L : ℕ} {k : Shell L}
    (π : Equiv.Perm (Fin L)) (hk : k ∘ π ∈ event c a L) : k ∈ event c a L := by
  obtain ⟨n, l, parts, ht, hh, hf, hprofile⟩ := hk
  exact ⟨n, l, parts.trans π, ht, hh, hf, hprofile⟩

section Assembly

variable {c : Constants} (x : Realized c) (a : Cell) {g : OccupationCoefficients a.hardCount}
    (hs : ∀ n l, ∀ᵐ q : Shell n × Shell a.hardCount × Shell l
        ∂((volume : Measure (Shell n)).prod ((volume : Measure (Shell a.hardCount)).prod volume)),
      ∀ t f, g n l q t f ≠ 0 →
        (∀ i, frequency c (q.1 i) ≤ 1) ∧
        (∀ i, 1 < frequency c (q.2.1 i)) ∧
        (∀ i, frequency c (q.2.2 i) ≤ 1) ∧
        ∃ p J i, PrivateCellHard.hard c a p J i (shape q.2.1) ≠ 0)

include hs

private theorem ordered_support (n l : ℕ) :
    ∀ᵐ k : Shell (n + (a.hardCount + l)) ∂volume, ∀ σ,
      orderedCoefficient (g n l) k σ ≠ 0 → k ∈ event c a _ := by
  let E := appendMeasurableEquiv n a.hardCount l
  have hmap := (appendBlocks_preserving n a.hardCount l).map_eq
  change Measure.map E _ = volume at hmap
  rw [← hmap, E.measurableEmbedding.ae_map_iff]
  filter_upwards [hs n l] with q hq σ hn
  obtain ⟨s,rfl⟩ := (appendBlocks n a.hardCount l).surjective σ
  change orderedCoefficient (g n l) (appendBlocks n a.hardCount l q)
    (appendBlocks n a.hardCount l s) ≠ 0 at hn
  simp only [orderedCoefficient, Equiv.symm_apply_apply] at hn
  split at hn
  · obtain ⟨ht, hh, hf, hprofile⟩ := hq s.1 s.2.2 hn
    let parts := index n a.hardCount l
    have he : hardTuple parts (appendBlocks n a.hardCount l q) = q.2.1 :=
      funext fun i => appendBlocks_at q (.inr (.inl i))
    change appendBlocks n a.hardCount l q ∈ event c a _
    refine ⟨n, l, parts, fun i => ?_, ?_, fun i => ?_, ?_⟩
    · simpa only [parts, appendBlocks_at, Sum.elim_inl] using ht i
    · simpa only [he] using hh
    · simpa only [parts, fillingTuple, appendBlocks_at, Sum.elim_inr] using hf i
    · simpa only [he] using hprofile
  · exact (hn rfl).elim

private theorem assemble_support (n l : ℕ) :
    ∀ᵐ k : Shell (n + (a.hardCount + l)) ∂volume, ∀ σ,
      MovingBlockSymmetrization.assemble (orderedCoefficient (g n l)) k σ ≠ 0 → k ∈ event c a _ := by
  let U := orderedCoefficient (g n l)
  filter_upwards [ae_all_iff.mpr fun π : Equiv.Perm (Fin (n + (a.hardCount + l))) =>
    (QG.Boson.shell_perm_preserving π).quasiMeasurePreserving.ae
      (ordered_support a hs n l)] with k hk σ hn
  have hex : ∃ π : Equiv.Perm (Fin (n + (a.hardCount + l))), U (k ∘ π) (σ ∘ π) ≠ 0 := by
    by_contra! hzero
    change MovingBlockSymmetrization.assemble U k σ ≠ 0 at hn
    exact hn (by simp [MovingBlockSymmetrization.assemble, symmetrize, hzero])
  obtain ⟨π,hπ⟩ := hex
  exact event_unpermute π (hk π (σ ∘ π) hπ)

/-- Symmetrization and the occupation sum preserve the cell event on every
admissible ordered family with the prescribed above-unit hard legs. -/
theorem attach_onCell (hg : AdmissibleOccupations (movingBands c a.scale) g) :
    OnCell x a (attachOccupations x.F (movingBands_disjoint c a.scale) hg) := by
  intro L
  have hpieces (q : Counts a.hardCount L) :
      ∀ᵐ k : Shell L ∂volume, ∀ σ, piece g q k σ ≠ 0 → k ∈ event c a L := by
    rcases q with ⟨⟨n,l⟩,rfl⟩
    exact assemble_support a hs n l
  have hw := attachOccupations_wave x.F (movingBands_disjoint c a.scale) hg L
  filter_upwards [hw, ae_all_iff.mpr hpieces] with k hw hk σ hn
  have hnon : occupationSector g L k σ ≠ 0 := by
    intro hz
    exact hn ((congrFun hw σ).trans hz)
  have hex : ∃ q : Counts a.hardCount L, piece g q k σ ≠ 0 := by
    by_contra! hzero
    exact hnon (by simp [occupationSector, Finset.sum_apply, hzero])
  obtain ⟨q,hq⟩ := hex
  exact hk q σ hq

end Assembly

end QG.Scalar.Binding.PrivateOuterApart
