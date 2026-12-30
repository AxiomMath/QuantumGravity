import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCellApart
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingOccupationAssembly

/-! Whole-shell support and separation across scales for outer-band attachments. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open QG.Canonical.MovingProduct (Cell)
open QG.ScalarModel.BH
open scoped Classical InnerProductSpace

namespace QG.Scalar.Binding.OccupiedOuterApart

open MovingFillingFamilies (Family ActiveCell RowCell)
open MovingBlockSymmetrization (OccupationCoefficients AdmissibleOccupations Counts orderedCoefficient
  occupationSector attachOccupations attachOccupations_wave movingBands movingBands_disjoint)
open private appendBlocks appendBlocks_preserving appendMeasurableEquiv appendBlocks_at index
  from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingBlockSymmetrization
open private piece from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingOccupationAssembly

set_option maxHeartbeats 1600000

variable {c : Constants} {b : Radius} {p : Body.Calibration b} {C τ : ℝ}
    {m : ℕ} {N : RowCell m → ℕ} (F : Family p C τ m N) (a : ActiveCell m)

private abbrev outsideCount (c : Constants) (R : ℝ) {L : ℕ} (k : Shell L) : ℕ :=
  ∑ i, if outerBand R (frequency c (k i)) then 0 else 1

private abbrev ShellSupport (c : Constants) (R : ℝ) {L : ℕ} (k : Shell L) (σ : Spins L) : Prop :=
  (k,σ) ∈ MovingCellApart.cellEvent F c a L ∧
    outsideCount c R k = a.val.hardCount + MovingFilling.size a.val

/-- Each nonzero physical shell coefficient belongs to the actual cell event
and has the fixed number of momenta outside the outer band. -/
def OnCell (x : Realized c) (R : ℝ) (v : x.H.E) : Prop :=
  ∀ L, ∀ᵐ k : Shell L ∂volume, ∀ σ, x.F.wave L v k σ ≠ 0 → ShellSupport F a c R k σ

private theorem cellEvent_unpermute {L : ℕ} {k : Shell L} {σ : Spins L} (π : Equiv.Perm (Fin L))
    (h : (k ∘ π, σ ∘ π) ∈ MovingCellApart.cellEvent F c a L) :
    (k,σ) ∈ MovingCellApart.cellEvent F c a L := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
  obtain ⟨n,l,parts,hchart,hbin,hside⟩ := hi
  exact Set.mem_iUnion.mpr ⟨i,n,l,parts.trans π,
    ⟨hchart.travel,hchart.hard,hchart.filling,hchart.hard_scalar⟩,hbin,hside⟩

private theorem outsideCount_append {R : ℝ} {n h l : ℕ} (q : Shell n × Shell h × Shell l)
    (ht : ∀ j, outerBand R (frequency c (q.1 j)))
    (hh : ∀ j, ¬ outerBand R (frequency c (q.2.1 j)))
    (hf : ∀ j, ¬ outerBand R (frequency c (q.2.2 j))) :
    outsideCount c R (appendBlocks n h l q) = h + l := by
  let χ (i : Fin (n + (h + l))) := if outerBand R (frequency c (appendBlocks n h l q i)) then (0 : ℕ) else 1
  change ∑ i, χ i = h + l
  rw [← Equiv.sum_comp (index n h l) χ, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [χ, appendBlocks_at, ht, hh, hf]

section Assembly

variable {R : ℝ} (hlow : ∀ h, outerBand R h → h ∈ Body.low a.val.scale)
    (g : OccupationCoefficients a.val.hardCount)
    (hs : ∀ n l, ∀ᵐ q : Shell n × Shell a.val.hardCount × Shell l
        ∂((volume : Measure (Shell n)).prod ((volume : Measure (Shell a.val.hardCount)).prod volume)),
      ∀ t f, g n l q t f ≠ 0 →
        (∀ j, outerBand R (frequency c (q.1 j))) ∧
        (∀ j, frequency c (q.2.1 j) ∈ Body.hardBand a.val.scale ∧
          frequency c (q.2.1 j) ∉ Body.low a.val.scale) ∧
        (∀ j, frequency c (q.2.2 j) ∉ Body.low a.val.scale ∪ Body.hardBand a.val.scale) ∧
        l = MovingFilling.size a.val ∧
        (Fin.append q.1 (Fin.append q.2.1 q.2.2), Fin.append t (Fin.append (fun _ => sc) f)) ∈
          MovingCellApart.cellEvent F c a _)

include hlow hs

private theorem ordered_support (n l : ℕ) :
    ∀ᵐ k : Shell (n + (a.val.hardCount + l)) ∂volume, ∀ σ,
      orderedCoefficient (g n l) k σ ≠ 0 → ShellSupport F a c R k σ := by
  let E := appendMeasurableEquiv n a.val.hardCount l
  have hmap := (appendBlocks_preserving n a.val.hardCount l).map_eq
  change Measure.map E _ = volume at hmap
  rw [← hmap, E.measurableEmbedding.ae_map_iff]
  filter_upwards [hs n l] with q hq σ hn
  obtain ⟨s,rfl⟩ := (appendBlocks n a.val.hardCount l).surjective σ
  change orderedCoefficient (g n l) (appendBlocks n a.val.hardCount l q)
    (appendBlocks n a.val.hardCount l s) ≠ 0 at hn
  simp only [orderedCoefficient, Equiv.symm_apply_apply] at hn
  split at hn
  · rename_i hscalar
    obtain ⟨ht, hh, hf, hl, hcell⟩ := hq s.1 s.2.2 hn
    have hc := outsideCount_append (c := c) q ht
      (fun j hj => (hh j).2 (hlow _ hj)) (fun j hj => hf j (Or.inl (hlow _ hj)))
    have hspin : appendBlocks n a.val.hardCount l s = Fin.append s.1 (Fin.append (fun _ => sc) s.2.2) := by
      change Fin.append s.1 (Fin.append s.2.1 s.2.2) = _
      rw [hscalar]
    change ShellSupport F a c R (appendBlocks n a.val.hardCount l q) (appendBlocks n a.val.hardCount l s)
    rw [hspin]
    exact ⟨hcell, hc.trans (congrArg (a.val.hardCount + ·) hl)⟩
  · exact (hn rfl).elim

private theorem assemble_support (n l : ℕ) :
    ∀ᵐ k : Shell (n + (a.val.hardCount + l)) ∂volume, ∀ σ,
      MovingBlockSymmetrization.assemble (orderedCoefficient (g n l)) k σ ≠ 0 →
        ShellSupport F a c R k σ := by
  let U := orderedCoefficient (g n l)
  filter_upwards [ae_all_iff.mpr fun π : Equiv.Perm (Fin (n + (a.val.hardCount + l))) =>
    (QG.Boson.shell_perm_preserving π).quasiMeasurePreserving.ae
      (ordered_support F a hlow g hs n l)] with k hk σ hn
  have hex : ∃ π : Equiv.Perm (Fin (n + (a.val.hardCount + l))), U (k ∘ π) (σ ∘ π) ≠ 0 := by
    by_contra! hzero
    change MovingBlockSymmetrization.assemble U k σ ≠ 0 at hn
    exact hn (by simp [MovingBlockSymmetrization.assemble, symmetrize, hzero])
  obtain ⟨π,hπ⟩ := hex
  obtain ⟨hc, ht⟩ := hk π (σ ∘ π) hπ
  refine ⟨cellEvent_unpermute F a π hc, ?_⟩
  let χ (i : Fin (n + (a.val.hardCount + l))) := if outerBand R (frequency c (k i)) then (0 : ℕ) else 1
  exact (Equiv.sum_comp π χ).symm.trans ht

/-- Symmetrization and the occupation sum preserve both components of the
ordered outer-band support. -/
theorem attach_onCell (x : Realized c) (hg : AdmissibleOccupations (movingBands c a.val.scale) g) :
    OnCell F a x R (attachOccupations x.F (movingBands_disjoint c a.val.scale) hg) := by
  intro L
  have hpieces (q : Counts a.val.hardCount L) :
      ∀ᵐ k : Shell L ∂volume, ∀ σ, piece g q k σ ≠ 0 → ShellSupport F a c R k σ := by
    rcases q with ⟨⟨n,l⟩,rfl⟩
    exact assemble_support F a hlow g hs n l
  have hw := attachOccupations_wave x.F (movingBands_disjoint c a.val.scale) hg L
  filter_upwards [hw, ae_all_iff.mpr hpieces] with k hw hk σ hn
  have hnon : occupationSector g L k σ ≠ 0 := by
    intro hz
    exact hn ((congrFun hw σ).trans hz)
  have hex : ∃ q : Counts a.val.hardCount L, piece g q k σ ≠ 0 := by
    by_contra! hzero
    exact hnon (by simp [occupationSector, Finset.sum_apply, hzero])
  obtain ⟨q,hq⟩ := hex
  exact hk q σ hq

end Assembly

private theorem outside_count_ne {m' : ℕ} {a : ActiveCell m} {a' : ActiveCell m'}
    (hne : m ≠ m') :
    a.val.hardCount + MovingFilling.size a.val ≠ a'.val.hardCount + MovingFilling.size a'.val := by
  have hpow : m ^ 8 ≠ m' ^ 8 :=
    fun h => hne (Nat.pow_left_injective (by decide : 8 ≠ 0) h)
  unfold MovingFilling.size Cell.hardCount
  rw [a.property.1, a'.property.1]
  cases a.val.parity <;> cases a'.val.parity <;> simp <;> omega

/-- Outer-band vectors at different scales have different hard-plus-filling
counts, independently of the two filling families. -/
theorem inner_eq_zero_of_scale_ne {b' : Radius} {p' : Body.Calibration b'} {C' τ' : ℝ}
    {m' : ℕ} {N' : RowCell m' → ℕ} (F' : Family p' C' τ' m' N') (a' : ActiveCell m')
    {x : Realized c} {R : ℝ} {u v : x.H.E} (hne : m ≠ m')
    (hu : OnCell F a x R u) (hv : OnCell F' a' x R v) : ⟪u, v⟫_ℂ = 0 := by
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
        exact outside_count_ne hne ((hku σ hs).2.symm.trans (hkv σ ht).2)
      simp [ht]
  simp [hz]

end QG.Scalar.Binding.OccupiedOuterApart
