import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingPhysicalAttachment
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingPhysicalSupport

/-! Whole-shell support of the concrete all-occupation attachment. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.MovingProduct QG.Canonical.ReserveFibre
open QG.ScalarModel.BH hiding Base
open scoped Classical ENNReal

namespace QG.Scalar.Binding.MovingAttachedSupport

open MovingFillingFamilies MovingFieldGenerators MovingPhysicalAttachment MovingBlockSymmetrization
open MovingCellApart (Partition hardTuple fillingTuple permutedPartition Chart event cellEvent)
open private piece from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingOccupationAssembly
open private index appendBlocks appendBlocks_at appendBlocks_preserving appendMeasurableEquiv
  from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingBlockSymmetrization

variable {c : Constants} (x : Realized c) {b : Radius} {p : Body.Calibration b} {C τ : ℝ}
  {m : ℕ} {N : RowCell m → ℕ} (F : Family p C τ m N) (a : ActiveCell m)
  {first : ℕ} (hN : 0 < N (rowCell a))
  (hmargin : C * a.val.scale ^ (-1 + 2 * τ : ℝ) ≤ r a.val.dyad / 2000)

private abbrev shellBase (c : Constants) (e : Ordered a.val) : Base := (MovingFieldBridge.physical c a.val e).1

private abbrev Pack (n l : ℕ) (q : Shell n × Shell a.val.hardCount × Shell l)
    (t : Spins n) (f : Spins l) : Ordered a.val :=
  (⟨n,q.1,t⟩, q.2.1, ⟨l,q.2.2,f⟩)

private theorem graph_ordered_support (h10 : 10 ≤ first ∨ 10 ≤ a.val.scaleIndex)
    (v : (source (first := first) x a hN).E) :
    ∀ᵐ e ∂MovingFieldBridge.shellMeasure a.val,
      (MovingFieldBridge.bridge (first := first) x F a hN hmargin).read
        (MovingCellSections.curry x v) (MovingFieldBridge.physical c a.val e) ≠ 0 →
      MovingPhysicalSupport.Support F a c first (shellBase a c e) e := by
  let B := MovingFieldBridge.bridge (first := first) x F a hN hmargin
  let u := MovingCellSections.curry x v
  have hg : ∀ᵐ ze ∂B.graphMeasure,
      B.read u ze ≠ 0 → MovingPhysicalSupport.SupportData F a c first ze.1 ze.2 := by
    apply B.ae_graph
    · refine ((measurableSet_eq_fun (Lp.stronglyMeasurable (B.read u)).measurable
          (measurable_const (a := (0 : ℂ)))).union
        (MovingPhysicalSupport.supportData_measurable F a c first)).congr ?_
      ext ze
      simp only [mem_union, mem_ofPred_eq]
      tauto
    · filter_upwards [B.slices u, MovingPhysicalSupport.localRead_supportData F a x hN hmargin v]
        with z hz hsup
      filter_upwards [hz, hsup] with e he hs hn
      exact hs (he ▸ hn)
  filter_upwards [B.physicalLaw.quasiMeasurePreserving.ae hg] with e he hn
  have hs := he hn
  exact hs.support F a (h10.elim (fun hf => hf.trans hs.1.1) id) rfl

private theorem coefficient_support (h10 : 10 ≤ first ∨ 10 ≤ a.val.scaleIndex)
    (v : (source (first := first) x a hN).E) (n l : ℕ) :
    ∀ᵐ k : Shell (n + (a.val.hardCount + l)) ∂volume, ∀ σ,
      orderedCoefficient (MovingFieldBridge.raw x F a hN hmargin v n l) k σ ≠ 0 →
      ∃ (q : Shell n × Shell a.val.hardCount × Shell l) (t : Spins n) (f : Spins l),
        appendBlocks n a.val.hardCount l q = k ∧
        appendBlocks n a.val.hardCount l (t, (fun _ => sc), f) = σ ∧
        MovingPhysicalSupport.Support F a c first (shellBase a c (Pack a n l q t f)) (Pack a n l q t f) := by
  let ev := appendMeasurableEquiv n a.val.hardCount l
  have hmap := (appendBlocks_preserving n a.val.hardCount l).map_eq
  change Measure.map ev _ = volume at hmap
  rw [← hmap, ev.measurableEmbedding.ae_map_iff]
  have hs := MovingFieldBridge.ae_shell_iff.mp (graph_ordered_support x F a hN hmargin h10 v) n l
  filter_upwards [ae_all_iff.mpr fun t : Spins n => ae_all_iff.mpr fun f : Spins l => hs t f,
    ae_all_iff.mpr fun t : Spins n => ae_all_iff.mpr fun f : Spins l =>
      MovingFieldBridge.raw_ae x F a hN hmargin v t f] with q hs he σ hne
  obtain ⟨s,rfl⟩ := (appendBlocks n a.val.hardCount l).surjective σ
  change orderedCoefficient (MovingFieldBridge.raw x F a hN hmargin v n l)
    (appendBlocks n a.val.hardCount l q) (appendBlocks n a.val.hardCount l s) ≠ 0 at hne
  simp only [orderedCoefficient, Equiv.symm_apply_apply] at hne
  split at hne
  · rename_i hscalar
    exact ⟨q, s.1, s.2.2, rfl, by rw [← hscalar], hs s.1 s.2.2 (he s.1 s.2.2 ▸ hne)⟩
  · exact (hne rfl).elim

private abbrev travelTuple {n h l L : ℕ} (parts : Partition n h l L) (k : Shell L) : Shell n :=
  k ∘ parts ∘ Sum.inl

private abbrev partitionRead {n l L : ℕ} (parts : Partition n a.val.hardCount l L)
    (k : Shell L) (σ : Spins L) : Ordered a.val :=
  Pack a n l (travelTuple parts k, hardTuple parts k, fillingTuple parts k)
    (σ ∘ parts ∘ Sum.inl) (σ ∘ parts ∘ Sum.inr ∘ Sum.inr)

private theorem partitionRead_of_append {n l : ℕ}
    {π : Equiv.Perm (Fin (n + (a.val.hardCount + l)))}
    {k : Shell (n + (a.val.hardCount + l))} {σ : Spins (n + (a.val.hardCount + l))}
    {q : Shell n × Shell a.val.hardCount × Shell l} {t : Spins n} {f : Spins l}
    (hk : appendBlocks n a.val.hardCount l q = k ∘ π)
    (hs : appendBlocks n a.val.hardCount l (t, (fun _ => sc), f) = σ ∘ π) :
    partitionRead a (permutedPartition π) k σ = Pack a n l q t f ∧
      ∀ j, σ (permutedPartition π (.inr (.inl j))) = sc := by
  have hm (j : Fin n ⊕ Fin a.val.hardCount ⊕ Fin l) :
      k (permutedPartition π j) = Sum.elim q.1 (Sum.elim q.2.1 q.2.2) j :=
    (congrFun hk (index n a.val.hardCount l j)).symm.trans (appendBlocks_at q j)
  have ht (j : Fin n ⊕ Fin a.val.hardCount ⊕ Fin l) :
      σ (permutedPartition π j) = Sum.elim t (Sum.elim (fun _ => sc) f) j :=
    (congrFun hs (index n a.val.hardCount l j)).symm.trans (appendBlocks_at (t, (fun _ => sc), f) j)
  refine ⟨?_, fun j => ht (.inr (.inl j))⟩
  have ht₁ : travelTuple (permutedPartition π) k = q.1 := funext fun j => hm (.inl j)
  have hh : hardTuple (permutedPartition π) k = q.2.1 := funext fun j => hm (.inr (.inl j))
  have hf : fillingTuple (permutedPartition π) k = q.2.2 := funext fun j => hm (.inr (.inr j))
  have hσt : (σ ∘ permutedPartition π ∘ Sum.inl) = t := funext fun j => ht (.inl j)
  have hσf : (σ ∘ permutedPartition π ∘ Sum.inr ∘ Sum.inr) = f := funext fun j => ht (.inr (.inr j))
  change Pack a n l (travelTuple (permutedPartition π) k, hardTuple (permutedPartition π) k,
    fillingTuple (permutedPartition π) k) (σ ∘ permutedPartition π ∘ Sum.inl)
    (σ ∘ permutedPartition π ∘ Sum.inr ∘ Sum.inr) = _
  rw [ht₁, hh, hf, hσt, hσf]

private def WholeSupport (c : Constants) {L : ℕ} (k : Shell L) (σ : Spins L) : Prop :=
  ∃ n l, n + (a.val.hardCount + l) = L ∧ ∃ (parts : Partition n a.val.hardCount l L),
    let e := partitionRead a parts k σ
    MovingPhysicalSupport.Support F a c first (shellBase a c e) e ∧
      ∀ j, σ (parts (.inr (.inl j))) = sc

private theorem assemble_support_full (h10 : 10 ≤ first ∨ 10 ≤ a.val.scaleIndex)
    (v : (source (first := first) x a hN).E) (n l : ℕ) :
    ∀ᵐ k : Shell (n + (a.val.hardCount + l)) ∂volume, ∀ σ,
      MovingBlockSymmetrization.assemble (orderedCoefficient (MovingFieldBridge.raw x F a hN hmargin v n l)) k σ ≠ 0 →
        WholeSupport (first := first) F a c k σ := by
  let g := orderedCoefficient (MovingFieldBridge.raw x F a hN hmargin v n l)
  filter_upwards [ae_all_iff.mpr fun π : Equiv.Perm (Fin (n + (a.val.hardCount + l))) =>
    (QG.Boson.shell_perm_preserving π).quasiMeasurePreserving.ae (coefficient_support x F a hN hmargin h10 v n l)]
    with k hk σ hne
  have hex : ∃ π : Equiv.Perm (Fin (n + (a.val.hardCount + l))), g (k ∘ π) (σ ∘ π) ≠ 0 := by
    by_contra! hzero
    change MovingBlockSymmetrization.assemble g k σ ≠ 0 at hne
    exact hne (by simp [MovingBlockSymmetrization.assemble, symmetrize, hzero])
  obtain ⟨π,hπ⟩ := hex
  obtain ⟨q,t,f,hm,hs,hq⟩ := hk π (σ ∘ π) hπ
  obtain ⟨he,hscalar⟩ := partitionRead_of_append a hm hs
  exact ⟨n, l, rfl, permutedPartition π, by rw [he]; exact ⟨hq,hscalar⟩⟩

private theorem whole_support (h10 : 10 ≤ first ∨ 10 ≤ a.val.scaleIndex)
    (hordered : OrderedData (first := first) x F a hN hmargin)
    (L : ℕ) (v : (source (first := first) x a hN).E) :
    ∀ᵐ k : Shell L ∂volume, ∀ σ, x.F.wave L (attach x F a hN hmargin hordered v) k σ ≠ 0 →
      WholeSupport (first := first) F a c k σ := by
  let g := MovingFieldBridge.raw x F a hN hmargin v
  let hg := admissible x F a hN hmargin hordered v
  have hpieces (q : Counts a.val.hardCount L) :
      ∀ᵐ k : Shell L ∂volume, ∀ σ, piece g q k σ ≠ 0 → WholeSupport (first := first) F a c k σ := by
    rcases q with ⟨⟨n,l⟩,rfl⟩
    exact assemble_support_full x F a hN hmargin h10 v n l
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

private theorem bandSum_parts {n h l L : ℕ} (parts : Partition n h l L) (k : Shell L) (I : Set ℝ) :
    Body.bandSum c k I = Body.bandSum c (travelTuple parts k) I +
      (Body.bandSum c (hardTuple parts k) I + Body.bandSum c (fillingTuple parts k) I) := by
  let f (i : Fin L) := if frequency c (k i) ∈ I then frequency c (k i) else 0
  change (∑ i, f i) = _
  rw [← Equiv.sum_comp parts f, Fintype.sum_sum_type, Fintype.sum_sum_type]
  rfl

private theorem momentum_parts {n h l L : ℕ} (parts : Partition n h l L) (k : Shell L) :
    Body.momentum c k = Body.momentum c (hardTuple parts k) +
      Body.momentum c (fillingTuple parts k) + Body.momentum c (travelTuple parts k) := by
  have he := Equiv.sum_comp parts k
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at he
  simp only [Body.momentum, hardTuple, fillingTuple, Function.comp_apply, ← he, smul_add]
  abel

private theorem bandSum_eq_energy {n : ℕ} (k : Shell n) (I : Set ℝ)
    (hk : ∀ i, frequency c (k i) ∈ I) : Body.bandSum c k I = Body.energy c k := by
  simp [Body.bandSum, Body.energy, hk]

private theorem bandSum_eq_zero {n : ℕ} (k : Shell n) (I : Set ℝ)
    (hk : ∀ i, frequency c (k i) ∉ I) : Body.bandSum c k I = 0 := by
  simp [Body.bandSum, hk]

/-- The exact support clause of the frozen moving row, for the concrete attachment. -/
theorem row_support (h10 : 10 ≤ first ∨ 10 ≤ a.val.scaleIndex)
    (hordered : OrderedData (first := first) x F a hN hmargin)
    (L : ℕ) (v : (source (first := first) x a hN).E) :
    ∀ᵐ k : Shell L ∂volume, ∀ σ, x.F.wave L (attach x F a hN hmargin hordered v) k σ ≠ 0 →
      ∃ n, ∃ parts : (Fin n ⊕ Fin a.val.hardCount ⊕ Fin (L-n-a.val.hardCount)) ≃ Fin L,
        let T := Sections a.val k parts
        let d := Body.energy c T.2.1
        let P := Body.momentum c T.2.1 + Body.momentum c T.2.2
        a.val.enlarged d P n T.1 c ∧
          Body.bandSum c k (Body.low a.val.scale) = Body.energy c T.1 ∧
          Body.bandSum c k (Body.hardBand a.val.scale) = d ∧
          Body.momentum c k = P + Body.momentum c T.1 ∧
          (∀ i, σ (parts (Sum.inr (Sum.inl i))) = sc ∧
            frequency c (T.2.1 i) / d ∈ Ioo (1/10 : ℝ) (15/100) ∧
            frequency c (T.2.1 i) ∈ Body.hardBand a.val.scale ∧
            frequency c (T.2.1 i) ∉ Body.low a.val.scale) ∧
          hardShape (a := a.val) (QG.Canonical.BindingRanges.shape T.2.1) ∧
          (∀ i, frequency c (T.2.2 i) ∉ Body.low a.val.scale) ∧
          ‖Body.momentum c T.2.1‖ < d/100 := by
  filter_upwards [whole_support x F a hN hmargin h10 hordered L v] with k hk σ hn
  obtain ⟨n,l,hNsum,parts,hs,hscalar⟩ := hk σ hn
  have hl : l = L - n - a.val.hardCount := by omega
  subst l
  let t := travelTuple parts k
  let q := hardTuple parts k
  let f := fillingTuple parts k
  have ht : ∀ i, frequency c (t i) ∈ Body.low a.val.scale :=
    fun i => (hs.enlarged.2.2.2.2.2.2 i).1
  have hsep := MovingCellGeometry.hardBand_disjoint_low
    (a := a.val) (h10.elim (fun hp => hp.trans hs.domain.1) id)
  have ht' (i : Fin n) : frequency c (t i) ∉ Body.hardBand a.val.scale :=
    fun hi => (Set.disjoint_left.mp hsep) hi (ht i)
  have hfL (i : Fin (L - n - a.val.hardCount)) : frequency c (f i) ∉ Body.low a.val.scale :=
    fun hi => hs.fillingBand i (Or.inl hi)
  have hfH (i : Fin (L - n - a.val.hardCount)) : frequency c (f i) ∉ Body.hardBand a.val.scale :=
    fun hi => hs.fillingBand i (Or.inr hi)
  refine ⟨n, parts, hs.enlarged, ?_, ?_, momentum_parts parts k, ?_, hs.regularShape, hfL, hs.recoil⟩
  · rw [bandSum_parts parts k _]
    change Body.bandSum c t _ + (Body.bandSum c q _ + Body.bandSum c f _) = Body.energy c t
    rw [bandSum_eq_energy _ _ ht, bandSum_eq_zero _ _ (fun i => (hs.hardBands i).2),
      bandSum_eq_zero _ _ hfL, add_zero, add_zero]
  · rw [bandSum_parts parts k _]
    change Body.bandSum c t _ + (Body.bandSum c q _ + Body.bandSum c f _) = Body.energy c q
    rw [bandSum_eq_zero _ _ ht', bandSum_eq_energy _ _ (fun i => (hs.hardBands i).1),
      bandSum_eq_zero _ _ hfH, add_zero, zero_add]
  · exact fun i => ⟨hscalar i, hs.hardRatios i, hs.hardBands i⟩

/-- Every nonzero whole-shell coefficient belongs to the signed cell event. -/
theorem wave_cellEvent (h10 : 10 ≤ first ∨ 10 ≤ a.val.scaleIndex)
    (hordered : OrderedData (first := first) x F a hN hmargin)
    (L : ℕ) (v : (source (first := first) x a hN).E) :
    ∀ᵐ k : Shell L ∂volume, ∀ σ, x.F.wave L (attach x F a hN hmargin hordered v) k σ ≠ 0 →
      (k,σ) ∈ cellEvent F c a L := by
  filter_upwards [whole_support x F a hN hmargin h10 hordered L v] with k hk σ hn
  obtain ⟨n,l,_,parts,hs,hscalar⟩ := hk σ hn
  obtain ⟨i,hi,_,_,_⟩ := hs.digit
  refine Set.mem_iUnion.mpr ⟨i, MovingCellApart.event_of_filling_ne_zero F c ?_ hi hs.side⟩
  exact ⟨fun j => (hs.enlarged.2.2.2.2.2.2 j).1, hs.hardBands, hs.fillingBand, hscalar⟩

end QG.Scalar.Binding.MovingAttachedSupport
