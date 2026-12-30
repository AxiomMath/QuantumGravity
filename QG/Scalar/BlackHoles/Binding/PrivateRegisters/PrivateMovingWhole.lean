import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMovingSupport
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingAttachedSupport

/-! Whole-shell support of the private moving attachment. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.MovingProduct QG.Canonical.ReserveFibre
open QG.ScalarModel.BH hiding Base
open scoped Classical ENNReal

namespace QG.Scalar.Binding.PrivateMovingWhole

open MovingFillingFamilies (ActiveCell)
open MovingBlockSymmetrization
open MovingCellApart (Partition hardTuple fillingTuple permutedPartition)
open PrivateSchedule (Schedule digits)
open private piece from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingOccupationAssembly
open private shellBase travelTuple partitionRead partitionRead_of_append bandSum_parts momentum_parts
  bandSum_eq_energy bandSum_eq_zero from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingAttachedSupport

variable {c : Constants} {b : Radius} {x : Realized c} {p : Body.Calibration b} {τ : ℝ}
  (S : Schedule x p τ) {m : ℕ} (hm : S.first ≤ m) (a : ActiveCell m)

private def WholeSupport {L : ℕ} (k : Shell L) (σ : Spins L) : Prop :=
  ∃ n l, n + (a.val.hardCount + l) = L ∧ ∃ parts : Partition n a.val.hardCount l L,
    let e := partitionRead a parts k σ
    PrivateMovingSupport.Support S hm a (shellBase a c e) e ∧
      ∀ j, σ (parts (.inr (.inl j))) = sc

private theorem assemble_support_full
    (v : MovingCellCoefficients.State a.val c S.first (digits S m)) (n l : ℕ) :
    ∀ᵐ k : Shell (n + (a.val.hardCount + l)) ∂volume, ∀ σ,
      MovingBlockSymmetrization.assemble (orderedCoefficient (PrivateMovingBridge.raw S hm a v n l)) k σ ≠ 0 →
        WholeSupport S hm a k σ := by
  let g := orderedCoefficient (PrivateMovingBridge.raw S hm a v n l)
  filter_upwards [ae_all_iff.mpr fun π : Equiv.Perm (Fin (n + (a.val.hardCount + l))) =>
    (QG.Boson.shell_perm_preserving π).quasiMeasurePreserving.ae
      (PrivateMovingSupport.coefficient_support S hm a v n l)] with k hk σ hn
  have hex : ∃ π : Equiv.Perm (Fin (n + (a.val.hardCount + l))), g (k ∘ π) (σ ∘ π) ≠ 0 := by
    by_contra! hzero
    change MovingBlockSymmetrization.assemble g k σ ≠ 0 at hn
    exact hn (by simp [MovingBlockSymmetrization.assemble, symmetrize, hzero])
  obtain ⟨π, hπ⟩ := hex
  obtain ⟨q, t, f, hq, ht, hs⟩ := hk π (σ ∘ π) hπ
  obtain ⟨he, hscalar⟩ := partitionRead_of_append a hq ht
  refine ⟨n, l, rfl, permutedPartition π, ?_⟩
  rw [he]
  exact ⟨hs, hscalar⟩

variable (v : MovingCellCoefficients.State a.val c S.first (digits S m))
  (hg : AdmissibleOccupations (movingBands c a.val.scale) (PrivateMovingBridge.raw S hm a v))

private theorem whole_support (L : ℕ) :
    ∀ᵐ k : Shell L ∂volume, ∀ σ,
      x.F.wave L (attachOccupations x.F (movingBands_disjoint c a.val.scale) hg) k σ ≠ 0 →
        WholeSupport S hm a k σ := by
  let g := PrivateMovingBridge.raw S hm a v
  have hpieces (q : Counts a.val.hardCount L) :
      ∀ᵐ k : Shell L ∂volume, ∀ σ, piece g q k σ ≠ 0 → WholeSupport S hm a k σ := by
    rcases q with ⟨⟨n, l⟩, rfl⟩
    exact assemble_support_full S hm a v n l
  have hw := attachOccupations_wave x.F (movingBands_disjoint c a.val.scale) hg L
  filter_upwards [hw, ae_all_iff.mpr hpieces] with k hw hk σ hn
  have hnon : occupationSector g L k σ ≠ 0 := by
    intro hz
    exact hn ((congrFun hw σ).trans hz)
  have hex : ∃ q : Counts a.val.hardCount L, piece g q k σ ≠ 0 := by
    by_contra! hzero
    exact hnon (by simp [occupationSector, Finset.sum_apply, hzero])
  obtain ⟨q, hq⟩ := hex
  exact hk q σ hq

/-- The exact support clause of the canonical moving row for the private attachment. -/
theorem row_support (L : ℕ) :
    ∀ᵐ k : Shell L ∂volume, ∀ σ,
      x.F.wave L (attachOccupations x.F (movingBands_disjoint c a.val.scale) hg) k σ ≠ 0 →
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
  filter_upwards [whole_support S hm a v hg L] with k hk σ hn
  obtain ⟨n, l, hcounts, parts, hs, hscalar⟩ := hk σ hn
  have hl : l = L - n - a.val.hardCount := by omega
  subst l
  let t := travelTuple parts k
  let q := hardTuple parts k
  let f := fillingTuple parts k
  have ht : ∀ i, frequency c (t i) ∈ Body.low a.val.scale :=
    fun i => (hs.enlarged.2.2.2.2.2.2 i).1
  have hsep := MovingCellGeometry.hardBand_disjoint_low
    (a := a.val) (S.large.trans (PrivateMovingCell.large S hm a))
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

/-- Every nonzero whole-shell coefficient belongs to the private hard event. -/
theorem wave_cellEvent (L : ℕ) :
    ∀ᵐ k : Shell L ∂volume, ∀ σ,
      x.F.wave L (attachOccupations x.F (movingBands_disjoint c a.val.scale) hg) k σ ≠ 0 →
        (k, σ) ∈ PrivateCellHard.event c a.val L := by
  filter_upwards [whole_support S hm a v hg L] with k hk σ hn
  obtain ⟨n, l, _, parts, hs, hscalar⟩ := hk σ hn
  exact ⟨n, l, parts, ⟨fun j => (hs.enlarged.2.2.2.2.2.2 j).1, hs.hardBands,
    hs.fillingBand, hscalar⟩, hs.hard⟩

end QG.Scalar.Binding.PrivateMovingWhole
