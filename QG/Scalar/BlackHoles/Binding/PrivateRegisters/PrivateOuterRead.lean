import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateOuterSupport
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateOuterApart
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMovingAttachment
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedOuterActions

/-! Extension to the full travelling band, preserving the literal
hard profile and both spin screens on the ordered coefficients. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open QG.ScalarModel.BH hiding Base
open QG.Canonical.MovingProduct (Cell)
open QG.Canonical.BindingRanges (shape)
open scoped Classical ENNReal

namespace QG.Scalar.Binding.PrivateOuterRead

open PrivateSchedule (Schedule digits)
open MovingFieldGenerators (Base)
open MovingFieldBridge (physical ae_shell_iff)
open MovingFillingFamilies (ActiveCell)
open MovingBlockSymmetrization (OccupationCoefficients orderedCoefficient movingBands blockPerm
  HardScalar AdmissibleOccupations movingBands_disjoint attachOccupations)
open MovingOrderedPermutations (atCount)
open MovingGraphPermutations
open OccupiedOuterRead (Sections)
open OccupiedOuterCut (InBand)
open PrivateMovingBridge (orderedRead orderedRead_ae components bridge)
open private components_ae components_memLp components_mass from QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMovingBridge
open private components_permute from QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMovingPerm
open private ordered_of_productScreens screens_congr physical_read_screens
  from QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMovingScreens
open private appendBlocks appendMeasurableEquiv appendBlocks_preserving
  from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingBlockSymmetrization
open private scalar_append from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingPhysicalSupport
open private scale_ge from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCellGeometry

set_option maxHeartbeats 250000

variable {c : Constants} {b : Radius} {x : Realized c} {p : Body.Calibration b} {τ : ℝ}
    (S : Schedule x p τ) {m : ℕ} (hm : S.first ≤ m) (a : ActiveCell m)

local notation "E" => Sections x.H (digits S m)
local notation "read" => orderedRead S hm a
local notation "base" => (volume : Measure Base)
local notation "law[" n ", " l "]" => (Measure.prod (volume : Measure (Shell n))
  (Measure.prod (volume : Measure (Shell a.val.hardCount)) (volume : Measure (Shell l))))

theorem norm (u : E) (hu : ∀ᵐ z ∂base, ¬a.val.fibreDomain S.first z.1 z.2 → u z = 0) :
    ‖read u‖ = ‖u‖ := by
  let B := bridge S hm a
  change ‖Lp.compMeasurePreservingₗᵢ ℂ _ B.physicalLaw (B.read u)‖ = _
  rw [LinearIsometry.norm_map]
  apply B.norm_eq
  filter_upwards [hu] with z hz
  by_cases h : a.val.fibreDomain S.first z.1 z.2
  · exact PrivateMovingCell.localRead_norm S hm a z h _
  · let w : (PrivateMovingCell.product S a).internal.E := u z
    have hw : w = 0 := hz h
    change ‖PrivateMovingCell.localRead S hm a z w‖ = ‖w‖
    simp only [hw,map_zero,norm_zero]

def coefficients : E →ₗ[ℂ] OccupationCoefficients a.val.hardCount :=
  (components a.val).comp (read).toLinearMap

local notation "g" => coefficients S hm a

private theorem value (u : E) {n l : ℕ} (t : Spins n) (f : Spins l) :
    (fun q => g u n l q t f) =ᵐ[law[n,l]] fun q =>
      (bridge S hm a).read u (physical c a.val (⟨n,q.1,t⟩,q.2.1,⟨l,q.2.2,f⟩)) :=
  (components_ae a.val (read u) t f).trans (ae_shell_iff.mp (orderedRead_ae S hm a u) n l t f)

private theorem ordered (u : E) (n l : ℕ) : ScalarModel.Ordered (orderedCoefficient (g u n l)) := by
  apply ordered_of_productScreens _ (fun t f => components_memLp a.val (read u) t f)
  refine screens_congr (ae_all_iff.mpr fun t => ae_all_iff.mpr fun f => value S hm a u t f) ?_
  exact physical_read_screens S hm a u

private theorem permute (u : E) {n l : ℕ} (t : Equiv.Perm (Fin n))
    (h : Equiv.Perm (Fin a.val.hardCount)) (f : Equiv.Perm (Fin l)) :
    ∀ᵐ k ∂volume, ∀ σ, orderedCoefficient (g u n l) (k ∘ blockPerm t h f)
      (σ ∘ blockPerm t h f) = orderedCoefficient (g u n l) k σ :=
  components_permute (read).toLinearMap u t h f
    (ordered_invariant_of_graph (bridge S hm a).physicalLaw (atCount t) h (atCount f)
      (physicalBase_permute c (atCount t) h (atCount f)) (orderedRead_ae S hm a u)
      (PrivateMovingPerm.graph_read_invariant S hm a (atCount t) h (atCount f) u))

variable {R : ℝ} (hlow : ∀ h, outerBand R h → h ∈ Body.low a.val.scale)

private theorem support (u : E) (hu : ∀ᵐ z ∂base, ∀ i, InBand x R (u z i)) (n l : ℕ) :
    ∀ᵐ q ∂law[n,l], ∀ t f, g u n l q t f ≠ 0 →
      (∀ j, outerBand R (frequency c (q.1 j))) ∧
      (∀ j, frequency c (q.2.1 j) ∈ Body.hardBand a.val.scale ∧
        frequency c (q.2.1 j) ∉ Body.low a.val.scale) ∧
      (∀ j, frequency c (q.2.2 j) ∉ Body.low a.val.scale ∪ Body.hardBand a.val.scale) ∧
      (∀ j, frequency c (q.2.2 j) ≤ 1) ∧
      ∃ p J i, PrivateCellHard.hard c a.val p J i (shape q.2.1) ≠ 0 := by
  have hs := ae_shell_iff.mp (PrivateOuterSupport.graph_ordered_support S hm a u hu) n l
  filter_upwards [ae_all_iff.mpr fun t => ae_all_iff.mpr fun f =>
    (value S hm a u t f).and (hs t f)] with q hq t f hn
  exact (hq t f).2 fun h => hn ((hq t f).1.trans h)

include hlow

theorem admissible (u : E) (hu : ∀ᵐ z ∂base, ∀ i, InBand x R (u z i)) : AdmissibleOccupations (movingBands c a.val.scale) (g u) := by
  refine ⟨fun n l => ⟨ordered S hm a u n l, ?_, permute S hm a u⟩,
    (components_mass a.val (read u)).summable⟩
  let L := appendMeasurableEquiv n a.val.hardCount l
  have hmap := (appendBlocks_preserving n a.val.hardCount l).map_eq
  change Measure.map L _ = volume at hmap
  rw [← hmap, L.measurableEmbedding.ae_map_iff]
  filter_upwards [support S hm a u hu n l] with q hq σ hn
  obtain ⟨s,rfl⟩ := (appendBlocks n a.val.hardCount l).surjective σ
  change orderedCoefficient (g u n l) (appendBlocks n a.val.hardCount l q)
    (appendBlocks n a.val.hardCount l s) ≠ 0 at hn
  simp only [orderedCoefficient, Equiv.symm_apply_apply] at hn
  split at hn
  · rename_i hs
    obtain ⟨ht,hh,hf,_⟩ := hq s.1 s.2.2 hn
    refine ⟨MovingBlockSymmetrization.admitted_append q.1 q.2.1 q.2.2
      (fun j => hlow _ (ht j)) hh hf, ?_⟩
    change HardScalar (n := n) (h := a.val.hardCount) (l := l)
      (Fin.append s.1 (Fin.append s.2.1 s.2.2))
    rw [hs]
    exact scalar_append s.1 s.2.2
  · exact (hn rfl).elim

theorem onCell (u : E) (hu : ∀ᵐ z ∂base, ∀ i, InBand x R (u z i)) : PrivateOuterApart.OnCell x a.val
    (attachOccupations x.F (movingBands_disjoint c a.val.scale) (admissible S hm a hlow u hu)) := by
  apply PrivateOuterApart.attach_onCell
  intro n l
  have ha := scale_ge (S.large.trans (PrivateMovingCell.large S hm a))
  have hcap : a.val.scale ^ (-3/4:ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  filter_upwards [support S hm a u hu n l] with q hq t f hn
  obtain ⟨ht,hh,_,hf,hshape⟩ := hq t f hn
  exact ⟨fun i => (hlow _ (ht i)).2.trans hcap,
    fun i => lt_trans (by linarith : 1 < a.val.scale / 25) (hh i).1.1, hf, hshape⟩

end QG.Scalar.Binding.PrivateOuterRead
