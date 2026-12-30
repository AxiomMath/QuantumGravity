import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingRowSet
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingReserveRows
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingGraphMate
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCellMate
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.FixedCompression
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowEnergy

/-! The physical reserve before assignment, and its use by the fixed
compression and the canonical moving product. -/

noncomputable section

open Filter MeasureTheory QG.Canonical QG.Canonical.MovingProduct
open QG.ScalarModel hiding total
open QG.ScalarModel.BH hiding total
open scoped Classical InnerProductSpace

set_option maxHeartbeats 1800000

namespace QG.Scalar.Binding.MovingReserveInstall

open MovingFillingFamilies MovingRowSet
open MovingDigitSupply (digits digits_pos)
open private activeAttachment lower from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingRowSet
open private space total from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingReserveSum
open private mateLinear from QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowMate

variable {c : Constants} (x : Realized c) {b : Radius} {p : Body.Calibration b} {C τ : ℝ}
  {first : ℕ} (S : Supply p first C τ)

private abbrev attachAt {m : ℕ} (hm : first ≤ m) (a : ActiveCell m) :=
  MovingPhysicalAttachment.attach (first := first) x (S.family m hm) a (digits_pos m)
    (S.margin a.val (lower hm a)) (MovingPhysicalBlocks.raw_blocks x (S.family m hm) a (digits_pos m)
      (S.margin a.val (lower hm a)) (S.start.trans (lower hm a)))

private theorem range_attachAt {m : ℕ} (hm : first ≤ m) (a : ActiveCell m) :
    Set.range (attachAt x S hm a) = Set.range (attachment x S a.val) := by
  rcases a with ⟨a,h,ha⟩
  subst m
  unfold attachment
  rw [dite_eq_left ⟨hm,ha⟩]
  rfl

theorem inRows (F : Charts x S) : MovingReserveRows.InRows (attachment x S) p first := by
  intro a u hu
  by_cases ha : first ≤ a.scaleIndex ∧ a.band.Nonempty
  · let a' : ActiveCell a.scaleIndex := ⟨a,rfl,ha.2⟩
    have hmem : attachment x S a u ∈ Set.range (attachAt x S ha.1 a') :=
      (range_attachAt x S ha.1 a').symm ▸ Set.mem_range_self u
    obtain ⟨v,hv⟩ := hmem
    refine ⟨ha.1, ?_⟩
    rw [← hv]
    exact MovingAttachedRow.shiftedRow x (S.family _ ha.1) a' (digits_pos _)
      (S.margin a ha.1) (S.start.trans ha.1) v _ (F _ ha.1 a' v)
  · have hz : attachment x S a u = 0 := by
      unfold attachment
      rw [dite_eq_right ha]
      rfl
    exact (hu hz).elim

theorem sameScale {a z : Cell} (hne : a ≠ z) (hscale : a.scaleIndex = z.scaleIndex) :
    ∀ u v, ⟪attachment x S a u, attachment x S z v⟫_ℂ = 0 := by
  intro u v
  by_cases ha : first ≤ a.scaleIndex ∧ a.band.Nonempty
  · by_cases hz : first ≤ z.scaleIndex ∧ z.band.Nonempty
    · let a' : ActiveCell a.scaleIndex := ⟨a,rfl,ha.2⟩
      let z' : ActiveCell a.scaleIndex := ⟨z,hscale.symm,hz.2⟩
      have hu : attachment x S a u ∈ Set.range (attachAt x S ha.1 a') :=
        (range_attachAt x S ha.1 a').symm ▸ Set.mem_range_self u
      have hv : attachment x S z v ∈ Set.range (attachAt x S ha.1 z') :=
        (range_attachAt x S ha.1 z').symm ▸ Set.mem_range_self v
      obtain ⟨u',hu⟩ := hu
      obtain ⟨v',hv⟩ := hv
      rw [← hu, ← hv]
      apply MovingCellApart.inner_eq_zero_of_cellEvents (S.family _ ha.1) (a := a') (z := z')
        (fun he => hne (congrArg Subtype.val he))
      · exact fun l => MovingAttachedSupport.wave_cellEvent x (S.family _ ha.1) a' (digits_pos _)
          (S.margin a ha.1) (Or.inl S.start)
          (MovingPhysicalBlocks.raw_blocks x (S.family _ ha.1) a' (digits_pos _)
            (S.margin a ha.1) (S.start.trans ha.1)) l u'
      · exact fun l => MovingAttachedSupport.wave_cellEvent x (S.family _ ha.1) z' (digits_pos _)
          (S.margin z (lower ha.1 z')) (Or.inl S.start)
          (MovingPhysicalBlocks.raw_blocks x (S.family _ ha.1) z' (digits_pos _)
            (S.margin z (lower ha.1 z')) (S.start.trans (lower ha.1 z'))) l v'
    · unfold attachment
      rw [dite_eq_right hz]
      change ⟪_, (0 : x.H.E)⟫_ℂ = 0
      exact inner_zero_right _
  · unfold attachment
    rw [dite_eq_right ha]
    change ⟪(0 : x.H.E), _⟫_ℂ = 0
    exact inner_zero_left _

/-- The two reflected coefficient inputs attach to conjugate physical
Fock vectors, using the same bins at the two signs. -/
theorem mate_attachment (a : Cell) (v : MovingCellCoefficients.State a c first (digits a.scaleIndex)) :
    attachment x S a.mate (MovingCellMate.input v) =
      x.θ.boundary.symmetry.mate (attachment x S a v) := by
  by_cases ha : first ≤ a.scaleIndex ∧ a.band.Nonempty
  · have hz : first ≤ a.mate.scaleIndex ∧ a.mate.band.Nonempty := ha
    unfold attachment
    rw [dite_eq_left hz, dite_eq_left ha]
    let a' : ActiveCell a.scaleIndex := ⟨a,rfl,ha.2⟩
    let F := S.family a.scaleIndex ha.1
    let hN := digits_pos a.scaleIndex
    let margin := S.margin a ha.1
    let h := S.start.trans ha.1
    exact MovingGraphMate.attach_mate x F a' hN margin
      (MovingPhysicalBlocks.raw_blocks x F a' hN margin h)
      (MovingPhysicalBlocks.raw_blocks x F (mate a') hN margin h)
      v (MovingCellMate.input v) (MovingCellMate.curry_input x hN v)
  · have hz : ¬ (first ≤ a.mate.scaleIndex ∧ a.mate.band.Nonempty) := ha
    unfold attachment
    rw [dite_eq_right hz, dite_eq_right ha]
    exact (map_zero (mateLinear x.θ.boundary.symmetry)).symm

/-- Mate covariance of the two cell embeddings implies covariance of
their sum, even on the orthogonal complement of the reserve. -/
theorem mate_projection :
    Function.Commute (MovingReserveSum.projection (attachment x S)) x.θ.boundary.symmetry.mate := by
  let J := attachment x S
  let T := x.θ.boundary.symmetry
  apply RowMate.projection_commutes T _ ⟨(MovingReserveSum.project J).2, (MovingReserveSum.project J).1⟩
  have hr : Set.range (MovingReserveSum.projection J) = (total J : Set x.H.E) := by
    change ((total J).starProjection.range : Set x.H.E) = _
    rw [Submodule.range_starProjection]
  rw [hr]
  exact fun v hv => MovingReserveSum.maps_total J (RowMate.mateOp T)
    (fun a u => ⟨a.mate, MovingCellMate.input u, (mate_attachment x S a u).symm⟩) hv

/-- Use the physical reserve in the fixed compression, prior to selecting
the binding completion and the remaining components of the assignment. -/
def fixedInputs {j : ℕ} (S : Supply p (GlobalTableSpectrum.floor j) C τ)
    (F : Charts x S)
    (E : GlobalRowSpans.SectionEnergyEnclosure p x (p.κ ^ (-8/3 : ℝ)) j) :
    FixedCompression.Inputs p x j where
  enclosure := E
  moving := MovingReserveSum.projection (attachment x S)
  project := MovingReserveSum.project _
  below := MovingReserveRows.below_aggregate _ (inRows x S F)
  scaleCommutes := MovingReserveRows.scale_commutes _ (inRows x S F)
    (GlobalTableSpectrum.pairwiseRows p x E) (fun _ _ => sameScale x S)

/-- Choose the common floor before constructing the binding completion.
All sufficiently large floors admit both the enclosure and the exact reserve. -/
theorem eventually_fixedInputs (p : Body.Calibration b) (hC : 0 < C) (hτ : τ ≤ 1 / 2048) :
    ∃ j₀ : ℕ, ∀ j ≥ j₀,
      ∃ S : Supply p (GlobalTableSpectrum.floor j) C τ, Charts x S ∧
        GlobalRowSpans.SectionEnergyEnclosure p x (p.κ ^ (-8/3 : ℝ)) j := by
  obtain ⟨jE, hE⟩ := exists_sectionEnergyEnclosure p x
  obtain ⟨jS, hS⟩ := MovingRowSet.eventually_supply (x := x) p hC hτ
  refine ⟨max jE jS, ?_⟩
  intro j hj
  have hjS := ((le_max_right jE jS).trans hj).trans (le_max_right 1024 j)
  obtain ⟨S, F⟩ := hS _ hjS
  exact ⟨S, F, fun m hm => hE m ((le_max_left jE jS).trans (hj.trans hm))⟩

variable {f : Factors x} {M : Body.Assignment f p}

theorem projection_eq (S : Supply p M.first C τ) (F : Charts x S) :
    MovingReserveSum.projection (fun a => (row S F a).attach) =
      MovingReserveSum.projection (attachment x S) := by
  have h (a : Cell) :
      space (fun a => (row S F a).attach) a = space (attachment x S) a := by
    apply SetLike.coe_injective
    exact range_eq S F a
  unfold MovingReserveSum.projection total
  simp only [h]

/-- Reflect the canonical input through its literal coefficient product. -/
def reverse (S : Supply p M.first C τ) (F : Charts x S) (a : Cell)
    (v : (row S F a).product.H.E) : (row S F a.mate).product.H.E :=
  fromState S F a.mate (MovingCellMate.input (state S F a v))

theorem reverse_attached (S : Supply p M.first C τ) (F : Charts x S) (a : Cell)
    (v : (row S F a).product.H.E) :
    (row S F a.mate).attach (reverse x S F a v) =
      x.θ.boundary.symmetry.mate ((row S F a).attach v) := by
  rw [attach_state S F a.mate, attach_state S F a, reverse, state_fromState]
  exact mate_attachment x S a (state S F a v)

private theorem transport_coefficient {a : Cell} {first : ℕ}
    {A A' : ProductCoordinates x first a} {B B' : ProductCoordinates x first a.mate}
    (hA : A = A') (hB : B = B') (rev : A'.H.E → B'.H.E)
    (n : ℕ) (i : Internal)
    (h : ∀ v : A'.H.E, ∀ᵐ z : ℝ × Space3 ∂volume, ∀ᵐ k ∂volume, ∀ σ,
      B'.coefficient n (B'.fibre (rev v) z.1 (-z.2)) i (fun j => -k j) σ =
        starRingEnd ℂ (A'.coefficient n (A'.fibre v z.1 z.2) i k σ))
    (v : A.H.E) :
    ∀ᵐ z : ℝ × Space3 ∂volume, ∀ᵐ k ∂volume, ∀ σ,
      B.coefficient n (B.fibre (cast (congrArg (fun Q : ProductCoordinates x first a.mate => Q.H.E) hB).symm
        (rev (cast (congrArg (fun Q : ProductCoordinates x first a => Q.H.E) hA) v))) z.1 (-z.2))
          i (fun j => -k j) σ =
        starRingEnd ℂ (A.coefficient n (A.fibre v z.1 z.2) i k σ) := by
  subst A
  subst B
  exact h v

theorem reverse_coefficient (S : Supply p M.first C τ) (F : Charts x S) (a : Cell)
    (v : (row S F a).product.H.E) (n : ℕ) (i : Internal) :
    ∀ᵐ z : ℝ × Space3 ∂volume, ∀ᵐ k ∂volume, ∀ σ,
      (row S F a.mate).product.coefficient n
          ((row S F a.mate).product.fibre (reverse x S F a v) z.1 (-z.2)) i (fun j => -k j) σ =
        starRingEnd ℂ ((row S F a).product.coefficient n ((row S F a).product.fibre v z.1 z.2) i k σ) :=
  transport_coefficient x (product_eq S F a) (product_eq S F a.mate) MovingCellMate.input n i
    (fun w => MovingCellMate.coefficient x (digits_pos a.scaleIndex) w n i) v

/-- Complete the frozen moving product on the same projection used by
the fixed compression. The assignment supplies the equality of projections. -/
def product (S : Supply p M.first C τ) (F : Charts x S)
    (hr : RowProjections.PairwiseRows x p M.first) (hC : 0 < C)
    (hτ : τ ∈ Set.Ioc (0 : ℝ) (1 / 2048))
    (hmoving : M.moving = MovingReserveSum.projection (attachment x S)) : Product M :=
  MovingReserveRows.product (row S F) hr (fun _ _ => MovingRowSet.sameScale S F) hC hτ
    (hmoving.trans (projection_eq x S F).symm) (reverse x S F) (reverse_attached x S F)
    (reverse_coefficient x S F) MovingDigitSupply.stage MovingDigitSupply.stage_top
    (fun a ha hb => by simpa only [← MovingDigitSupply.digits_eq a] using row_digits S F a ha hb)

/-- Build the canonical moving product on the precise assignment returned
by the fixed compression for this reserve. -/
def assignedProduct {j : ℕ} (S : Supply p (GlobalTableSpectrum.floor j) C τ)
    (F : Charts x S) (E : GlobalRowSpans.SectionEnergyEnclosure p x (p.κ ^ (-8/3 : ℝ)) j)
    (K : FixedCompression.Completion (fixedInputs x S F E) f)
    (hC : 0 < C) (hτ : τ ∈ Set.Ioc (0 : ℝ) (1 / 2048)) :
    Product (FixedCompression.assignment (fixedInputs x S F E) K) :=
  product x S F (GlobalTableSpectrum.pairwiseRows p x E) hC hτ rfl

end QG.Scalar.Binding.MovingReserveInstall
