import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedReserve
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedOuterRows
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateOuterRows

/-! Physical hard, centre and travelling actions after changing the
multiplicity coordinates of the ordered occupied analysis. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Canonical.MovingProduct
open scoped Classical InnerProductSpace

namespace QG.Scalar.Binding.OccupiedReserve

open OccupiedSeparation (Ready)
open OccupiedSynthesis (E)
open OccupiedBaseCut (input)
open OccupiedOuterActions (act)
open MovingCellSections (curry)
open MovingDigitSupply (digits digits_pos)
open MovingFillingFamilies (ActiveCell)
open GlobalTableSpectrum (floor)
open PrivateMovingAttachment (admissible)
open private commute_and_adjoint from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedRowCuts

set_option maxHeartbeats 1400000

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b}
    {n : ℕ} {C τ R edge : ℝ} (D : OccupiedReserve x p n C τ)

private theorem marked_cut {S : PrivateSchedule.Schedule x p τ} (T : PrivateBinding.Table S n)
    (a : Cell) (hf : floor n ≤ a.scaleIndex) (hb : a.band.Nonempty)
    {Z : Set (ℝ × Space3)} (hZ : MeasurableSet Z) (A : Op x.H)
    (hcut : ∀ u,
      let a' : ActiveCell a.scaleIndex := ⟨a,rfl,hb⟩
      PrivateMovingAttachment.attach T.schedule hf a' (input hZ u) =
        A (PrivateMovingAttachment.attach T.schedule hf a' u))
    (v : (E c n a).E) :
    (marked T).attachment a (input hZ v) = A ((marked T).attachment a v) := by
  let a' : ActiveCell a.scaleIndex := ⟨a,rfl,hb⟩
  have he : PrivateMovingRows.attachment T.schedule a =
      PrivateMovingAttachment.attach T.schedule hf a' := by
    unfold PrivateMovingRows.attachment
    exact dite_eq_left ⟨hf,hb⟩
  have hi := PrivateRadix.state_input_base_cut (digits_pos a.scaleIndex)
    (PrivateSchedule.positive T.schedule a.scaleIndex) hZ v
  change PrivateMovingRows.attachment T.schedule a (reindex T a (input hZ v)) =
    A (PrivateMovingRows.attachment T.schedule a (reindex T a v))
  rw [he]
  exact (congrArg (PrivateMovingAttachment.attach T.schedule hf a') hi).trans
    (hcut (reindex T a v))

theorem hard_cut (a : Cell) (X : Charges x)
    (hr : Ready X.edge R) (hactive : active R a.dyad)
    (hf : floor n ≤ a.scaleIndex) (hb : a.band.Nonempty) {U : Set ℝ} (hU : MeasurableSet U) :
    let J := D.attachment a
    Commute (projector J) (X.hard.P U) ∧ ∀ v, J.toContinuousLinearMap.adjoint (X.hard.P U v) =
      input (measurable_fst hU) (J.toContinuousLinearMap.adjoint v) := by
  cases D with
  | original T => exact OccupiedRowCuts.hard_cut T.supply a X hr hactive hf hb hU
  | marked T =>
    apply commute_and_adjoint ((marked T).attachment a) (X.hard.symm U hU)
    exact marked_cut T a hf hb (measurable_fst hU) (X.hard.P U) fun u => by
      let a' : ActiveCell a.scaleIndex := ⟨a,rfl,hb⟩
      exact PrivateMovingBaseCut.hard_cut T.schedule hf a' X hr hactive hU u
        (admissible T.schedule hf a' u) (admissible T.schedule hf a' _)

theorem momentum_cut (a : Cell) (X : Charges x)
    (hr : Ready X.edge R) (hactive : active R a.dyad)
    (hf : floor n ≤ a.scaleIndex) (hb : a.band.Nonempty) {U : Set Space3} (hU : MeasurableSet U) :
    let J := D.attachment a
    Commute (projector J) (OccupiedCharges.cut x R U) ∧
      ∀ v, J.toContinuousLinearMap.adjoint (OccupiedCharges.cut x R U v) =
        input (measurable_snd hU) (J.toContinuousLinearMap.adjoint v) := by
  cases D with
  | original T => exact OccupiedRowCuts.momentum_cut T.supply a X hr hactive hf hb hU
  | marked T =>
    apply commute_and_adjoint ((marked T).attachment a)
      (OccupiedCharges.cut_projection x R hU).isSelfAdjoint
    exact marked_cut T a hf hb (measurable_snd hU) (OccupiedCharges.cut x R U) fun u => by
      let a' : ActiveCell a.scaleIndex := ⟨a,rfl,hb⟩
      exact PrivateMovingBaseCut.momentum_cut T.schedule hf a' hr hactive hU u
        (admissible T.schedule hf a' u) (admissible T.schedule hf a' _)

variable (hr : Ready edge R) {g : Amp} (hg : Amplitude g)
    (hs : ∀ᵐ k ∂volume, ¬ outerBand R (frequency c k) → g k = 0)

include hr hg hs

theorem travel (a : Cell) (hR : active R a.dyad)
    (ha : floor n ≤ a.scaleIndex ∧ a.band.Nonempty) (v w : (E c n a).E) :
    ⟪D.attachment a v, x.F.D g (D.attachment a w)⟫_ℂ =
      ⟪curry x v, act (digits a.scaleIndex) (unitaryOp (x.F.D g)) (curry x w)⟫_ℂ := by
  cases D with
  | original T => exact (OccupiedOuterRows.row x T.supply hr hg hs a hR ha v w).2.2
  | marked T =>
    exact (PrivateOuterRows.row T.schedule hr hg hs a hR ha
      (reindex T a v) (reindex T a w)).2.2.trans
      (PrivateRadixRotation.travelling_matrix_element x a (digits_pos a.scaleIndex)
        (PrivateSchedule.positive T.schedule a.scaleIndex) v w (unitaryOp (x.F.D g))).symm

theorem travel_apart (a : Cell) (hR : active R a.dyad)
    (ha : floor n ≤ a.scaleIndex ∧ a.band.Nonempty) (z : Cell) (hR' : active R z.dyad)
    (hz : floor n ≤ z.scaleIndex ∧ z.band.Nonempty) (hne : a ≠ z)
    (v : (E c n a).E) (w : (E c n z).E) :
    ⟪D.attachment a v, x.F.D g (D.attachment z w)⟫_ℂ = 0 := by
  cases D with
  | original T => exact OccupiedOuterRows.apart x T.supply hr hg hs a hR ha z hR' hz hne v w
  | marked T =>
    exact PrivateOuterRows.apart T.schedule hr hg hs a hR ha z hR' hz hne
      (reindex T a v) (reindex T z w)

end QG.Scalar.Binding.OccupiedReserve
