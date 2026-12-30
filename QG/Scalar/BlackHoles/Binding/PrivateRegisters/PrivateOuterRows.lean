import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateOuterMotion
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMovingRows
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateRadixRotation

/-! Compressed ordinary displacement on the signed marked product.
Even with unbounded travelling number the hard shape separates cells. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.MovingProduct (Cell)
open scoped Classical InnerProductSpace

namespace QG.Scalar.Binding.PrivateOuterRows

open MovingFillingFamilies (ActiveCell)
open MovingCellCoefficients (State)
open MovingCellSections (curry)
open PrivateSchedule (Schedule digits)
open PrivateMovingRows (attachment)
open OccupiedOuterActions (act act_domain act_weyl)
open OccupiedOuterCut (curry_mem)
open PrivateOuterMotion (lift lift_curry lift_inner onCell displace)
open PrivateOuterApart (OnCell)
open OccupiedSeparation (Ready)

set_option maxHeartbeats 1200000

variable {c : Constants} {b : Radius} {x : Realized c} {p : Body.Calibration b} {τ : ℝ}
    (S : Schedule x p τ) {R edge : ℝ} (hr : Ready edge R)
    {g : Amp} (hg : Amplitude g)
    (hs : ∀ᵐ k ∂volume, ¬ outerBand R (frequency c k) → g k = 0)

local notation "T" => unitaryOp (x.F.D g)
local notation "E[" a "]" => State a c S.first (digits S (Cell.scaleIndex a))

include hg hs in
private theorem attached {m : ℕ} (hm : S.first ≤ m) (a : ActiveCell m)
    (hlow : ∀ h, outerBand R h → h ∈ Body.low a.val.scale)
    (hband : ∀ h, r a.val.dyad * h ∈ plateau (r a.val.dyad) 16 → outerBand R h)
    (v w : State a.val c S.first (digits S m)) :
    let J := PrivateMovingAttachment.attach S hm a
    OnCell x a.val (J v) ∧ OnCell x a.val (x.F.D g (J w)) ∧
      ⟪J v, x.F.D g (J w)⟫_ℂ =
        ⟪curry x v, act (digits S m) T (curry x w)⟫_ℂ := by
  let L := lift S hm a hlow
  let t := act (digits S m) T
  have hv := curry_mem x R hband v
  have hw := curry_mem x R hband w
  have hD : x.F.D g (L (curry x w)) = L (t (curry x w)) :=
    displace S hm a hlow hg hs (curry x w) hw
  have hv' := (lift_curry S hm a hlow hband v).symm
  have hw' := (congrArg (x.F.D g) (lift_curry S hm a hlow hband w).symm).trans hD
  have hInner := lift_inner S hm a hlow (u := curry x v) (v := t (curry x w))
    hv (act_weyl x R hg hs (u := curry x w) hw)
    (MovingSectionSupport.curry_zero_off_fibreDomain x v)
    (act_domain (a := a.val) (first := S.first) T (u := curry x w)
      (MovingSectionSupport.curry_zero_off_fibreDomain x w))
  exact ⟨hv'.symm ▸ onCell S hm a hlow (curry x v),
    hw'.symm ▸ onCell S hm a hlow (t (curry x w)),
    (congrArg₂ (fun l r : x.H.E => ⟪l,r⟫_ℂ) hv' hw').trans hInner⟩

include hr hg hs

theorem row (a : Cell) (hactive : active R a.dyad)
    (ha : S.first ≤ a.scaleIndex ∧ a.band.Nonempty) (v w : E[a]) :
    OnCell x a (attachment S a v) ∧ OnCell x a (x.F.D g (attachment S a w)) ∧
      ⟪attachment S a v, x.F.D g (attachment S a w)⟫_ℂ =
        ⟪curry x v, act (digits S a.scaleIndex) T (curry x w)⟫_ℂ := by
  let a' : ActiveCell a.scaleIndex := ⟨a,rfl,ha.2⟩
  obtain ⟨hband,hlow,_⟩ := hr a hactive ha.2
  have he : attachment S a = PrivateMovingAttachment.attach S ha.1 a' := by
    unfold attachment
    exact dite_eq_left ha
  simp only [he]
  exact attached S hg hs ha.1 a' hlow hband v w

theorem apart (a : Cell) (hactive : active R a.dyad)
    (ha : S.first ≤ a.scaleIndex ∧ a.band.Nonempty)
    (z : Cell) (hactive' : active R z.dyad)
    (hz : S.first ≤ z.scaleIndex ∧ z.band.Nonempty) (hne : a ≠ z) (v : E[a]) (w : E[z]) :
    ⟪attachment S a v, x.F.D g (attachment S z w)⟫_ℂ = 0 :=
  PrivateOuterApart.inner_eq_zero hne
    (row S hr hg hs a hactive ha v v).1 (row S hr hg hs z hactive' hz w w).2.1

end QG.Scalar.Binding.PrivateOuterRows
