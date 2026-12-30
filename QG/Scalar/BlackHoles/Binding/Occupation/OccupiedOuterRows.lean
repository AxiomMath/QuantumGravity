import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedOuterMotion
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedSeparation
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingRowSet

/-! Travelling matrix elements on the original moving rows, for both clock signs. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.MovingProduct (Cell)
open scoped Classical InnerProductSpace

namespace QG.Scalar.Binding.OccupiedOuterRows

open MovingFillingFamilies (ActiveCell)
open MovingRowSet (Supply attachment)
open MovingDigitSupply (digits digits_pos)
open MovingCellCoefficients (State)
open MovingCellSections (curry)
open OccupiedOuterActions (act act_domain act_weyl)
open OccupiedOuterAssembly (lift lift_curry lift_inner onCell)
open OccupiedOuterCut (curry_mem)
open OccupiedOuterMotion (displace)
open OccupiedOuterApart (OnCell)
open OccupiedSeparation (Ready)

set_option maxHeartbeats 1400000

variable {c : Constants} (x : Realized c) {b : Radius} {p : Body.Calibration b}
    {C τ : ℝ} {first : ℕ} (D : Supply p first C τ)
    {R edge : ℝ} (hr : Ready edge R)
    {g : Amp} (hg : Amplitude g)
    (hs : ∀ᵐ k ∂volume, ¬ outerBand R (frequency c k) → g k = 0)

local notation "T" => unitaryOp (x.F.D g)
local notation "E[" a "]" => State a c first (digits (Cell.scaleIndex a))

include hg hs in
private theorem attached {m : ℕ} {N : MovingFillingFamilies.RowCell m → ℕ}
    (F : MovingFillingFamilies.Family p C τ m N) (a : ActiveCell m)
    (hN : 0 < N (MovingFillingFamilies.rowCell a))
    (hmargin : C * a.val.scale ^ (-1 + 2 * τ : ℝ) ≤ r a.val.dyad / 2000)
    (h10 : 10 ≤ a.val.scaleIndex)
    (hlow : ∀ h, outerBand R h → h ∈ Body.low a.val.scale)
    (hband : ∀ h, r a.val.dyad * h ∈ plateau (r a.val.dyad) 16 → outerBand R h)
    (ho : MovingPhysicalAttachment.OrderedData (first := first) x F a hN hmargin)
    (v w : State a.val c first (N (MovingFillingFamilies.rowCell a))) :
    let J := MovingPhysicalAttachment.attach (first := first) x F a hN hmargin ho
    OnCell F a x R (J v) ∧ OnCell F a x R (x.F.D g (J w)) ∧
      ⟪J v, x.F.D g (J w)⟫_ℂ =
        ⟪curry x v, act (N (MovingFillingFamilies.rowCell a)) T (curry x w)⟫_ℂ := by
  let L := lift (first := first) x F a hN hmargin h10 hlow
  let t := act (N (MovingFillingFamilies.rowCell a)) T
  have hv := curry_mem (a := a.val) (first := first) x R hband v
  have hw := curry_mem (a := a.val) (first := first) x R hband w
  have hD : x.F.D g (L (curry x w)) = L (t (curry x w)) :=
    displace (first := first) x F a hN hmargin h10 hlow hg hs (curry x w) hw
  have hv' := (lift_curry (first := first) x F a hN hmargin h10 hlow hband ho v).symm
  have hw' := (congrArg (x.F.D g)
    (lift_curry (first := first) x F a hN hmargin h10 hlow hband ho w).symm).trans hD
  have hInner := lift_inner (first := first) x F a hN hmargin h10 hlow
    (u := curry x v) (v := t (curry x w)) hv (act_weyl x R hg hs (u := curry x w) hw)
    (MovingSectionSupport.curry_zero_off_fibreDomain x v)
    (act_domain (a := a.val) (first := first) T (u := curry x w)
      (MovingSectionSupport.curry_zero_off_fibreDomain x w))
  exact ⟨hv'.symm ▸ onCell (first := first) x F a hN hmargin h10 hlow (curry x v),
    hw'.symm ▸ onCell (first := first) x F a hN hmargin h10 hlow (t (curry x w)),
    (congrArg₂ (fun l r : x.H.E => ⟪l,r⟫_ℂ) hv' hw').trans hInner⟩

include hr hg hs in
/-- Both columns remain in their actual cell. On a single cell the
compression is exactly the Bochner action on the travelling variable. -/
theorem row (a : Cell) (hactive : active R a.dyad)
    (ha : first ≤ a.scaleIndex ∧ a.band.Nonempty) (v w : E[a]) :
    let A : ActiveCell a.scaleIndex := ⟨a,rfl,ha.2⟩
    let F := D.family a.scaleIndex ha.1
    OnCell F A x R (attachment x D a v) ∧
      OnCell F A x R (x.F.D g (attachment x D a w)) ∧
      ⟪attachment x D a v, x.F.D g (attachment x D a w)⟫_ℂ =
        ⟪curry x v, act (digits a.scaleIndex) T (curry x w)⟫_ℂ := by
  let A : ActiveCell a.scaleIndex := ⟨a,rfl,ha.2⟩
  let F := D.family a.scaleIndex ha.1
  let margin := D.margin a ha.1
  obtain ⟨hband, hlow, _, h10⟩ := hr a hactive ha.2
  let ho := MovingPhysicalBlocks.raw_blocks (first := first) x F A (digits_pos _) margin h10
  simp only [attachment, dite_eq_left ha]
  exact attached x hg hs F A (digits_pos _) margin h10 hlow hband ho v w

private theorem cells_apart {m m' : ℕ} (hm : first ≤ m) (hm' : first ≤ m')
    (a : ActiveCell m) (a' : ActiveCell m') (hne : a.val ≠ a'.val) {u v : x.H.E}
    (hu : OnCell (D.family m hm) a x R u)
    (hv : OnCell (D.family m' hm') a' x R v) : ⟪u, v⟫_ℂ = 0 := by
  by_cases h : m = m'
  · subst m'
    apply MovingCellApart.inner_eq_zero_of_cellEvents (D.family m hm) (a := a) (z := a')
      (fun he => hne (congrArg Subtype.val he))
    · exact fun L => (hu L).mono fun _ hk σ hσ => (hk σ hσ).1
    · exact fun L => (hv L).mono fun _ hk σ hσ => (hk σ hσ).1
  · exact OccupiedOuterApart.inner_eq_zero_of_scale_ne _ a _ a' h hu hv

include hr hg hs in
/-- Within one scale the filling bins and hard handedness separate
the cells. Across scales the nondisplaced particle count separates them. -/
theorem apart (a : Cell) (hactive : active R a.dyad)
    (ha : first ≤ a.scaleIndex ∧ a.band.Nonempty)
    (a' : Cell) (hactive' : active R a'.dyad)
    (ha' : first ≤ a'.scaleIndex ∧ a'.band.Nonempty) (hne : a ≠ a') (v : E[a]) (w : E[a']) :
    ⟪attachment x D a v, x.F.D g (attachment x D a' w)⟫_ℂ = 0 :=
  cells_apart x D ha.1 ha'.1 ⟨a,rfl,ha.2⟩ ⟨a',rfl,ha'.2⟩ hne
    (row x D hr hg hs a hactive ha v v).1 (row x D hr hg hs a' hactive' ha' w w).2.1

end QG.Scalar.Binding.OccupiedOuterRows
