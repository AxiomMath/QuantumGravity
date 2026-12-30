import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingAttachedSupport
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingPhysicalBlocks

/-! The canonical active row built from the actual physical attachment. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Canonical.MovingProduct
open QG.Canonical.BindingRanges (rowSpan)

set_option maxHeartbeats 1400000

namespace QG.Scalar.Binding.MovingActiveRow

open MovingFillingFamilies MovingPhysicalAttachment

variable {c : Constants} {x : Realized c} {f : Factors x} {b : Radius}
  {p : Body.Calibration b} (M : Body.Assignment f p) {C τ : ℝ}
  {m : ℕ} {N : RowCell m → ℕ} (F : Family p C τ m N) (a : ActiveCell m)
  (hN : 0 < N (rowCell a))
  (hmargin : C * a.val.scale ^ (-1 + 2 * τ : ℝ) ≤ r a.val.dyad / 2000)
  (h10 : 10 ≤ a.val.scaleIndex)

abbrev ordered : OrderedData (first := M.first) x F a hN hmargin :=
  MovingPhysicalBlocks.raw_blocks x F a hN hmargin h10

abbrev attachment : Iso (source (first := M.first) x a hN) x.H :=
  attach x F a hN hmargin (ordered M F a hN hmargin h10)

/-- The exact active-cell row, given the shifted-row membership of the
physical coefficients. -/
def row (hfirst : M.first ≤ a.val.scaleIndex)
    (hshift : ∀ v, attachment M F a hN hmargin h10 v ∈ rowSpan x p a.val.scaleIndex true Set.univ) :
    Row M a.val C τ where
  product := MovingCellSections.product x hN
  attach := attachment M F a hN hmargin h10
  hardMeasure := MovingHardGeometry.hardMeasure c a.val
  fibreEmbedding := fun _ _ hz => MovingPhysicalFibre.fibre x F a hN hz hmargin
  fill := MovingMarkerFilling.fill F c a
  hard := MovingComplement.hard c a.val
  hardRotate := MovingComplement.hard_rotate c a.val
  filling := by
    intro l i
    exact ae_of_all _ fun k σ hk =>
      MovingFilling.fill_reads p c (F.bands (rowCell a)) F.constant_pos
        (fun j => F.bin_spec a j) l i k σ ((MovingMarkerFilling.fill_nonzero_iff F c a l i k σ).mp hk)
  complementRead := fun _ _ hz i => MovingPhysicalFibre.complementRead x F a hN hz hmargin i
  support := MovingAttachedSupport.row_support x F a hN hmargin (Or.inr h10)
    (ordered M F a hN hmargin h10)
  shiftedRow := fun v _ => hshift v
  belowStart := fun _ _ => hfirst
  physical := physical x F a hN hmargin (ordered M F a hN hmargin h10)
    (MovingCellGeometry.hardBand_disjoint_low h10)

end QG.Scalar.Binding.MovingActiveRow
