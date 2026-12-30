import QG.Scalar.Integration.Shapes.RegisteredShapeOriginalAxes
import QG.Scalar.Integration.Shapes.RegisteredShapeRawRest
import QG.Scalar.Integration.Shapes.RegisteredShapeRawLowGram
import QG.Scalar.Integration.Shapes.RegisteredShapeRawHighGram
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHighBodyTravelCut

/-! Distinct residents on one arm have orthogonal ranges, including
the two mixed cases. The inputs and restorations are independent. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.ScalarModel.Null
open QG.Canonical
open scoped Classical InnerProductSpace

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open Canonical.BH.IdleLaw (RecoilSpace)
open Canonical.PartnerFrame (Signs)
open QG.Scalar.Microscopic

set_option autoImplicit false
set_option maxHeartbeats 840000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option quotPrecheck false

local notation "Slot" => ScalarModel.BH.IdleLaw.Slot

open PhysicalPolygonResidualSupport (Windows)
open PhysicalHighBodyTravelCut (cutoff_lt_occupiedBands travel_le_cutoff)
open private inner_eq_zero_of_wave_products from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonInstalledGram
open private hardBand_mem_hardMomenta low_supported from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedSameArmGram

variable {c : Constants} {x : Realized c} {H : Harmonics} {s : ScalarModel.BH.IdleLaw.Setting}
    {b : Radius} {p : Body.Calibration b} {μ : Measure Mat3}
    {d : Mesh s} {D : PartnerFrame.Data s μ} {τ C : ℝ}
    (W : OriginalAxes x H p d D τ C)

namespace OriginalAxes

local notation "put" => rawPlace x d C W.axis W.partner.axis

private theorem mixed (hw : Windows s C) (i : Fin 2)
    {j j' : ℕ} (k : Fin (dimension d j)) (k' : Fin (dimension d j'))
    (hj : 0 < j) (high : threshold s < mass s j) (small : mass s j' ≤ threshold s)
    (y y' : Space3) (v v' : Option D.Index → x.H.E) :
    ⟪restore x 0 y (∑ l, put (.resident i j k.val) l (v l)),
      restore x 0 y' (∑ l, put (.resident i j' k'.val) l (v' l))⟫_ℂ = 0 := by
  have up := rawPlace_high_supported W.partner i k hj high (W.geometry.separation ⟨j,high⟩) y v
  have down := low_supported (s := s) (x := x)
    (rawPlace_lowRest d C W.axis W.partner.axis (.resident i j' k'.val) small y' v')
  apply inner_eq_zero_of_wave_products
  intro n
  filter_upwards [up n, down n] with p hp hp' σ
  by_contra! h
  have card : (BodyPlacement.bandLegs c p (Body.hardBand (mass s j))).card = 8 :=
    (hp σ h.1).2.2.1
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 <
    (BodyPlacement.bandLegs c p (Body.hardBand (mass s j))).card by rw [card]; decide)
  exact hp' σ h.2 a (hardBand_mem_hardMomenta hw high (Finset.mem_filter.mp ha).2)

/-- The high products use the common travel cut and the physical
filling Gram. Low products use the literal pair digit. -/
theorem distinct (floor : 25 ≤ s.1) (hw : Windows s C) (i : Fin 2)
    {j j' : ℕ} (k : Fin (dimension d j)) (k' : Fin (dimension d j'))
    (hj : 0 < j) (hj' : 0 < j') (top : mass s j ≤ 4.2 * r s.1) (top' : mass s j' ≤ 4.2 * r s.1)
    (diff : (j,k.val) ≠ (j',k'.val))
    (y y' : Space3) (v v' : Option D.Index → x.H.E) :
    ⟪restore x 0 y (∑ l, put (.resident i j k.val) l (v l)),
      restore x 0 y' (∑ l, put (.resident i j' k'.val) l (v' l))⟫_ℂ = 0 := by
  rcases le_or_gt (mass s j) (threshold s) with small | high <;>
    rcases le_or_gt (mass s j') (threshold s) with small' | high'
  · exact rawPlace_low_inner x H d C W.axis W.partner.axis i k k' hj hj' small small' diff
      (W.digit j hj small k) (W.digit j' hj' small' k') v v' y y'
  · exact inner_eq_zero_symm.mp (W.mixed hw i k' k hj' high' small y' y v' v)
  · exact W.mixed hw i k k' hj high small' y y' v v'
  · exact rawPlace_high_high_inner_of_body W.partner i k k' high high' (travel_le_cutoff hw)
      (fun _ h => cutoff_lt_occupiedBands floor hw W.positive high top h)
      (fun _ h => cutoff_lt_occupiedBands floor hw W.positive high' top' h)
      (W.partner_gram k k' high high' diff) y y' v v'

end OriginalAxes

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
