import QG.Scalar.Integration.Shapes.RegisteredShapeRawAxisGram
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalLowBodyRotation
import QG.Scalar.BlackHoles.Microscopic.Partners.PhysicalBodyPacking

/-! The same physical axes serve the full visit budget, independent
spatial restorations and both rotation laws before registration. -/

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

open private norm_eq_one from QG.Scalar.BlackHoles.Microscopic.Partners.PhysicalBodyPacking

/-- The low digit is literal. Above threshold the parity-mounted
filling is read in the very same product as the carried partner. -/
structure OriginalAxes {c : Constants} (x : Realized c) (H : Harmonics)
    {b : Radius} (p : Body.Calibration b) {s : ScalarModel.BH.IdleLaw.Setting} (d : Mesh s)
    {μ : Measure Mat3} (D : PartnerFrame.Data s μ) (τ C : ℝ) where
  Cf : ℝ
  positive : 0 < C
  geometry : PhysicalLargeBodyOpening.Geometry (s := s) τ C Cf
  axis : ∀ j, Fin (dimension d j) → x.H.E
  large : ∀ j, 0 < j → threshold s < mass s j →
    BodyPlacement.Large x p s d.partner (mass s j) τ C (axis j)
  partner : PartnerBody.Data x p d D τ C axis large
  digit : ∀ j, 0 < j → mass s j ≤ threshold s → ∀ k,
    axis j k = PhysicalLowBodyWave.vector H s x (Nat.pair j k.val)
  filled : ∀ j (hj : 0 < j) (high : threshold s < mass s j) k,
    BodyPlacement.Filling x p (mass s j) τ Cf ((large j hj high).filling k)
  fixed : ∀ j (hj : 0 < j) (high : threshold s < mass s j) k,
    x.θ.boundary.symmetry.sign ((large j hj high).filling k) = (large j hj high).filling k
  restored : ∀ {j j' : ℕ} (hj : 0 < j) (hj' : 0 < j')
    (high : threshold s < mass s j) (high' : threshold s < mass s j')
    (k : Fin (dimension d j)) (k' : Fin (dimension d j')),
    (j,k.val) ≠ (j',k'.val) → ∀ Y Y' : Space3,
    ⟪restore x 0 Y ((large j hj high).filling k),
      restore x 0 Y' ((large j' hj' high').filling k')⟫_ℂ = 0

variable {c : Constants} {x : Realized c} {H : Harmonics} {s : ScalarModel.BH.IdleLaw.Setting}
    {b : Radius} {p : Body.Calibration b} {μ : Measure Mat3}
    {d : Mesh s} {D : PartnerFrame.Data s μ} {τ C : ℝ}
    (W : OriginalAxes x H p d D τ C)

namespace OriginalAxes

theorem low (j : ℕ) (hj : 0 < j) (small : mass s j ≤ threshold s) (k : Fin (dimension d j)) :
    BodyPlacement.Low x s (W.axis j k) := by
  rw [W.digit j hj small k]
  exact (PhysicalLowBodyRotation.lowAxes H s x).low _

theorem unit (j : ℕ) (hj : 0 < j) (k : Fin (dimension d j)) : ‖W.axis j k‖ ≤ 1 := by
  rcases le_or_gt (mass s j) (threshold s) with small | high
  · rw [W.digit j hj small k]
    exact ((PhysicalLowBodyWave.vector_orthonormal H s x).1 _).le
  · rw [← W.partner.fixedSlice j k]
    apply le_of_eq
    apply norm_eq_one
    simpa only [and_self, ↓reduceIte] using
      W.partner.basis j hj high j hj high k k W.partner.slice W.partner.slice

theorem partner_gram {j j' : ℕ} (k : Fin (dimension d j)) (k' : Fin (dimension d j'))
    (high : threshold s < mass s j) (high' : threshold s < mass s j')
    (diff : (j,k.val) ≠ (j',k'.val)) (l l' : D.Index) (Y Y' : Space3) :
    ⟪restore x 0 Y (W.partner.axis j k l), restore x 0 Y' (W.partner.axis j' k' l')⟫_ℂ = 0 :=
  raw_partner_axis_restore_inner_eq_zero_of_filling W.partner W.geometry W.filled
    W.restored k k' high high' diff l l' Y Y'

end OriginalAxes

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
