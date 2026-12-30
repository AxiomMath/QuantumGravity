import QG.Scalar.Integration.Shapes.RegisteredShapeOpeningAngular
import QG.Scalar.Integration.Shapes.RegisteredShapeFibreSign
import QG.Scalar.Integration.Shapes.RegisteredShapeFibreRotation
import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalMountedLegActions
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingAttachmentRotation

/-! Scalar sign and rest rotation on the original complementary opening legs. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Recognition
open QG.ScalarModel.BH.IdleLaw (key)
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Integration.RegisteredClockBlocks.LineFlights

open QG.Canonical.Precut (energyCut numberCut)
open QG.Scalar.Microscopic.PhysicalOldBand (oldBand)
open QG.Scalar.Microscopic.PhysicalMountedLegActions (free_sign free_rotation)
open QG.Scalar.Binding.MovingAttachmentRotation (restLift)
open RegisteredEmission.ShapeGrid (oldBand_sign oldBand_rotation)
open private energyCut_sign numberCut_sign from QG.Scalar.Integration.Shapes.RegisteredShapeFibreSign
open private energyCut_rotation numberCut_rotation from QG.Scalar.Integration.Shapes.RegisteredShapeFibreRotation
open private inverseRotation from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedRotation
open private recoilTurn from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalFrozenOpticalActions

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {s : Schedule}
    (P : LineFlights x s) (t : IdleLaw.Setting)

local notation "sgn" => x.θ.boundary.symmetry.sign

private theorem openingFibre_sign :
    Commute (P.openingPrecut t).fibre (unitaryOp sgn) := by
  change Commute
    (energyCut x t (P.stopped t) * numberCut x t * oldBand x P.H t (P.E.design t.2.1).list) _
  exact ((energyCut_sign x t _).mul_left (numberCut_sign x t)).mul_left (oldBand_sign x P.H t _)

private theorem openingFibre_rotation (L : Lorentz) (hL : L.L (1, 0) = (1, 0)) :
    Commute (P.openingPrecut t).fibre (unitaryOp (x.F.boost L)) := by
  change Commute
    (energyCut x t (P.stopped t) * numberCut x t * oldBand x P.H t (P.E.design t.2.1).list) _
  exact ((energyCut_rotation x t _ L hL).mul_left (numberCut_rotation x t L hL)).mul_left
    (oldBand_rotation x P.H t _ L hL)

variable {μ : Measure Front.Fine} [SFinite μ] [IsSeparable μ]
    (h : P.openingMeasurable t μ) {n : ℕ}
    (rows : (Dits n).E →ₗᵢ[ℂ] Lp x.H.E 2 μ) (D : Unitary (Dits n) (Dits n))

local notation "release" => μ.prod (volume : Measure Four)

/-- Scalar sign reverses the original label and carries the conjugate
orientation matrix through the complementary cut and free flight. -/
theorem openingLeg_sign
    (preserve : MeasurePreserving Front.reverse μ μ)
    (kets : ∀ i, ∀ᵐ l ∂μ, rows (D (ket i)) (Front.reverse l) = sgn (rows (ket i) l))
    (right : ∀ᵐ l ∂μ, key l.1 = t → ∀ z : x.H.E,
      P.openingRight t.1 (Front.reverse l) (sgn z) = sgn (P.openingRight t.1 l z))
    (u v : Lp x.H.E 2 release)
    (action : ∀ᵐ p ∂release, v p = sgn (u (Front.reverse p.1, p.2))) :
    ∀ᵐ q : Four ∂volume, ∀ j,
      x.F.free (c.length * q.1) (P.openingComponent t h rows j v q) =
        ∑ i, conj ⟪ket i, D.symm (ket j)⟫_ℂ •
          sgn (x.F.free (c.length * q.1) (P.openingComponent t h rows i u q)) := by
  have hc := P.openingComponent_action t sgn Front.reverse (LinearIsometryEquiv.refl ℝ Space3)
    h rows D preserve Front.reversal (QG.Scalar.Binding.OccupiedResidualSplit.sign x) kets (fun _ => rfl)
    (QG.Scalar.Binding.OccupiedEnlargement.regroup_sign x t.1) right (openingFibre_sign P t) u v action
  filter_upwards [hc] with q hq
  intro j
  simp only [hq j, map_sum, map_smul, free_sign]
  rfl

/-- A rest rotation pulls back the recoil momentum and carries the conjugate
orientation matrix through the complementary cut and free flight. -/
theorem openingLeg_rotation (L : Lorentz) (hL : L.L (1, 0) = (1, 0))
    (kets : ∀ i, ∀ᵐ l ∂μ, rows (D (ket i)) l = x.F.boost L (rows (ket i) l))
    (right : ∀ᵐ l ∂μ, key l.1 = t → ∀ z : x.H.E,
      P.openingRight t.1 l (x.F.boost L z) = x.F.boost L (P.openingRight t.1 l z))
    (u v : Lp x.H.E 2 release)
    (action : ∀ᵐ p ∂release, v p =
      x.F.boost L (u (p.1, p.2.1, (restLift L hL).momentum.symm p.2.2))) :
    let R := inverseRotation (QG.Scalar.Binding.vacancyLorentzRotation L hL)
    ∀ᵐ q : Four ∂volume, ∀ j,
      x.F.free (c.length * q.1) (P.openingComponent t h rows j v q) =
        ∑ i, conj ⟪ket i, D.symm (ket j)⟫_ℂ •
          x.F.boost L (x.F.free (c.length * (recoilTurn R.val q).1)
            (P.openingComponent t h rows i u (recoilTurn R.val q))) := by
  let R := inverseRotation (QG.Scalar.Binding.vacancyLorentzRotation L hL)
  have hc := P.openingComponent_action t (x.F.boost L) id R.val h rows D
    (MeasurePreserving.id μ) (fun _ => rfl) (QG.Scalar.Binding.OccupiedResidualSplit.rotate x L hL)
    kets (fun _ => rfl) (QG.Scalar.Binding.OccupiedEnlargement.regroup_rotation x t.1 L hL)
    right (openingFibre_rotation P t L hL) u v action
  filter_upwards [hc] with q hq
  intro j
  simp only [hq j, map_sum, map_smul, free_rotation L hL]
  rfl

end QG.Scalar.Integration.RegisteredClockBlocks.LineFlights
