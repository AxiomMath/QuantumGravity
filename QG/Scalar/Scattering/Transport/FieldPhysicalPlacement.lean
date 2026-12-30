import QG.Scalar.Scattering.Transport.FieldBindingEscape
import QG.Scalar.Scattering.Transport.FieldMovingEscape
import QG.Scalar.Scattering.Transport.FieldEmissionEscape
import QG.Scalar.Scattering.Products.FieldClockRotation
import QG.Scalar.Scattering.Transport.FieldLateClock

/-! Physical placement at either end of the marked product. The full
late projection is recovered before using the occupied completion. -/

noncomputable section

namespace QG.Scalar.Scattering
open ScalarModel ScalarModel.BH Canonical.BH.IdleLaw

variable {c : Constants} {x : Realized c} {f : Factors x} {w : Field x}
    {J : ℝ} {F : Barrier} {Z : Canonical.BH.System w f J F}
    {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}
    {T : Table Z} {D : Placement M T} {L : Chart D} (N : Link D L)

include N in
theorem FieldCutEscape.of_clock (hT : FieldPolygonRegular T)
    (hfinite : ∀ l : ℕ, Finite {s : Live Z // s.val.1 < l})
    (hclock : FieldCutAction x (fieldClockRange Z.clock).starProjection)
    (hplace : FieldCutAction x (unitaryOp f.placement - 1))
    (hbind : FieldCutAction x (unitaryOp f.binding - 1))
    (hocc : FieldCutAction x (fieldCutLevelSum D.Q) →
      FieldCutAction x (unitaryOp f.occupied - 1)) :
    FieldCutEscape x (fieldPlacement f) := by
  have hLate := FieldCutAction.lateClock D hclock hbind hplace
  have h₁ := FieldCutEscape.of_displacement (FieldCutAction.emission N hT hfinite)
  have h₂ := FieldCutEscape.of_displacement (hocc hLate)
  have h₃ := FieldCutEscape.of_displacement (FieldCutAction.clockRotation D hLate)
  exact (((h₁.trans h₂).trans h₃.symm).trans (.of_displacement hbind)).trans
    (.of_displacement hplace)

include N in
/-- The binding and moving chains can be chosen before the final price.
Only the old dyad's complementary part uses the defect reserve. -/
theorem FieldCutEscape.physical (hT : FieldPolygonRegular T)
    (hfinite : ∀ l : ℕ, Finite {s : Live Z // s.val.1 < l})
    (hclock : FieldCutAction x (fieldClockRange Z.clock).starProjection)
    (hplace : FieldCutAction x (unitaryOp f.placement - 1))
    {j : ℕ} (G : QG.Scalar.Binding.FixedCompression.Inputs p x j)
    (S : QG.Scalar.Binding.BindingPhysicalSource.MovingSymmetries G)
    (h : QG.Scalar.Binding.BindingFirstCopies.HeadVacancyOrthogonal G)
    (hbind : f.binding = QG.Scalar.Binding.BindingPhysicalChains.unitary G S h)
    {P : ℕ → Op x.H} {lower : ℕ → ℝ}
    (Y : QG.Scalar.Binding.MovingPhysicalInstallation.Data p P D.Q lower)
    (hocc : f.occupied = QG.Scalar.Binding.MovingCompletion.unitary Y.completion)
    (H : QG.Scalar.Binding.MovingPhysicalLevels.Heads x D.Q) (R : ℕ → Op x.H)
    (hsplit : ∀ j v, (1 - G.moving : Op x.H) (P j v) = QG.Scalar.Binding.OccupiedBank.reserve p H j (R j v)) :
    FieldCutEscape x (fieldPlacement f) := by
  apply FieldCutEscape.of_clock N hT hfinite hclock hplace
  · rw [hbind]
    exact FieldCutAction.physicalBinding G S h
  · intro hLate
    rw [hocc]
    exact FieldCutAction.reserveMoving Y hLate H G.moving R (FieldCutAction.movingInput G) hsplit

end QG.Scalar.Scattering
