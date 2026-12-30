import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryLevelFilling
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryBodyGram
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStoredBodyTransport

/-! Install the base and full angular body axes with one hard family. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical
open scoped Classical InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalInstalledFillingBodies

open QG.Canonical.BH.IdleLaw (Feed Live Bodies)
open PhysicalFillingOpening (HighLevel)
open PhysicalInstalledStoredInterior (Stage)
open PhysicalInstalledPartnerBody (fixedIndex)
open PhysicalStationaryLevelFilling (MeshFilling)
open PhysicalStationaryOpening (Family)
open PhysicalPolygonResidualSupport (Windows)
open PhysicalStationaryPackedInsertion (SameArmGram)
open PhysicalStoredBodyTransport (stage_of_largeAxes)

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {b : Radius} {p : Body.Calibration b} {s : IdleLaw.Setting}
  {P : QG.Canonical.BH.IdleLaw.Opening B s}
  {τ C Cf rate count exteriorRadius : ℝ} {bound : ℕ → ℝ} {hard : ℝ → x.H.E}

/-- A physical body's filling, hard and stored factors are the same
columns used in the interior graph and in the independently restored
Gram. The small levels use the original low-axis construction. -/
structure Installed (M : MeshFilling p P τ Cf rate count exteriorRadius bound)
    (hf : Assigned x f) (hr : 1 < C ∧ τ ∈ Ioc 0 (1/2048)) (hard : ℝ → x.H.E) where
  stage : Stage p P τ C rate count exteriorRadius bound hard
  large : PhysicalBodyAxes.LargeAxes P p τ C
  bodies_eq : stage.bodies = PhysicalLowBodyRotation.bodies P large hf hr
  filling_eq : ∀ m hh j, (large.large m hh).filling j = M.axes.column ⟨m, hh⟩ j

/-- Install the literal shell, marker and fixed stored angular slice.
The hard vectors are chosen before all graph orders and decay powers. -/
theorem exists_installed (M : MeshFilling p P τ Cf rate count exteriorRadius bound)
    (hf : Assigned x f) (hr : 1 < C ∧ τ ∈ Ioc 0 (1/2048))
    (hNarrow : Cf ≤ C) (geometry : PhysicalLargeBodyOpening.Geometry (s := s) τ C Cf)
    (hPorts : 7 * P.ports.C < C) (hMesh : P.d.C < C)
    (hHard : ∀ m > 0, BodyPlacement.Hard x b m τ C (hard m)) :
    Nonempty (Installed M hf hr hard) := by
  obtain ⟨T⟩ := PhysicalInstalledStoredFrame.exists_family (P := P) (τ := τ) hPorts hMesh
  obtain ⟨U, hH, hU⟩ := PhysicalHighFillingGram.install_axes_with_hard M.axes
    (T.baseStored p (fixedIndex P)) geometry hNarrow hard hHard
  let L := PhysicalLowBodyRotation.lowAxes B.H s x
  let W := stage_of_largeAxes (T := T) L U hf hr M.axes geometry hNarrow
    (fun i => funext fun j => (hU i.1 i.2 j).1) (fun i j => (hU i.1 i.2 j).2)
    (fun i => hH i.1 i.2) (fun i => Classical.choice (M.level i).interiorInput)
  exact ⟨⟨W, U, rfl, fun m hh j => (hU m hh j).1⟩⟩

variable (A : Family B) (key : Live B) (G : Feed p (A.table.atKey key))

/-- Use the actual normalized filling Gram for the same-arm packed
insertion, on the full physical recoil and frame law. -/
theorem installed_sameArmGram
    (M : MeshFilling p (A.table.atKey key) τ Cf rate count exteriorRadius bound)
    (hf : Assigned x f) (hr : 1 < C ∧ τ ∈ Ioc 0 (1/2048)) (I : Installed M hf hr hard)
    (geometry : PhysicalLargeBodyOpening.Geometry (s := key.val) τ C Cf)
    (hBodies : G.bodies = I.stage.bodies) (hWindows : Windows key.val G.bodies.C) (hDyad : 25 ≤ key.val.1) :
    SameArmGram A key G :=
  PhysicalStationaryBodyGram.sameArmGram_of_axes A key G M.axes
    (fun h X Y => M.restore_inner_eq_zero h X Y) I.large hf hr (hBodies.trans I.bodies_eq)
    I.filling_eq geometry hWindows hDyad

end QG.Scalar.Microscopic.PhysicalInstalledFillingBodies
