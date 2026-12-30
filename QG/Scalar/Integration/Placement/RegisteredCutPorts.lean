import QG.Scalar.Integration.Placement.RegisteredCutShell
import QG.Scalar.Integration.Emission.RegisteredParityData
import QG.Scalar.Integration.ClockLines.RegisteredLineActive

/-! The six-pair partner ports, charges and mounted waves are available
directly on the original line. The construction only uses the selected
layout and width at this dyad. -/

noncomputable section

open MeasureTheory
open scoped Classical

namespace QG.Scalar.Integration.RegisteredEmission

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.IdleLaw Witness Boson QG.Approximation
open QG.Scalar.Microscopic (LivePartnerLayout physicalPartnerFrame physicalPartnerPorts)
open QG.Scalar.Microscopic.PhysicalStationaryOpening (StageDesign)
open QG.Scalar.Microscopic.PhysicalSelectedBodyWidth (width width_gt_mesh width_gt_ports)
open QG.Scalar.Microscopic.PhysicalOpeningFrames (frameHaar_uniform)
open RegisteredClockBlocks (LineFlights)

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option quotPrecheck false

variable {c : Constants} {S : Schedule} {s : IdleLaw.Setting}
    (N : ℕ) (stage : ℕ → ℕ) (D : ℕ → StageDesign) (L : LivePartnerLayout S s)

theorem contactMesh_partner :
    L.price = (contactMesh N stage (D 0) D L).partner := by
  unfold contactMesh
  split <;> rfl

/-- Use the actual angular columns and transmissions at the original
rounded price, before the stationary mixer or registered cut. -/
def contactPorts (x : Realized c) (H : Harmonics) (F : Barrier) :
    Canonical.PartnerPorts.Data x H F (contactMesh N stage (D 0) D L)
      (physicalPartnerFrame frameHaar_uniform H) :=
  physicalPartnerPorts x H F _ L.integers (by decide : (0 : ℕ) < 6) L.codeBound L.scales
    _ frameHaar_uniform (contactMesh_partner N stage D L)

variable {τ : ℝ} (shell : ℕ → OriginalStage)
    (P : LineFlights (elementaryInputs c).witness S)

local notation "C" => contactWidth N stage (D 0) D (fun k => (shell k).count)

theorem contactMesh_bound (t : P.Live) (L : LivePartnerLayout S t.val) (late : N ≤ t.val.1) :
    (contactMesh N stage (D 0) D L).C < (C) t.val.1 := by
  simp only [contactMesh, contactWidth, ite_eq_left late]
  exact width_gt_mesh _ _ _

/-- All levels and their actual mounted compressions for this live key.
The port clearance follows from the six pairs and the common width. -/
theorem contactColumns (t : P.Live) (L : LivePartnerLayout S t.val) (late : N ≤ t.val.1)
    (ready : (shell (stage t.val.1)).Ready c QG.Scalar.Binding.radiusCalibration τ
      (stage t.val.1) (D (stage t.val.1)) t.val.1) :
    Nonempty ((shell (stage t.val.1)).Mounted QG.Scalar.Binding.radiusCalibration
      (contactPorts N stage D L (elementaryInputs c).witness P.H P.F)
      τ (stage t.val.1) ((C) t.val.1)) := by
  have hRate : (contactMesh N stage (D 0) D L).rate ≤ (Records.refiningMesh (stage t.val.1)).rate := by
    rw [contactMesh, ite_eq_left late]
    exact le_rfl
  have hMesh := contactMesh_bound N stage D shell P t L late
  rw [contactWidth, ite_eq_left late] at hMesh ⊢
  refine ready t.val rfl (P.band t) _ hRate _ frameHaar_uniform ?_ hMesh
  have hPorts : (contactPorts N stage D L (elementaryInputs c).witness P.H P.F).C = 56 := by
    change QG.Scalar.Microscopic.partnerPortWindowConstant 6 = (56 : ℝ)
    norm_num [QG.Scalar.Microscopic.partnerPortWindowConstant]
  rw [hPorts, show (7 * 56 : ℝ) = 392 by norm_num]
  exact width_gt_ports _ _ _

end QG.Scalar.Integration.RegisteredEmission
