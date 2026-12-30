import QG.Scalar.Measurements.Stations.Recovery.StationTerminalColumns
import QG.Scalar.Measurements.Stations.Readout.StationSharpCalibration
import QG.Scalar.Fields.Flight.Instruments.FlightCalibratedWriter
import QG.Scalar.Fields.Flight.Instruments.FlightCalibratedReader

/-! The actual occupied branch identity on the calibrated pair of laboratories. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open scoped Classical InnerProductSpace
open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Witness QG.Recognition QG.Boson
open QG.Canonical QG.Canonical.Stations QG.Canonical.StationFlags
open QG.Scalar.Records (swapLegs)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 4200000

open QG.ScalarModel.Stations (groupAt)
open QG.Scalar.Fields

variable {c : Constants} {x : Realized c} {w : Field x}
    {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
    {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
    {C₅ : Encoder} {L C : ℝ} {A : Slots P k} {E : Code k C₅}
    {T : PilotPlan w P N L C} {σ : ℝ} {h : ℝ → ℝ} {ref : Apparatus x}
    (β : P.box) (hL : 0 < L) (F : OscFrame w k.Ports)
    (sh : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = sh.boundary sectors basis) (hC : 0 < C)
    (hwidth : let r := k.s*b/((N:ℝ)*k.m)
      r/C ≤ 2*σ ∧ 2*σ ≤ C*r ∧ pulse h σ ∧ 3*σ < P.time)
    (sources : A.layout.Ports → Bool →
      StationPlacement.CompactAxis (P.D β.val) S L (2*σ) σ)
    (hclear : ∀ i s, StationLaunchClearance (sources i s)) (η : ℝ)
    (hc : StationSources.corrected b L η
      (fun i => held S P β L (2*σ) (A.sample β i.1 i.2))
      (fun i => A.layout.selected (fun j => (sources j i.2).axis) i.1) (axis F))
    (Q : ∀ j, Central (w := w) ref (returnedGroup w S (P.z β.val) L (2*σ) F (groupAt k j none)))
    (hscale : ∀ j,
      let scale := (N:ℝ)*k.m/(b*k.s)
      let gap := stationBeforeMean (Q j) - stationAfterMean (Q j)
      scale/C ≤ gap ∧ gap ≤ C*scale)
    (W : ∀ θ, Writer w S P A E θ L C) (D : Reader w S A T)
    (e₀ : ℝ) (he₀ : 0 ≤ e₀)
    (bound : ∀ M r, r ∈ T.records → ∀ i, stationReferenceReaderGap D W M r i ≤ e₀)

local notation "InstalledWriter" =>
  stationCalibratedWriter A E β hL F sh sectors basis hx hC hwidth sources hclear η hc Q hscale
local notation "InstalledReader" => stationCalibratedReader D W sh sectors basis hx hL e₀ he₀ bound

variable {K I V Y I₀ I₁ : Hilbert}
    (X : Split
      (stationCalibratedWriter A E β hL F sh sectors basis hx hC hwidth sources hclear η hc Q hscale).lab.equipment
      (stationCalibratedReader D W sh sectors basis hx hL e₀ he₀ bound).lab.equipment K)
    (U : Split K I V) (R : Split x.H V Y)
    (J₀ : Split
      (stationCalibratedWriter A E β hL F sh sectors basis hx hC hwidth sources hclear η hc Q hscale).lab.H I₀ Y)
    (J₁ : Split (stationCalibratedReader D W sh sectors basis hx hL e₀ he₀ bound).lab.H I₁ Y)
    (hField₀ : ∀ B, R.left.pull B = J₀.left.pull
      ((stationCalibratedWriter A E β hL F sh sectors basis hx hC hwidth sources hclear η hc Q hscale).lab.split.left.pull B))
    (hField₁ : ∀ B, R.left.pull B = J₁.left.pull
      ((stationCalibratedReader D W sh sectors basis hx hL e₀ he₀ bound).lab.split.left.pull B))
    (hEquip₀ : ∀ B, J₀.left.pull
      ((stationCalibratedWriter A E β hL F sh sectors basis hx hC hwidth sources hclear η hc Q hscale).lab.split.right.pull B) =
      R.right.pull (U.left.pull (X.left.pull B)))
    (hEquip₁ : ∀ B, J₁.left.pull
      ((stationCalibratedReader D W sh sectors basis hx hL e₀ he₀ bound).lab.split.right.pull B) =
      R.right.pull (U.left.pull (X.right.pull B)))

local notation "SharpRows" => stationSharpCalibration β hL F sh sectors basis hx hC hwidth
  sources hclear η hc Q hscale W D e₀ he₀ bound X U R J₀ J₁ hField₀ hField₁ hEquip₀ hEquip₁

variable (hW : W β =
  stationCalibratedWriter A E β hL F sh sectors basis hx hC hwidth sources hclear η hc Q hscale)

include hW in
/-- Both installations use the same field and equipment legs in the
operated product. The writer equality is used only at the true member. -/
theorem stationTerminalCalibration :
    let Z := SharpRows
    let D₁ := Z.calibrated sh sectors basis hx
    let write := fun B => R.right.pull (U.left.pull (X.left.pull B))
    let read := fun B => R.right.pull (U.left.pull (X.right.pull B))
    (∀ M r i, FlightStockProgram (stationReaderFlagKey A.layout) (D₁.frame r i)
      (A.layout.group i) i ⌊C*k.cols⌋₊ read hL D₁.lab J₁ (D₁.programV M r i)) ∧
    ∃ J : Split (W β).lab.H I₀ Y,
      (∀ B, R.left.pull B = J.left.pull ((W β).lab.split.left.pull B)) ∧
      (∀ j, FlightStockProgram (stationWriterFlagKey k) (W β).T (groupAt k j none) j
        ⌊C*k.m/k.s⌋₊ write hL (W β).lab J ((W β).V j)) ∧
      Z.writeDrive sh sectors basis hx =
        (fun i s => J.left.pull (stationWriterCommand sh sectors basis hx (W β) β hL i s)) ∧
      ∀ (M : Mask) (y : I.E), ‖y‖ = 1 →
        let A := stationTerminalBranch D₁ (W β) R J J₁ M
        ∀ B a b, ⟪a,Canonical.Stations.received D₁ (W β) M B b⟫_ℂ =
          ∑ r, ⟪A r (Z.terminalInput y a),
            R.right.pull (Z.terminalRead sh sectors basis hx r B) (A r (Z.terminalInput y b))⟫_ℂ := by
  intro Z D₁ write read
  have hDrive := stationSharpCalibration_drive β hL F sh sectors basis hx hC hwidth
    sources hclear η hc Q hscale W D e₀ he₀ bound X U R J₀ J₁ hField₀ hField₁ hEquip₀ hEquip₁ hW
  refine ⟨flight_calibrated_reader_stock D W sh sectors basis hx hL e₀ he₀ bound
    J₁ read (fun B => (hEquip₁ B).symm),?_⟩
  rw [hW]
  refine ⟨J₀,hField₀,flight_calibrated_writer_stock A E β hL F sh sectors basis hx hC hwidth
    sources hclear η hc Q hscale J₀ write (fun B => (hEquip₀ B).symm),hDrive,?_⟩
  intro M y hy
  let stock := stationEquipmentBasis A.layout.Ports A.layout.Keys
    (StationRows.Group k A.layout.rows) (StationReaderSlot T.records)
    ((0,fun _ => true),Z.reader.nominal)
  have hs : ‖stock‖ = 1 := (stationEquipmentBasis A.layout.Ports A.layout.Keys
    (StationRows.Group k A.layout.rows) (StationReaderSlot T.records)).orthonormal.norm_eq_one _
  exact stationTerminalFlight D₁ InstalledWriter rfl stock hs (Z.terminalStock sh sectors basis hx)
    X U R J₀ J₁ hField₀ hField₁ (fun B => (hEquip₀ B).symm) (fun B => (hEquip₁ B).symm) y hy M

end QG.Scalar.Measurements.Stations
