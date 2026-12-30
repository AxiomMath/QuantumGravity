import QG.Scalar.Measurements.Stations.Readout.StationMarkRows
import QG.Scalar.Measurements.Stations.Recovery.StationTerminalCalibration
import QG.Scalar.Measurements.Stations.Recovery.StationTerminalSplits
import QG.Scalar.BlackHoles.Records.Memory.Triangle

/-! The fixed marked input on both presentations of the calibrated writer. -/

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

private theorem markEquipment {H V₀ V₁ H₀ K I V Y : Hilbert}
    (lab : Split H V₀ H₀) (X : Split V₀ V₁ K) (U : Split K I V) (R : Split H V Y) :
    ∃ (I₀ : Hilbert) (J : Split H₀ I₀ Y),
      (∀ B, R.left.pull B = J.left.pull (lab.left.pull B)) ∧
      (∀ B, J.left.pull (lab.right.pull B) = R.right.pull (U.left.pull (X.left.pull B))) ∧
      ∀ (v : V₁.E) (y : I.E), ‖v‖ = 1 → ‖y‖ = 1 →
        ∃ r : I₀.E, ‖r‖ = 1 ∧ ∀ a b, J.pair (lab.pair a b) r = R.pair a (U.pair (X.pair b v) y) := by
  obtain ⟨I₀,⟨B⟩⟩ := hasSplit V₁ I
  obtain ⟨S,hS,hs,_,_⟩ := Records.reassociateSplit_exists X U B
  obtain ⟨C,hC,_,he,hf⟩ := Records.reassociateSplit_exists (swapLegs S) (swapLegs R) (swapLegs lab)
  refine ⟨I₀,swapLegs C,fun A => (hf A).symm,fun A =>
    (he A).trans (congrArg R.right.pull (hs A)),?_⟩
  intro v y hv hy
  refine ⟨B.pair v y,by rw [pairNorm,hv,hy,mul_one],fun a b => ?_⟩
  exact (hC (B.pair v y) b a).trans (congrArg (R.pair a) (hS b v y))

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

local notation "ReaderBasis" => stationEquipmentBasis A.layout.Ports A.layout.Keys
  (StationRows.Group k A.layout.rows) (StationReaderSlot T.records)

include he₀ bound in
/-- The initial vectors and the writer pull appearing in the physical
matrix comparison are fixed before the width, the marks and the battery
levels. On the sharp input the message enters through the outer code. -/
theorem stationMarkInput {K I V Y : Hilbert}
    (X : Split (StationEquipment k.Ports (Key k) (Fin k.s) Unit)
      (StationEquipment A.layout.Ports A.layout.Keys
        (StationRows.Group k A.layout.rows) (StationReaderSlot T.records)) K)
    (U : Split K I V) (R : Split x.H V Y) (y : I.E) (hy : ‖y‖ = 1)
    (write : Op (StationEquipment k.Ports (Key k) (Fin k.s) Unit) → Op Y)
    (enter : Between k.Message Y)
    (hw : ∀ B, write B = R.right.pull (U.left.pull (X.left.pull B)))
    (hIn : ∀ D₀ : StationBatteryData (Fin k.s) Unit, ∀ v,
      enter v = R.pair x.o (U.pair (X.pair (stationEncodedIsometry D₀ E v)
        (ReaderBasis ((0,fun _ => true),fun _ => none))) y))
    (hW : W β = InstalledWriter) :
    ∃ (B : StationSharpRows D W β Y) (z : B.idle.E) (hz : ‖z‖ = 1)
      (I₀ : Hilbert) (J : Split (W β).lab.H I₀ Y),
    (∀ A, R.left.pull A = B.R.left.pull A) ∧
    (∀ A, R.left.pull A = J.left.pull ((W β).lab.split.left.pull A)) ∧
    (∀ j, FlightStockProgram (stationWriterFlagKey k) (W β).T (groupAt k j none)
      j ⌊C*k.m/k.s⌋₊ write hL (W β).lab J ((W β).V j)) ∧
    B.writeDrive sh sectors basis hx =
      (fun i s => J.left.pull (stationWriterCommand sh sectors basis hx (W β) β hL i s)) ∧
    (∃ r : I₀.E, ‖r‖ = 1 ∧ ∀ v, enter v = J.pair ((W β).lab.split.pair x.o ((W β).encoded v)) r) ∧
    (∀ v, ((stationStockInsert (swapLegs B.R) x.o (Cutoffs.vacuumNorm x.D)).comp
      ((B.logicalInput z hz).comp (tensorRegisterIso E.outer))) v = enter v) ∧
    (∀ i, B.drop i = stationBeforeMean ((W β).quadratic i) - stationAfterMean ((W β).quadratic i)) := by
  obtain ⟨I₀,J₀,hf₀,heq₀,hPair⟩ := markEquipment (InstalledWriter).lab.split X U R
  obtain ⟨I₁,J₁,hf₁,heq₁,_⟩ := markEquipment (InstalledReader).lab.split (swapLegs X) U R
  let B := stationSharpCalibration β hL F sh sectors basis hx hC hwidth sources hclear η hc Q hscale
    W D e₀ he₀ bound X U R J₀ J₁ hf₀ hf₁ heq₀ heq₁
  have hDrive := stationSharpCalibration_drive β hL F sh sectors basis hx hC hwidth sources hclear
    η hc Q hscale W D e₀ he₀ bound X U R J₀ J₁ hf₀ hf₁ heq₀ heq₁ hW
  have hDrop (i : Fin k.s) :
      B.drop i = stationBeforeMean ((W β).quadratic i) - stationAfterMean ((W β).quadratic i) := by
    rw [stationSharpCalibration_drop β hL F sh sectors basis hx hC hwidth sources hclear η hc Q hscale
      W D e₀ he₀ bound X U R J₀ J₁ hf₀ hf₁ heq₀ heq₁ hW i,hW]
    rfl
  let stock := ReaderBasis ((0,fun _ => true),fun _ => none)
  obtain ⟨r,hr,hPairing⟩ := hPair stock y ((ReaderBasis).orthonormal.norm_eq_one _) hy
  refine ⟨B,y,hy,I₀,?_⟩
  rw [hW] at hDrop ⊢
  refine ⟨J₀,fun _ => rfl,hf₀,flight_calibrated_writer_stock A E β hL F sh sectors basis hx hC
    hwidth sources hclear η hc Q hscale J₀ write (fun A => (hw A).trans (heq₀ A).symm),hDrive,
    ⟨r,hr,fun v => (hIn B.writer v).trans (hPairing x.o _).symm⟩,?_,hDrop⟩
  intro v
  change B.R.pair x.o (B.innerInput y (tensorRegisterIso E.outer v)) = enter v
  rw [B.innerInput_outer]
  exact (hIn B.writer v).symm

end QG.Scalar.Measurements.Stations
