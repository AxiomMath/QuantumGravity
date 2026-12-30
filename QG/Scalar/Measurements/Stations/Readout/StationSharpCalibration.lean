import QG.Scalar.Measurements.Stations.Writing.StationWriterBand
import QG.Scalar.Measurements.Stations.Readout.StationReaderClock
import QG.Scalar.Measurements.Stations.Writing.StationCalibratedWriter
import QG.Scalar.Measurements.Stations.Optics.StationLaunchSum

/-! Assemble the sharp rows on the same calibrated equipment as the ordinary word. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Boson
open QG.Canonical QG.Canonical.Stations QG.Canonical.StationFlags
open QG.ScalarModel.Stations (groupAt)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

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

/-- Keep the splits of the ordinary word and use the calibrated writer
levels and the reader's signed reference-gap table. -/
def stationSharpCalibration : StationSharpRows D W β Y := by
  let gap j := stationBeforeMean (Q j) - stationAfterMean (Q j)
  have hb : 0 < b := (P.D β.val).regular.2.2.2.2.1
  have hg (j) : 0 ≤ gap j := le_trans (by positivity) (hscale j).1
  exact {
    scale := hL
    writer := writerBatteryData gap hg
    energy := e₀
    nonneg := he₀
    bound := bound
    stock := K
    idle := I
    rest := V
    left := I₀
    right := I₁
    X := X
    U := U
    R := R
    J₀ := J₀
    J₁ := J₁
    field₀ := hField₀
    field₁ := hField₁
    equip₀ := fun B => (hEquip₀ B).symm
    equip₁ := fun B => (hEquip₁ B).symm
    writerReturn := fun j => Classical.choice (stationReturn_exists sh sectors basis hx
      (InstalledWriter).lab S (P.z β.val) hL (2*(W β).σ) (W β).T (groupAt k j none))
    readerReturn := fun r i => Classical.choice (stationReturn_exists sh sectors basis hx
      (InstalledReader).lab S (P.z β.val) hL (D.date r i) (D.frame r i) (A.layout.group i)) }

local notation "SharpRows" => stationSharpCalibration β hL F sh sectors basis hx hC hwidth
  sources hclear η hc Q hscale W D e₀ he₀ bound X U R J₀ J₁ hField₀ hField₁ hEquip₀ hEquip₁

variable (hW : W β =
  stationCalibratedWriter A E β hL F sh sectors basis hx hC hwidth sources hclear η hc Q hscale)

include hW in
theorem stationSharpCalibration_drop (i : Fin k.s) :
    (SharpRows).drop i = ((W β).battery i).incomingEnergy := calc
  _ = ((InstalledWriter).battery i).incomingEnergy := by
    change _ - (0:ℝ) = _
    exact sub_zero _
  _ = _ := congrArg (fun W₀ : Writer w S P A E β L C => (W₀.battery i).incomingEnergy) hW.symm

include hW in
theorem stationSharpCalibration_drive :
    (SharpRows).writeDrive sh sectors basis hx =
      (fun i s => J₀.left.pull (stationWriterCommand sh sectors basis hx InstalledWriter β hL i s)) := by
  funext i s
  unfold StationSharpRows.writeDrive StationSharpRows.writeReturn StationSharpRows.writeExchange
  rw [hW]
  rfl

end QG.Scalar.Measurements.Stations
