import QG.Scalar.Measurements.Stations.Writing.StationWeylExchange
import QG.Scalar.Measurements.Stations.Readout.StationReturn
import QG.Scalar.Measurements.Stations.QuantumFields.StationExchangeCuts
import QG.Scalar.Measurements.Stations.Recovery.StationBandFrames

/-! The actual writing and retuned reading matrices on any returned switch date. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Boson QG.Approximation
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open Canonical Canonical.Stations Canonical.StationFlags
open ScalarModel.Stations (Record groupAt)
open private flagUpdate_eq from QG.Scalar.Measurements.Stations.QuantumFields.StationExchangeCuts
open QG.Scalar.Evaporation.TerminalPhaseGraph (originalSectors)

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {w : Field x}
  {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
  {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
  {C₅ : Encoder} {L C : ℝ} {A : Slots P k} {E : Code k C₅}
  {θ : P.box} {T : PilotPlan w P N L C} {M : ℝ}

/-- Bound a conjugated operation on the same laboratory. -/
theorem stationPullNorm {Y : Hilbert} (U : Unitary Y Y) (A : Op Y) :
    ‖pullOp U A‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  change ‖U.symm (A (U v))‖ ≤ _
  rw [U.symm.norm_map]
  exact (A.le_opNorm _).trans_eq (by rw [U.norm_map])

def stationSwitchCost {ι : Type} (I : Finset ι) (M : ℝ) (cap : ℕ) : ℝ :=
  2*(Fintype.card (AxisIndex ↥I):ℝ)*M*(4*((cap:ℝ)+1)^2)

theorem stationWeylWriter (F : Sectors x.H) (hF : x.F = F.fock c.hbar)
    (W : Writer w S P A E θ L C) (i : Fin k.s)
    {g : ℝ → AxisIndex ↥(groupAt k i none) → Amp}
    (D : Return W.lab W.T (groupAt k i none) g)
    (hg : Shift (fun j => g 0 (j,false)) (fun j => g 0 (j,true)))
    (hM : 0 ≤ M) (hn : ∀ j, normAmp (g 0 j) ≤ M) :
    let B := pullOp D.identify (W.V i)
    ‖B‖ ≤ 1 ∧ StationWeylCost (originalSectors x) W.lab.split B
      (stationSwitchCost (groupAt k i none) M ⌊C*k.m/k.s⌋₊) := by
  obtain ⟨z,hz,_⟩ := W.fresh.2
  obtain ⟨ha,hb,hc⟩ := W.cuts i
  refine ⟨(stationPullNorm _ _).trans hb,?_⟩
  let y := W.R.V 0 z
  have hy : ‖y‖ = 1 := ((W.R.V 0).norm_map z).trans hz
  apply stationWeylExchange F hF D (W.sharpAtCentre i) y hy hg hM hn _ ha
  intro a b y u v
  dsimp only
  let key : Key k := (i,none)
  have hflag : @Function.update (Key k) (fun _ => Bool) (Classical.decEq _) y key (!y key) =
      Function.update y key (!y key) := flagUpdate_eq _ _ y key
  rw [W.sharpAtCentre i,hflag]
  exact hc a b y u v

/-- The estimate applies to every program, including a row left disabled.
The returned identification is independent of the mask. -/
theorem stationWeylReader (F : Sectors x.H) (hF : x.F = F.fock c.hbar)
    (D : Reader w S A T) (r : Record) (hr : r ∈ T.records)
    (i : StationRows.Group k A.layout.rows)
    {g : ℝ → AxisIndex ↥(A.layout.group i) → Amp}
    (R : Return D.lab (D.frame r i) (A.layout.group i) g)
    (hg : Shift (fun j => g 0 (j,false)) (fun j => g 0 (j,true)))
    (hM : 0 ≤ M) (hn : ∀ j, normAmp (g 0 j) ≤ M) (mask : Mask) :
    let B := pullOp R.identify (D.programV mask r i)
    ‖B‖ ≤ 1 ∧ StationWeylCost (originalSectors x) D.lab.split B
      (stationSwitchCost (A.layout.group i) M ⌊C*k.cols⌋₊) := by
  obtain ⟨z,hz,_⟩ := D.initial
  obtain ⟨ha,hb,hc⟩ := (D.setup r hr i).2.2.2
  let y := D.ports.V 0 z
  have hy : ‖y‖ = 1 := ((D.ports.V 0).norm_map z).trans hz
  let B := D.retune mask r i
  constructor
  · refine (stationPullNorm _ _).trans ?_
    rw [B.cutLaw]
    exact (stationPullNorm _ _).trans hb
  apply StationWeylCost.program B
  apply stationWeylExchange F hF R (D.sharpAtCentre r hr i) y hy hg hM hn _ ha
  intro a b y u v
  dsimp only
  let key : A.layout.Keys := (i.1,some i.2)
  have hflag : @Function.update A.layout.Keys (fun _ => Bool) (Classical.decEq _) y key (!y key) =
      Function.update y key (!y key) := flagUpdate_eq _ _ y key
  rw [D.sharpAtCentre r hr i,hflag]
  exact hc a b y u v

/-- Return at the true displaced date, retaining all equipment. -/
theorem stationSwitchReturn {ι : Type} [Fintype ι]
    (a : Shear c) (F : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = a.boundary F basis)
    (lab : Apparatus x) (S : History → Tangent) (z : Label) (hL : 0 < L)
    (t s : ℝ) (T : OscFrame w ι) (I : Finset ι) :
    Nonempty (Return lab T I (fun _ => returnedGroup w S z L t T I s)) := by
  obtain ⟨D⟩ := stationReturn_exists a F basis hx lab S z hL (t+s) T I
  refine ⟨⟨D.identify,D.equipment,?_⟩⟩
  intro j d
  simpa only [returnedGroup,add_zero] using D.axes j d

end QG.Scalar.Measurements.Stations
