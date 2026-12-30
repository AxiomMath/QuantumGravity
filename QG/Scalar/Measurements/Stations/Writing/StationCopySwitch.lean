import QG.Scalar.Measurements.Stations.Writing.StationCopyBand
import QG.Scalar.Measurements.Stations.Writing.StationCopySharp
import QG.Scalar.Measurements.Stations.Writing.StationCopyGrazing
import QG.Scalar.Measurements.Stations.Writing.StationWeylSwitch

/-! Locality of the actual returned switches, with the full equipment algebra. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Boson QG.Approximation
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open Canonical Canonical.Stations Canonical.StationFlags
open ScalarModel.Stations (Record groupAt)
open private flagUpdate_eq from QG.Scalar.Measurements.Stations.QuantumFields.StationExchangeCuts

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {w : Field x}
  {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
  {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
  {C₅ : Encoder} {L C : ℝ} {A : Slots P k} {E : Code k C₅}
  {θ : P.box} {T : PilotPlan w P N L C}

theorem stationWriterOn (W : Writer w S P A E θ L C) (i : Fin k.s)
    {g : ℝ → AxisIndex ↥(groupAt k i none) → Amp}
    (D : Return W.lab W.T (groupAt k i none) g) :
    StationMatrixOn W.lab.split (g 0) (pullOp D.identify (W.V i)) := by
  obtain ⟨z,hz,_⟩ := W.fresh.2
  obtain ⟨_,_,hc⟩ := W.cuts i
  let y := W.R.V 0 z
  have hy : ‖y‖ = 1 := ((W.R.V 0).norm_map z).trans hz
  refine stationCopySharp D (W.sharpAtCentre i) y hy ⌊C*k.m/k.s⌋₊ _ ?_
  intro a b y u v
  dsimp only
  let key : Key k := (i,none)
  have hflag : @Function.update (Key k) (fun _ => Bool) (Classical.decEq _) y key (!y key) =
      Function.update y key (!y key) := flagUpdate_eq _ _ y key
  rw [W.sharpAtCentre i,hflag]
  exact hc a b y u v

/-- The same field lines work for all masks on a programmed row. -/
theorem stationReaderOn (D : Reader w S A T) (r : Record) (hr : r ∈ T.records)
    (i : StationRows.Group k A.layout.rows)
    {g : ℝ → AxisIndex ↥(A.layout.group i) → Amp}
    (R : Return D.lab (D.frame r i) (A.layout.group i) g) (mask : Mask) :
    StationMatrixOn D.lab.split (g 0) (pullOp R.identify (D.programV mask r i)) := by
  obtain ⟨z,hz,_⟩ := D.initial
  obtain ⟨_,_,hc⟩ := (D.setup r hr i).2.2.2
  let y := D.ports.V 0 z
  have hy : ‖y‖ = 1 := ((D.ports.V 0).norm_map z).trans hz
  intro B hb hw
  apply stationCopyProgram (D.retune mask r i) R B hb
  refine stationCopySharp R (D.sharpAtCentre r hr i) y hy ⌊C*k.cols⌋₊ _ ?_ B hb hw
  intro a b y u v
  dsimp only
  let key : A.layout.Keys := (i.1,some i.2)
  have hflag : @Function.update A.layout.Keys (fun _ => Bool) (Classical.decEq _) y key (!y key) =
      Function.update y key (!y key) := flagUpdate_eq _ _ y key
  rw [D.sharpAtCentre r hr i,hflag]
  exact hc a b y u v

theorem stationGrazingOn {ι : Type} [Fintype ι] {T : OscFrame w ι} {g : AxisIndex ι → Amp}
    {U : Unitary x.H x.H} {P A : Op x.H} {K : ℝ}
    (hU : ∀ j (t : ℝ) v, w.W (t • axis T j) (U v) = U (x.F.D (t • g j) v))
    (hP : ∀ a z, P (T.V a z) = if (∑ i, (a i : ℝ)) ≤ K then T.V a z else 0)
    {u : ι → Bool → ℝ} (hA : PilotSettings.linearCut T u K P A)
    {Z Y : Hilbert} (J : Split x.H Z Y) :
    StationMatrixOn J g (J.left.pull (pullOp U A)) :=
  fun B _ hw => stationCopyGrazing hU hP hA J B hw

end QG.Scalar.Measurements.Stations
