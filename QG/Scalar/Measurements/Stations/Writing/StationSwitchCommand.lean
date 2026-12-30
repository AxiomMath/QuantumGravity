import QG.Scalar.Measurements.Stations.Writing.StationOrdinaryCommand
import QG.Scalar.Measurements.Stations.Writing.StationCopyMotion
import QG.Scalar.Measurements.Stations.Writing.StationCopySwitch
import QG.Scalar.Measurements.Stations.Readout.ReaderEvolution

/-! The writer and each authorized reader row on the ordinary returned field. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Boson QG.Approximation
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open Canonical Canonical.Stations Canonical.StationFlags
open ScalarModel.Stations (Record groupAt)

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {w : Field x}
    {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
    {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
    {C₅ : Encoder} {L C : ℝ} {A : Slots P k} {E : Code k C₅}
    {θ : P.box} {T : PilotPlan w P N L C}
    (a : Shear c) (F : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = a.boundary F basis)

/-- Choose a return at every true date, before the program and the mask. -/
def stationDateReturn {ι : Type} [Fintype ι] (lab : Apparatus x)
    (S : History → Tangent) (z : Label) (hL : 0 < L) (t : ℝ)
    (T : OscFrame w ι) (I : Finset ι) (s : ℝ) :
    Return lab T I (fun _ => returnedGroup w S z L t T I (s-t)) :=
  Classical.choice (stationSwitchReturn a F basis hx lab S z hL t (s-t) T I)

/-- One simultaneous writer pulse, including its offset and the actual wait. -/
def stationWriterCommand (W : Writer w S P A E θ L C) (β : P.box) (hL : 0 < L)
    (i : Fin k.s) : ℝ → Op W.lab.H :=
  stationOrdinaryCommand W.lab L 0 (2*W.σ) W.h (W.V i)
    (fun s => (stationDateReturn a F basis hx W.lab S (P.z β.val) hL (2*W.σ)
      W.T (groupAt k i none) s).identify) True

/-- `β` sets the actual propagation. The stored record sets the programmed
frame, date and tune. Authorization uses the literal prefix and veto. -/
def stationReaderCommand (D : Reader w S A T) (β : P.box) (hL : 0 < L)
    (r : Record) (mask : Mask) (i : StationRows.Group k A.layout.rows) : ℝ → Op D.lab.H :=
  stationOrdinaryCommand D.lab L T.finish (D.date r i) D.h (D.programV mask r i)
    (fun s => (stationDateReturn a F basis hx D.lab S (P.z β.val) hL (D.date r i)
      (D.frame r i) (A.layout.group i) s).identify)
    (rowEnabled T D.date D.allow mask r i)

variable {Φ : Geometry.EinsteinFlow c} {M η B : ℝ} {Z : Submodule ℂ RealFrameAmbient}
    {J₀ K Y : Hilbert}

theorem stationWriterCommand_band (hF : x.F = F.fock c.hbar) (hΦ : QG.Scalar.Integration.PilotBounds Φ e S)
    (W : Writer w S P A E θ L C) (β : P.box) (hL : 0 < L) (i : Fin k.s)
    (hM : 0 ≤ M) (hB : ∀ s, |W.h s| ≤ B)
    (hf : ∀ s ∈ Icc (-W.σ) W.σ, StationBandFrame Z N M η
      (returnedGroup w S (P.z β.val) L (2*W.σ) W.T (groupAt k i none) s))
    (J₁ : Split W.lab.H J₀ Y) (R : Split x.H K Y)
    (hR : ∀ X, R.left.pull X = J₁.left.pull (W.lab.split.left.pull X)) :
    StationBandCommand x R Z N M η
      (fun s => J₁.left.pull (stationWriterCommand a F basis hx W β hL i s)) (B*2)
      (B*stationSwitchCost (groupAt k i none) M ⌊C*k.m/k.s⌋₊) := by
  let I := groupAt k i none
  let f := returnedGroup w S (P.z β.val) L (2*W.σ) W.T I
  let U := stationDateReturn a F basis hx W.lab S (P.z β.val) hL (2*W.σ) W.T I
  have ha (s : ℝ) : StationMatrixOn W.lab.split (f (s-2*W.σ))
      (pullOp (U s).identify (W.V i)) := stationWriterOn W i (U s)
  have hc := stationReturnContinuous hΦ β hL (2*W.σ) W.T I (W.V i) U ha
  have hp := W.length.2.2.1
  refine stationOrdinaryCommand_band W.lab L 0 (2*W.σ) P.time hp
    (by linarith only [hp.1]) (by linarith only [W.length.2.2.2]) hB
    (W.V i) (W.cuts i).1 (W.cuts i).2.1 (fun s => (U s).identify) True hc
    f Z hf ha ?_ J₁ R hR
  intro s hs
  have h := hf _ hs
  exact (stationWeylWriter F hF W i (U s) h.2.2.1 hM h.2.1).2

theorem stationReaderCommand_band (hF : x.F = F.fock c.hbar) (hΦ : QG.Scalar.Integration.PilotBounds Φ e S)
    (D : Reader w S A T) (β : P.box) (hL : 0 < L)
    (r : Record) (hr : r ∈ T.records) (i : StationRows.Group k A.layout.rows)
    (hM : 0 ≤ M) (hB : ∀ s, |D.h s| ≤ B)
    (hf : ∀ s ∈ Icc (-D.σ) D.σ, StationBandFrame Z N M η
      (returnedGroup w S (P.z β.val) L (D.date r i) (D.frame r i) (A.layout.group i) s))
    (J₁ : Split D.lab.H J₀ Y) (R : Split x.H K Y)
    (hR : ∀ X, R.left.pull X = J₁.left.pull (D.lab.split.left.pull X)) (mask : Mask) :
    StationBandCommand x R Z N M η
      (fun s => J₁.left.pull (stationReaderCommand a F basis hx D β hL r mask i s)) (B*2)
      (B*stationSwitchCost (A.layout.group i) M ⌊C*k.cols⌋₊) := by
  let I := A.layout.group i
  let f := returnedGroup w S (P.z β.val) L (D.date r i) (D.frame r i) I
  let U := stationDateReturn a F basis hx D.lab S (P.z β.val) hL (D.date r i) (D.frame r i) I
  have ha (s : ℝ) : StationMatrixOn D.lab.split (f (s-D.date r i))
      (pullOp (U s).identify (D.programV mask r i)) := stationReaderOn D r hr i (U s) mask
  have hc := stationReturnContinuous hΦ β hL (D.date r i) (D.frame r i) I
    (D.programV mask r i) U ha
  have ht := (T.limits.1.trans (T.limits.2.2 0 r).1).trans_lt
    ((T.arms 0 r).forward.trans_le (T.limits.2.2 0 r).2.1)
  have hi := (D.place.2.2.2.2 r hr).1 i
  have hcut := (D.setup r hr i).2.2.2
  have hn : ‖D.programV mask r i‖ ≤ 1 := by
    rw [(D.retune mask r i).cutLaw]
    exact (stationPullNorm _ _).trans hcut.2.1
  refine stationOrdinaryCommand_band D.lab L T.finish (D.date r i) P.time D.pulseLaw
    (ht.trans hi.1) hi.2.1 hB (D.programV mask r i)
    (readerRetune_selfAdjoint (D.retune mask r i) hcut.1) hn (fun s => (U s).identify)
    (rowEnabled T D.date D.allow mask r i) hc f Z hf ha ?_ J₁ R hR
  intro s hs
  have h := hf _ hs
  exact (stationWeylReader F hF D r hr i (U s) h.2.2.1 hM h.2.1 mask).2

end QG.Scalar.Measurements.Stations
