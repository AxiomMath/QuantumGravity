import QG.Scalar.Measurements.Stations.Readout.StationSharpMean
import QG.Scalar.Measurements.Stations.Writing.StationWriter
import QG.Scalar.Measurements.Stations.Readout.StationReturn
import QG.Scalar.Measurements.Stations.Readout.StationHeldMix

/-! The two calibration readings are numbers on the returned axes.
Compute them before the physical flag levels are chosen. -/

noncomputable section

open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Boson QG.Canonical.StationFlags

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {c : Constants} {x : Realized c} {w : Field x}
    {N : ℕ} {k : Scale N} {C₅ : Encoder} {L : ℝ}
    {ref : Apparatus x} {I : Finset k.Ports} {G : ℝ → AxisIndex ↥I → Amp}

def stationBeforeMean (Q : Central (w := w) ref G) : ℝ :=
  ∑ i, ∑ j, Q.coefficient i j * (2 * (pairAmp (Q.ambient i) (Q.ambient j)).re)

def stationAfterMean (Q : Central (w := w) ref G) : ℝ :=
  ∑ i, ∑ j, Q.coefficient i j * stationSharpCovariance k (G 0) (Q.ambient i) (Q.ambient j)

/-- Realize the numerical calibration on any battery levels, with the
same two real coordinate matrices and the same ambient axes. -/
def stationInstallCentral {ι : Type} [Fintype ι] {F : ℝ → AxisIndex ι → Amp}
    (Q : Central (w := w) ref F) (lab : Apparatus x) : Central (w := w) lab F :=
  stationCentral w lab F Q.ambient Q.symplectic Q.position Q.velocity Q.central Q.derivative

variable {Slot : Type} [Fintype Slot] (charge : StationBatteryData (Fin k.s) Slot)
    (E : Code k C₅) (hL : 0 < L)

local notation "Lab" => stationBatteryApparatus (ι := k.Ports) x charge (stationWriterFlagKey k) hL
local notation "Ports" => stationBatteryColumns (ι := k.Ports) x charge (stationWriterFlagKey k) hL

/-- Every unit message sees the same two calibrated means, including
the actual sharp swap and the flag flip. -/
theorem stationWriter_means (a : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = a.boundary sectors basis)
    (T : OscFrame w k.Ports) (key : Key k) {F : Unitary (Lab).H (Lab).H}
    (hF : Sharp Lab T Ports I key F)
    (hG : Shift (fun i => G 0 (i,false)) (fun i => G 0 (i,true)))
    (D : Return Lab T I G) (Q : Central (w := w) ref G)
    (u : k.Message.E) (hu : ‖u‖ = 1) :
    let v := (Lab).split.pair x.o (stationEncodedIsometry charge E u)
    let B := stationInstallCentral Q Lab
    B.mean v (stationBeforeMean Q) ∧
      B.mean (pullOp D.identify (unitaryOp F) v) (stationAfterMean Q) := by
  have hs : x.F = sectors.fock c.hbar := by
    unfold Realized.F
    rw [hx]
    rfl
  intro v B
  refine ⟨stationVacuumMean w sectors hs B (stationEncodedIsometry charge E) u hu,?_⟩
  let M := Classical.choice (stationEncodedStock_letterMoments charge E x hL)
  exact stationReturnedWriterMean w sectors hs D hF hG B M u hu
    (β := k.Codewords × StationLetterIndex k.Ports)
    (fun b => stationLetterNumber k.level b.2) (fun _ _ => true)
    (fun _ => stationLetterSlotKet charge.nominal)
    (fun b => ⟪ket b.1,E.encode u⟫_ℂ * (stationLetterWeight k.level b.1 b.2 : ℂ))
    (stationWriter_finiteColumns charge E hL u)

end QG.Scalar.Measurements.Stations
