import QG.Scalar.Measurements.Stations.Writing.StationWriterCentralCut
import QG.Scalar.Measurements.Stations.Writing.StationAppliedWriterApart
import QG.Scalar.Measurements.Stations.Writing.StationAppliedProduct
import QG.Scalar.Measurements.Stations.Recovery.StationBandProduct

/-! Weyl cost and locality of the physical cuts on the common writer. -/

noncomputable section

open MeasureTheory Filter Set
open scoped Classical InnerProductSpace Interval

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Recognition QG.Witness QG.Boson
open QG.Canonical QG.Canonical.Stations QG.Canonical.StationFlags
open QG.ScalarModel.Stations (Record groupAt)
open QG.Scalar.Evaporation.TerminalPhaseGraph (originalSectors)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000

variable {c : Constants} {x : Realized c} {w : Field x}
    {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
    {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
    {C₅ : Encoder} {L C : ℝ} {A : Slots P k} {E : Code k C₅}
    {T : PilotPlan w P N L C}

namespace StationSharpRows

variable {D : Reader w S A T} {W : ∀ θ, Writer w S P A E θ L C}
    {β : P.box} {Y : Hilbert} (B : StationSharpRows D W β Y)

/-- Every bare input, including one entangled with the idle, has an exact
vacuum in the field factor. -/
theorem input_vacuum {v : Y.E} (hv : v ∈ B.inputs) :
    ∃ z : B.rest.E, ‖z‖ ≤ 1 ∧ v = B.R.pair x.o z := by
  obtain ⟨hn,f,hv⟩ := hv
  let e := stationEquipmentBasis A.layout.Ports A.layout.Keys (StationRows.Group k A.layout.rows)
    (StationReaderSlot T.records) ((0,fun _ => true),B.reader.nominal)
  let z (u : k.Codewords) := B.U.pair (B.X.pair
    (stationLetterWord (Key := Key k) B.writer.nominal k.level u) e) (f u)
  have he : v = B.R.pair x.o (∑ u, z u) := by
    change v = pairWith (Records.swapLegs B.R) x.o (∑ u, z u)
    rw [map_sum,hv]
    exact Finset.sum_congr (by ext; simp) (fun _ _ => rfl)
  refine ⟨_,?_,he⟩
  rwa [he,pairNorm,Cutoffs.vacuumNorm x.D,one_mul] at hn

def writerCost (M : ℝ) (i : Fin k.s) : ℝ :=
  stationSwitchCost (groupAt k i none) M ⌊C*k.m/k.s⌋₊

variable (sh : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = sh.boundary sectors basis)

def writeReturn (i : Fin k.s) :=
  stationDateReturn sh sectors basis hx B.writeLab S (P.z β.val) B.scale
    (2*(W β).σ) (W β).T (groupAt k i none)

def writeDrive (i : Fin k.s) (s : ℝ) : Op Y :=
  B.J₀.left.pull (stationOrdinaryCommand B.writeLab L 0 (2*(W β).σ) (W β).h
    (B.writeExchange i).cut (fun t => (B.writeReturn sh sectors basis hx i t).identify) True s)

def movingCut (i : Fin k.s) (s : ℝ) : Op Y :=
  let t := 2*(W β).σ+s
  stationWaitedCut B.J₀ (B.writeReturn sh sectors basis hx i t) (B.writeExchange i).cut L 0 t

def charge (i : Fin k.s) : Op Y :=
  B.J₀.left.pull (stationLevelIndicator (ι := k.Ports) x B.writer (stationWriterFlagKey k)
    B.scale i (true,()))

def drop (i : Fin k.s) : ℝ :=
  B.writer.level i true (B.writer.nominal i) - B.writer.level i false (B.writer.nominal i)

private theorem cut_local (i : Fin k.s)
    {g : ℝ → AxisIndex ↥(groupAt k i none) → Amp}
    (U : Return B.writeLab (W β).T (groupAt k i none) g) :
    StationMatrixOn B.writeLab.split (g 0) (pullOp U.identify (B.writeExchange i).cut) := by
  let e := stationEquipmentBasis k.Ports (Key k) (Fin k.s) Unit ((0,fun _ => true),B.writer.nominal)
  have he : ‖e‖ = 1 := (stationEquipmentBasis _ _ _ _).orthonormal.1 _
  exact stationCopySharp U (B.writeExchange i).sharpSpec e he _
    (B.writeExchange i).cut (B.writeExchange i).cutSpec

private theorem cut_cost (hF : x.F = sectors.fock c.hbar) (i : Fin k.s)
    {g : ℝ → AxisIndex ↥(groupAt k i none) → Amp}
    (U : Return B.writeLab (W β).T (groupAt k i none) g)
    {V : Submodule ℂ RealFrameAmbient} {M η : ℝ} (hM : 0 ≤ M)
    (hg : StationBandFrame V N M η (g 0)) :
    StationWeylCost (originalSectors x) B.writeLab.split (pullOp U.identify (B.writeExchange i).cut)
      (writerCost (k := k) (C := C) M i) := by
  let e := stationEquipmentBasis k.Ports (Key k) (Fin k.s) Unit ((0,fun _ => true),B.writer.nominal)
  have he : ‖e‖ = 1 := (stationEquipmentBasis _ _ _ _).orthonormal.1 _
  exact stationWeylExchange sectors hF U (B.writeExchange i).sharpSpec e he hg.2.2.1 hM hg.2.1 _
    (B.writeExchange i).cutSelf (B.writeExchange i).cutSpec

/-- The offset-free insertion has cost independent of the length of
the pulse. This applies also to the independently chosen central return. -/
theorem waitedCut_band (hF : x.F = sectors.fock c.hbar) (i : Fin k.s)
    {g : ℝ → AxisIndex ↥(groupAt k i none) → Amp}
    (U : Return B.writeLab (W β).T (groupAt k i none) g) (s : ℝ)
    {V : Submodule ℂ RealFrameAmbient} {M η : ℝ} (hM : 0 ≤ M)
    (hg : StationBandFrame V N M η (g 0)) :
    let A := stationWaitedCut B.J₀ U (B.writeExchange i).cut L 0 s
    ‖A‖ ≤ 1 ∧ StationMatrixOn B.R (g 0) A ∧
      StationWeylCost (originalSectors x) B.R A (writerCost (k := k) (C := C) M i) := by
  intro A
  let R := B.writeLab.split
  let T := stationCopyBattery B.writeLab L 0 s
  have he : unitaryOp T = R.right.pull (unitaryOp (Oscillator.waitUnitary c.hbar B.writeLab.A
      (L*(s-0)))) := stationCopyBattery_op B.writeLab L 0 s
  have hi : unitaryOp T.symm = R.right.pull
      (unitaryOp (Oscillator.waitUnitary c.hbar B.writeLab.A (L*(s-0))).symm) := by
    have adj (H : Hilbert) (V : Unitary H H) : (unitaryOp V).adjoint = unitaryOp V.symm :=
      V.adjoint_eq_symm
    rw [← adj,he,← pullAdjoint R.right.toOperation,adj]
  have hCost : StationWeylCost (originalSectors x) R (unitaryOp T) 0 := by
    rw [he]
    exact StationWeylCost.equipment _ _ _
  refine ⟨(pullNorm B.J₀.left.toOperation _).trans ((stationPullNorm _ _).trans
    ((stationPullNorm _ _).trans (B.writeExchange i).cutBound)),?_,?_⟩
  · apply StationMatrixOn.idle _ B.J₀ B.R B.field₀
    intro Q hQ h
    change Commute Q (unitaryOp T.symm * _ * unitaryOp T)
    rw [hi,he]
    exact ((hQ _).mul_right (B.cut_local i U Q hQ h)).mul_right (hQ _)
  · have hc := B.cut_cost sectors hF i U hM hg
    apply StationWeylCost.idle _ B.J₀ B.R B.field₀
    apply ((hCost.symm.mul hc).mul hCost).mono
    rw [zero_mul,zero_add,mul_zero,add_zero]
    exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) hc.1) (stationUnitaryNorm _)).trans
      (mul_le_of_le_one_left hc.1 (stationUnitaryNorm _))

theorem writeDrive_band {Φ : Geometry.EinsteinFlow c} (hΦ : QG.Scalar.Integration.PilotBounds Φ e S)
    {V : Submodule ℂ RealFrameAmbient} {M η H : ℝ} (i : Fin k.s) (hM : 0 ≤ M)
    (hp : StationPulseBounds (W β).h (W β).σ H)
    (hf : ∀ s ∈ Icc (-(W β).σ) (W β).σ, StationBandFrame V N M η
      (returnedGroup w S (P.z β.val) L (2*(W β).σ) (W β).T (groupAt k i none) s)) :
    let a := H/(W β).σ
    StationBandCommand x B.R V N M η (B.writeDrive sh sectors basis hx i)
      (a*2) (a*writerCost (k := k) (C := C) M i) := by
  let g := returnedGroup w S (P.z β.val) L (2*(W β).σ) (W β).T (groupAt k i none)
  let v := B.writeReturn sh sectors basis hx i
  have hF : x.F = sectors.fock c.hbar := by unfold Realized.F; rw [hx]; rfl
  have h := (W β).length.2.2.1
  have hc := stationReturnContinuous hΦ β B.scale (2*(W β).σ) (W β).T (groupAt k i none)
    (B.writeExchange i).cut v (fun s => B.cut_local i (v s))
  refine stationOrdinaryCommand_band B.writeLab L 0 (2*(W β).σ) P.time h
    (by linarith only [h.1]) (by linarith only [(W β).length.2.2.2]) hp.1
    (B.writeExchange i).cut (B.writeExchange i).cutSelf (B.writeExchange i).cutBound
    (fun s => (v s).identify) True hc g V hf (fun s => B.cut_local i (v s))
    (fun s hs => B.cut_cost sectors hF i (v s) hM (hf _ hs)) B.J₀ B.R B.field₀

end StationSharpRows

end QG.Scalar.Measurements.Stations
