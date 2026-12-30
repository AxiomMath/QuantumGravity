import QG.Scalar.Measurements.Stations.Pulses.StationAxesBridge
import QG.Scalar.Measurements.Stations.Readout.StationCommonAxes
import QG.Scalar.Measurements.Stations.Writing.StationMemoryBlock
import QG.Scalar.Measurements.Stations.Writing.StationMemoryEntry

/-! Agreement of the aligned raw readouts on the entire retained memory. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open scoped Classical InnerProductSpace
open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Recognition QG.Witness QG.Boson
open QG.Canonical QG.Canonical.Stations QG.Canonical.StationFlags
open QG.ScalarModel.Stations (Record)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 4000000

variable {c : Constants} {x : Realized c} {w : Field x}
    {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
    {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
    {C₅ : Encoder} {L C : ℝ} {A : Slots P k} {E : Code k C₅}
    {T : PilotPlan w P N L C}

local notation "Row" => StationRows.Group k A.layout.rows

namespace StationSharpRows

variable {D : Reader w S A T} {W : ∀ θ, Writer w S P A E θ L C}
    {β : P.box} {Y : Hilbert} (B : StationSharpRows D W β Y)

open QG.ScalarModel.Stations (groupAt)
open QG.Scalar.Records (swapLegs)
open private idealSelected_one from QG.Scalar.Measurements.Stations.Readout.StationRowIdealSelected
open private stockAxes_gram stockAxes_cross from QG.Scalar.Measurements.Stations.Readout.StationSharpOutput

local notation "ReaderColumns" =>
  stationEquipmentColumns A.layout.Ports A.layout.Keys Row (StationReaderSlot T.records)

private theorem number_on_inputs (F : Op Y) (V U : Unitary Y Y)
    (h : ∀ n y, F (V (B.number n y)) = U (B.number n y)) :
    ∀ v ∈ B.inputs, F (V v) = U v := by
  rintro v ⟨_,y,rfl⟩
  let a := stationEquipmentBasis A.layout.Ports A.layout.Keys Row (StationReaderSlot T.records)
    ((0,fun _ => true),B.reader.nominal)
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro b _
  let W := (pairWith (swapLegs B.R) x.o).comp ((pairWith B.U (y b)).comp (pairWith B.X a))
  change F (V (W (stationLetterWord (Key := Key k) B.writer.nominal k.level b))) =
    U (W (stationLetterWord (Key := Key k) B.writer.nominal k.level b))
  simp only [stationLetterWord,map_sum,map_smul]
  exact Finset.sum_congr rfl fun t _ =>
    congrArg (fun z : Y.E => stationLetterWeight k.level b t • z)
      (h (stationLetterNumber k.level t) (y b))

open private stationLeft_mul from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn
open private pulseBattery_pull_adjoint from QG.Scalar.Measurements.Stations.Pulses.StationPulseBattery

/-- The clock at readout acts by one phase on each fixed flag and slot
slice. The phase cancels even for an off-diagonal matrix entry. -/
private theorem terminal_entry (M : Mask) (r : ↥T.records) (s t : ℝ)
    (O : Op B.readLab.equipment) (a b : Y.E)
    (ha : B.terminalProjection M r.val r.property a = a)
    (hb : B.terminalProjection M r.val r.property b = b) :
    let u := Oscillator.waitUnitary c.hbar B.readLab.A (L*(t-s))
    let test := fun E => B.R.right.pull (B.U.left.pull (B.X.right.pull E))
    ⟪a,test (pullOp u O) b⟫_ℂ = ⟪a,test O b⟫_ℂ := by
  intro u test
  let J := B.J₁
  let Z := B.readLab.split
  let W := stationCopyBattery B.readLab L s t
  let F := J.left.pull (unitaryOp W)
  have hF : F = J.left.pull (Z.right.pull (unitaryOp u)) := by
    dsimp only [F,W]
    rw [stationCopyBattery_op]
  let _ : DecidableEq Row := Classical.decEq _
  let key := stationReaderFlagKey A.layout
  let l := stationEnabledRows D M r.val r.property
  let y := stationFlagPattern key l.get l.length
  let q := stationSlotPattern B.reader key
    (fun _ : Row => stationReaderExit T.records M r.val) y
  let phase := cis (-(t-s)*stationEquipmentLevel (ι := A.layout.Ports) B.reader key ((0,y),q))
  have hphase : ‖phase‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have hWait : F * B.terminalProjection M r.val r.property =
      phase • B.terminalProjection M r.val r.property := by
    unfold terminalProjection
    rw [stationLeft_mul]
    exact (congrArg J.left.pull
      (stationFlagSlice_wait (ι := A.layout.Ports) x B.reader key B.scale y q s t)).trans
      (map_smul J.left.pull phase _)
  have hA : F a = phase • a := by
    simpa only [mul_apply_eq_comp,smul_apply,ha] using DFunLike.congr_fun hWait a
  have hB : F b = phase • b := by
    simpa only [mul_apply_eq_comp,smul_apply,hb] using DFunLike.congr_fun hWait b
  have hTest : test (pullOp u O) = sandwich F (test O) := by
    dsimp only [test]
    rw [B.equip₁,B.equip₁,hF,pulseBattery_pull_adjoint,mul_assoc]
    change J.left.pull ((swapLegs Z).left.pull _) =
      (J.left.pull ((swapLegs Z).left.pull (unitaryOp u))).adjoint *
        (J.left.pull ((swapLegs Z).left.pull O) * J.left.pull ((swapLegs Z).left.pull (unitaryOp u)))
    rw [← stationLeft_mul,← stationLeft_mul,← stationLeft_mul,← stationLeft_mul,
      pullAdjoint,pullAdjoint]
  rw [hTest,sandwichEntry,hA,hB,map_smul,inner_smul_left,inner_smul_right,← mul_assoc,
    Complex.conj_mul',hphase]
  norm_num

variable (sh : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = sh.boundary sectors basis)

local notation "Installed" => B.calibrated sh sectors basis hx

/-- On a full-pass record, every retained test has the same matrix
entries for both aligned masks. This includes off-diagonal bare states. -/
def RawAligned (M : Mask) (r : ↥T.records) (V U : Unitary Y Y) : Prop :=
  ∀ s t : ℝ, ∀ X ∈ memoryAlgebra Installed M, ∀ a ∈ B.inputs, ∀ b ∈ B.inputs,
    let u := Oscillator.waitUnitary c.hbar B.readLab.A (L*(t-s))
    let O := B.R.right.pull (B.U.left.pull (B.X.right.pull (pullOp u ((Installed).blockRead X r))))
    ⟪V a,O (V b)⟫_ℂ = ⟪U a,O (U b)⟫_ℂ

theorem raw_aligned (M : Mask) (r : ↥T.records) (h : ¬D.vetoed five r.val)
    {d : ℕ} {u₀ : Matrix (AxisIndex (Fin d)) (AxisIndex k.Ports) ℝ}
    {v₀ : Matrix (AxisIndex (Fin d)) (AxisIndex A.layout.Ports) ℝ}
    (hv : symplecticAdjoint v₀ * v₀ = 1) (V U : Unitary Y Y)
    (hV : B.AlignedAxes M r.val r.property V u₀ v₀)
    (hU : B.AlignedAxes five r.val r.property U u₀ v₀) :
    B.RawAligned sh sectors basis hx M r V U := by
  obtain ⟨H₁,J,T₀,R,hJ,hN,ho,hFlag,hR,hAxes⟩ := hV
  obtain ⟨H₂,J',T₀',R',hJ',hN',ho',hFlag',hR',hAxes'⟩ := hU
  let α := k.Ports ⊕ (Fin d ⊕ A.layout.Ports)
  let fieldPort := fun i : Fin d => (Sum.inr (.inl i) : α)
  let readerPort := fun i : A.layout.Ports => (Sum.inr (.inr i) : α)
  let X := stationStockAxes fieldPort
  let Z₀ := stationStockAxes (fun i : k.Ports => (Sum.inl i : α))
  let Z₁ := stationStockAxes readerPort
  let groups := List.ofFn (fun j : Fin k.s => j)
  let P₀ := stationRowExchangeWord X Z₀ u₀ (fun j => groupAt k j none) groups
  have hX := stockAxes_gram fieldPort (fun _ _ h => Sum.inl.inj (Sum.inr.inj h))
  have hZ := stockAxes_gram readerPort (fun _ _ h => Sum.inr.inj (Sum.inr.inj h))
  have hXZ := stockAxes_cross fieldPort readerPort (by intro i j h; cases Sum.inr.inj h)
  have common := stationCommonAxes D M r.val r.property h X Z₁ v₀ P₀ (hX.trans (idealSelected_one _ _)) (hZ.trans (idealSelected_one _ _)) hXZ hv
  obtain ⟨F,hF,hAdj,hComm⟩ := stationAxesBridge ReaderColumns J J'
    (fun O => (hJ O).trans (hJ' O).symm) T₀ T₀' ho ho' R R' hR hR' V U
    (A.layout.inMask M) (by
      intro i hi
      obtain ⟨j,hj,hj',hij,he⟩ := common i hi
      refine ⟨A.layout.group j,hij,_,hAxes j hj,?_⟩
      rw [he]
      exact hAxes' j hj')
  have hMove := B.number_on_inputs F V U (by
    intro n y
    simpa only [hN,hN'] using hF (Sum.elim n (fun _ => 0)) y)
  have hBack := B.number_on_inputs F.adjoint U V (by
    intro n y
    simpa only [hN,hN'] using hAdj (Sum.elim n (fun _ => 0)) y)
  have hp := B.number_on_inputs _ V V hFlag
  have hq := B.number_on_inputs _ U U hFlag'
  let _ : DecidableEq Row := Classical.decEq _
  let key := stationReaderFlagKey A.layout
  let y := fun Q => let l := stationEnabledRows D Q r.val r.property
    stationFlagPattern key l.get l.length
  let slot := fun Q => stationSlotPattern B.reader key
    (fun _ : Row => stationReaderExit T.records Q r.val) (y Q)
  let u := fun Q => ket (slot Q)
  have hu (Q) : ‖u Q‖ = 1 := (EuclideanSpace.basisFun _ ℂ).norm_eq_one (slot Q)
  intro s t O hO a ha b hb
  have hBlock := stationMemoryBlock Installed M r O hO (u M) (hu M)
  have hEntry := stationMemoryEntry A.layout ReaderColumns M ((Installed).blockRead O r) hBlock
    J F hComm (y M) (y five) (stationTerminalFlags_match D M r.val r.property h)
    (u M) (u five) (hu M) (hu five) (V a) (V b) (U a) (U b) (hBack a ha) (hMove b hb)
  dsimp only at hEntry ⊢
  rw [hJ,hJ,hJ] at hEntry
  rw [B.terminal_entry M r s t _ _ _ (hp a ha) (hp b hb),
    B.terminal_entry five r s t _ _ _ (hq a ha) (hq b hb)]
  dsimp only
  rw [B.equip₁]
  exact hEntry (hp a ha) (hp b hb) (hq a ha) (hq b hb)

end StationSharpRows

end QG.Scalar.Measurements.Stations
