import QG.Scalar.Measurements.Stations.Recovery.StationInnerStock
import QG.Scalar.Measurements.Stations.Readout.StationSharpMask
import QG.Scalar.Measurements.Stations.Readout.StationRawComparison
import QG.Witness.Processing

/-! Raw receiver channels at a fixed record and terminal clock. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open scoped Classical BigOperators ComplexConjugate InnerProductSpace
open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Recognition QG.Witness QG.Boson
open QG.Canonical QG.Canonical.Stations QG.Canonical.StationFlags
open QG.Scalar.Records (ErrorLE_symm op_ext_ket postChannel postChannel_pull swapLegs)
open private localTestBlock_sub from QG.Scalar.Laboratory.Controls.LabTerminalPrivacy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

variable {c : Constants} {x : Realized c} {w : Field x}
    {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
    {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
    {C₅ : Encoder} {L C : ℝ} {A : Slots P k} {E : Code k C₅}
    {T : PilotPlan w P N L C}

/-- One phase on an entire input sphere costs twice the column error,
including arbitrary entanglement with a passive reference. -/
theorem stationPhaseDistance {G Y Z : Hilbert} (post : Channel Y Z) (X V : Iso G Y)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ z, ‖z‖ = 1 → ‖X z - a • V z‖ ≤ δ) :
    ErrorLE (process post X).pull (process post V).pull (2*δ) := by
  obtain ⟨a, ha, hMove⟩ := h
  let phase : Iso G Y :=
    { toLinearMap := a • V.toLinearMap
      norm_map' := fun z => by
        change ‖a • V z‖ = ‖z‖
        rw [norm_smul, ha, V.norm_map, one_mul] }
  have hNorm : ‖X.toContinuousLinearMap - phase.toContinuousLinearMap‖ ≤ δ := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm hδ
    intro z hz
    exact hMove z hz
  refine ⟨process post X, process post phase, fun F => ⟨rfl, ?_⟩, ?_⟩
  · apply operatorDiag
    intro z
    change ⟪z, sandwich V.toContinuousLinearMap (post.pull F) z⟫_ℂ =
      ⟪z, sandwich phase.toContinuousLinearMap (post.pull F) z⟫_ℂ
    rw [sandwichEntry, sandwichEntry]
    change ⟪V z, post.pull F (V z)⟫_ℂ =
      ⟪a • V z, post.pull F (a • V z)⟫_ℂ
    have hUnit : a * conj a = 1 := by
      rw [Complex.mul_conj, ← Complex.sq_norm, ha, one_pow, Complex.ofReal_one]
    simp only [map_smul, inner_smul_right, inner_smul_left]
    rw [← mul_assoc, hUnit, one_mul]
  · exact (processedDistance post X phase Set.univ).trans
      (mul_le_mul_of_nonneg_left hNorm zero_le_two)

namespace StationSharpRows

variable {D : Reader w S A T} {W : ∀ θ, Writer w S P A E θ L C}
    {β : P.box} {Y : Hilbert} (B : StationSharpRows D W β Y)

variable (sh : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = sh.boundary sectors basis)

local notation "Installed" => B.calibrated sh sectors basis hx

/-- The raw fixed-record read preserves the masked comparison under
phase-aligned perturbations of both transfer unitaries. -/
theorem rawRecord (r : ↥T.records) (y : B.idle.E) (hy : ‖y‖ = 1) (s t : ℝ) :
    ∃ Φ : Unitary Y Y → Channel k.Message (Installed).output,
    (∀ V X a b,
      let u := Oscillator.waitUnitary c.hbar B.readLab.A (L*(t-s))
      let O := B.R.right.pull (B.U.left.pull (B.X.right.pull (pullOp u ((Installed).blockRead X r))))
      let f := fun z => B.R.pair x.o (B.encoded z y)
      ⟪a,(Φ V).pull X b⟫_ℂ = ⟪V (f a),O (V (f b))⟫_ℂ) ∧
    ∀ (M : Mask) (V U X Z : Unitary Y Y) (δ : ℝ), 0 ≤ δ →
      B.RawAligned sh sectors basis hx M r V U →
      (∃ a : ℂ, ‖a‖ = 1 ∧ ∀ v ∈ B.inputs, ‖X v - a • V v‖ ≤ δ) →
      (∃ a : ℂ, ‖a‖ = 1 ∧ ∀ v ∈ B.inputs, ‖Z v - a • U v‖ ≤ δ) →
      restrictedError (Φ X).pull (Φ Z).pull (memoryAlgebra Installed M) (4*δ) := by
  let u := Oscillator.waitUnitary c.hbar B.readLab.A (L*(t-s))
  let O (X : Op (Installed).output) :=
    B.R.right.pull (B.U.left.pull (B.X.right.pull (pullOp u ((Installed).blockRead X r))))
  let f (z : k.Message.E) := B.R.pair x.o (B.encoded z y)
  let outerCode : Iso k.Message (StationRows.Logical k) := tensorRegisterIso E.outer
  let bare := (pairWith (swapLegs B.R) x.o).comp
    ((B.innerInput y).comp outerCode.toContinuousLinearMap)
  have hBare (z : k.Message.E) : bare z = f z := by
    change B.R.pair x.o (B.innerInput y (outerCode z)) = B.R.pair x.o (B.encoded z y)
    rw [B.innerInput_outer]
  let reader := stationEquipmentBasis A.layout.Ports A.layout.Keys
    (StationRows.Group k A.layout.rows) (StationReaderSlot T.records)
    ((0,fun _ => true),B.reader.nominal)
  have hReader : ‖reader‖ = 1 :=
    (stationEquipmentBasis A.layout.Ports A.layout.Keys (StationRows.Group k A.layout.rows)
      (StationReaderSlot T.records)).orthonormal.norm_eq_one _
  let start : Iso k.Message Y :=
    { toLinearMap := bare.toLinearMap
      norm_map' := fun z => by
        change ‖B.R.pair x.o (B.U.pair (B.X.pair (B.innerStock (outerCode z)) reader) y)‖ = ‖z‖
        rw [pairNorm, pairNorm, pairNorm, Cutoffs.vacuumNorm x.D, B.innerStock.norm_map,
          outerCode.norm_map, hReader, hy, mul_one, mul_one, one_mul] }
  have hInput (z : k.Message.E) (hz : ‖z‖ = 1) : f z ∈ B.inputs := by
    rw [← hBare]
    exact (B.innerInput_unit y hy (outerCode z) ((outerCode.norm_map z).trans hz)).2
  let post : Channel Y (Installed).output :=
    postChannel B.R.right (postChannel B.U.left (postChannel B.X.right
      (postChannel (Witness.rotation u) (inclusionChannel (readerRecordInsert (Installed).record r)))))
  have hBlock (X : Op (Installed).output) :
      (inclusionChannel (readerRecordInsert (Installed).record r)).pull X = (Installed).blockRead X r := by
    rw [station_inclusion_pull]
    apply operatorDiag
    intro z
    change ⟪z, sandwich (readerRecordInsert (Installed).record r).toContinuousLinearMap X z⟫_ℂ =
      ⟪z, (Installed).blockRead X r z⟫_ℂ
    exact (sandwichEntry _ _ _ _).trans (((Installed).blockSpec X r z z).symm)
  have hPost (X : Op (Installed).output) : post.pull X = O X := by
    simp only [post, postChannel_pull, rotationPull, O]
    exact congrArg (fun F : Op B.readLab.equipment =>
      B.R.right.pull (B.U.left.pull (B.X.right.pull (pullOp u F)))) (hBlock X)
  let column (V : Unitary Y Y) : Iso k.Message Y := V.toLinearIsometry.comp start
  let Φ (V : Unitary Y Y) := process post (column V)
  have hEntry (V : Unitary Y Y) (X : Op (Installed).output) (a b : k.Message.E) :
      ⟪a,(Φ V).pull X b⟫_ℂ = ⟪V (f a),O X (V (f b))⟫_ℂ := by
    change ⟪a, sandwich (column V).toContinuousLinearMap (post.pull X) b⟫_ℂ = _
    rw [sandwichEntry, hPost]
    change ⟪V (bare a), O X (V (bare b))⟫_ℂ = _
    rw [hBare, hBare]
  have hNear (X V : Unitary Y Y) (δ : ℝ) (hδ : 0 ≤ δ)
      (h : ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ v ∈ B.inputs, ‖X v - a • V v‖ ≤ δ) :
      ErrorLE (Φ X).pull (Φ V).pull (2*δ) := by
    obtain ⟨a,ha,hMove⟩ := h
    refine stationPhaseDistance post (column X) (column V) hδ ⟨a,ha,fun z hz => ?_⟩
    change ‖X (bare z) - a • V (bare z)‖ ≤ δ
    rw [hBare]
    exact hMove (f z) (hInput z hz)
  refine ⟨Φ, hEntry, ?_⟩
  intro M V U X Z δ hδ hAligned hX hZ
  have hSame (F : Op (Installed).output) (hF : F ∈ memoryAlgebra Installed M) :
      (Φ V).pull F = (Φ U).pull F := by
    apply op_ext_ket (ι := k.Data)
    intro i j
    rw [hEntry V, hEntry U]
    have hi : ‖ket i‖ = 1 := (EuclideanSpace.basisFun k.Data ℂ).norm_eq_one i
    have hj : ‖ket j‖ = 1 := (EuclideanSpace.basisFun k.Data ℂ).norm_eq_one j
    unfold RawAligned at hAligned
    exact hAligned s t F hF (f (ket i)) (hInput _ hi) (f (ket j)) (hInput _ hj)
  have hZero : restrictedError (Φ V).pull (Φ U).pull (memoryAlgebra Installed M) 0 := by
    refine ⟨⟨Φ V, fun _ => rfl⟩, ⟨Φ U, fun _ => rfl⟩, fun n ρ F hF _ => ?_⟩
    have hz (i j : Fin n) : block ρ i j (0 : Op k.Message) = 0 := by
      simpa only [sub_self] using localTestBlock_sub ρ i j (0 : Op k.Message) 0
    simp only [hSame _ (hF _ _), sub_self, hz, Finset.sum_const_zero, norm_zero, le_refl]
  have hTotal := station_restrictedError_triangle
    (station_restrictedError_triangle (station_restrictedError_of_errorLE (hNear X V δ hδ hX)) hZero)
    (station_restrictedError_of_errorLE (ErrorLE_symm (hNear Z U δ hδ hZ)))
  convert hTotal using 1
  ring

end StationSharpRows

end QG.Scalar.Measurements.Stations
