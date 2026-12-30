import QG.Scalar.Measurements.Stations.Recovery.StationTerminalFlight
import QG.Scalar.Measurements.Stations.Readout.StationFoldComparison

/-! The calibrated reader stock and the occupied columns on the common field. -/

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

variable {c : Constants} {x : Realized c} {w : Field x}
    {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
    {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
    {C₅ : Encoder} {L C : ℝ} {A : Slots P k} {E : Code k C₅}
    {T : PilotPlan w P N L C}

open scoped ComplexConjugate
open private stationSpectator stationSpectator_apply from QG.Scalar.Measurements.Stations.Writing.StationBatteryBank

/-- Remove the pilot phase once per record on the entire message input.
It cancels from the entry against any operator on the terminal output. -/
theorem stationTerminalColumns {G Y K : Hilbert} {ι : Type} [Fintype ι]
    (enter : Between G Y) (Φ : Pull G K) (test : ι → Op K → Op Y)
    (A J : ι → Op Y)
    (hEntry : ∀ X a b, ⟪a,Φ X b⟫_ℂ = ∑ r, ⟪A r (enter a),test r X (A r (enter b))⟫_ℂ)
    {η : ℝ} (hPhase : ∀ r, ∃ φ : ℂ, ‖φ‖ = 1 ∧
      ∀ a, ‖a‖ = 1 → ‖A r (enter a) - φ • J r (enter a)‖ ≤ η) :
    ∃ Z : ι → Between G Y,
      (∀ X a b, ⟪a,Φ X b⟫_ℂ = ∑ r, ⟪Z r a,test r X (Z r b)⟫_ℂ) ∧
      ∀ r a, ‖a‖ = 1 → ‖Z r a - J r (enter a)‖ ≤ η := by
  choose φ hφ h using hPhase
  let Z (r : ι) := conj (φ r) • (A r).comp enter
  have hOne (r : ι) : conj (φ r) * φ r = 1 := by
    rw [mul_comm, Complex.mul_conj, ← Complex.sq_norm, hφ, one_pow, Complex.ofReal_one]
  refine ⟨Z,?_,?_⟩
  · intro X a b
    rw [hEntry]
    apply Finset.sum_congr rfl
    intro r _
    change _ = ⟪conj (φ r) • A r (enter a),test r X (conj (φ r) • A r (enter b))⟫_ℂ
    rw [map_smul, inner_smul_right, inner_smul_left, starRingEnd_self_apply, ← mul_assoc,
      hOne, one_mul]
  · intro r a ha
    have hZ : Z r a - J r (enter a) =
        conj (φ r) • (A r (enter a) - φ r • J r (enter a)) := by
      rw [smul_sub, smul_smul, hOne, one_smul]
      rfl
    rw [hZ, norm_smul, RCLike.norm_conj, hφ, one_mul]
    exact h r a ha

namespace StationSharpRows

variable {D : Reader w S A T} {W : ∀ θ, Writer w S P A E θ L C}
    {β : P.box} {Y : Hilbert} (B : StationSharpRows D W β Y)
    (sh : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = sh.boundary sectors basis)

local notation "Installed" => B.calibrated sh sectors basis hx
local notation "Row" => StationRows.Group k A.layout.rows
local notation "Vacuum" => stationEquipmentBasis A.layout.Ports A.layout.Keys Row
  (StationReaderSlot T.records) ((0,fun _ => true),B.reader.nominal)

/-- The installed power stock is pure in the all-true, nominal number column. -/
theorem terminalStock (X : Op B.readLab.equipment) :
    (Installed).stock.read X = ev Vacuum X := by
  let R := stationBatteryIncoming (ι := A.layout.Ports) x B.reader (stationReaderFlagKey A.layout) B.scale
  have h : R.column 0 (1 : ℂ) = Vacuum := by
    change (stationEquipmentColumns A.layout.Ports A.layout.Keys Row (StationReaderSlot T.records)).V
      (0,fun _ => true) (stationSpectator B.reader.nominal (1 : ℂ)) = _
    rw [stationSpectator_apply, one_smul, stationEquipmentColumns_ket]
  rw [← h]
  exact stationReady_read (A := A.layout) R 1 norm_one X

/-- The common input map retains the full message and both nominal stocks. -/
def terminalInput (y : B.idle.E) : Between k.Message Y :=
  (pairWith (swapLegs B.R) x.o).comp
    ((pairWith B.U y).comp ((pairWith B.X Vacuum).comp
      (stationEncodedIsometry B.writer E).toContinuousLinearMap))

theorem terminalInput_apply (y : B.idle.E) (u : k.Message.E) :
    B.terminalInput y u = B.R.pair x.o (B.encoded u y) := rfl

end StationSharpRows

end QG.Scalar.Measurements.Stations
