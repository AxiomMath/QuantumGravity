import QG.Scalar.Measurements.Survey.Estimation.ApparatusPrice
import QG.Scalar.Measurements.Stations.Writing.StationFreeCharge
import QG.Scalar.Measurements.Stations.Writing.WriterDrive

/-! The writer price and the smaller energy increment entering the pilot. -/

noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal Interval

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Canonical QG.Canonical.Stations
open QG.Recognition QG.Witness QG.Spectral
open QG.Scalar.Laboratory.NativeWriterAdmission
open private prefix_read_abs_le_norm from QG.Scalar.Measurements.Survey.Apparatus.NativeWriterWork

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {S : History → Tangent}
  {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics} {P : Prior e χ b H}
  {N : ℕ} {L C : ℝ} {k : Scale N} {A : Slots P k}
  {C₅ : Encoder} {E : Code k C₅} {β : P.box}

local notation "work" => WriterAdmission.workBudget (c := c) (N := N) (L := L) (C := C) (b := b)

/-- The writer's equipment mean plus its full drive variation is a valid
terminal increment above the original blank. The canonical writer price
also holds with the full installed budget. -/
theorem writer_price_and_terminal_of_switch (W : Writer w S P A E β L C)
    {ι : Type} [Countable ι] (basis : HilbertBasis ι ℂ W.lab.equipment.E) {price : ι → ℝ}
    (diagonal : Diagonal W.lab.A basis price) (hL : 0 < L)
    (blankFinite : W.field.mean x.D.energy ≠ ⊤)
    (blankBounds : L / C ≤ stateMean W.field x.D.energy ∧ stateMean W.field x.D.energy ≤ C * L)
    {equipmentAllowance driveAllowance : ℝ}
    (incoming : ∀ ρ : State k.Message, MeanBound (equipmentFor W ρ) W.lab.A equipmentAllowance)
    (variation : (∫ s in (0 : ℝ)..(3 * L * W.σ), ‖deriv W.F s‖) ≤ driveAllowance)
    (peak : ∀ t ∈ Icc 0 (3 * L * W.σ), ‖W.F t‖ ≤ work)
    (reserve : equipmentAllowance + driveAllowance ≤ work) :
    W.price ∧ ∀ ρ : State k.Message, ∃ σ : State W.lab.H, Reduced W.written ρ σ ∧
      TotalPrice W.lab σ (stateMean W.field x.D.energy + (equipmentAllowance + driveAllowance)) := by
  let finish := 3 * L * W.σ
  let base := stateMean W.field x.D.energy
  let Q := writerFreeCharge_of_diagonal W basis diagonal
  have hQ := writerFreeCharge_of_diagonal_nonnegative W basis diagonal
  have hBase : 0 ≤ base := ENNReal.toReal_nonneg
  have hTrace := writer_powerTrace W hL
  have hStop : finish ∈ Icc 0 finish := ⟨hTrace.switch.ordered, le_rfl⟩
  have hDriveAllowance : 0 ≤ driveAllowance :=
    (intervalIntegral.integral_nonneg hStop.1 (fun _ _ => norm_nonneg _)).trans variation
  have hFull : (∫⁻ s in Icc 0 finish, ENNReal.ofReal ‖deriv W.F s‖) ≤ ENNReal.ofReal driveAllowance := by
    simpa only [switchVariation, finish, min_self] using
      (stationSwitchVariation_eq_integral hTrace.switch hStop).trans_le (ENNReal.ofReal_le_ofReal variation)
  have hPartial (t : ℝ) : switchVariation W.F 0 finish t ≤ ENNReal.ofReal driveAllowance :=
    (stationSwitchVariation_le_full W.F 0 finish t).trans hFull
  have energy (t : ℝ) (ht : t ∈ Icc 0 finish) (ρ : State k.Message) :
      ∃ σ : State W.lab.H, Reduced (W.powerPrefix t) ρ σ ∧
        TotalPrice W.lab σ (base + (equipmentAllowance + driveAllowance)) := by
    let equipment := equipmentFor W ρ
    let prep := partialExpectation W.lab.split equipment
    obtain ⟨entrance, hEntrance⟩ := channelState prep W.field
    have hReduced : Reduced prep.pull W.field entrance := fun B => (hEntrance B).symm
    obtain ⟨hField, hEquipment⟩ :=
      freshApparatus_marginals W.lab.split (blankFresh W.lab.split equipment) hReduced
    let out := inFrame (W.U t) entrance
    have hOut : Reduced (W.powerPrefix t) ρ out := by
      intro B
      change (inFrame (W.U t) entrance).read B = ρ.read (W.start (pullOp (W.U t) B))
      rw [pushed (W.U t) entrance B, ← hEntrance]
      exact initial_read W (equipmentFor_reduced W ρ) _
    have hInput : entrance.mean Q.total ≤ ENNReal.ofReal (base + equipmentAllowance) := by
      rw [Q.mean entrance W.field equipment hField hEquipment, ENNReal.ofReal_add hBase (incoming ρ).2]
      exact add_le_add (ENNReal.ofReal_toReal blankFinite).symm.le (incoming ρ).1
    have hEnergy := apparatus_switch_mean Q.total hQ Q.free W.actual hTrace.switch
      (fun s _ => writerDrive_nonnegative W hL s) ht entrance
    have hAccrued : ENNReal.ofReal (∫ s in (0 : ℝ)..t, ‖deriv W.F s‖) ≤ ENNReal.ofReal driveAllowance := by
      rw [← stationSwitchVariation_eq_integral hTrace.switch ht]
      exact hPartial t
    obtain ⟨field, hOutField⟩ := channelState W.lab.split.left out
    obtain ⟨stock, hOutEquipment⟩ := channelState W.lab.split.right out
    have hOutField' : Reduced W.lab.split.left.pull out field := fun B => (hOutField B).symm
    have hOutEquipment' : Reduced W.lab.split.right.pull out stock := fun B => (hOutEquipment B).symm
    refine ⟨out, hOut, field, stock, hOutField', hOutEquipment', ?_,
      add_nonneg hBase (add_nonneg (incoming ρ).2 hDriveAllowance)⟩
    rw [← Q.mean out field stock hOutField' hOutEquipment', ← add_assoc,
      ENNReal.ofReal_add (add_nonneg hBase (incoming ρ).2) hDriveAllowance]
    exact hEnergy.trans (add_le_add hInput hAccrued)
  refine ⟨⟨blankBounds.1, blankBounds.2, ?_, hTrace, ?_⟩, fun ρ => energy finish hStop ρ⟩
  · intro ρ
    exact ⟨equipmentFor W ρ, equipmentFor_reduced W ρ,
      ⟨(incoming ρ).1.trans (ENNReal.ofReal_le_ofReal
          ((le_add_of_nonneg_right hDriveAllowance).trans reserve)),
        (incoming ρ).2.trans ((le_add_of_nonneg_right hDriveAllowance).trans reserve)⟩⟩
  · intro t ht ρ
    have hDriveBudget := (le_add_of_nonneg_left (incoming ρ).2).trans reserve
    have hBill := billedWork_le_variation W.F W.powerPrefix ρ (prefix_read_abs_le_norm W ρ) 0 finish t
    obtain ⟨out, hOut, field, equipment, hField, hEquipment, hEnergy, hNonneg⟩ := energy t ht ρ
    exact ⟨(hBill.trans (hPartial t)).trans (ENNReal.ofReal_le_ofReal hDriveBudget), out, hOut,
      ⟨field, equipment, hField, hEquipment,
        hEnergy.trans (ENNReal.ofReal_le_ofReal (add_le_add (le_refl base) reserve)),
        hNonneg.trans (add_le_add (le_refl base) reserve)⟩,
      (Complex.abs_re_le_norm _).trans ((readBound _ _).trans (peak t ht))⟩

end QG.Scalar.Measurements.Stations
