import QG.Scalar.Measurements.Survey.Estimation.ApparatusPrice
import QG.Scalar.Measurements.Stations.Writing.StationFreeCharge
import QG.Scalar.Measurements.Stations.Readout.ReceiverCost
import QG.Scalar.Measurements.Stations.Readout.ReaderDrive

/-! Propagate the weighted pilot output energy through the physical masked receiver. -/

noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal Interval

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Canonical QG.Canonical.Stations
open QG.Recognition QG.Witness QG.Spectral
open QG.Scalar.Laboratory.NativeReaderAdmission
open QG.ScalarModel.Stations (Record)
open private initialChannel initialPull from QG.Scalar.Measurements.Survey.Apparatus.NativeReaderTerminal
open private pilotRecordMass_sum from QG.Scalar.Measurements.Stations.Readout.ReceiverVariation

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {S : History → Tangent}
  {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics} {P : Prior e χ b H}
  {N : ℕ} {L C : ℝ} {k : Scale N} {A : Slots P k} {T : PilotPlan w P N L C}
  {C₅ : Encoder} {E : Code k C₅} {β : P.box}

private theorem reader_prefix_mean_le_of_switch (D : Reader w S A T)
    (Q : ReaderAdmission.FreeCharge D) (hQ : Q.total.nonnegative)
    (hL : 0 < L) (M : Mask) (r : ↥T.records) (stock : State x.H)
    {stockAllowance driveAllowance : ℝ}
    (hStock : MeanBound D.stock D.lab.A stockAllowance)
    (variation : (∫⁻ s in Icc (L * T.finish) (L * P.time),
      ENNReal.ofReal ‖deriv (receiveDrive D M r.val) s‖) ≤ ENNReal.ofReal driveAllowance)
    {t : ℝ} (ht : t ∈ Icc (L * T.finish) (L * P.time)) :
    (prefixStock D M r.val stock t).mean Q.total ≤
      stock.mean x.D.energy + (ENNReal.ofReal stockAllowance + ENNReal.ofReal driveAllowance) := by
  obtain ⟨entrance, hEntrance⟩ := channelState (initialChannel D) stock
  have hReduced : Reduced D.init stock entrance :=
    fun B => (hEntrance B).symm.trans (congrArg stock.read (initialPull D B))
  obtain ⟨hField, hStock'⟩ := freshApparatus_marginals D.lab.split D.supply hReduced
  let out := inFrame (D.U M r.val t) entrance
  have hSame : SameState (prefixStock D M r.val stock t) out := by
    intro B
    rw [prefixStock_reduced D M r.val stock t B]
    change stock.read (D.init (pullOp (D.U M r.val t) B)) =
      (inFrame (D.U M r.val t) entrance).read B
    rw [pushed (D.U M r.val t) entrance B, ← hEntrance, initialPull]
  have hMean : (prefixStock D M r.val stock t).mean Q.total = out.mean Q.total := by
    rw [trueMean, trueMean, sameLaw _ hSame]
  have trace := (reader_powerTrace D hL M r).switch
  have hEnergy := apparatus_switch_mean Q.total hQ Q.free (D.evolve M r.val r.property)
    trace (fun s _ => receiverDrive_nonnegative D hL M r.val r.property s) ht entrance
  have hAccrued : ENNReal.ofReal (∫ s in (L * T.finish)..t, ‖deriv (receiveDrive D M r.val) s‖) ≤
      ENNReal.ofReal driveAllowance := by
    rw [← stationSwitchVariation_eq_integral trace ht]
    exact (stationSwitchVariation_le_full _ _ _ _).trans variation
  rw [hMean]
  rw [Q.mean entrance stock D.stock hField hStock', add_assoc] at hEnergy
  exact hEnergy.trans (add_le_add le_rfl (add_le_add hStock.1 hAccrued))

/-- Advance the real terminal pilot weights through the reader. Both
marginals come from the actual complete conditional receiver state. -/
theorem reader_weighted_partial_means_of_switch (D : Reader w S A T)
    (Q : ReaderAdmission.FreeCharge D) (hQ : Q.total.nonnegative)
    (hL : 0 < L) (M : Mask) (pilot : State x.H)
    {incoming stockAllowance driveAllowance : ℝ} (hIncoming : 0 ≤ incoming)
    (hStock : MeanBound D.stock D.lab.A stockAllowance) (hDrive : 0 ≤ driveAllowance)
    (variation : ∀ r ∈ T.records, (∫⁻ s in Icc (L * T.finish) (L * P.time),
      ENNReal.ofReal ‖deriv (receiveDrive D M r) s‖) ≤ ENNReal.ofReal driveAllowance)
    (terminal : (∑ r ∈ T.records, ENNReal.ofReal (T.probability pilot r) *
      (receiverRecordStock T pilot r).mean x.D.energy) ≤ ENNReal.ofReal incoming)
    {t : ℝ} (ht : t ∈ Icc (L * T.finish) (L * P.time)) :
    let σ := fun r => prefixStock D M r (receiverRecordStock T pilot r) t
    ∃ (field : Record → State x.H) (equipment : Record → State D.lab.equipment),
      (∀ r ∈ T.records, Reduced D.lab.split.left.pull (σ r) (field r) ∧
        Reduced D.lab.split.right.pull (σ r) (equipment r)) ∧
      (∑ r ∈ T.records, ENNReal.ofReal (T.probability pilot r) *
          ((field r).mean x.D.energy + (equipment r).mean D.lab.A)) ≤
        ENNReal.ofReal (incoming + stockAllowance + driveAllowance) := by
  let σ := fun r => prefixStock D M r (receiverRecordStock T pilot r) t
  let p := fun r => ENNReal.ofReal (T.probability pilot r)
  let extra := ENNReal.ofReal stockAllowance + ENNReal.ofReal driveAllowance
  have fields (r : Record) : ∃ f : State x.H, Reduced D.lab.split.left.pull (σ r) f := by
    obtain ⟨f, hf⟩ := channelState D.lab.split.left (σ r)
    exact ⟨f, fun B => (hf B).symm⟩
  have stocks (r : Record) : ∃ s : State D.lab.equipment, Reduced D.lab.split.right.pull (σ r) s := by
    obtain ⟨s, hs⟩ := channelState D.lab.split.right (σ r)
    exact ⟨s, fun B => (hs B).symm⟩
  choose field hField using fields
  choose equipment hEquipment using stocks
  refine ⟨field, equipment, fun r _ => ⟨hField r, hEquipment r⟩, ?_⟩
  calc
    _ ≤ ∑ r ∈ T.records, p r * ((receiverRecordStock T pilot r).mean x.D.energy + extra) := by
      refine Finset.sum_le_sum fun r hr => mul_le_mul' le_rfl ?_
      rw [← Q.mean (σ r) (field r) (equipment r) (hField r) (hEquipment r)]
      exact reader_prefix_mean_le_of_switch D Q hQ hL M ⟨r, hr⟩
        (receiverRecordStock T pilot r) hStock (variation r hr) ht
    _ = (∑ r ∈ T.records, p r * (receiverRecordStock T pilot r).mean x.D.energy) + extra := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, p,
        pilotRecordMass_sum (T := T) pilot, one_mul]
    _ ≤ ENNReal.ofReal incoming + extra := add_le_add terminal le_rfl
    _ = _ := by
      rw [ENNReal.ofReal_add (add_nonneg hIncoming hStock.2) hDrive, ENNReal.ofReal_add hIncoming hStock.2,
        add_assoc]

local notation "work" => WriterAdmission.workBudget (c := c) (N := N) (L := L) (C := C) (b := b)

/-- The occupied reader fits its installed price when the occupied pilot
terminal allowance, receiver stock, and reader drive share that budget. -/
theorem receiverCost_of_switch_price (D : Reader w S A T)
    (W : Writer w S P A E β L C) {ι : Type} [Countable ι]
    (basis : HilbertBasis ι ℂ D.lab.equipment.E) {price : ι → ℝ}
    (diagonal : Diagonal D.lab.A basis price) (hL : 0 < L)
    {pilotAllowance stockAllowance driveAllowance : ℝ}
    (hPilotAllowance : 0 ≤ pilotAllowance) (hDrive : 0 ≤ driveAllowance)
    (hStock : MeanBound D.stock D.lab.A stockAllowance)
    (variation : ∀ M : Mask, T.disk ∈ M → ∀ r ∈ T.records,
      (∫⁻ s in Icc (L * T.finish) (L * P.time), ENNReal.ofReal ‖deriv (receiveDrive D M r) s‖) ≤
        ENNReal.ofReal driveAllowance)
    (peak : ∀ M : Mask, T.disk ∈ M → ∀ r ∈ T.records, ∀ t ∈ Icc (L * T.finish) (L * P.time),
      ‖receiveDrive D M r t‖ ≤ work)
    (terminal : ∀ (ρ : State k.Message) (pilot : State x.H), Reduced (atPilot T W) ρ pilot →
      (∑ r ∈ T.records, ENNReal.ofReal (T.probability pilot r) *
          (receiverRecordStock T pilot r).mean x.D.energy) ≤
        ENNReal.ofReal (stateMean W.field x.D.energy + pilotAllowance))
    (reserve : pilotAllowance + stockAllowance + driveAllowance ≤ work) :
    ReceiverCost D W := by
  let Q := readerFreeCharge_of_diagonal D basis diagonal
  have hQ := readerFreeCharge_of_diagonal_nonnegative D basis diagonal
  have hStockBound : stockAllowance ≤ work :=
    (le_add_of_nonneg_right hDrive).trans
      ((add_le_add (le_add_of_nonneg_left hPilotAllowance) (le_refl driveAllowance)).trans reserve)
  have hDriveBound : driveAllowance ≤ work :=
    (le_add_of_nonneg_left (add_nonneg hPilotAllowance hStock.2)).trans reserve
  apply receiverCost_of_variation_peak_partial_means D W hL
  · exact ⟨hStock.1.trans (ENNReal.ofReal_le_ofReal hStockBound), hStock.2.trans hStockBound⟩
  · exact fun M hM r hr => (variation M hM r hr).trans (ENNReal.ofReal_le_ofReal hDriveBound)
  · exact peak
  · intro M hM ρ pilot hPilot t ht
    obtain ⟨field, equipment, hMarginals, hEnergy⟩ := reader_weighted_partial_means_of_switch D Q hQ
      hL M pilot (add_nonneg ENNReal.toReal_nonneg hPilotAllowance) hStock hDrive
      (variation M hM) (terminal ρ pilot hPilot) ht
    refine ⟨field, equipment, hMarginals, hEnergy.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    change stateMean W.field x.D.energy + pilotAllowance + stockAllowance + driveAllowance ≤
      stateMean W.field x.D.energy + work
    simpa only [← add_assoc] using add_le_add (le_refl (stateMean W.field x.D.energy)) reserve

end QG.Scalar.Measurements.Stations
