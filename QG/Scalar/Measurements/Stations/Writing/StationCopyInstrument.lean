import QG.Scalar.Measurements.Stations.Writing.StationCopyConditional
import QG.Scalar.Measurements.Stations.Writing.StationCopyRecords
import QG.Scalar.Measurements.Stations.Writing.StationCopyWork

/-! Whole-record unhalved comparison for the ordinary experiment. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Recognition QG.Witness
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open Canonical.Stations
open ScalarModel.Stations (Record prefixRecord)
open QG.Scalar.Evaporation.TerminalPhaseGraph (originalSectors)

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
    {H : Harmonics} {b : ℝ} {χ : Test} {Q : Prior e χ b H} {N : ℕ} {L C : ℝ}
    {K Y : Hilbert} {α : Type}
    {Z : α ⊕ Fin 6 → Submodule ℂ RealFrameAmbient} [∀ i, CompleteSpace (Z i)]

/-- All record-dependent equipment tests are allowed simultaneously.
Each branch estimate is on the initial, possibly entangled, column. -/
theorem StationCopies.instrument (P : StationCopies x Z) (R : Split x.H K Y)
    (T : PilotPlan w Q N L C) (U : ∀ i r, Fin (T.arms i r).P → Unitary x.H x.H)
    (he : ∀ i r, T.authorized i r) (l : List α) (hl : l.Nodup)
    (D : ↥T.records → α → Unitary Y Y) (W : α → Unitary Y Y)
    (h : ∀ r i j, i ≠ j → StationEquipmentApart R (unitaryOp (D r i)) (unitaryOp (W j)))
    (A : ↥T.records → Op Y) (hA : ∀ z, ∑ r, ‖A r (R.pair x.o z)‖^2 ≤ ‖z‖^2)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hΔ : ∀ r : ↥T.records, StationColumnChange x R ((P.common.install R).left.pull (A r))
      (P.trialWord R l (List.finRange 6).reverse (fun i => unitaryOp (D r i))
        (fun i => unitaryOp (W i)) (stationPilotAtoms T U r.val)) δ)
    (E : ↥T.records → Op K) (hE : ∀ r, ‖E r‖ ≤ 1) :
    ‖(∑ r, stationVacuum x R (sandwich (A r) (R.right.pull (E r)))) -
      (∑ r : ↥T.records, pilotCyclicWeight (pilotOrdinaryKernel T U he) r.val •
        l.foldl (fun B i => stationVacuum x R
          (sandwich (unitaryOp (D r i) * unitaryOp (W i)) (R.right.pull B))) (E r))‖ ≤
      2*(Real.sqrt T.records.card * δ) := by
  let V := fun r : ↥T.records => P.trialWord R l (List.finRange 6).reverse
    (fun i => unitaryOp (D r i)) (fun i => unitaryOp (W i)) (stationPilotAtoms T U r.val)
  have hMass (z : K.E) : ∑ r, ‖V r (R.pair x.o z)‖^2 ≤ ‖z‖^2 := by
    simp only [V, fun r => P.conditionalMass R T U he r.val l hl (D r) W (h r) z,
      ← Finset.sum_mul]
    rw [Finset.sum_coe_sort T.records (pilotCyclicWeight (pilotOrdinaryKernel T U he)),
      pilot_cyclic_normalized, one_mul]
  have hSum (z : K.E) :
      ∑ r, ‖V r (R.pair x.o z) -
        (P.common.install R).pair (A r (R.pair x.o z)) P.common.z‖^2 ≤
      (Real.sqrt T.records.card * δ * ‖z‖)^2 := by
    calc
      _ ≤ ∑ _r : ↥T.records, (δ*‖z‖)^2 := Finset.sum_le_sum fun r _ =>
        pow_le_pow_left₀ (norm_nonneg _) (P.common.reached (hΔ r) z) _
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_assoc,
          mul_pow (Real.sqrt _), Real.sq_sqrt (Nat.cast_nonneg _)]
  have hEq (r : ↥T.records) := P.conditional R T U he r.val l hl (fun i => unitaryOp (D r i))
    (fun i => unitaryOp (W i)) (E r) (h r)
  have hTest := P.common.records R A V (mul_nonneg (Real.sqrt_nonneg _) hδ)
    hA hMass hSum E hE
  rw [Finset.sum_congr (s₂ := Finset.univ) rfl (fun r _ => hEq r)] at hTest
  exact hTest

end QG.Scalar.Measurements.Stations
