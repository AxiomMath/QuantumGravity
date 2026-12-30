import QG.Scalar.Measurements.Stations.Writing.StationCopyTrial
import QG.Scalar.Measurements.Survey.Estimation.PilotOrdinary

/-! The six observations in clock order, with the raw adaptive probability. -/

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

/-- The arm used at stage i reads only the padded record before i. -/
def stationPilotAtoms (T : PilotPlan w Q N L C)
    (U : ∀ i r, Fin (T.arms i r).P → Unitary x.H x.H) (r : Record) (i : Fin 6) : Op x.H :=
  pilotOrdinaryBranch (T.arms i (prefixRecord r i)) (U i (prefixRecord r i)) (r i)

theorem StationCopies.conditional (P : StationCopies x Z) (R : Split x.H K Y)
    (T : PilotPlan w Q N L C) (U : ∀ i r, Fin (T.arms i r).P → Unitary x.H x.H)
    (he : ∀ i r, T.authorized i r) (r : Record) (l : List α) (hl : l.Nodup)
    (D W : α → Op Y) (E : Op K)
    (h : ∀ i j, i ≠ j → StationEquipmentApart R (D i) (W j)) :
    stationVacuum x R (sandwich
      (P.trialWord R l (List.finRange 6).reverse D W (stationPilotAtoms T U r)) (R.right.pull E)) =
      pilotCyclicWeight (pilotOrdinaryKernel T U he) r •
        l.foldl (fun B i => stationVacuum x R (sandwich (D i * W i) (R.right.pull B))) E := by
  have hn := List.nodup_reverse.mpr (List.nodup_finRange 6)
  have hp : (List.finRange 6).reverse.Perm (Finset.univ : Finset (Fin 6)).toList := by
    rw [List.perm_ext_iff_of_nodup hn (Finset.nodup_toList _)]
    simp
  rw [P.trial R l hl _ hn D W _ E h,
    (hp.map (fun i => ‖stationPilotAtoms T U r i x.o‖^2)).prod_eq, ← pilotOrdinaryWeight]
  rfl

/-- Testing the identity gives the branch mass even when it vanishes. -/
theorem StationCopies.conditionalMass (P : StationCopies x Z) (R : Split x.H K Y)
    (T : PilotPlan w Q N L C) (U : ∀ i r, Fin (T.arms i r).P → Unitary x.H x.H)
    (he : ∀ i r, T.authorized i r) (r : Record) (l : List α) (hl : l.Nodup)
    (D W : α → Unitary Y Y)
    (h : ∀ i j, i ≠ j → StationEquipmentApart R (unitaryOp (D i)) (unitaryOp (W j))) (z : K.E) :
    let V := P.trialWord R l (List.finRange 6).reverse (fun i => unitaryOp (D i))
      (fun i => unitaryOp (W i)) (stationPilotAtoms T U r)
    ‖V (R.pair x.o z)‖^2 = pilotCyclicWeight (pilotOrdinaryKernel T U he) r * ‖z‖^2 := by
  intro V
  let channel (B : Op K) (i : α) :=
    stationVacuum x R (sandwich (unitaryOp (D i) * unitaryOp (W i)) (R.right.pull B))
  have hOne (i : α) : channel 1 i = 1 := by
    apply operatorDiag
    intro u
    simp only [channel, stationVacuum, sandwichEntry, R.right.total, one_apply_eq_self,
      inner_self_eq_norm_sq_to_K]
    change (↑‖D i (W i (R.pair x.o u))‖ : ℂ)^2 = _
    rw [(D i).norm_map, (W i).norm_map, pairNorm, Cutoffs.vacuumNorm x.D, one_mul]
    rfl
  have hFold (s : List α) : s.foldl channel 1 = 1 := by
    induction s with
    | nil => rfl
    | cons a s ih => rw [List.foldl_cons, hOne, ih]
  have hRead : stationVacuum x R (sandwich V (R.right.pull 1)) =
      pilotCyclicWeight (pilotOrdinaryKernel T U he) r • l.foldl channel 1 :=
    P.conditional R T U he r l hl _ _ 1 h
  rw [hFold, R.right.total] at hRead
  have hv := congrArg (fun A : Op K => ⟪z, A z⟫_ℂ) hRead
  simp only [stationVacuum, sandwichEntry, one_apply_eq_self, smul_apply,
    ← Complex.coe_smul, inner_smul_right, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal] at hv
  exact_mod_cast hv

end QG.Scalar.Measurements.Stations
