import QG.Scalar.Measurements.Survey.Estimation.PilotColumnTransfer
import QG.Scalar.Measurements.Survey.Estimation.PilotCyclicLaw

/-! Ordinary unitary columns and the installed Fourier law on padded pilot records. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical QG.Canonical.Stations QG.Recognition
open QG.ScalarModel.Stations (Record prefixRecord)
open private pilotFourier from QG.Scalar.Measurements.Survey.Estimation.PilotCyclic
open private QG.Scalar.Laboratory.NativePilotAdmission.phase from QG.Scalar.Measurements.Survey.Apparatus.NativePilotFourier

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
  {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H} {N : ℕ} {L C : ℝ}

def pilotOrdinaryBranch (a : Arm w L) (U : Fin a.P → Unitary x.H x.H) (m : ℕ) : Op x.H :=
  if m < a.P then
    ∑ j, ((a.weights j / Real.sqrt a.P : ℝ) * cis (-2*Real.pi*m*j.val/a.P)) • unitaryOp (U j)
  else 0

theorem pilotOrdinaryBranch_apply (a : Arm w L) (U : Fin a.P → Unitary x.H x.H)
    (m : Fin a.P) (v : x.H.E) :
    pilotOrdinaryBranch a U m.val v = pilotArmColumns a (fun j => U j v) m := by
  simp only [pilotOrdinaryBranch, ite_eq_left m.isLt, sum_apply, smul_apply,
    pilotArmColumns, pilotFourier, Finset.smul_sum, QG.Scalar.Laboratory.NativePilotAdmission.phase,
    smul_smul, div_eq_mul_inv]
  apply Finset.sum_congr rfl
  intro j _
  change (_ : ℂ) • U j v = _
  congr 1
  push_cast
  ring

def pilotOrdinaryKernel (T : PilotPlan w P N L C)
    (U : ∀ i r, Fin (T.arms i r).P → Unitary x.H x.H)
    (he : ∀ i r, T.authorized i r) : PilotCyclicKernel T where
  enabled := he
  weight i r m := ‖pilotOrdinaryBranch (T.arms i r) (U i r) m x.o‖^2
  nonneg _ _ _ _ := sq_nonneg _
  normalized i r := by
    simp only [pilotOrdinaryBranch_apply]
    apply pilot_arm_columns_normalized
    intro j
    exact ((U i r.val j).norm_map x.o).trans (Cutoffs.vacuumNorm x.D)

theorem pilotOrdinaryWeight (T : PilotPlan w P N L C)
    (U : ∀ i r, Fin (T.arms i r).P → Unitary x.H x.H)
    (he : ∀ i r, T.authorized i r) (r : Record) :
    ((Finset.univ : Finset (Fin 6)).toList.map (fun i =>
      ‖pilotOrdinaryBranch (T.arms i (prefixRecord r i)) (U i (prefixRecord r i))
        (r i) x.o‖^2)).prod = pilotCyclicWeight (pilotOrdinaryKernel T U he) r := by
  have hAll : (Finset.univ : Finset (Fin 6)).filter (fun i => i.val < 6) = Finset.univ :=
    Finset.filter_true_of_mem (fun i _ => i.isLt)
  rw [Finset.prod_map_toList, pilotCyclicWeight, pilotPrefixWeight, hAll]
  rfl

end QG.Scalar.Measurements.Stations
