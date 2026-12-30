import QG.Scalar.Measurements.Survey.Estimation.PilotOrdinary
import QG.Scalar.Measurements.Survey.Estimation.PilotRecordTransfer

/-! Comparison of the ordinary and ideal record laws on the padded pilot tree. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical QG.Canonical.Stations QG.Recognition
open QG.ScalarModel.Stations (Record)
open QG.Scalar.Laboratory.NativePilotTree (histories)
open private history_mem from QG.Scalar.Measurements.Survey.Apparatus.NativePilotTree
open private pilot_child_weight from QG.Scalar.Measurements.Survey.Estimation.PilotCyclicLaw

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
  {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H} {N : ℕ} {L C : ℝ}

theorem pilotOrdinaryDistance (T : PilotPlan w P N L C)
    (U : ∀ i r, Fin (T.arms i r).P → Unitary x.H x.H)
    (he : ∀ i r, T.authorized i r) (S : History → Tangent) (β : P.box)
    (V : Sectors x.H) (d : Fin 6 → Record → Amp) (δ : Fin 6 → Record → ℝ)
    (h : ∀ i (r : ↥(histories T i.val)), 1 ≤ δ i r.val ∨
      ∃ J : Iso x.H x.H, ∀ j, ‖U i r.val j x.o -
        J (pilotIdealArmColumn (T.arms i r.val) V
          (Canonical.Stations.phase S P (T.arms i r.val) β.val) (d i r.val) j)‖ ≤ δ i r.val) :
    let Y := pilotIdealKernel T S β V d he
    pilotRecordDistance T (pilotCyclicWeight Y) (pilotCyclicWeight (pilotOrdinaryKernel T U he)) ≤
      ∑ i : Fin 6, ∑ r : ↥(histories T i.val), 2 * pilotPrefixWeight Y i.val r.val * δ i r.val := by
  dsimp only
  let Y := pilotIdealKernel T S β V d he
  let W := pilotOrdinaryKernel T U he
  have hRoot : pilotPrefixWeight Y 0 0 = 1 := by simp [pilotPrefixWeight]
  refine (pilot_record_distance_le_defects W (pilotPrefixWeight Y) hRoot).trans ?_
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro r _
  let a := T.arms i r.val
  let q := pilotPrefixWeight Y i.val r.val
  have hq : 0 ≤ q := pilot_prefixWeight_nonneg Y i.val r.val (history_mem r)
  have hCount : PilotAdmission.resultCount T i r.val = a.P := by
    simp only [PilotAdmission.resultCount, ite_eq_left (he i r.val), a]
  have hDefect : pilotBranchDefect W (pilotPrefixWeight Y) i r =
      q * ∑ m : Fin a.P, |Y.weight i r.val m.val - W.weight i r.val m.val| := by
    unfold pilotBranchDefect
    have hAbs : |pilotPrefixWeight Y i.val r.val| = q := abs_of_nonneg hq
    simp_rw [pilot_child_weight Y i, ← mul_sub, abs_mul, hAbs, ← Finset.mul_sum]
    rw [hCount]
  change _ ≤ 2 * q * δ i r.val
  rw [hDefect, mul_comm 2 q, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hq
  rcases h i r with hBad | ⟨J, hGood⟩
  · calc
      _ ≤ ∑ m : Fin a.P, (Y.weight i r.val m.val + W.weight i r.val m.val) := by
        apply Finset.sum_le_sum
        intro m _
        exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (Y.nonneg i r m.val m.isLt),
          abs_of_nonneg (W.nonneg i r m.val m.isLt)])
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, Y.normalized i r, W.normalized i r]
        linarith
  · let Φ := Canonical.Stations.phase S P a β.val
    let ideal := pilotTransferIdeal a V Φ (d i r.val) J 1
    let ordinary (j : Fin a.P) := U i r.val j x.o
    have hOrd (m : Fin a.P) :
        W.weight i r.val m.val = ‖pilotTransferColumns a ordinary m‖^2 := by
      change ‖pilotOrdinaryBranch a (U i r.val) m.val x.o‖^2 = _
      rw [pilotOrdinaryBranch_apply]
      rfl
    have hIdeal (m : Fin a.P) :
        Y.weight i r.val m.val = ‖pilotTransferColumns a ideal m‖^2 := by
      rw [pilot_ideal_kernel_weight T S β V d he i r.val m]
      symm
      simpa only [ideal, one_mul] using
        pilot_transfer_ideal_residue a V Φ (d i r.val) J zero_le_one m
    have hIdealMass : (∑ j, a.weights j^2 * ‖ideal j‖^2) = 1 := by
      simp only [ideal, pilot_transfer_ideal_level_norm a V Φ (d i r.val) J zero_le_one,
        mul_one, a.normalized.1]
    have hOrdMass : (∑ j, a.weights j^2 * ‖ordinary j‖^2) = 1 := by
      simp only [ordinary, LinearIsometryEquiv.norm_map, Cutoffs.vacuumNorm x.D,
        one_pow, mul_one, a.normalized.1]
    have hPoint (j : Fin a.P) : ‖ideal j - ordinary j‖ ≤ δ i r.val := by
      rw [norm_sub_rev]
      simpa only [ideal, pilotTransferIdeal, Real.sqrt_one, Complex.ofReal_one, one_smul]
        using hGood j
    have hδ : 0 ≤ δ i r.val :=
      (norm_nonneg _).trans (hPoint ⟨0, a.levels_positive⟩)
    have hSq : (∑ j, a.weights j^2 * ‖ideal j - ordinary j‖^2) ≤ (δ i r.val)^2 := by
      calc
        _ ≤ ∑ j : Fin a.P, a.weights j^2 * (δ i r.val)^2 := by
          exact Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left
              ((sq_le_sq₀ (norm_nonneg _) hδ).mpr (hPoint j)) (sq_nonneg _)
        _ = _ := by rw [← Finset.sum_mul, a.normalized.1, one_mul]
    simp only [hIdeal, hOrd]
    have hL1 := pilot_transfer_columns_l1 a ideal ordinary zero_le_one hIdealMass hOrdMass
    rw [Real.sqrt_one, mul_one] at hL1
    exact hL1.trans (mul_le_mul_of_nonneg_left
      ((Real.sqrt_le_sqrt hSq).trans_eq (Real.sqrt_sq hδ)) (by norm_num))

end QG.Scalar.Measurements.Stations
