import QG.Scalar.BlackHoles.Microscopic.Residence.StationarySparseSurvival
import QG.Scalar.BlackHoles.Microscopic.Residence.StrictPathExponential

/-! Append sparse exhaustion to a partially completed native strict
walk while retaining its actual numerical and Haar probabilities. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical ENNReal BigOperators

namespace QG.Scalar.Microscopic.StationaryFirstZeroTrace

open StrictHaarTree
open private sourceEdgeMatrix installed from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryFirstZeroTrace
open private survivalSubstochastic from QG.Scalar.BlackHoles.Microscopic.Residence.StationarySurvivalEffect
open private sparseWeight_row survivalWordProbability_nonneg survivalWordProbability_sum_le_one
  from QG.Scalar.BlackHoles.Microscopic.Residence.StationarySparseSurvival
open private numerical_nonneg from QG.Scalar.BlackHoles.Microscopic.Residence.StrictFirstHitPotential

variable {s : IdleLaw.Setting} {d : Mesh s} {F : Barrier} {initial : ℕ}
  (A : Allocation d) (root : UpperLevel (d := d) initial)
  (G : StationaryContactData d) (E : ExteriorFallbackMargins d)

local notation "T" => upperTree A root
local notation "gate" => installed A (F := F) (identityData (initial := initial) G) E
local notation "edge" => sourceEdgeMatrix A (F := F) G E
local notation "fit" => survivalSubstochastic A root (F := F) G E

/-- The actual surviving numerical mass on the main list at a completed
visit. Sparse descendants retain their original prior probability. -/
def mainSurvivalProbability (N : ℕ) : ℝ :=
  ∑ v : (T).Node N, if main d ((T).level N v).val then (T).numerical edge fit N v else 0

private theorem child_low (hs : 0 ≤ spacing s) (i : ℕ) (u : (T).Node i)
    (hu : lowRange d ((T).level i u).val) (v : (T).Child i u) : lowRange d ((T).level (i+1) v.val).val := by
  have hle : IdleLaw.mass s ((T).level (i+1) v.val).val ≤ IdleLaw.mass s ((T).level i u).val := by
    have h := ((T).descends i v.val).le
    rw [v.property] at h
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hs
  exact ((T).level (i+1) v.val).property.2.1.resolve_left fun hm => hu.2.not_ge (hm.1.trans hle)

/-- A visit budget above the square of the main cutoff is enough for the
low-list continuation. The remaining main-list mass is paid at its
original probability and both parts stay on the same strict tree. -/
theorem survivalProbability_le_main_add_sparse (hs : 0 ≤ spacing s)
    (N K : ℕ) {loss η : ℝ} (hη : 0 ≤ η) (hbudget : (d.x₀ * s.2.1)^2 < K * loss)
    (htail : ∀ m, lowRange d m →
      (∑' α : IdleLaw.Word, if stationarySquaredDebit s m α < loss then
        ENNReal.ofReal (IdleLaw.transition gate m α) else 0) ≤ ENNReal.ofReal η) :
    stationarySurvivalProbability A root (F := F) G E (N+K) ≤
      mainSurvivalProbability A root (F := F) G E N + K * η := by
  let W (i : ℕ) (v : (T).Node i) : ℝ := if lowRange d ((T).level i v).val then
    min 1 (stationaryDebitSurvivalWeight s K loss η (i-N) ((T).level i v).val) else 1
  have hW (i : ℕ) (v : (T).Node i) : W i v ≤ 1 := by
    simp only [W]
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  have hrow (i : ℕ) (hi : N ≤ i) (hk : i < N+K) (u : (T).Node i) :
      (∑ v : (T).Child i u, survivalWordProbability A root (F := F) G E i u v * W (i+1) v.val) ≤ W i u := by
    let m := ((T).level i u).val
    have htotal : (∑ v : (T).Child i u, survivalWordProbability A root (F := F) G E i u v * W (i+1) v.val) ≤ 1 :=
      (Finset.sum_le_sum fun v _ => mul_le_of_le_one_right
        (survivalWordProbability_nonneg A root (F := F) G E i u v) (hW (i+1) v.val)).trans
        (survivalWordProbability_sum_le_one A root (F := F) G E i u)
    by_cases hm : lowRange d m
    · have hchild (v : (T).Child i u) := child_low A root hs i u hm v
      have hcut : i+1-N = (i-N)+1 := by omega
      have hw : W i u = min 1 (stationaryDebitSurvivalWeight s K loss η (i-N) m) := ite_eq_left hm
      rw [hw, le_min_iff]
      refine ⟨htotal, ?_⟩
      have hphys := sparseWeight_row K (i-N) (by omega) m
        (fun v : (T).Child i u => ((T).level (i+1) v.val).val)
        (survivalWordProbability A root (F := F) G E i u) hη
        (survivalWordProbability_nonneg A root (F := F) G E i u)
        (survivalWordProbability_sum_le_one A root (F := F) G E i u)
        (sparseSurvival_bad_row_le A root (F := F) G E i u hη (htail m hm))
      refine (Finset.sum_le_sum (fun v _ => mul_le_mul_of_nonneg_left ?_
        (survivalWordProbability_nonneg A root (F := F) G E i u v))).trans hphys
      simp only [W, ite_eq_left (hchild v), hcut]
      exact min_le_right _ _
    · rw [show W i u = 1 from ite_eq_right hm]
      exact htotal
  have hlast (v : (T).Node (N+K)) : W (N+K) v = 1 := by
    have heq : N+K-N = K := by omega
    simp only [W, heq, stationaryDebitSurvivalWeight_terminal, min_self, ite_self]
  have hfirst (v : (T).Node N) : W N v ≤
      (if main d ((T).level N v).val then 1 else 0) + (K : ℝ) * η := by
    rcases ((T).level N v).property.2.1 with hm | hl
    · rw [ite_eq_left hm]
      exact (hW N v).trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hη))
    · have hm : ¬ main d ((T).level N v).val := fun hh => hl.2.not_ge hh.1
      have hmass : 0 ≤ IdleLaw.mass s ((T).level N v).val := mul_nonneg (Nat.cast_nonneg _) hs
      have hlt := (pow_le_pow_left₀ hmass hl.2.le 2).trans_lt hbudget
      simp only [W, ite_eq_left hl, ite_eq_right hm, Nat.sub_self, zero_add,
        stationaryDebitSurvivalWeight_root K loss η _ hlt]
      exact min_le_right _ _
  have h := numerical_suffix_weight_le T edge fit N K W hrow
  simp_rw [hlast, mul_one] at h
  refine h.trans ?_
  calc
    _ ≤ ∑ v : (T).Node N, (T).numerical edge fit N v *
        ((if main d ((T).level N v).val then 1 else 0) + (K : ℝ) * η) :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hfirst v) (numerical_nonneg T edge fit N v)
    _ = mainSurvivalProbability A root (F := F) G E N +
        (∑ v : (T).Node N, (T).numerical edge fit N v) * ((K : ℝ) * η) := by
      simp_rw [mainSurvivalProbability, mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_ite, mul_one, mul_zero]
    _ ≤ _ := add_le_add le_rfl (mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg _) hη)
      (numerical_sum_le_one T edge fit N))

end QG.Scalar.Microscopic.StationaryFirstZeroTrace
