import QG.Scalar.Measurements.Survey.Apparatus.PilotPriceChronology

/-! Completeness of the physical pilot before a receiver is installed. -/

noncomputable section

open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Canonical.Stations QG.Recognition
open QG.ScalarModel.Stations (Record prefixRecord)
open QG.Scalar.Laboratory.NativePilotTree (childEquiv histories restrictRecord)
open private cut_update histories_six history_cut from QG.Scalar.Measurements.Survey.Apparatus.NativePilotTree
open private prior_eq_of_prefix prior_squares from QG.Scalar.Measurements.Survey.Apparatus.PilotPriceChronology

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x}
  {e : Canonical.Background x} {H : Harmonics} {b : ℝ} {χ : Test}
  {P : Prior e χ b H} {N : ℕ} {L C : ℝ} {T : PilotPlan w P N L C}

private theorem final_stage (p : ↥(histories T 5))
    (m : Fin (PilotAdmission.resultCount T 5 p.val)) :
    let q := childEquiv T 5 ⟨p, m⟩
    T.outcome q.val =
      unitaryOp (x.wait (L * (T.finish - (T.arms 5 q.val).stop))) *
        (PilotAdmission.branch T 5 p.val m.val * T.prior p.val 5) := by
  dsimp only
  have hq : (childEquiv T 5 ⟨p, m⟩).val = Function.update p.val 5 m.val := rfl
  rw [hq]
  let r := Function.update p.val 5 m.val
  have hp : prefixRecord r 5 = prefixRecord p.val 5 := by
    change restrictRecord (5 : Fin 6).val (Function.update p.val 5 m.val) =
      restrictRecord (5 : Fin 6).val p.val
    exact (cut_update (i := 5) p m.val).trans (history_cut p).symm
  have hGate : T.authorized 5 r ↔ T.authorized 5 p.val := by
    rw [← T.authorized_prefix 5 r, hp, T.authorized_prefix 5 p.val]
  have hArm : T.arms 5 r = T.arms 5 p.val := by
    rw [T.adaptive 5 r, hp, ← T.adaptive]
  have hBranch : T.stage 5 r = PilotAdmission.branch T 5 p.val m.val := by
    simp only [PilotPlan.stage, PilotAdmission.branch, hGate, hArm, r, Function.update_self]
  have hSplit :
      T.outcome r =
        unitaryOp (x.wait (L * (T.finish - (T.arms 5 r).stop))) *
          (T.stage 5 r * T.prior r 5) := by
    simp [PilotPlan.outcome, PilotPlan.prior, List.ofFn_succ, mul_assoc]
  change T.outcome r = _
  rw [hSplit, hBranch, prior_eq_of_prefix hp]

private theorem branch_squares (i : Fin 6) (r : Record) (v : x.H.E) :
    (∑ m : Fin (PilotAdmission.resultCount T i r), ‖PilotAdmission.branch T i r m.val v‖ ^ 2) =
      ‖v‖ ^ 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun m : ℕ => ‖PilotAdmission.branch T i r m v‖ ^ 2)]
  by_cases h : T.authorized i r
  · simp only [PilotAdmission.resultCount, PilotAdmission.branch, ite_eq_left h]
    simpa only [NativePilot.armBranch_actual] using
      QG.Scalar.Laboratory.NativePilotAdmission.arm_normalized (T.arms i r) (T.arms i r).U v
  · simp only [PilotAdmission.resultCount, PilotAdmission.branch, ite_eq_right h,
      Finset.sum_range_one, ite_true, unitaryOp, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.norm_map]

private theorem outcome_squares (v : x.H.E) :
    (∑ r ∈ T.records, ‖T.outcome r v‖ ^ 2) = ‖v‖ ^ 2 := by
  rw [← histories_six T, ← Finset.sum_coe_sort]
  erw [← (childEquiv T 5).sum_comp
    (fun q : ↥(histories T 6) => ‖T.outcome q.val v‖ ^ 2), Fintype.sum_sigma]
  refine Eq.trans ?_ (prior_squares (T := T) 5 (by omega) v)
  apply Finset.sum_congr rfl
  intro p _
  change (∑ m : Fin (PilotAdmission.resultCount T 5 p.val),
    ‖T.outcome (childEquiv T 5 ⟨p, m⟩).val v‖ ^ 2) = ‖T.prior p.val 5 v‖ ^ 2
  rw [← branch_squares 5 p.val (T.prior p.val 5 v)]
  apply Finset.sum_congr rfl
  intro m _
  rw [final_stage p m, mul_apply_eq_comp, mul_apply_eq_comp]
  change ‖x.wait _ _‖ ^ 2 = _
  rw [LinearIsometryEquiv.norm_map]

/-- The actual coherent arms, adaptive records and veto waits form a
complete instrument on the pilot input field. -/
theorem pilot_total (T : PilotPlan w P N L C) : T.total := by
  apply operatorDiag
  intro v
  simp only [sum_apply, inner_sum, mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right,
    one_apply_eq_self, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, ← Complex.ofReal_sum, outcome_squares (T := T) v]

end QG.Scalar.Measurements.Stations
