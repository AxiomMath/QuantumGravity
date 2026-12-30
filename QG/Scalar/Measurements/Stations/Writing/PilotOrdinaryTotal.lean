import QG.Scalar.Measurements.Survey.Estimation.PilotOrdinary
import QG.Scalar.Measurements.Survey.Apparatus.NativePilotTree

/-! The full adaptive ordinary pilot column preserves squared norm. -/

noncomputable section

open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical QG.Canonical.Stations QG.Recognition
open QG.ScalarModel.Stations (Record prefixRecord)
open QG.Scalar.Laboratory.NativePilotTree (histories childEquiv restrictRecord_at)
open private before_update cut_update histories_zero histories_six from QG.Scalar.Measurements.Survey.Apparatus.NativePilotTree

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
  {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H} {N : ℕ} {L C : ℝ}

private theorem pilotOrdinaryPullParseval (a : Arm w L) (U : Fin a.P → Unitary x.H x.H)
    {K Y : Hilbert} (R : Split x.H K Y) (v : Y.E) :
    ∑ m : Fin a.P, ‖R.left.pull (pilotOrdinaryBranch a U m.val) v‖^2 = ‖v‖^2 := by
  let A (m : Fin a.P) := pilotOrdinaryBranch a U m.val
  have hField (z : x.H.E) : ∑ m, ‖A m z‖^2 = ‖z‖^2 := by
    simp only [A, pilotOrdinaryBranch_apply, pilot_arm_columns_parseval,
      LinearIsometryEquiv.norm_map, ← Finset.sum_mul, a.normalized.1, one_mul]
  have hResolution : ∑ m, (A m).adjoint * A m = (1 : Op x.H) := by
    apply operatorDiag
    intro z
    simpa only [sum_apply, inner_sum, mul_apply_eq_comp, one_apply_eq_self,
      ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_sum] using
      congrArg Complex.ofReal (hField z)
  have hMul (B D : Op x.H) : R.left.pull (B * D) = R.left.pull B * R.left.pull D := by
    apply onTotal (QG.Witness.pairTotal R)
    rintro ⟨z, k⟩
    simp only [mul_apply_eq_comp, R.first]
  have hLift : ∑ m, (R.left.pull (A m)).adjoint * R.left.pull (A m) = (1 : Op Y) := by
    simpa only [map_sum, hMul, QG.Witness.pullAdjoint R.left.toOperation, R.left.total] using
      congrArg (fun B => R.left.pull B) hResolution
  have hEntry := congrArg (fun B : Op Y => (⟪v, B v⟫_ℂ).re) hLift
  simpa only [sum_apply, inner_sum, mul_apply_eq_comp, one_apply_eq_self,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.re_sum, Complex.ofReal_re]
    using hEntry

theorem pilotOrdinaryTotal (T : PilotPlan w P N L C)
    (U : ∀ i r, Fin (T.arms i r).P → Unitary x.H x.H)
    (he : ∀ i r, T.authorized i r) {K Y : Hilbert} (R : Split x.H K Y) (v : Y.E) :
    ∑ r : ↥T.records, ‖(((List.finRange 6).reverse.map (fun i =>
      R.left.pull (pilotOrdinaryBranch (T.arms i (prefixRecord r.val i))
        (U i (prefixRecord r.val i)) (r.val i)))).prod) v‖^2 = ‖v‖^2 := by
  let branch (i : Fin 6) (p : Record) (m : ℕ) : Op Y :=
    R.left.pull (pilotOrdinaryBranch (T.arms i p) (U i p) m)
  let stage (r : Record) (i : Fin 6) : Op Y := branch i (prefixRecord r i) (r i)
  let column (r : Record) (n : ℕ) : Op Y := (((List.finRange 6).take n).reverse.map (stage r)).prod
  have hStep (r : Record) (i : Fin 6) : column r (i.val+1) = stage r i * column r i.val := by
    have hi : i.val < (List.finRange 6).length := by simpa only [List.length_finRange] using i.isLt
    have hIndex : (List.finRange 6)[i.val]'hi = i := by
      rw [List.getElem_finRange]
      exact Fin.ext rfl
    simp only [column, List.take_succ_eq_append_getElem hi, hIndex, List.reverse_append,
      List.reverse_singleton, List.singleton_append, List.map_cons, List.prod_cons]
  have hUpdate (r : Record) (i : Fin 6) (m : ℕ) :
      column (Function.update r i m) i.val = column r i.val := by
    apply congrArg List.prod
    apply List.map_congr_left
    intro j hj
    obtain ⟨k, hk, hj⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mp hj)
    have hjk : k = j.val := by
      rw [List.getElem_take, List.getElem_finRange] at hj
      exact congrArg Fin.val hj
    have hji : j < i := by
      change j.val < i.val
      exact hjk ▸ hk.trans_le (List.length_take_le _ _)
    simp only [stage, before_update r i j hji.le m, Function.update_of_ne hji.ne]
  have hMass (n : ℕ) (hn : n ≤ 6) :
      ∑ p : ↥(histories T n), ‖column p.val n v‖^2 = ‖v‖^2 := by
    induction n with
    | zero =>
      simp [histories_zero, column]
    | succ n ih =>
      let i : Fin 6 := ⟨n, by omega⟩
      rw [← ih (by omega)]
      change (∑ p : ↥(histories T (i.val+1)), ‖column p.val (i.val+1) v‖^2) =
        ∑ p : ↥(histories T i.val), ‖column p.val i.val v‖^2
      rw [← (childEquiv T i).sum_comp, Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro p _
      change (∑ m : Fin (PilotAdmission.resultCount T i p.val),
        ‖column (Function.update p.val i m.val) (i.val+1) v‖^2) = _
      have hp (m : ℕ) : prefixRecord (Function.update p.val i m) i = p.val := by
        rw [← restrictRecord_at]
        exact cut_update p m
      simp only [hStep, hUpdate, stage, hp, Function.update_self, mul_apply_eq_comp]
      have hCount : PilotAdmission.resultCount T i p.val = (T.arms i p.val).P := by
        simp only [PilotAdmission.resultCount, ite_eq_left (he i p.val)]
      rw [hCount]
      exact pilotOrdinaryPullParseval (T.arms i p.val) (U i p.val) R (column p.val i.val v)
  let recordEquiv : ↥T.records ≃ ↥(histories T 6) :=
    Equiv.subtypeEquivRight (fun _ => by rw [histories_six])
  refine Eq.trans (Fintype.sum_equiv recordEquiv _ _ ?_) (hMass 6 le_rfl)
  intro r
  change _ = ‖column r.val 6 v‖^2
  simp only [column, stage, branch, List.take_of_length_le (by simp : (List.finRange 6).length ≤ 6)]

end QG.Scalar.Measurements.Stations
