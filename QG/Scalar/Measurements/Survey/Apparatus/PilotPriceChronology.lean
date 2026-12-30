import QG.Scalar.Measurements.Survey.Apparatus.PilotSwitchEnergy
import QG.Scalar.Measurements.Survey.Apparatus.NativePilotTree
import QG.Scalar.Measurements.Survey.Apparatus.NativePilotFourier

/-! Exact phase completeness on the original padded pilot tree. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ENNReal InnerProductSpace Interval

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel ScalarModel.Null Canonical Canonical.Stations Recognition Witness
open ScalarModel.Stations (Record prefixRecord)
open QG.Scalar.Laboratory.NativePilotTree (histories childEquiv restrictRecord)
open private cut_update histories_zero history_cut from QG.Scalar.Measurements.Survey.Apparatus.NativePilotTree
open private column_parseval from QG.Scalar.Measurements.Survey.Apparatus.NativePilotFourier
open private sectorUnitary from QG.Scalar.Measurements.Survey.Apparatus.NativePilotGrant
open private physicalWait_energy_law
  from QG.Scalar.Measurements.Survey.Apparatus.NativePilotZeroSector

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {w : Field x} {L : ℝ}
  {e : Canonical.Background x} {H : Harmonics} {b : ℝ} {χ : Test}
  {P : Prior e χ b H} {N : ℕ} {C : ℝ} {T : PilotPlan w P N L C}

private def previous (T : PilotPlan w P N L C) (r : Record) (i : Fin 6) : ℝ :=
  if i.val = 0 then T.ready else (T.arms ⟨i.val-1, by omega⟩ r).stop

private theorem prior_eq_of_prefix {i : Fin 6} {r s : Record}
    (h : prefixRecord r i = prefixRecord s i) : T.prior r i = T.prior s i := by
  have hprefix (j : Fin 6) (hj : j ≤ i) : prefixRecord r j = prefixRecord s j := by
    rw [← StationPlacement.prefixRecord_nested r hj, h, StationPlacement.prefixRecord_nested s hj]
  have hArm (j : Fin 6) (hj : j ≤ i) : T.arms j r = T.arms j s := by
    rw [T.adaptive j r, T.adaptive j s, hprefix j hj]
  have hDate (j : Fin 6) (hj : j ≤ i) : previous T r j = previous T s j := by
    unfold previous
    split
    · rfl
    · exact congrArg Arm.stop (hArm _ (by change j.val - 1 ≤ i.val; omega))
  have hStage (j : Fin 6) (hj : j < i) : T.stage j r = T.stage j s := by
    have hGate : T.authorized j r ↔ T.authorized j s := by
      rw [← T.authorized_prefix j r, hprefix j hj.le, T.authorized_prefix j s]
    have hResult : r j = s j := by simpa only [prefixRecord, ite_eq_left hj] using congrFun h j
    simp only [PilotPlan.stage, hGate, hArm j hj.le, hResult]
  change unitaryOp (x.wait (L * ((T.arms i r).start - previous T r i))) * _ = _
  unfold PilotPlan.prior
  rw [hArm i le_rfl]
  change unitaryOp (x.wait (L * ((T.arms i s).start - previous T r i))) * _ =
    unitaryOp (x.wait (L * ((T.arms i s).start - previous T s i))) * _
  rw [hDate i le_rfl]
  congr 1
  congr 1
  congr 1
  congr 1
  funext j
  by_cases hj : j < i
  · simp only [ite_eq_left hj, hStage j hj, hArm j hj.le]
    change _ * unitaryOp (x.wait (L * ((T.arms j s).start - previous T r j))) =
      _ * unitaryOp (x.wait (L * ((T.arms j s).start - previous T s j)))
    rw [hDate j hj.le]
  · simp only [ite_eq_right hj]

private theorem prior_zero (r : Record) :
    T.prior r 0 = unitaryOp (x.wait (L * ((T.arms 0 r).start - T.ready))) := by
  simp [PilotPlan.prior]

private theorem prior_succ (r : Record) (i : Fin 5) :
    T.prior r i.succ =
      unitaryOp (x.wait (L * ((T.arms i.succ r).start - (T.arms i.castSucc r).stop))) *
        (T.stage i.castSucc r * T.prior r i.castSucc) := by
  fin_cases i <;> simp [PilotPlan.prior, List.ofFn_succ, mul_assoc]

private theorem child_prior (i : Fin 5) (p : ↥(histories T i.castSucc.val))
    (m : Fin (PilotAdmission.resultCount T i.castSucc p.val)) :
    let q := childEquiv T i.castSucc ⟨p, m⟩
    T.prior q.val i.succ =
      unitaryOp (x.wait (L * ((T.arms i.succ q.val).start - (T.arms i.castSucc q.val).stop))) *
        (PilotAdmission.branch T i.castSucc p.val m.val * T.prior p.val i.castSucc) := by
  dsimp only
  rw [prior_succ]
  have hq : (childEquiv T i.castSucc ⟨p, m⟩).val = Function.update p.val i.castSucc m.val := rfl
  have hp := cut_update p m.val
  have hp' : prefixRecord (Function.update p.val i.castSucc m.val) i.castSucc =
      prefixRecord p.val i.castSucc := by
    change restrictRecord _ _ = restrictRecord _ _
    rw [hp]
    exact (history_cut p).symm
  rw [hq, prior_eq_of_prefix hp']
  congr 2
  unfold PilotPlan.stage PilotAdmission.branch
  have hGate : T.authorized i.castSucc (Function.update p.val i.castSucc m.val) ↔
      T.authorized i.castSucc p.val := by
    rw [← T.authorized_prefix i.castSucc, hp', T.authorized_prefix i.castSucc]
  have hArm : T.arms i.castSucc (Function.update p.val i.castSucc m.val) = T.arms i.castSucc p.val := by
    rw [T.adaptive i.castSucc (Function.update p.val i.castSucc m.val), hp', ← T.adaptive]
  simp only [hGate, hArm, Function.update_self]


/-- Phase readout preserves the weighted sector squares after applying any
fixed bounded test operator to the output. -/
private theorem phase_test_squares (a : Arm w L) (B : Op x.H) (v : x.H.E) :
    (∑ m : Fin a.P, ‖B (a.branch m.val v)‖ ^ 2) =
      ∑ j, a.weights j ^ 2 * ‖B (a.U j (L * a.stop) v)‖ ^ 2 := by
  let q (j : Fin a.P) : x.H.E := ((a.weights j / Real.sqrt a.P : ℝ) : ℂ) •
    B (a.U j (L * a.stop) v)
  have h (m : Fin a.P) : B (a.branch m.val v) = ∑ j : Fin a.P, cis (-2 * Real.pi * m.val * j.val / a.P) • q j := by
    simp only [Arm.branch, ite_eq_left m.isLt, sum_apply, smul_apply, map_sum, map_smul,
      q, smul_smul, mul_comm (cis _)]
    rfl
  have hp := column_parseval q
  change (∑ m : Fin a.P, ‖∑ j : Fin a.P, cis (-2 * Real.pi * m.val * j.val / a.P) • q j‖ ^ 2) =
    (a.P : ℝ) * ∑ j, ‖q j‖ ^ 2 at hp
  simp only [h]
  rw [hp]
  simp only [q, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, div_pow,
    Real.sq_sqrt (Nat.cast_nonneg a.P), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr a.levels_positive.ne')]

/-- On an authorized arm the original coherent readout has exactly the
weighted sector energy law when the outcome is summed. -/
private theorem phase_energy_law (a : Arm w L) (v : x.H.E) :
    (∑ m : Fin a.P, x.D.energy.law (a.branch m.val v)) =
      ∑ j, ENNReal.ofReal (a.weights j ^ 2) • x.D.energy.law (a.U j (L * a.stop) v) := by
  ext D hD
  simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
  have evaluate (u : x.H.E) :
      x.D.energy.law u D = ENNReal.ofReal (‖x.D.energy.P D u‖ ^ 2) := by
    let := x.D.energy.finite u
    rw [← x.D.energy.mass u D hD, ofReal_measureReal (measure_ne_top _ _)]
  simp_rw [evaluate, ← ENNReal.ofReal_mul (sq_nonneg _),
    ← ENNReal.ofReal_sum_of_nonneg (fun m _ => sq_nonneg _),
    ← ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  rw [phase_test_squares a (x.D.energy.P D) v]

private def vectorMoment (x : Realized c) (v : x.H.E) : ℝ≥0∞ :=
  ∫⁻ e, ENNReal.ofReal e ∂x.D.energy.law v

private theorem endpoint_squares (i : Fin 6) (r : Record) (v : x.H.E) :
    (∑ m : Fin (PilotAdmission.resultCount T i r), ‖PilotAdmission.branch T i r m.val v‖ ^ 2) =
      ‖v‖ ^ 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun m : ℕ => ‖PilotAdmission.branch T i r m v‖ ^ 2)]
  by_cases h : T.authorized i r
  · simp only [PilotAdmission.resultCount, PilotAdmission.branch, ite_eq_left h]
    have he := phase_test_squares (T.arms i r) (1 : Op x.H) v
    rw [Fin.sum_univ_eq_sum_range (fun m : ℕ => ‖(1 : Op x.H) ((T.arms i r).branch m v)‖ ^ 2)] at he
    simpa only [one_apply_eq_self, LinearIsometryEquiv.norm_map, ← Finset.sum_mul,
      (T.arms i r).normalized.1, one_mul] using he
  · simp only [PilotAdmission.resultCount, PilotAdmission.branch, ite_eq_right h,
      Finset.sum_range_one, ite_true, unitaryOp, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.norm_map]

private theorem endpoint_moments (i : Fin 6) (r : Record) (v : x.H.E) :
    (∑ m : Fin (PilotAdmission.resultCount T i r),
      vectorMoment x (PilotAdmission.branch T i r m.val v)) =
      ∑ j, ENNReal.ofReal ((T.arms i r).weights j ^ 2) *
        vectorMoment x (sectorUnitary T i r j (L * (T.arms i r).stop) v) := by
  rw [Fin.sum_univ_eq_sum_range (fun m : ℕ => vectorMoment x (PilotAdmission.branch T i r m v))]
  by_cases h : T.authorized i r
  · simp only [PilotAdmission.resultCount, PilotAdmission.branch, sectorUnitary, ite_eq_left h]
    have he := congrArg (fun μ : Measure ℝ => ∫⁻ e, ENNReal.ofReal e ∂μ)
      (phase_energy_law (T.arms i r) v)
    simp only [lintegral_finsetSum_measure, lintegral_smul_measure, smul_eq_mul] at he
    rw [Fin.sum_univ_eq_sum_range (fun m : ℕ => ∫⁻ e, ENNReal.ofReal e ∂x.D.energy.law ((T.arms i r).branch m v))] at he
    exact he
  · simp only [PilotAdmission.resultCount, PilotAdmission.branch, sectorUnitary, ite_eq_right h,
      Finset.sum_range_one, ite_true, unitaryOp, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, vectorMoment, physicalWait_energy_law,
      ← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun j _ => sq_nonneg _),
      (T.arms i r).normalized.1, ENNReal.ofReal_one, one_mul]

private theorem prior_squares_succ (i : Fin 5) (v : x.H.E) :
    (∑ q : ↥(histories T i.succ.val), ‖T.prior q.val i.succ v‖ ^ 2) =
      ∑ p : ↥(histories T i.castSucc.val), ‖T.prior p.val i.castSucc v‖ ^ 2 := by
  erw [← (childEquiv T i.castSucc).sum_comp
    (fun q : ↥(histories T i.succ.val) => ‖T.prior q.val i.succ v‖ ^ 2), Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro p _
  rw [← endpoint_squares i.castSucc p.val (T.prior p.val i.castSucc v)]
  apply Finset.sum_congr rfl
  intro m _
  rw [child_prior i p m, mul_apply_eq_comp, mul_apply_eq_comp]
  change ‖x.wait _ _‖ ^ 2 = _
  rw [LinearIsometryEquiv.norm_map]

private theorem prior_squares (n : ℕ) (hn : n < 6) (v : x.H.E) :
    let i : Fin 6 := ⟨n, hn⟩
    (∑ p : ↥(histories T n), ‖T.prior p.val i v‖ ^ 2) = ‖v‖ ^ 2 := by
  induction n with
  | zero =>
      dsimp only
      erw [Finset.sum_coe_sort (histories T 0) (fun p : Record => ‖T.prior p 0 v‖ ^ 2)]
      simp [histories_zero, prior_zero, unitaryOp]
  | succ n ih =>
      let i : Fin 5 := ⟨n, by omega⟩
      exact (prior_squares_succ i v).trans (ih (by omega))

/-- The original interstage waits and complete phase readout transport the
exact total free moment to the next stored prefixes. -/
theorem prior_moments_succ (i : Fin 5) (v : x.H.E) :
    (∑ q : ↥(histories T i.succ.val), vectorMoment x (T.prior q.val i.succ v)) =
      ∑ p : ↥(histories T i.castSucc.val), ∑ j,
        ENNReal.ofReal ((T.arms i.castSucc p.val).weights j ^ 2) *
          vectorMoment x (sectorUnitary T i.castSucc p.val j (L * (T.arms i.castSucc p.val).stop)
            (T.prior p.val i.castSucc v)) := by
  erw [← (childEquiv T i.castSucc).sum_comp
    (fun q : ↥(histories T i.succ.val) => vectorMoment x (T.prior q.val i.succ v)), Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro p _
  rw [← endpoint_moments i.castSucc p.val (T.prior p.val i.castSucc v)]
  apply Finset.sum_congr rfl
  intro m _
  rw [child_prior i p m, mul_apply_eq_comp, mul_apply_eq_comp]
  unfold vectorMoment
  change (∫⁻ e, ENNReal.ofReal e ∂x.D.energy.law (x.wait _ _)) = _
  rw [physicalWait_energy_law]

end QG.Scalar.Laboratory.NativePilotAdmission
