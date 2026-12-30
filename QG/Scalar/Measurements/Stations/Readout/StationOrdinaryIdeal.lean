import QG.Scalar.Measurements.Stations.Readout.StationOrdinaryProduct
import QG.Scalar.Measurements.Survey.Estimation.PilotRecordTransfer

/-! Reweight the full ordinary instrument and recover its unhalved pilot marginal. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Recognition QG.Witness
open QG.Canonical.Stations
open QG.ScalarModel.Stations (Record)
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

set_option maxHeartbeats 1800000

private theorem stationOrdinaryIdeal_sandwich_le {H K : Hilbert} (V : Between H K)
    (hV : ‖V‖ ≤ 1) (B : Op K) : ‖sandwich V B‖ ≤ ‖B‖ := by
  have hInner : ‖B.comp V‖ ≤ ‖B‖ := (B.opNorm_comp_le V).trans
    (mul_le_of_le_one_right (norm_nonneg _) hV)
  change ‖V.adjoint.comp (B.comp V)‖ ≤ ‖B‖
  refine (V.adjoint.opNorm_comp_le _).trans ?_
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact (mul_le_of_le_one_left (norm_nonneg _) hV).trans hInner

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
    {b : ℝ} {χ : Test} {Q : Prior e χ b Barriers.modes} {N : ℕ} {L C : ℝ}

theorem StationOrdinaryWord.ideal {K Y : Hilbert} {α : Type} [Fintype α]
    {R : Split x.H K Y} {T : PilotPlan w Q N L C} {he : ∀ i r, T.authorized i r}
    {V : ∀ i r, Fin (T.arms i r).P → ℝ → Unitary x.H x.H}
    {G : α → ℝ → Op Y} {F : ↥T.records → α → ℝ → Op Y} {b₀ ε δ : ℝ}
    (h : StationOrdinaryWord R T he V G F b₀ ε) (weight : Record → ℝ) :
    let U := fun i r j => V i r j (T.arms i r).stop
    pilotRecordDistance T weight (pilotCyclicWeight (pilotOrdinaryKernel T U he)) ≤ δ →
    ∃ (W : ℝ → Unitary Y Y) (D : ↥T.records → ℝ → Unitary Y Y)
      (W₁ : α → ℝ → Unitary Y Y) (D₁ : ↥T.records → α → ℝ → Unitary Y Y),
      StationSolution (fun s => ∑ i, G i s) 0 W ∧
      (∀ r, StationSolution (fun s => ∑ i, F r i s) T.finish (D r)) ∧
      (∀ i, StationSolution (G i) 0 (W₁ i)) ∧
      (∀ r i, StationSolution (F r i) T.finish (D₁ r i)) ∧
      ∀ (t : ↥T.records → ℝ), (∀ r, t r ∈ Icc T.finish Q.time) →
      let A := fun r : ↥T.records => stationOrdinaryTrial R T U r.val (D r (t r)) (W b₀)
      (∀ E : ↥T.records → Op K, (∀ r, ‖E r‖ ≤ 1) →
        ‖(∑ r : ↥T.records, stationVacuum x R (sandwich (A r) (R.right.pull (E r)))) -
          (∑ r : ↥T.records, weight r.val •
            (Finset.univ : Finset α).toList.foldl (fun B i => stationVacuum x R
              (sandwich (unitaryOp (D₁ r i (t r)) * unitaryOp (W₁ i b₀)) (R.right.pull B))) (E r))‖
          ≤ ε + δ) ∧
      ∀ z : K.E, ‖z‖ = 1 →
        ∑ r : ↥T.records, |‖A r (R.pair x.o z)‖^2 - weight r.val| ≤ ε + δ := by
  intro U hWeight
  obtain ⟨W, D, W₁, D₁, hW, hD, hW₁, hD₁, hWord⟩ := h
  refine ⟨W, D, W₁, D₁, hW, hD, hW₁, hD₁, ?_⟩
  intro t ht A
  let ordinary := pilotCyclicWeight (pilotOrdinaryKernel T U he)
  let step (r : ↥T.records) (B : Op K) (i : α) :=
    stationVacuum x R (sandwich (unitaryOp (D₁ r i (t r)) * unitaryOp (W₁ i b₀)) (R.right.pull B))
  let readout (E : ↥T.records → Op K) (r : ↥T.records) :=
    (Finset.univ : Finset α).toList.foldl (step r) (E r)
  let slice (E : ↥T.records → Op K) (r : ↥T.records) :=
    stationVacuum x R (sandwich (A r) (R.right.pull (E r)))
  have hVacuum : ‖pairWith (Records.swapLegs R) x.o‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    change ‖R.pair x.o z‖ ≤ 1 * ‖z‖
    rw [pairNorm, Cutoffs.vacuumNorm x.D]
  have hStep (r : ↥T.records) (B : Op K) (i : α) : ‖step r B i‖ ≤ ‖B‖ := by
    let J := unitaryOp (D₁ r i (t r)) * unitaryOp (W₁ i b₀)
    have hJ : ‖J‖ ≤ 1 := (norm_mul_le _ _).trans
      ((mul_le_mul (stationUnitaryNorm _) (stationUnitaryNorm _) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul _))
    exact (stationOrdinaryIdeal_sandwich_le _ hVacuum _).trans
      ((stationOrdinaryIdeal_sandwich_le J hJ _).trans (pullNorm R.right.toOperation B))
  have hFold (r : ↥T.records) (l : List α) (B : Op K) : ‖l.foldl (step r) B‖ ≤ ‖B‖ := by
    induction l generalizing B with
    | nil => exact le_rfl
    | cons i l ih => exact (ih (step r B i)).trans (hStep r B i)
  have hDistance : (∑ r : ↥T.records, |ordinary r.val - weight r.val|) ≤ δ := by
    calc
      _ = ∑ r : ↥T.records, |weight r.val - ordinary r.val| :=
        Finset.sum_congr rfl fun _ _ => abs_sub_comm _ _
      _ = pilotRecordDistance T weight ordinary :=
        Finset.sum_coe_sort T.records (fun r => |weight r - ordinary r|)
      _ ≤ δ := hWeight
  have hOp (E : ↥T.records → Op K) (hE : ∀ r, ‖E r‖ ≤ 1) :
      ‖(∑ r, slice E r) - ∑ r : ↥T.records, weight r.val • readout E r‖ ≤ ε + δ := by
    let M : Op K := ∑ r : ↥T.records, ordinary r.val • readout E r
    have hActual : ‖(∑ r, slice E r) - M‖ ≤ ε :=
      hWord (fun i r => (T.arms i r).stop) (fun i r => ⟨(T.arms i r).forward.le, le_rfl⟩)
        t ht E hE
    have hReplace : ‖M - ∑ r : ↥T.records, weight r.val • readout E r‖ ≤ δ := by
      simp only [M, ← Finset.sum_sub_distrib, ← sub_smul]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun r _ => ?_).trans hDistance)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) ((hFold r _ (E r)).trans (hE r))
    calc
      _ = ‖((∑ r, slice E r) - M) + (M - ∑ r : ↥T.records, weight r.val • readout E r)‖ := by
        rw [sub_add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add hActual hReplace)
  refine ⟨hOp, ?_⟩
  intro z hz
  let diff (r : ↥T.records) := ‖A r (R.pair x.o z)‖^2 - weight r.val
  let s (r : ↥T.records) : ℝ := if 0 ≤ diff r then 1 else -1
  let E (r : ↥T.records) : Op K := s r • (1 : Op K)
  let P : Op K := (∑ r, slice E r) - ∑ r : ↥T.records, weight r.val • readout E r
  have hs (r : ↥T.records) : s r * diff r = |diff r| := by
    by_cases hSign : 0 ≤ diff r
    · simp only [s, ite_eq_left hSign, one_mul, abs_of_nonneg hSign]
    · simp only [s, ite_eq_right hSign, neg_one_mul, abs_of_neg (lt_of_not_ge hSign)]
  have hE (r : ↥T.records) : ‖E r‖ ≤ 1 := by
    have hSign : ‖s r‖ = 1 := by
      by_cases hSign : 0 ≤ diff r
      · simp only [s, ite_eq_left hSign, norm_one]
      · simp only [s, ite_eq_right hSign, norm_neg, norm_one]
    change ‖s r • (1 : Op K)‖ ≤ _
    rw [norm_smul, hSign, one_mul]
    exact ContinuousLinearMap.norm_id_le
  have hOne (r : ↥T.records) (i : α) : step r 1 i = 1 := by
    apply operatorDiag
    intro u
    simp only [step, stationVacuum, sandwichEntry, R.right.total, one_apply_eq_self,
      inner_self_eq_norm_sq_to_K]
    change (↑‖D₁ r i (t r) (W₁ i b₀ (R.pair x.o u))‖ : ℂ)^2 = _
    rw [(D₁ r i (t r)).norm_map, (W₁ i b₀).norm_map, pairNorm, Cutoffs.vacuumNorm x.D, one_mul]
    rfl
  have hScale (r : ↥T.records) (i : α) : step r (E r) i = E r := by
    calc
      _ = s r • step r 1 i := by simp only [E, step, stationVacuum, ← Complex.coe_smul, map_smul]
      _ = _ := by rw [hOne]
  have hFoldScale (r : ↥T.records) (l : List α) : l.foldl (step r) (E r) = E r := by
    induction l with
    | nil => rfl
    | cons i l ih => rw [List.foldl_cons, hScale, ih]
  have hSliceEval (r : ↥T.records) :
      ⟪z, slice E r z⟫_ℂ = ((s r * ‖A r (R.pair x.o z)‖^2 : ℝ) : ℂ) := by
    simp only [slice, E, stationVacuum, ← Complex.coe_smul, map_smul, sandwichEntry,
      R.right.total, smul_apply, inner_smul_right, one_apply_eq_self, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_mul, Complex.ofReal_pow]
    rfl
  have hReadEval (r : ↥T.records) :
      ⟪z, (weight r.val • readout E r) z⟫_ℂ = ((s r * weight r.val : ℝ) : ℂ) := by
    rw [show readout E r = E r from hFoldScale r _]
    simp only [E, ← Complex.coe_smul, smul_apply, one_apply_eq_self, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hz, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_mul,
      Complex.ofReal_one, one_pow]
    ring
  have hEval : (⟪z, P z⟫_ℂ).re = ∑ r : ↥T.records, |diff r| := by
    simp only [P, sub_apply, inner_sub_right, sum_apply, inner_sum, hSliceEval, hReadEval,
      Complex.sub_re, Complex.re_sum, Complex.ofReal_re, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ => (mul_sub _ _ _).symm.trans (hs r)
  change (∑ r : ↥T.records, |diff r|) ≤ _
  rw [← hEval]
  calc
    _ ≤ ‖⟪z, P z⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ ‖z‖ * (‖P‖ * ‖z‖) := (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (P.le_opNorm z) (norm_nonneg _))
    _ ≤ ε + δ := by simp only [hz, mul_one, one_mul]; exact hOp E hE

end QG.Scalar.Measurements.Stations
