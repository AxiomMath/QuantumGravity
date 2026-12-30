import QG.Scalar.Measurements.Survey.Estimation.PilotCyclic

/-! Finite Fourier columns for a commuting family of unitaries. -/

noncomputable section

open QG.ScalarModel QG.Canonical

namespace QG.Scalar.Measurements.Stations

open private QG.Scalar.Laboratory.NativePilotAdmission.phase from QG.Scalar.Measurements.Survey.Apparatus.NativePilotFourier
open private pilotFourier pilot_fourier_parseval pilot_fourier_diff from
  QG.Scalar.Measurements.Survey.Estimation.PilotCyclic

set_option autoImplicit false

variable {H : Hilbert}

private theorem stationCentralPartition_one (U : Unitary H H) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (P : Fin n → Op H) (z : Fin n → ℂ),
      (∀ j, ‖z j‖ = 1) ∧
      (∀ v : H.E, ∑ j, ‖P j v‖ ^ 2 = ‖v‖ ^ 2) ∧
      (∀ T : Op H, Commute T (unitaryOp U) → ∀ j, Commute T (P j)) ∧
      ∀ v : H.E, ∑ j, ‖U (P j v) - z j • P j v‖ ^ 2 ≤ ε ^ 2 * ‖v‖ ^ 2 := by
  have hε2 : 0 < ε ^ 2 := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (4 / ε ^ 2)
  have hnR : (0 : ℝ) < n := lt_trans (by positivity) hn
  have hnNat : 0 < n := by exact_mod_cast hnR
  have hBound : 4 / (n : ℝ) ≤ ε ^ 2 := by
    rw [div_le_iff₀ hnR, mul_comm (ε ^ 2)]
    exact le_of_lt ((div_lt_iff₀ hε2).mp hn)
  let c : ℂ := ((Real.sqrt n : ℝ) : ℂ)⁻¹
  let Q (p : Fin n) : Op H := c • (unitaryOp U) ^ p.val
  let P (m : Fin n) : Op H :=
    c • ∑ p, QG.Scalar.Laboratory.NativePilotAdmission.phase m p • Q p
  have hEval (m : Fin n) (v : H.E) : P m v = pilotFourier (fun p => Q p v) m := by
    simp only [P, c, pilotFourier, smul_apply, sum_apply]
  have hNormPow (k : ℕ) (v : H.E) : ‖((unitaryOp U) ^ k) v‖ = ‖v‖ := by
    induction k with
    | zero => rw [pow_zero, one_apply_eq_self]
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact (U.norm_map _).trans ih
  have hScale : ‖c‖ ^ 2 = (n : ℝ)⁻¹ := by
    simp only [c, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hnR.le]
  have hQ (p : Fin n) (v : H.E) : ‖Q p v‖ = ‖c‖ * ‖v‖ := by
    simp only [Q, smul_apply, norm_smul, hNormPow]
  refine ⟨n, P, pilotCyclicOutcome, ?_, ?_, ?_, ?_⟩
  · intro m
    exact Complex.norm_exp_I_mul_ofReal _
  · intro v
    simp_rw [hEval]
    rw [pilot_fourier_parseval hnNat]
    simp only [hQ, mul_pow, hScale, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hnR.ne', one_mul]
  · intro T hT m
    exact (Commute.sum_right _ _ _ fun p _ =>
      ((hT.pow_right p.val).smul_right c).smul_right _).smul_right c
  · intro v
    let E (p : Fin n) := U (Q p v) - Q (finRotate n p) v
    have hRotate : pilotCyclicDiff 0 (fun p : Fin n => Q p v) =
        (fun p => Q (finRotate n p) v) := by
      funext p
      simp only [pilotCyclicDiff, zero_smul, sub_zero]
    have hShift (m : Fin n) :
        pilotFourier (fun p => Q (finRotate n p) v) m =
          pilotCyclicOutcome m • pilotFourier (fun p => Q p v) m := by
      simpa only [hRotate, sub_zero] using pilot_fourier_diff (fun p => Q p v) m 0
    have hDefect (m : Fin n) :
        U (P m v) - pilotCyclicOutcome m • P m v = pilotFourier E m := by
      rw [hEval, ← hShift]
      simp only [E, pilotFourier, map_smul, map_sum, smul_sub, Finset.sum_sub_distrib]
    let q : Fin n := ⟨n - 1, by omega⟩
    have hOff (p : Fin n) (hp : p ≠ q) : E p = 0 := by
      have hLt : p.val + 1 < n := by
        by_contra! hn'
        apply hp
        apply Fin.ext
        have hpLt := p.isLt
        change p.val = n - 1
        omega
      have hNext : (finRotate n p).val = p.val + 1 := by
        rw [pilot_finRotate_val, Nat.mod_eq_of_lt hLt]
      simp only [E, Q, smul_apply, map_smul, hNext, pow_succ', mul_apply_eq_comp]
      exact sub_self (c • U (((unitaryOp U) ^ p.val) v))
    have hEnd : ‖E q‖ ≤ 2 * (‖c‖ * ‖v‖) := calc
      _ ≤ ‖U (Q q v)‖ + ‖Q (finRotate n q) v‖ := norm_sub_le _ _
      _ = _ := by rw [U.norm_map, hQ, hQ, two_mul]
    calc
      _ = ∑ p, ‖E p‖ ^ 2 := by
        simp_rw [hDefect]
        exact pilot_fourier_parseval hnNat E
      _ = ‖E q‖ ^ 2 := by
        apply Finset.sum_eq_single_of_mem q (Finset.mem_univ q)
        intro p _ hp
        simp only [hOff p hp, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      _ ≤ (2 * (‖c‖ * ‖v‖)) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hEnd
      _ = (4 / (n : ℝ)) * ‖v‖ ^ 2 := by rw [mul_pow, mul_pow, hScale]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hBound (sq_nonneg _)

/-- A finite family of commuting unitaries admits common Fourier columns with exact
total squared norm and a uniform squared eigenvector error for each unitary. -/
theorem stationCentralPartition (s : Finset (Unitary H H))
    (hc : ∀ U ∈ s, ∀ V ∈ s, Commute (unitaryOp U) (unitaryOp V))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (ι : Type) (_ : Fintype ι) (P : ι → Op H),
      (∀ v : H.E, ∑ j, ‖P j v‖ ^ 2 = ‖v‖ ^ 2) ∧
      (∀ T : Op H, (∀ U ∈ s, Commute T (unitaryOp U)) → ∀ j, Commute T (P j)) ∧
      ∀ U ∈ s, ∃ z : ι → ℂ, (∀ j, ‖z j‖ = 1) ∧ ∀ v : H.E,
        ∑ j, ‖U (P j v) - z j • P j v‖ ^ 2 ≤ ε ^ 2 * ‖v‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Unit, inferInstance, fun _ => 1, ?_, ?_, ?_⟩
    · intro v
      simp only [one_apply_eq_self, Finset.sum_const, Finset.card_univ, Fintype.card_unit,
        one_smul]
    · exact fun T _ _ => Commute.one_right T
    · simp only [Finset.notMem_empty, false_implies, implies_true]
  | @insert U s hU ih =>
    obtain ⟨ι, hι, Q, hMassQ, hCommQ, hApproxQ⟩ :=
      ih (fun V hV W hW => hc V (Finset.mem_insert_of_mem hV) W (Finset.mem_insert_of_mem hW))
    let _ : Fintype ι := hι
    obtain ⟨n, P, z, hz, hMassP, hCommP, hApproxP⟩ := stationCentralPartition_one U hε
    let W (j : ι × Fin n) := P j.2 * Q j.1
    refine ⟨ι × Fin n, inferInstance, W, ?_, ?_, ?_⟩
    · intro v
      rw [Fintype.sum_prod_type]
      change (∑ i, ∑ j, ‖P j (Q i v)‖ ^ 2) = ‖v‖ ^ 2
      simp_rw [hMassP, hMassQ]
    · intro T hT j
      exact (hCommP T (hT U (Finset.mem_insert_self ..)) j.2).mul_right
        (hCommQ T (fun V hV => hT V (Finset.mem_insert_of_mem hV)) j.1)
    · intro V hV
      rcases Finset.mem_insert.mp hV with rfl | hV
      · refine ⟨fun k => z k.2, fun k => hz k.2, fun v => ?_⟩
        rw [Fintype.sum_prod_type]
        calc
          (∑ i, ∑ j, ‖V (P j (Q i v)) - z j • P j (Q i v)‖ ^ 2) ≤
              ∑ i, ε ^ 2 * ‖Q i v‖ ^ 2 := Finset.sum_le_sum fun i _ => hApproxP (Q i v)
          _ = _ := by rw [← Finset.mul_sum, hMassQ]
      · obtain ⟨w, hw, hApprox⟩ := hApproxQ V hV
        have hVP := hCommP (unitaryOp V)
          (hc V (Finset.mem_insert_of_mem hV) U (Finset.mem_insert_self ..))
        refine ⟨fun k => w k.1, fun k => hw k.1, fun v => ?_⟩
        have hError (i : ι) (j : Fin n) :
            V (W (i, j) v) - w i • W (i, j) v = P j (V (Q i v) - w i • Q i v) := by
          have he := DFunLike.congr_fun (hVP j).eq (Q i v)
          change V (P j (Q i v)) = P j (V (Q i v)) at he
          change V (P j (Q i v)) - w i • P j (Q i v) = _
          rw [he, map_sub, map_smul]
        rw [Fintype.sum_prod_type]
        simp_rw [hError, hMassP]
        exact hApprox v

end QG.Scalar.Measurements.Stations
