import QG.Scalar.Scattering.Products.FieldRemoveMiddle
import QG.Scalar.Scattering.Products.FieldMiddleLevel

/-! The exact total-count shifts of the physical middle ladder. -/

noncomputable section

open scoped Classical Polynomial

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields

open private fieldRemove_block_zero fieldRemove_project from QG.Scalar.Scattering.Products.FieldRemoveMiddle

variable {H : Hilbert} {d : ℕ} (S : Sectors H) (e : Fin d → Amp)
  (he : ∀ i, Amplitude (e i))
  (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)

private theorem fieldMiddleCount_create_uncut {R m : ℕ} (hm : m ≤ R) (j : Fin d)
    {v : H.E} (hv : orderedCount S m v = v) :
    let T := relativeEntry_wickOccupationColumns S e he ho
    let C := relativeEntry_countMiddle T R j (fun _ => 1)
    orderedCount S (m+1) (C v) = C v := by
  intro T C
  let hK := relativeEntry_countProbe_memLp (he j) 0
  let A := relativeEntry_countAnnihilation S m hK
  have h : C (orderedCount S m v) = A.adjoint v :=
    DFunLike.congr_fun (relativeEntry_wickOccupation_uncutCreator S e he ho m R hm j) v
  rw [hv] at h
  have hInput : A.comp (orderedCount S (1+m)) = A :=
    ContinuousLinearMap.ext (relativeEntry_countAnnihilation_input S m hK)
  have hAdj := congrArg ContinuousLinearMap.adjoint hInput
  rw [ContinuousLinearMap.adjoint_comp, orderedCount_adjoint] at hAdj
  rw [h, Nat.add_comm m 1]
  exact DFunLike.congr_fun hAdj v

private theorem fieldMiddleCount_lower_uncut {R m : ℕ} (hm : m+1 ≤ R) (j : Fin d)
    {v : H.E} (hv : orderedCount S (m+1) v = v) :
    let T := relativeEntry_wickOccupationColumns S e he ho
    let C := relativeEntry_countMiddle T R j (fun _ => 1)
    orderedCount S m (C.adjoint v) = C.adjoint v := by
  intro T C
  have hC : C.adjoint v = fieldRemove S R (he j) v :=
    fieldRemove_middle_adjoint S e he ho R j (orderedLow_of_count S hm hv)
  rw [hC, fieldRemove_project S R m (he j), ite_eq_left (by omega : m ≤ R)]
  symm
  rw [fieldRemove, sum_apply, Finset.sum_eq_single_of_mem m
    (Finset.mem_range_succ_iff.mpr (by omega : m ≤ R))]
  intro n _ hn
  rw [← relativeEntry_countAnnihilation_input S n (relativeEntry_countProbe_memLp (he j) 0) v]
  change relativeEntry_countAnnihilation S n (relativeEntry_countProbe_memLp (he j) 0)
    (orderedCount S (1+n) v) = 0
  rw [← hv, orderedCount_count, ite_eq_right (by omega : 1+n ≠ m+1), map_zero]

private theorem fieldMiddleCount_vacuum_uncut (R : ℕ) (j : Fin d)
    {v : H.E} (hv : orderedCount S 0 v = v) :
    (relativeEntry_countMiddle (relativeEntry_wickOccupationColumns S e he ho) R j
      (fun _ => 1)).adjoint v = 0 := by
  rw [fieldRemove_middle_adjoint S e he ho R j (orderedLow_of_count S (Nat.zero_le R) hv),
    fieldRemove, sum_apply]
  exact Finset.sum_eq_zero fun n _ =>
    fieldRemove_block_zero S (by omega : 0 < 1+n) (he j) (orderedLow_of_count S le_rfl hv)

/-- The finite-mode number preserves each exact total count within the cutoff. -/
theorem fieldModeNumber_count {R m : ℕ} (hm : m ≤ R) {v : H.E} (hv : orderedCount S m v = v) :
    let T := relativeEntry_wickOccupationColumns S e he ho
    orderedCount S m (fieldModeNumber T R v) = fieldModeNumber T R v := by
  intro T
  simp only [fieldModeNumber, sum_apply, ContinuousLinearMap.comp_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases m with
  | zero =>
    rw [fieldMiddleCount_vacuum_uncut S e he ho R j hv, map_zero, map_zero]
  | succ m =>
    exact fieldMiddleCount_create_uncut S e he ho (by omega : m ≤ R) j
      (fieldMiddleCount_lower_uncut S e he ho hm j hv)

private theorem fieldModePolynomial_count {R m : ℕ} (hm : m ≤ R) (p : ℂ[X])
    {v : H.E} (hv : orderedCount S m v = v) :
    let T := relativeEntry_wickOccupationColumns S e he ho
    let P := Polynomial.aeval (fieldModeNumber T R) p
    orderedCount S m (P v) = P v := by
  intro T P
  let N := fieldModeNumber T R
  have hPow (i : ℕ) : orderedCount S m ((N ^ i) v) = (N ^ i) v := by
    induction i with
    | zero => simpa using hv
    | succ i hi =>
      rw [pow_succ']
      change orderedCount S m (N ((N ^ i) v)) = N ((N ^ i) v)
      exact fieldModeNumber_count S e he ho hm hi
  change orderedCount S m (Polynomial.aeval N p v) = Polynomial.aeval N p v
  rw [Polynomial.aeval_eq_sum_range]
  simp only [sum_apply, smul_apply, map_sum, map_smul, hPow]

private theorem fieldMiddleCount_low {r : ℕ} (A : Op H)
    (hA : ∀ m ≤ r, ∀ u : H.E, orderedCount S m u = u → orderedCount S m (A u) = A u)
    {v : H.E} (hv : v ∈ orderedLow S r) : A v ∈ orderedLow S r := by
  rw [← orderedLow_sum S hv, map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hmr := Finset.mem_range_succ_iff.mp hm
  exact orderedLow_of_count S hmr (hA m hmr _ (by rw [orderedCount_count, ite_eq_left rfl]))

/-- The finite-mode number preserves the total-count prefix. -/
theorem fieldModeNumber_low {R r : ℕ} (hr : r ≤ R) {v : H.E} (hv : v ∈ orderedLow S r) :
    fieldModeNumber (relativeEntry_wickOccupationColumns S e he ho) R v ∈ orderedLow S r :=
  fieldMiddleCount_low S _ (fun _ hm _ hu => fieldModeNumber_count S e he ho (hm.trans hr) hu) hv

/-- Every polynomial of the finite-mode number preserves the total-count prefix. -/
theorem fieldModePolynomial_low {R r : ℕ} (hr : r ≤ R) (p : ℂ[X])
    {v : H.E} (hv : v ∈ orderedLow S r) :
    Polynomial.aeval (fieldModeNumber (relativeEntry_wickOccupationColumns S e he ho) R) p v ∈
      orderedLow S r :=
  fieldMiddleCount_low S _ (fun _ hm _ hu => fieldModePolynomial_count S e he ho (hm.trans hr) p hu) hv

/-- The profiled middle creator raises total count by one. -/
theorem fieldMiddleCount_create (cap : ℕ) (j : Fin d) (F : ℕ → ℝ)
    (hF : ∀ k, cap < k → F k = 0) {m : ℕ} {v : H.E} (hv : orderedCount S m v = v) :
    let T := relativeEntry_wickOccupationColumns S e he ho
    let M := relativeEntry_countMiddle T cap j F
    orderedCount S (m+1) (M v) = M v := by
  intro T M
  have h := (fieldMiddleLevel_profile_orderedLow S e he ho m cap j F hF
    (orderedLow_of_count S le_rfl hv)).1
  change M v = _ at h
  rw [h]
  exact fieldMiddleCount_create_uncut S e he ho le_rfl j
    (fieldModePolynomial_count S e he ho le_rfl (fieldMiddlePolynomial m F) hv)

/-- The adjoint of the profiled middle creator lowers positive total count by one. -/
theorem fieldMiddleCount_adjoint (cap : ℕ) (j : Fin d) (F : ℕ → ℝ)
    (hF : ∀ k, cap < k → F k = 0) {m : ℕ} {v : H.E} (hv : orderedCount S (m+1) v = v) :
    let T := relativeEntry_wickOccupationColumns S e he ho
    let M := relativeEntry_countMiddle T cap j F
    orderedCount S m (M.adjoint v) = M.adjoint v := by
  intro T M
  have h := (fieldMiddleLevel_profile_orderedLow S e he ho (m+1) cap j F hF
    (orderedLow_of_count S le_rfl hv)).2
  change M.adjoint v = _ at h
  rw [h]
  exact fieldModePolynomial_count S e he ho (Nat.le_succ m) (fieldMiddlePolynomial (m+1) F)
    (fieldMiddleCount_lower_uncut S e he ho le_rfl j hv)

/-- The profiled middle adjoint kills vacuum count. -/
theorem fieldMiddleCount_adjoint_vacuum (cap : ℕ) (j : Fin d) (F : ℕ → ℝ)
    (hF : ∀ k, cap < k → F k = 0) {v : H.E} (hv : orderedCount S 0 v = v) :
    (relativeEntry_countMiddle (relativeEntry_wickOccupationColumns S e he ho) cap j F).adjoint v =
      0 := by
  rw [(fieldMiddleLevel_profile_orderedLow S e he ho 0 cap j F hF
    (orderedLow_of_count S le_rfl hv)).2, fieldMiddleCount_vacuum_uncut S e he ho 0 j hv, map_zero]

end QG.Scalar.Scattering
