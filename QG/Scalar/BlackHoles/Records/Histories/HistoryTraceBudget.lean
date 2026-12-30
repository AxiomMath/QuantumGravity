import QG.Scalar.BlackHoles.Records.Histories.HistoryTrace

/-! The trace-norm budget of a batch of distinct history parents. -/

noncomputable section
open scoped Classical Matrix

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven

variable {d : Mesh} {F : Barrier} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

private theorem parentTraceNorm_zero {n : Type*} [Fintype n] [DecidableEq n] :
    matrixTraceNorm (0 : Matrix n n ℂ) = 0 := by
  obtain ⟨T, _, h⟩ := matrixTraceNorm_exists_test (0 : Matrix n n ℂ)
  simpa using h.symm

private theorem rawPrefix_traceNorm_le_scaled (z : Draw t) (π : Path t) (m : ℕ)
    (X : Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ) :
    matrixTraceNorm (prefixMatrix t z π m * X * (prefixMatrix t z π m)ᴴ) ≤
      continuationCount t m * matrixTraceNorm (prefixKraus t z π m * X * (prefixKraus t z π m)ᴴ) := by
  let N := continuationCount t m
  let A := prefixMatrix t z π m
  let K := prefixKraus t z π m
  have hN : 0 < N := by unfold N continuationCount; positivity
  have hK : K * X * Kᴴ = (N⁻¹ : ℝ) • (A * X * Aᴴ) := by
    simp only [K, A, N, prefixKraus, Matrix.conjTranspose_smul, star_trivial,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_two, inv_pow, Real.sq_sqrt hN.le]
  have hA : A * X * Aᴴ = (N : ℂ) • (K * X * Kᴴ) := by
    rw [hK, ← Complex.coe_smul, smul_smul, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hN.ne', Complex.ofReal_one, one_smul]
  change matrixTraceNorm (A * X * Aᴴ) ≤ N * matrixTraceNorm (K * X * Kᴴ)
  rw [hA]
  simpa only [Complex.norm_of_nonneg hN.le] using matrixTraceNorm_smul_le (N : ℂ) (K * X * Kᴴ)

private theorem selectedTerm_traceNorm_of_reached (z : Draw t) (π : Path t) {m e : ℕ}
    (he : prior t π m = e) (X : Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ) :
    matrixTraceNorm (selectedHistoryTerm t z π m e X) =
      matrixTraceNorm (prefixMatrix t z π m * X * (prefixMatrix t z π m)ᴴ) := by
  subst e
  simp only [selectedHistoryTerm]
  rfl

private theorem prefixTraceNorm_eq_of_agrees (z : Draw t) {π π' : Path t} {m : ℕ}
    (hm : m ≤ t.slots * t.rounds) (hp : ∀ j : t.Port, j.val < m → π j = π' j)
    (X : Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ) :
    matrixTraceNorm (prefixMatrix t z π m * X * (prefixMatrix t z π m)ᴴ) =
      matrixTraceNorm (prefixMatrix t z π' m * X * (prefixMatrix t z π' m)ᴴ) := by
  rw [← selectedTerm_traceNorm_of_reached t z π rfl,
    selectedHistoryTerm_eq_of_prefix_agrees t z hm hp,
    selectedTerm_traceNorm_of_reached t z π' (prior_eq_of_prefix_agrees t hp).symm]

/-- The sum of raw propagated prefix trace norms over a selected fixed-suffix
family obeys the normalized Kraus budget. -/
theorem prefixTraceNorm_sum_le_of_fixed_suffix (hR : 0 < R) (z : Draw t) (S : Finset (Path t))
    {m : ℕ} (hm : m ≤ t.slots * t.rounds) (τ : Path t)
    (hS : ∀ π ∈ S, ∀ j : t.Port, m ≤ j.val → π j = τ j)
    (X : Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ) :
    ∑ π ∈ S, matrixTraceNorm (prefixMatrix t z π m * X * (prefixMatrix t z π m)ᴴ) ≤
      matrixTraceNorm X := by
  let f (π : Path t) := matrixTraceNorm (prefixMatrix t z π m * X * (prefixMatrix t z π m)ᴴ)
  have hsel := history_sum_le_normalized_of_fixed_suffix t S hm τ hS f (fun _ => matrixTraceNorm_nonneg _)
    (fun _ _ hp => prefixTraceNorm_eq_of_agrees t z hm hp X)
  have hN : 0 < continuationCount t m := by unfold continuationCount; positivity
  refine hsel.trans ?_
  calc
    _ ≤ (∑ π : Path t, continuationCount t m *
        matrixTraceNorm (prefixKraus t z π m * X * (prefixKraus t z π m)ᴴ)) / continuationCount t m :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun π _ => rawPrefix_traceNorm_le_scaled t z π m X) hN.le
    _ = ∑ π : Path t, matrixTraceNorm (prefixKraus t z π m * X * (prefixKraus t z π m)ᴴ) := by
      rw [← Finset.mul_sum, mul_div_cancel_left₀ _ hN.ne']
    _ ≤ _ := prefixKraus_traceNorm_sum_le t hR z hm X

/-- The actual distinct parents at a common positive end share one trace-norm
budget. Replacing the last occupation by a common value gives a fixed-suffix
selection at the previous depth, without identifying distinct parents. -/
theorem selectedHistoryParentMatrix_traceNorm_sum_le_of_fixed_suffix (hR : 0 < R) (z : Draw t)
    (S : Finset (Path t)) (u : t.Port) {e : ℕ} (he : 0 < e) (τ : Path t)
    (hS : ∀ π ∈ S, ∀ j : t.Port, u.val + 1 ≤ j.val → π j = τ j)
    {a : Type*} [Fintype a] (X : a → Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ)
    (c : Path t → a → ℂ) (hc : ∀ π j, ‖c π j‖ ≤ 1) :
    ∑ k ∈ historyParentCounts t u e,
      matrixTraceNorm (selectedHistoryParentMatrix t z S u e k (fun π => ∑ j, c π j • X j)) ≤
        ∑ j, matrixTraceNorm (X j) := by
  let B := S.filter fun π => prior t π (u.val + 1) = e
  let edit (π : Path t) : Path t := Function.update π u (τ u)
  let P := B.image edit
  let f (j : a) (π : Path t) :=
    matrixTraceNorm (prefixMatrix t z π u.val * X j * (prefixMatrix t z π u.val)ᴴ)
  have hkeep (π : Path t) (j : t.Port) (hj : j.val < u.val) : π j = edit π j :=
    (Function.update_of_ne (ne_of_lt (show j < u from hj)) _ _).symm
  have hinj : Set.InjOn edit (↑B : Set (Path t)) := by
    intro π hπ π' hπ' h
    rw [Finset.mem_coe, Finset.mem_filter] at hπ hπ'
    have hag (j : t.Port) (hj : j ≠ u) : π j = π' j := by
      have hval := congrFun h j
      simpa only [edit, Function.update_of_ne hj] using hval
    have hprev := prior_eq_of_prefix_agrees t (fun j hj => hag j (ne_of_lt (show j < u from hj)))
    have hu : π u = π' u := historyParentLevel_injective t u e
      ((prior_eq_historyParentLevel t π u he hπ.2).symm.trans
        (hprev.trans (prior_eq_historyParentLevel t π' u he hπ'.2)))
    funext j
    by_cases hj : j = u
    · subst j
      exact hu
    · exact hag j hj
  have hP : ∀ π ∈ P, ∀ j : t.Port, u.val ≤ j.val → π j = τ j := by
    intro π hπ j hj
    obtain ⟨π', hπ', rfl⟩ := Finset.mem_image.mp hπ
    by_cases hju : j = u
    · subst j
      exact Function.update_self _ _ _
    · have hlt : u.val < j.val := lt_of_le_of_ne hj (fun heq => hju (Fin.ext heq.symm))
      rw [show edit π' j = π' j from Function.update_of_ne hju _ _]
      exact hS π' (Finset.mem_filter.mp hπ').1 j hlt
  have hterm (π : Path t) (k : Fin (s₀ + 1)) (hk : π u = k)
      (hend : prior t π (u.val + 1) = e) :
      matrixTraceNorm (selectedHistoryTerm t z π u.val (historyParentLevel t u e k)
        (∑ j, c π j • X j)) ≤ ∑ j, f j π := by
    have hp := (prior_eq_historyParentLevel t π u he hend).trans
      (congrArg (historyParentLevel t u e) hk)
    have hs : selectedHistoryTerm t z π u.val (historyParentLevel t u e k) (∑ j, c π j • X j) =
        ∑ j, c π j • selectedHistoryTerm t z π u.val (historyParentLevel t u e k) (X j) := by
      simp only [selectedHistoryTerm, dite_eq_left hp, Matrix.mul_sum, Matrix.sum_mul,
        Matrix.mul_smul, Matrix.smul_mul]
    rw [hs]
    refine (matrixTraceNorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (matrixTraceNorm_smul_le _ _).trans ?_
    rw [selectedTerm_traceNorm_of_reached t z π hp]
    exact mul_le_of_le_one_left (matrixTraceNorm_nonneg _) (hc π j)
  calc
    _ ≤ ∑ k ∈ historyParentCounts t u e, ∑ π ∈ S,
        if π u = k ∧ prior t π (u.val + 1) = e then ∑ j, f j π else 0 := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [selectedHistoryParentMatrix, selectedHistoryMatrix]
      refine (matrixTraceNorm_sum_le _ _).trans ?_
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun π _ => ?_
      by_cases hk : π u = k
      · by_cases hend : prior t π (u.val + 1) = e
        · simpa [hk, hend] using hterm π k hk hend
        · have hp : prior t π u.val ≠ historyParentLevel t u e k := by
            intro hp
            apply hend
            rw [prior_succ, hp, hk, historyParentLevel_sub]
          simp [hk, hend, selectedHistoryTerm, hp, parentTraceNorm_zero]
      · simp [hk]
    _ = ∑ π ∈ B, ∑ j, f j π := by
      rw [Finset.sum_comm]
      change _ = ∑ π ∈ S.filter (fun π => prior t π (u.val + 1) = e), ∑ j, f j π
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun π _ => ?_
      by_cases hend : prior t π (u.val + 1) = e
      · have hmem : π u ∈ historyParentCounts t u e :=
          (mem_historyParentCounts t u e _).mpr
            ((prior_eq_historyParentLevel t π u he hend) ▸ Nat.sub_le _ _)
        rw [Finset.sum_eq_single (π u)]
        · simp [hend]
        · exact fun k _ hk => by simp [hk.symm]
        · exact fun hn => (hn hmem).elim
      · simp [hend]
    _ = ∑ π ∈ P, ∑ j, f j π := by
      change _ = ∑ π ∈ B.image edit, ∑ j, f j π
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun j _ => ?_
      exact prefixTraceNorm_eq_of_agrees t z u.isLt.le (hkeep π) (X j)
    _ ≤ _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun j _ => prefixTraceNorm_sum_le_of_fixed_suffix t hR z P u.isLt.le τ hP _

/-- A single matrix used on every selected path gives the same aggregate bound
by its trace norm. -/
theorem selectedHistoryParentMatrix_traceNorm_sum_le_of_fixed_suffix_input (hR : 0 < R) (z : Draw t)
    (S : Finset (Path t)) (u : t.Port) {e : ℕ} (he : 0 < e) (τ : Path t)
    (hS : ∀ π ∈ S, ∀ j : t.Port, u.val + 1 ≤ j.val → π j = τ j)
    (X : Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ) :
    ∑ k ∈ historyParentCounts t u e,
      matrixTraceNorm (selectedHistoryParentMatrix t z S u e k (fun _ => X)) ≤ matrixTraceNorm X := by
  simpa using selectedHistoryParentMatrix_traceNorm_sum_le_of_fixed_suffix t hR z S u he τ hS
    (fun _ : Unit => X) (fun _ _ => 1) (by simp)

end QG.Scalar.Records
