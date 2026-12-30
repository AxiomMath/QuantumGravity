import QG.Scalar.BlackHoles.Microscopic.Partners.StationaryPartnerReduction

/-! Euclidean operator bounds for the vacuum-input columns of the original
and transmitted stationary contacts. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open WithLp
open scoped Classical Matrix BigOperators ComplexConjugate Matrix.Norms.L2Operator

namespace QG.Scalar.Microscopic

open private ordinaryResidual_bounds from QG.Scalar.BlackHoles.Microscopic.Partners.StationaryPartnerGates

section Finite

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Keep the full output and restrict the input of a finite contact to its
vacuum summand. -/
def stationaryVacuumColumns (M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) : Matrix (ι ⊕ κ) ι ℂ :=
  M.submatrix id Sum.inl

omit [DecidableEq κ] in
private theorem norm_le_one_of_gram (A : Matrix κ ι ℂ) (hA : Aᴴ * A = 1) : ‖A‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self A
  rw [hA] at h
  have hone : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => by simp
  nlinarith [norm_nonneg A]

private theorem norm_le_one_of_unitary (U : Matrix ι ι ℂ)
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) : ‖U‖ ≤ 1 :=
  norm_le_one_of_gram U (Matrix.mem_unitaryGroup_iff'.mp hU)

private def leftAxis : Matrix (ι ⊕ κ) ι ℂ :=
  fun i j => i.elim (fun i => (1 : Matrix ι ι ℂ) i j) (fun _ => 0)

private def rightAxis : Matrix (ι ⊕ κ) κ ℂ :=
  fun i j => i.elim (fun _ => 0) (fun i => (1 : Matrix κ κ ℂ) i j)

omit [DecidableEq κ] in
private theorem leftAxis_gram :
    (leftAxis (ι := ι) (κ := κ))ᴴ * leftAxis (ι := ι) (κ := κ) = 1 := by
  ext i j
  simp [leftAxis, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sum_type,
    Matrix.one_apply, eq_comm]

omit [DecidableEq ι] in
private theorem rightAxis_gram :
    (rightAxis (ι := ι) (κ := κ))ᴴ * rightAxis (ι := ι) (κ := κ) = 1 := by
  ext i j
  simp [rightAxis, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sum_type,
    Matrix.one_apply, eq_comm]

private theorem vacuumColumns_norm_le_blocks (M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) :
    ‖stationaryVacuumColumns M‖ ≤ ‖M.toBlocks₁₁‖ + ‖M.toBlocks₂₁‖ := by
  have hsplit : stationaryVacuumColumns M =
      (leftAxis * M.toBlocks₁₁ : Matrix (ι ⊕ κ) ι ℂ) +
        (rightAxis * M.toBlocks₂₁ : Matrix (ι ⊕ κ) ι ℂ) := by
    ext i j
    change M i (.inl j) = (∑ k : ι, leftAxis i k * M (.inl k) (.inl j)) +
      ∑ k : κ, rightAxis i k * M (.inr k) (.inl j)
    rcases i with i | i <;> simp [leftAxis, rightAxis, Matrix.one_apply]
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (Matrix.l2_opNorm_mul _ _).trans
      (by simpa using mul_le_mul_of_nonneg_right (norm_le_one_of_gram _ leftAxis_gram) (norm_nonneg _))
  · exact (Matrix.l2_opNorm_mul _ _).trans
      (by simpa using mul_le_mul_of_nonneg_right (norm_le_one_of_gram _ rightAxis_gram) (norm_nonneg _))

private theorem outgoingBlock_norm_le_one (M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ)
    (hM : M ∈ Matrix.unitaryGroup (ι ⊕ κ) ℂ) : ‖M.toBlocks₂₁‖ ≤ 1 := by
  have hright : ‖(rightAxis (ι := ι) (κ := κ))ᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]
    exact norm_le_one_of_gram _ rightAxis_gram
  have hleft : ‖(leftAxis (ι := ι) (κ := κ))‖ ≤ 1 := norm_le_one_of_gram _ leftAxis_gram
  let A : Matrix (ι ⊕ κ) ι ℂ := M * leftAxis
  have hread : M.toBlocks₂₁ = (rightAxis (ι := ι) (κ := κ))ᴴ * A := by
    ext i j
    simp [rightAxis, Matrix.mul_apply, Matrix.one_apply,
      Matrix.conjTranspose_apply, Fintype.sum_sum_type, Matrix.toBlocks₂₁]
    change M (.inr i) (.inl j) = ∑ u, M (.inr i) u * leftAxis u j
    simp [leftAxis, Matrix.one_apply, Fintype.sum_sum_type]
  have hmiddle : ‖A‖ ≤ 1 :=
    (Matrix.l2_opNorm_mul M (leftAxis (ι := ι) (κ := κ))).trans (by
      simpa using mul_le_mul (norm_le_one_of_unitary M hM) hleft (norm_nonneg _) zero_le_one)
  rw [hread]
  exact (Matrix.l2_opNorm_mul (rightAxis (ι := ι) (κ := κ))ᴴ A).trans
    (by simpa using mul_le_mul hright hmiddle (norm_nonneg A) zero_le_one)

private theorem mixedResidual_norm_le {c : ι → ℝ} (hc : ∀ i, c i ∈ Set.Icc 0 1)
    (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 1) :
    ‖contactZeroBlock (fun i => partnerResidual (c i) τ) U - contactZeroBlock c U‖ ≤
      Real.sqrt (1 - τ) := by
  let v (i : ι) : ℂ := ((partnerResidual (c i) τ - c i : ℝ) : ℂ)
  have hv : ‖Matrix.diagonal v‖ ≤ Real.sqrt (1 - τ) := by
    rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
    obtain ⟨h₀, h₁⟩ := partnerResidual_bounds (hc i) hτ
    simpa only [v, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h₀)] using h₁
  have hd : contactZeroBlock (fun i => partnerResidual (c i) τ) U - contactZeroBlock c U =
      Uᵀ * Matrix.diagonal v * U := by
    have hv' : Matrix.diagonal v =
        Matrix.diagonal (fun i => (partnerResidual (c i) τ : ℂ)) -
        Matrix.diagonal (fun i => (c i : ℂ)) := by
      rw [Matrix.diagonal_sub]
      congr 1
      funext i
      exact Complex.ofReal_sub _ _
    rw [hv', Matrix.mul_sub, Matrix.sub_mul]
    rfl
  have hleft : ‖Uᵀ * Matrix.diagonal v‖ ≤ Real.sqrt (1 - τ) :=
    (Matrix.l2_opNorm_mul _ _).trans (by
      simpa using mul_le_mul
        (norm_le_one_of_unitary _ (Matrix.transpose_mem_unitaryGroup_iff.mpr hU))
        hv (norm_nonneg _) zero_le_one)
  rw [hd]
  exact (Matrix.l2_opNorm_mul _ _).trans (by
    have h := mul_le_mul hleft (norm_le_one_of_unitary U hU) (norm_nonneg _) (Real.sqrt_nonneg _)
    simpa using h)

private theorem norm_toLp_conj {ν : Type*} [Fintype ν] (x : ν → ℂ) :
    ‖toLp 2 (fun k => conj (x k))‖ = ‖toLp 2 x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [EuclideanSpace.norm_sq_eq]

private theorem norm_matrix_conj_le {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℂ) :
    ‖A.map conj‖ ≤ ‖A‖ := by
  rw [Matrix.l2_opNorm_def (A.map conj)]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  let x' : β → ℂ := fun j => conj (ofLp x j)
  have he : (A.map conj) *ᵥ ofLp x = fun i => conj ((A *ᵥ x') i) := by
    funext i
    simp [Matrix.mulVec, dotProduct, x', map_sum, map_mul]
  change ‖toLp 2 ((A.map conj) *ᵥ ofLp x)‖ ≤ ‖A‖ * ‖x‖
  rw [he, norm_toLp_conj]
  have hx : ‖toLp 2 x'‖ = ‖x‖ := norm_toLp_conj (ofLp x)
  have h := A.l2_opNorm_mulVec (toLp 2 x')
  change ‖toLp 2 (A *ᵥ x')‖ ≤ ‖A‖ * ‖toLp 2 x'‖ at h
  rwa [hx] at h

omit [DecidableEq κ] in
private theorem vacuumColumns_adjoint_norm_le (M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) (hs : Mᵀ = M) :
    ‖stationaryVacuumColumns Mᴴ‖ ≤ ‖stationaryVacuumColumns M‖ := by
  have h : stationaryVacuumColumns Mᴴ = (stationaryVacuumColumns M).map conj := by
    ext i j
    change conj (M (.inl j) i) = conj (M i (.inl j))
    exact congrArg (fun N : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ => conj (N i (.inl j))) hs
  rw [h]
  exact norm_matrix_conj_le _

end Finite

variable {s : IdleLaw.Setting} {d : Mesh s}
variable (G : StationaryContactData d) (D : Allocation d) (F : Barrier)

private theorem stationaryReduced_vacuum_block {m : ℕ} {τ : ℝ} (hτ : τ ∈ Set.Icc 0 1) :
    (stationaryThinnedOrdinaryReduced G D F m τ).toBlocks₁₁ =
      contactZeroBlock (fun i => partnerResidual (ordinaryVacuumResidual D F m i) τ) (G.mix m) := by
  ext i j
  exact (stationaryThinnedOrdinaryReduced_vacuum G D F hτ i j).trans
    (stationaryPartnerReturn_entry G D F m τ i j)

private theorem stationaryReduced_original_vacuum_block (m : ℕ) :
    (stationaryOrdinaryReduced G D F m).toBlocks₁₁ =
      contactZeroBlock (ordinaryVacuumResidual D F m) (G.mix m) := by
  rw [← stationaryThinnedOrdinaryReduced_one G D F m, stationaryReduced_vacuum_block G D F (by simp)]
  have h (i : Fin (dimension d m)) :
      partnerResidual (ordinaryVacuumResidual D F m i) 1 = ordinaryVacuumResidual D F m i := by
    simp [partnerResidual, Real.sqrt_sq_eq_abs, abs_of_nonneg (ordinaryResidual_bounds D F m i).1]
  simp only [h]

/-- Both actual reduced stationary differences, restricted to their full
vacuum input, have Euclidean operator norm at most twice the square root
of the missing transmission. -/
theorem stationaryPartnerVacuum_bound {m : ℕ} (hm : main d m ∨ lowRange d m)
    {τ : ℝ} (hτ : τ ∈ Set.Icc 0 1) :
    ‖stationaryVacuumColumns
      (stationaryThinnedOrdinaryReduced G D F m τ - stationaryOrdinaryReduced G D F m)‖ ≤
      2 * Real.sqrt (1 - τ) ∧
    ‖stationaryVacuumColumns
      ((stationaryThinnedOrdinaryReduced G D F m τ)ᴴ - (stationaryOrdinaryReduced G D F m)ᴴ)‖ ≤
      2 * Real.sqrt (1 - τ) := by
  let T := stationaryThinnedOrdinaryReduced G D F m τ
  let M := stationaryOrdinaryReduced G D F m
  have hM := stationaryOrdinaryReduced_unitary G D F hm
  have hT := stationaryThinnedOrdinaryReduced_unitary G D F hm hτ
  have htop : (T - M).toBlocks₁₁ =
      contactZeroBlock (fun i => partnerResidual (ordinaryVacuumResidual D F m i) τ) (G.mix m) -
      contactZeroBlock (ordinaryVacuumResidual D F m) (G.mix m) := by
    change T.toBlocks₁₁ - M.toBlocks₁₁ = _
    rw [stationaryReduced_vacuum_block G D F hτ, stationaryReduced_original_vacuum_block G D F]
  have hbottom : (T - M).toBlocks₂₁ = ((Real.sqrt τ : ℂ) - 1) • M.toBlocks₂₁ := by
    ext b j
    change T (.inr b) (.inl j) - M (.inr b) (.inl j) =
      ((Real.sqrt τ : ℂ) - 1) * M (.inr b) (.inl j)
    have hr : T (.inr b) (.inl j) = (Real.sqrt τ : ℂ) * M (.inr b) (.inl j) :=
      stationaryThinnedOrdinaryReduced_outgoing G D F hτ b j
    rw [hr, sub_mul, one_mul]
  have hscalar : ‖(Real.sqrt τ : ℂ) - 1‖ ≤ Real.sqrt (1 - τ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr (by simpa using Real.sqrt_le_sqrt hτ.2)), neg_sub]
    exact (partnerTrigger_amplitude hτ).2
  have hf : ‖stationaryVacuumColumns (T - M)‖ ≤ 2 * Real.sqrt (1 - τ) := by
    refine (vacuumColumns_norm_le_blocks _).trans ?_
    rw [htop, hbottom, two_mul]
    refine add_le_add (mixedResidual_norm_le (ordinaryResidual_bounds D F m) _ (G.unitary m) hτ)
      ((norm_smul_le _ _).trans ?_)
    simpa using mul_le_mul hscalar (outgoingBlock_norm_le_one M hM.1)
      (norm_nonneg _) (Real.sqrt_nonneg _)
  refine ⟨hf, ?_⟩
  rw [← Matrix.conjTranspose_sub]
  exact (vacuumColumns_adjoint_norm_le _ (by rw [Matrix.transpose_sub, hT.2, hM.2])).trans hf


section Labels

open scoped Kronecker

private theorem norm_kronecker_one_le {α β Λ : Type*}
    [Fintype α] [Fintype β] [Fintype Λ] [DecidableEq Λ] (A : Matrix α β ℂ) :
    ‖A ⊗ₖ (1 : Matrix Λ Λ ℂ)‖ ≤ ‖A‖ := by
  rw [Matrix.l2_opNorm_def (A ⊗ₖ (1 : Matrix Λ Λ ℂ))]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  let slice (a : Λ) (j : β) : ℂ := ofLp x (j, a)
  let B : Matrix (α × Λ) (β × Λ) ℂ := A ⊗ₖ (1 : Matrix Λ Λ ℂ)
  have he (i : α) (a : Λ) : (B *ᵥ ofLp x) (i, a) = (A *ᵥ slice a) i := by
    simp [B, slice, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]
  change ‖toLp 2 (B *ᵥ ofLp x)‖ ≤ ‖A‖ * ‖x‖
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  calc
    _ = ∑ a, ‖toLp 2 (A *ᵥ slice a)‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, he]
      exact Finset.sum_comm
    _ ≤ ∑ a, (‖A‖ * ‖toLp 2 (slice a)‖) ^ 2 := by
      apply Finset.sum_le_sum
      intro a _
      have h := A.l2_opNorm_mulVec (toLp 2 (slice a))
      change ‖toLp 2 (A *ᵥ slice a)‖ ≤ ‖A‖ * ‖toLp 2 (slice a)‖ at h
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr h
    _ = (‖A‖ * ‖x‖) ^ 2 := by
      simp only [mul_pow, ← Finset.mul_sum, EuclideanSpace.norm_sq_eq,
        Fintype.sum_prod_type, slice]
      rw [Finset.sum_comm]

/-- Take the vacuum-input columns after replication on a finite carried
label type. -/
def stationaryLabeledVacuumColumns {ι κ Λ : Type*}
    (M : Matrix ((ι ⊕ κ) × Λ) ((ι ⊕ κ) × Λ) ℂ) : Matrix ((ι ⊕ κ) × Λ) (ι × Λ) ℂ :=
  M.submatrix id (fun (j, a) => (.inl j, a))

theorem stationaryLabeledVacuumColumns_norm_le {ι κ Λ : Type*}
    [Fintype ι] [Fintype κ] [Fintype Λ] [DecidableEq Λ] (M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) :
    ‖stationaryLabeledVacuumColumns (stationaryLabeledContact Λ M)‖ ≤
      ‖stationaryVacuumColumns M‖ :=
  norm_kronecker_one_le (stationaryVacuumColumns M)

private theorem stationaryLabeledContact_sub {α Λ : Type*} [DecidableEq Λ] (A B : Matrix α α ℂ) :
    stationaryLabeledContact Λ (A - B) = stationaryLabeledContact Λ A - stationaryLabeledContact Λ B := by
  ext ⟨i, a⟩ ⟨j, b⟩
  exact sub_mul (A i j) (B i j) ((1 : Matrix Λ Λ ℂ) a b)

private theorem stationaryLabeledContact_adjoint {α Λ : Type*} [DecidableEq Λ] (A : Matrix α α ℂ) :
    (stationaryLabeledContact Λ A)ᴴ = stationaryLabeledContact Λ Aᴴ := by
  simp [stationaryLabeledContact, Matrix.conjTranspose_kronecker]

theorem stationaryLabeledPartnerVacuum_bound {m : ℕ} (hm : main d m ∨ lowRange d m)
    {τ : ℝ} (hτ : τ ∈ Set.Icc 0 1) (Λ : Type*) [Fintype Λ] [DecidableEq Λ] :
    ‖stationaryLabeledVacuumColumns
      (stationaryLabeledContact Λ (stationaryThinnedOrdinaryReduced G D F m τ) -
        stationaryLabeledContact Λ (stationaryOrdinaryReduced G D F m))‖ ≤
      2 * Real.sqrt (1 - τ) ∧
    ‖stationaryLabeledVacuumColumns
      ((stationaryLabeledContact Λ (stationaryThinnedOrdinaryReduced G D F m τ))ᴴ -
        (stationaryLabeledContact Λ (stationaryOrdinaryReduced G D F m))ᴴ)‖ ≤
      2 * Real.sqrt (1 - τ) := by
  obtain ⟨hf, ha⟩ := stationaryPartnerVacuum_bound G D F hm hτ
  constructor
  · rw [← stationaryLabeledContact_sub]
    exact (stationaryLabeledVacuumColumns_norm_le _).trans hf
  · rw [stationaryLabeledContact_adjoint, stationaryLabeledContact_adjoint,
      ← stationaryLabeledContact_sub]
    exact (stationaryLabeledVacuumColumns_norm_le _).trans ha

end Labels

end QG.Scalar.Microscopic
