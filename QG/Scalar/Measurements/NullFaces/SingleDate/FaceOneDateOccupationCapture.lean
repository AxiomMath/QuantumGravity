import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalOccupiedCapture

/-! One list for the full coherent count sectors, from its finite one-particle
Hilbert–Schmidt omission. -/

noncomputable section

open QG.ScalarModel QG.Recognition Set
open scoped ComplexOrder InnerProductSpace

namespace QG.Scalar.Laboratory

open QG.Scalar.Binding.PressureHardExterior (TensorModel tensorPower tensorPower_project)
open QG.Scalar.Evaporation (terminalSpan_compressed_rejection terminalCount_compressed_rejection)
open private rejected_sq_of_compressed from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalOccupiedCapture

variable {H : Hilbert}

/-- The squared omission bound of a single orthonormal occupied list
controls every vector of its full coherent ordered count sector.
The estimate is independent of the number of coherent columns. -/
theorem oneDate_occupied_count_rejected_sq (T : TensorModel H) {ι : Type*} [Fintype ι]
    (u : ι → H.E) (hu : Orthonormal ℂ u) {P Q : Op H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hSpan : ∀ v, Q v ∈ Submodule.span ℂ (Set.range u))
    {ε : ℝ} (hε : (∑ i, ‖u i - P (u i)‖ ^ 2) ≤ ε)
    (n : ℕ) (v : (T.carrier n).E) (hv : tensorPower T Q n v = v) :
    ‖v - tensorPower T P n v‖ ^ 2 ≤ (n : ℝ) * ε * ‖v‖ ^ 2 := by
  classical
  have hComp := (terminalSpan_compressed_rejection u hu hP hQ hSpan).trans
    (smul_le_smul_of_nonneg_right hε (zero_le_one : (0 : Op H) ≤ 1))
  exact rejected_sq_of_compressed (tensorPower_project T hQ n) (tensorPower_project T hP n)
    (terminalCount_compressed_rejection T hP hQ hComp n) v hv

/-- If the original count vector is only approximately captured by the
occupied list, its own coherent residual is added once. This allows an
entangled fixed-degree marker to enter by a norm approximation. -/
theorem oneDate_occupied_count_rejected_le (T : TensorModel H) {ι : Type*} [Fintype ι]
    (u : ι → H.E) (hu : Orthonormal ℂ u) {P Q : Op H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hSpan : ∀ v, Q v ∈ Submodule.span ℂ (Set.range u))
    {ε : ℝ} (hε : (∑ i, ‖u i - P (u i)‖ ^ 2) ≤ ε)
    (n : ℕ) (v : (T.carrier n).E) :
    ‖v - tensorPower T P n v‖ ≤
      ‖v - tensorPower T Q n v‖ + Real.sqrt ((n : ℝ) * ε) * ‖v‖ := by
  let A := tensorPower T Q n
  let B := tensorPower T P n
  have hA := tensorPower_project T hQ n
  have hB := tensorPower_project T hP n
  have hAA : A (A v) = A v := by
    rw [← mul_apply_eq_comp, hA.isIdempotentElem.eq]
  have hLoss := oneDate_occupied_count_rejected_sq T u hu hP hQ hSpan hε n (A v) hAA
  have hε₀ : 0 ≤ ε := (Finset.sum_nonneg fun i _ => sq_nonneg ‖u i - P (u i)‖).trans hε
  have hSq : ‖A v - B (A v)‖ ≤ Real.sqrt ((n : ℝ) * ε) * ‖A v‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rwa [mul_pow, Real.sq_sqrt (by positivity)]
  have hNormA : ‖A v‖ ≤ ‖v‖ := by simpa using A.le_of_opNorm_le hA.norm_le v
  have hNormB : ‖(1 - B : Op (T.carrier n)) (v - A v)‖ ≤ ‖v - A v‖ := by
    simpa using (1 - B).le_of_opNorm_le hB.one_sub.norm_le (v - A v)
  have he : v - B v = (1 - B : Op (T.carrier n)) (v - A v) + (A v - B (A v)) := by
    rw [sub_apply, one_apply_eq_self, map_sub]
    abel
  change ‖v - B v‖ ≤ ‖v - A v‖ + Real.sqrt ((n : ℝ) * ε) * ‖v‖
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add hNormB (hSq.trans
    (mul_le_mul_of_nonneg_left hNormA (Real.sqrt_nonneg _))))

/-- Sum the sector estimates in the fixed number graph. The squared graph
loss has one factor `M ε`, times the squared number-weight ceiling. -/
theorem oneDate_occupied_number_graph_rejected_sq (T : TensorModel H)
    {ι : Type*} [Fintype ι] (u : ι → H.E) (hu : Orthonormal ℂ u) {P Q : Op H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hSpan : ∀ v, Q v ∈ Submodule.span ℂ (Set.range u))
    {ε : ℝ} (hε : (∑ i, ‖u i - P (u i)‖ ^ 2) ≤ ε)
    (M m : ℕ) (v : ∀ n, (T.carrier n).E)
    (hv : ∀ n ≤ M, tensorPower T Q n (v n) = v n) :
    (∑ n ∈ Finset.range (M+1), ((1 + (n : ℝ)) ^ m * ‖v n - tensorPower T P n (v n)‖) ^ 2) ≤
      (((1 + (M : ℝ)) ^ m) ^ 2 * ((M : ℝ) * ε)) * ∑ n ∈ Finset.range (M+1), ‖v n‖ ^ 2 := by
  have hε₀ : 0 ≤ ε := (Finset.sum_nonneg fun i _ => sq_nonneg ‖u i - P (u i)‖).trans hε
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  have hnM : n ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  have hW : (1 + (n : ℝ)) ^ m ≤ (1 + (M : ℝ)) ^ m :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_left hnM 1) m
  have hLoss := oneDate_occupied_count_rejected_sq T u hu hP hQ hSpan hε n (v n) (hv n hnM)
  have hLoss' : ‖v n - tensorPower T P n (v n)‖ ^ 2 ≤ (M : ℝ) * ε * ‖v n‖ ^ 2 :=
    hLoss.trans (by gcongr)
  rw [mul_pow, mul_assoc]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hW 2) hLoss'
    (sq_nonneg _) (sq_nonneg _)


end QG.Scalar.Laboratory
