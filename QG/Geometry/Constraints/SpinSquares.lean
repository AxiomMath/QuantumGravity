import QG.Geometry.Constraints.SpinAlgebra

/-! Pointwise spinor squares in the energy identity. -/

noncomputable section

open Matrix

namespace QG.Geometry

open ScalarModel

def pauliSum (U : Axis → Spinor) : Spinor :=
  ∑ a, pauli a *ᵥ U a

def deformSpin (S : Mat3) (v : Spinor) (U : Axis → Spinor) (a : Axis) : Spinor :=
  U a + (1 / 2 : ℝ) • ∑ b, (S a b - S.trace / 2 * kr a b) • (pauli b *ᵥ v)

def spinSquare (U : Axis → Spinor) : ℝ :=
  (∑ a, U a ⬝ᵥ U a) - (pauliSum U) ⬝ᵥ (pauliSum U)

def matterSpin (b : ℝ) (a : Axis → ℝ) (v : Spinor) : Spinor :=
  b • v + ∑ k, a k • (pauli k *ᵥ v)

private theorem sum_kr_smul_left (a : Axis) (f : Axis → Spinor) :
    (∑ b, kr a b • f b) = f a := by
  simpa only [fun b => kr_symm b a] using sum_kr_smul a f

private theorem sum_kr_mul_left (a : Axis) (f : Axis → ℝ) :
    (∑ b, kr a b * f b) = f a := by
  simpa only [fun b => kr_symm b a] using sum_kr_mul a f

private theorem dot_add_self (v w : Spinor) :
    (v + w) ⬝ᵥ (v + w) = (v ⬝ᵥ v) + 2 * (v ⬝ᵥ w) + (w ⬝ᵥ w) := by
  simp only [add_dotProduct, dotProduct_add, dotProduct_comm w v]
  ring

private theorem dot_pauli_mulVec (v : Spinor) (i j : Axis) :
    (pauli i *ᵥ v) ⬝ᵥ (pauli j *ᵥ v) = kr i j * (v ⬝ᵥ v) := calc
  _ = spinPair v (pauli j * pauli i) v := by
    simpa only [spinPair, ← Matrix.mulVec_mulVec, pauli_transpose] using
      (Matrix.dotProduct_transpose_mulVec (pauli j) v (pauli i *ᵥ v)).symm
  _ = _ := by rw [spinPair_pauli_mul, kr_symm j i]

private theorem dot_pauli_sum (w v : Spinor) (c : Axis → ℝ) :
    w ⬝ᵥ (∑ b, c b • (pauli b *ᵥ v)) = ∑ b, c b * spinPair w (pauli b) v := by
  simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul, spinPair]

private theorem pauli_self_sum (v : Spinor) (c : Axis → ℝ) :
    (∑ b, c b • (pauli b *ᵥ v)) ⬝ᵥ (∑ b, c b • (pauli b *ᵥ v)) =
      (∑ b, (c b) ^ 2) * (v ⬝ᵥ v) := calc
  _ = ∑ b, ∑ d, kr b d * (c b * c d * (v ⬝ᵥ v)) := by
    simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, dot_pauli_mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
    rw [kr_symm d b]
    ring
  _ = _ := by simp only [sum_kr_mul_left, ← Finset.sum_mul, pow_two]

private theorem pauli_mixed_sum (U : Axis → Spinor) (v : Spinor) :
    pauliSum U ⬝ᵥ v = ∑ a, spinPair (U a) (pauli a) v := by
  simp only [pauliSum, sum_dotProduct, spinPair]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [dotProduct_comm (pauli a *ᵥ U a) v]
  simpa only [pauli_transpose] using Matrix.dotProduct_transpose_mulVec (pauli a) v (U a)

private theorem pauli_contract_vec (T : Mat3) (hT : T.IsSymm) (v : Spinor) :
    (∑ a, ∑ b, T a b • ((pauli a * pauli b) *ᵥ v)) = T.trace • v := by
  have swapped :
      (∑ a, ∑ b, T a b • ((pauli b * pauli a) *ᵥ v)) =
        ∑ a, ∑ b, T a b • ((pauli a * pauli b) *ᵥ v) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have h : T b a = T a b := congrArg (fun A : Mat3 => A a b) hT
    rw [h]
  have doubled :
      (∑ a, ∑ b, T a b • ((pauli a * pauli b) *ᵥ v)) +
        (∑ a, ∑ b, T a b • ((pauli b * pauli a) *ᵥ v)) = (2 : ℝ) • (T.trace • v) := calc
    _ = ∑ a, ∑ b, (2 : ℝ) • (kr a b • (T a b • v)) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [← smul_add, ← Matrix.add_mulVec, pauli_anticommute, Matrix.smul_mulVec,
        one_mulVec, ← smul_smul, smul_comm (T a b) (2 : ℝ), smul_comm (T a b) (kr a b)]
    _ = _ := by
      simp only [← Finset.smul_sum, sum_kr_smul_left, Matrix.trace, Matrix.diag, Finset.sum_smul]
  rw [swapped, ← two_smul ℝ] at doubled
  exact smul_right_injective Spinor (by norm_num : (2 : ℝ) ≠ 0) doubled

private def traceShift (S : Mat3) : Mat3 :=
  S - (S.trace / 2) • 1

private theorem traceShift_apply (S : Mat3) (a b : Axis) :
    traceShift S a b = S a b - S.trace / 2 * kr a b := by
  simp only [traceShift, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, kr]

private theorem traceShift_symm {S : Mat3} (hS : S.IsSymm) : (traceShift S).IsSymm := by
  change (S - (S.trace / 2) • 1)ᵀ = S - (S.trace / 2) • 1
  rw [transpose_sub, hS, transpose_smul, transpose_one]

private theorem trace_traceShift (S : Mat3) : (traceShift S).trace = -S.trace / 2 := by
  norm_num [traceShift, trace_sub, trace_smul, trace_one, Axis]
  ring

theorem pauliSum_deformSpin (S : Mat3) (hS : S.IsSymm) (v : Spinor) (U : Axis → Spinor) :
    pauliSum (deformSpin S v U) = pauliSum U - (S.trace / 4) • v := calc
  _ = pauliSum U + (1 / 2 : ℝ) •
      ∑ a, ∑ b, traceShift S a b • ((pauli a * pauli b) *ᵥ v) := by
    simp only [pauliSum, deformSpin, ← traceShift_apply, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_sum, Matrix.mulVec_mulVec, Finset.sum_add_distrib, ← Finset.smul_sum]
  _ = _ := by
    rw [pauli_contract_vec _ (traceShift_symm hS) v, trace_traceShift, smul_smul,
      sub_eq_add_neg, ← neg_smul]
    congr 2
    ring

private theorem traceShift_sq (S : Mat3) :
    (∑ a, ∑ b, (traceShift S a b) ^ 2) = dot3 S S - S.trace ^ 2 / 4 := by
  have row (a : Axis) :
      (∑ b, (traceShift S a b) ^ 2) =
        (∑ b, S a b * S a b) - S.trace * S a a + (S.trace / 2) ^ 2 := calc
    _ = ∑ b, (S a b * S a b - S.trace * (kr a b * S a b) +
          kr a b * (S.trace / 2) ^ 2) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases h : a = b <;> simp [traceShift_apply, kr, h] <;> ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_kr_mul_left]
  have htrace : (∑ a, S a a) = S.trace := rfl
  simp only [row, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, htrace]
  norm_num [dot3, Axis]
  ring

private theorem traceShift_mixed (S : Mat3) (v : Spinor) (U : Axis → Spinor) :
    (∑ a, ∑ b, traceShift S a b * spinPair (U a) (pauli b) v) =
      (∑ a, ∑ b, S a b * spinPair (U a) (pauli b) v) -
        S.trace / 2 * (pauliSum U ⬝ᵥ v) := by
  rw [pauli_mixed_sum]
  simp only [traceShift_apply, sub_mul, mul_assoc (S.trace / 2),
    Finset.sum_sub_distrib, ← Finset.mul_sum, sum_kr_mul_left]

theorem spinSquare_deformSpin (S : Mat3) (hS : S.IsSymm) (v : Spinor) (U : Axis → Spinor) :
    spinSquare (deformSpin S v U) =
      spinSquare U + (∑ a, ∑ b, S a b * spinPair (U a) (pauli b) v) +
        (dot3 S S - S.trace ^ 2 / 2) * (v ⬝ᵥ v) / 4 := by
  have row (a : Axis) : deformSpin S v U a ⬝ᵥ deformSpin S v U a =
      (U a ⬝ᵥ U a) + (∑ b, traceShift S a b * spinPair (U a) (pauli b) v) +
        (1 / 4 : ℝ) * ((∑ b, (traceShift S a b) ^ 2) * (v ⬝ᵥ v)) := by
    simp only [deformSpin, ← traceShift_apply, dot_add_self, dotProduct_smul, smul_dotProduct,
      smul_eq_mul]
    rw [pauli_self_sum, dot_pauli_sum]
    ring
  have hsum :
      (∑ a, deformSpin S v U a ⬝ᵥ deformSpin S v U a) =
        (∑ a, U a ⬝ᵥ U a) +
          ((∑ a, ∑ b, S a b * spinPair (U a) (pauli b) v) -
            S.trace / 2 * (pauliSum U ⬝ᵥ v)) +
          (1 / 4 : ℝ) * ((dot3 S S - S.trace ^ 2 / 4) * (v ⬝ᵥ v)) := by
    simp only [row, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      traceShift_sq, traceShift_mixed]
  simp only [spinSquare, pauliSum_deformSpin S hS, hsum, sub_eq_add_neg, ← neg_smul,
    dot_add_self, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

theorem matterSpin_square (b : ℝ) (a : Axis → ℝ) (v : Spinor) :
    matterSpin b a v ⬝ᵥ matterSpin b a v =
      (b ^ 2 + ∑ k, (a k) ^ 2) * (v ⬝ᵥ v) +
        2 * b * ∑ k, a k * spinPair v (pauli k) v := by
  simp only [matterSpin, dot_add_self, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [dot_pauli_sum, pauli_self_sum]
  ring

end QG.Geometry
