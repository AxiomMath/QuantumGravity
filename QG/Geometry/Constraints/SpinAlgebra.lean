import QG.Geometry.Constraints.Clifford

/-! The Lie algebra lift of skew frame matrices to real spinor coordinates. -/

noncomputable section

open Matrix

namespace QG.Geometry

open ScalarModel

/-- The spin representation of the frame connection in the +1/4 convention. -/
def spinLift (Ω : Mat3) : EndSpin :=
  (1 / 4 : ℝ) • ∑ a, ∑ b, Ω a b • (pauli a * pauli b)

theorem pauli_commutator (a b c : Axis) :
    pauli a * pauli b * pauli c - pauli c * (pauli a * pauli b) =
      (2 : ℝ) • (kr b c • pauli a - kr a c • pauli b) := calc
  _ = pauli a * (pauli b * pauli c + pauli c * pauli b) -
        (pauli a * pauli c + pauli c * pauli a) * pauli b := by noncomm_ring
  _ = _ := by
    rw [pauli_anticommute b c, pauli_anticommute a c]
    simp only [mul_smul_comm, smul_mul_assoc, mul_one, one_mul, smul_sub, smul_smul]

theorem skew_entry {Ω : Mat3} (hΩ : Ωᵀ = -Ω) (a b : Axis) :
    Ω b a = -Ω a b :=
  congrArg (fun A : Mat3 => A a b) hΩ

theorem sum_kr_smul {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (c : Axis) (f : Axis → V) : (∑ a, kr a c • f a) = f c := by
  simp [kr, ite_smul]

theorem spinLift_skew (Ω : Mat3) (hΩ : Ωᵀ = -Ω) : (spinLift Ω)ᵀ = -spinLift Ω := by
  simp only [spinLift, transpose_smul, transpose_sum, transpose_mul, pauli_transpose, ← smul_neg]
  congr 1
  rw [Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [skew_entry hΩ a b, neg_smul]

theorem spinLift_comm (Ω : Mat3) (hΩ : Ωᵀ = -Ω) (c : Axis) :
    spinLift Ω * pauli c - pauli c * spinLift Ω = ∑ a, Ω a c • pauli a := calc
  _ = (1 / 4 : ℝ) • ∑ a, ∑ b, Ω a b •
        ((2 : ℝ) • (kr b c • pauli a - kr a c • pauli b)) := by
    simp only [spinLift, smul_mul_assoc, mul_smul_comm, ← smul_sub, Finset.sum_mul,
      Finset.mul_sum, ← Finset.sum_sub_distrib, pauli_commutator]
  _ = (1 / 2 : ℝ) •
      ((∑ a, ∑ b, kr b c • (Ω a b • pauli a)) -
        (∑ a, ∑ b, kr a c • (Ω a b • pauli b))) := by
    have h (a b : Axis) :
        Ω a b • ((2 : ℝ) • (kr b c • pauli a - kr a c • pauli b)) =
          (2 : ℝ) • (kr b c • (Ω a b • pauli a) - kr a c • (Ω a b • pauli b)) := by
      rw [smul_comm (Ω a b) (2 : ℝ), smul_sub,
        smul_comm (Ω a b) (kr b c), smul_comm (Ω a b) (kr a c)]
    simp only [h, ← Finset.smul_sum, smul_smul, Finset.sum_sub_distrib]
    norm_num
  _ = (1 / 2 : ℝ) • ((∑ a, Ω a c • pauli a) - ∑ a, Ω c a • pauli a) := by
    rw [Finset.sum_comm (f := fun a b => kr a c • (Ω a b • pauli b))]
    simp only [sum_kr_smul]
  _ = _ := by
    have h : (∑ a, Ω c a • pauli a) = -(∑ a, Ω a c • pauli a) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [skew_entry hΩ a c, neg_smul]
    rw [h, sub_neg_eq_add, ← two_smul ℝ, smul_smul]
    norm_num

theorem spinLift_bracket (Ω Λ : Mat3) (hΩ : Ωᵀ = -Ω) (_hΛ : Λᵀ = -Λ) :
    spinLift Ω * spinLift Λ - spinLift Λ * spinLift Ω = spinLift (Ω * Λ - Λ * Ω) := by
  have comm_mul (X Y Z : EndSpin) :
      X * (Y * Z) - (Y * Z) * X = (X * Y - Y * X) * Z + Y * (X * Z - Z * X) := by
    noncomm_ring
  have left :
      (∑ a, ∑ b, Λ a b • ((∑ c, Ω c a • pauli c) * pauli b)) =
        ∑ c, ∑ b, (Ω * Λ) c b • (pauli c * pauli b) := calc
    _ = ∑ a, ∑ b, ∑ c, (Ω c a * Λ a b) • (pauli c * pauli b) := by
      simp only [Finset.sum_mul, smul_mul_assoc, Finset.smul_sum, smul_smul]
      simp_rw [mul_comm (Λ _ _)]
    _ = ∑ a, ∑ c, ∑ b, (Ω c a * Λ a b) • (pauli c * pauli b) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, (Ω c a * Λ a b) • (pauli c * pauli b) := Finset.sum_comm
    _ = ∑ c, ∑ b, ∑ a, (Ω c a * Λ a b) • (pauli c * pauli b) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by simp only [← Finset.sum_smul, Matrix.mul_apply]
  have right :
      (∑ a, ∑ b, Λ a b • (pauli a * (∑ c, Ω c b • pauli c))) =
        -(∑ a, ∑ c, (Λ * Ω) a c • (pauli a * pauli c)) := calc
    _ = ∑ a, ∑ b, ∑ c, (Λ a b * Ω c b) • (pauli a * pauli c) := by
      simp only [Finset.mul_sum, mul_smul_comm, Finset.smul_sum, smul_smul]
    _ = ∑ a, ∑ c, ∑ b, (Λ a b * Ω c b) • (pauli a * pauli c) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      simp only [← Finset.sum_neg_distrib, Matrix.mul_apply, Finset.sum_smul]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ =>
        Finset.sum_congr rfl fun b _ => ?_
      rw [skew_entry hΩ b c, mul_neg, neg_smul]
  calc
    _ = (1 / 4 : ℝ) • ∑ a, ∑ b, Λ a b •
        ((∑ c, Ω c a • pauli c) * pauli b + pauli a * (∑ c, Ω c b • pauli c)) := by
      rw [show spinLift Λ = (1 / 4 : ℝ) • ∑ a, ∑ b, Λ a b • (pauli a * pauli b) from rfl]
      simp only [smul_mul_assoc, mul_smul_comm, ← smul_sub, Finset.sum_mul,
        Finset.mul_sum, ← Finset.sum_sub_distrib, comm_mul, spinLift_comm Ω hΩ]
    _ = _ := by
      rw [show (∑ a, ∑ b, Λ a b •
          ((∑ c, Ω c a • pauli c) * pauli b + pauli a * (∑ c, Ω c b • pauli c))) =
          (∑ a, ∑ b, Λ a b • ((∑ c, Ω c a • pauli c) * pauli b)) +
          ∑ a, ∑ b, Λ a b • (pauli a * (∑ c, Ω c b • pauli c)) by
            simp only [smul_add, Finset.sum_add_distrib]]
      rw [left, right, ← sub_eq_add_neg]
      simp only [spinLift, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]

theorem spinPair_sub (v : Spinor) (A B : EndSpin) :
    spinPair v (A - B) v = spinPair v A v - spinPair v B v := by
  simp only [sub_eq_add_neg, spinPair_add, spinPair_neg]

theorem spinPair_sum {ι : Type*} (s : Finset ι) (A : ι → EndSpin) (v : Spinor) :
    spinPair v (∑ i ∈ s, A i) v = ∑ i ∈ s, spinPair v (A i) v := by
  simp only [spinPair, Matrix.sum_mulVec, dotProduct_sum]

theorem kr_symm (i j : Axis) : kr i j = kr j i := by
  simp [kr, eq_comm]

theorem sum_kr_mul (c : Axis) (f : Axis → ℝ) :
    (∑ a, kr a c * f a) = f c := by
  simp [kr, ite_mul]

theorem spinLift_pair (Ω : Mat3) (hΩ : Ωᵀ = -Ω) (v : Spinor) (i j : Axis) :
    spinPair v ((kr i j • (1 : EndSpin) - pauli i * pauli j) * spinLift Ω) v =
      Ω i j * (v ⬝ᵥ v) / 2 := by
  have pair_term (a b : Axis) :
      spinPair v ((kr i j • (1 : EndSpin) - pauli i * pauli j) * (pauli a * pauli b)) v =
        (kr i a * kr j b - kr i b * kr j a) * (v ⬝ᵥ v) := by
    simp only [sub_mul, smul_mul_assoc, one_mul, spinPair_sub, spinPair_smul,
      spinPair_pauli_mul, ← mul_assoc, spinPair_pauli_four]
    ring
  calc
    _ = (1 / 4 : ℝ) * ∑ a, ∑ b, Ω a b *
          ((kr i a * kr j b - kr i b * kr j a) * (v ⬝ᵥ v)) := by
      simp only [spinLift, mul_smul_comm, Finset.mul_sum, spinPair_smul, spinPair_sum, pair_term]
    _ = (1 / 4 : ℝ) *
        ((∑ a, ∑ b, kr a i * (kr b j * (Ω a b * (v ⬝ᵥ v)))) -
          (∑ a, ∑ b, kr a j * (kr b i * (Ω a b * (v ⬝ᵥ v))))) := by
      congr 1
      simp only [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [kr_symm a i, kr_symm b j, kr_symm a j, kr_symm b i]
      ring
    _ = _ := by
      simp only [← Finset.mul_sum, sum_kr_mul]
      rw [skew_entry hΩ i j]
      ring

end QG.Geometry
