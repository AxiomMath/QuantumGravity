import QG.Geometry.Constraints.SpinDerivatives
import QG.Geometry.Constraints.SpinSquares

/-! The pointwise gravitational current divergence in a parallel spin frame. -/

noncomputable section

open Matrix

namespace QG.Geometry

open ScalarModel

def bivectorDensity (v : Function3) (e : Metric3) (i j : Axis) (x : Space3) : EndSpin :=
  ∑ a, ∑ b, (v x * e x i a * e x j b) • spinBivector a b

theorem spinBivector_swap (a b : Axis) : spinBivector b a = -spinBivector a b := by
  apply eq_neg_iff_add_eq_zero.mpr
  simp only [spinBivector, kr_symm b a]
  calc
    _ = (2 : ℝ) • (kr a b • (1 : EndSpin)) -
        (pauli a * pauli b + pauli b * pauli a) := by rw [two_smul]; abel
    _ = _ := by rw [smul_smul, pauli_anticommute, sub_self]

theorem spinBivector_transpose (a b : Axis) : (spinBivector a b)ᵀ = -spinBivector a b := calc
  _ = spinBivector b a := by
    simp only [spinBivector, transpose_sub, transpose_smul, transpose_one, transpose_mul,
      pauli_transpose, kr_symm b a]
  _ = _ := spinBivector_swap a b

theorem bivectorDensity_swap (v : Function3) (e : Metric3) (i j : Axis) (x : Space3) :
    bivectorDensity v e j i x = -bivectorDensity v e i j x := by
  simp only [bivectorDensity]
  rw [Finset.sum_comm (f := fun a b => (v x * e x j a * e x i b) • spinBivector a b)]
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [spinBivector_swap a b, smul_neg]
  congr 2
  ring

theorem bivectorDensity_transpose (v : Function3) (e : Metric3) (i j : Axis) (x : Space3) :
    (bivectorDensity v e i j x)ᵀ = -bivectorDensity v e i j x := by
  simp only [bivectorDensity, transpose_sum, transpose_smul, spinBivector_transpose,
    smul_neg, Finset.sum_neg_distrib]

theorem bivectorDensity_smooth {n : ℕ} {v : Function3} {e : Metric3}
    (hv : ContDiff ℝ n v) (he : MatSmooth n e) (i j : Axis) :
    MatSmooth n (bivectorDensity v e i j) := by
  intro r s
  simp only [bivectorDensity, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact ContDiff.sum fun a _ => ContDiff.sum fun b _ =>
    ((hv.mul (he i a)).mul (he j b)).mul contDiff_const

theorem spinPair_smooth {n : ℕ} {u w : SpinField} {A : Space3 → EndSpin}
    (hu : SpinSmooth n u) (hA : MatSmooth n A) (hw : SpinSmooth n w) :
    ContDiff ℝ n (fun y => spinPair (u y) (A y) (w y)) := by
  simp only [spinPair, dotProduct]
  exact ContDiff.sum fun r _ => (hu r).mul ((hA.mulVec hw) r)

theorem spinPair_mulVec_left (u w : Spinor) (B A : EndSpin) :
    spinPair (B *ᵥ u) A w = spinPair u (Bᵀ * A) w := by
  simp only [spinPair, ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec]
  exact dotProduct_comm _ _

theorem spinPair_mulVec_right (u w : Spinor) (A B : EndSpin) :
    spinPair u A (B *ᵥ w) = spinPair u (A * B) w := by
  simp only [spinPair, Matrix.mulVec_mulVec]

private theorem spinPair_add_left (u w z : Spinor) (A : EndSpin) :
    spinPair (u + w) A z = spinPair u A z + spinPair w A z := by
  simp only [spinPair, add_dotProduct]

private theorem spinPair_add_right (u w z : Spinor) (A : EndSpin) :
    spinPair u A (w + z) = spinPair u A w + spinPair u A z := by
  simp only [spinPair, Matrix.mulVec_add, dotProduct_add]

private theorem spinPair_sub_right (u w z : Spinor) (A : EndSpin) :
    spinPair u A (w - z) = spinPair u A w - spinPair u A z := by
  simp only [spinPair, Matrix.mulVec_sub, dotProduct_sub]

private theorem spinPair_sum_matrix {ι : Type*} (s : Finset ι) (A : ι → EndSpin)
    (u w : Spinor) : spinPair u (∑ a ∈ s, A a) w = ∑ a ∈ s, spinPair u (A a) w := by
  simp only [spinPair, Matrix.sum_mulVec, dotProduct_sum]

theorem partialD_spinPair_cov {Ω : Axis → Metric3} {u w : SpinField} {A : Space3 → EndSpin}
    (hu : SpinSmooth 1 u) (hA : MatSmooth 1 A) (hw : SpinSmooth 1 w)
    (i : Axis) (x : Space3) (hskew : (Ω i x)ᵀ = -Ω i x) :
    partialD (fun y => spinPair (u y) (A y) (w y)) i x =
      spinPair (covSpin Ω u i x) (A x) (w x) +
        spinPair (u x) (matD A i x +
          (spinLift (Ω i x) * A x - A x * spinLift (Ω i x))) (w x) +
        spinPair (u x) (A x) (covSpin Ω w i x) := by
  rw [partialD_spinPair hu hA hw]
  simp only [covSpin, spinPair_add_left, spinPair_add_right, spinPair_add, spinPair_mulVec_left,
    spinPair_mulVec_right, spinLift_skew _ hskew, neg_mul, sub_eq_add_neg, spinPair_neg]
  abel

theorem gravCurrent_eq_density (v : Function3) (e : Metric3) (Ω : Axis → Metric3) (ψ : SpinField)
    (i : Axis) (x : Space3) :
    gravCurrent v e Ω ψ i x =
      ∑ j, spinPair (ψ x) (bivectorDensity v e i j x) (covSpin Ω ψ j x) := by
  simp only [gravCurrent, bivectorDensity, spinPair_smul, spinPair_sum_matrix]

private theorem spinPair_bivector_square (U : Axis → Spinor) :
    (∑ a, ∑ b, spinPair (U a) (spinBivector a b) (U b)) = spinSquare U := by
  have hterm (a b : Axis) :
      spinPair (U a) (spinBivector a b) (U b) =
        kr a b * (U a ⬝ᵥ U b) - (pauli a *ᵥ U a) ⬝ᵥ (pauli b *ᵥ U b) := by
    have h := spinPair_mulVec_left (U a) (U b) (pauli a) (pauli b)
    rw [pauli_transpose] at h
    simp only [spinBivector, spinPair, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul]
    exact congrArg (fun t : ℝ => kr a b * (U a ⬝ᵥ U b) - t) h.symm
  simp only [hterm, Finset.sum_sub_distrib, spinSquare, pauliSum]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    simpa only [fun b => kr_symm b a] using sum_kr_mul a (fun b => U a ⬝ᵥ U b)
  · simp only [sum_dotProduct]
    simp only [dotProduct_sum]

private theorem sum_swap_pairs {V : Type*} [AddCommMonoid V] (f : Axis → Axis → Axis → Axis → V) :
    (∑ i, ∑ j, ∑ a, ∑ b, f i j a b) = ∑ a, ∑ b, ∑ i, ∑ j, f i j a b := calc
  _ = ∑ i, ∑ a, ∑ j, ∑ b, f i j a b := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  _ = ∑ a, ∑ i, ∑ j, ∑ b, f i j a b := Finset.sum_comm
  _ = ∑ a, ∑ i, ∑ b, ∑ j, f i j a b :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem density_pair_square (v : Function3) (e : Metric3) (W : Axis → Spinor)
    (x : Space3) :
    (∑ i, ∑ j, spinPair (W i) (bivectorDensity v e i j x) (W j)) =
      v x * spinSquare (fun a => ∑ i, e x i a • W i) := calc
  _ = v x * ∑ i, ∑ j, ∑ a, ∑ b, (e x i a * e x j b) * spinPair (W i) (spinBivector a b) (W j) := by
    simp only [bivectorDensity, spinPair_sum_matrix, spinPair_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  _ = v x * ∑ a, ∑ b, ∑ i, ∑ j, (e x i a * e x j b) * spinPair (W i) (spinBivector a b) (W j) := by
    rw [sum_swap_pairs]
  _ = _ := by
    rw [← spinPair_bivector_square]
    simp only [spinPair, sum_dotProduct, smul_dotProduct, smul_eq_mul]
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, dotProduct_sum, dotProduct_smul,
      smul_eq_mul, Finset.mul_sum, mul_assoc]

private theorem density_pair_curvature (v : Function3) (e : Metric3) (Ω : Axis → Metric3)
    (hskew : ∀ i x, (Ω i x)ᵀ = -Ω i x) (w : Spinor) (x : Space3) :
    (∑ i, ∑ j, spinPair w (bivectorDensity v e i j x)
      (spinLift (curvature Ω i j x) *ᵥ w)) =
      v x * ((∑ i, ∑ j, ∑ a, ∑ b, e x i a * e x j b * curvature Ω i j x a b) *
        (w ⬝ᵥ w) / 2) := by
  simp only [bivectorDensity, spinPair_sum_matrix, spinPair_mulVec_right, smul_mul_assoc,
    spinPair_smul, spinBivector, Finset.sum_mul, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [spinLift_pair _ (curvature_skew hskew i j x)]
  ring

private theorem density_pair_second (v : Function3) (e : Metric3) (Ω : Axis → Metric3)
    (ψ : SpinField) (hΩ : ∀ i, MatSmooth 1 (Ω i))
    (hskew : ∀ i x, (Ω i x)ᵀ = -Ω i x) (hψ : SpinSmooth 2 ψ) (x : Space3) :
    (∑ i, ∑ j, spinPair (ψ x) (bivectorDensity v e i j x)
      (covSpin Ω (covSpin Ω ψ j) i x)) =
      (∑ i, ∑ j, spinPair (ψ x) (bivectorDensity v e i j x)
        (spinLift (curvature Ω i j x) *ᵥ ψ x)) / 2 := by
  have hswap :
      (∑ i, ∑ j, spinPair (ψ x) (bivectorDensity v e i j x) (covSpin Ω (covSpin Ω ψ j) i x)) =
        -(∑ i, ∑ j, spinPair (ψ x) (bivectorDensity v e i j x) (covSpin Ω (covSpin Ω ψ i) j x)) := by
    rw [Finset.sum_comm (f := fun i j =>
      spinPair (ψ x) (bivectorDensity v e i j x) (covSpin Ω (covSpin Ω ψ j) i x))]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [bivectorDensity_swap v e i j x, spinPair_neg]
  simp only [← covSpin_comm hΩ hskew hψ, spinPair_sub_right, Finset.sum_sub_distrib]
  linarith

theorem gravCurrent_divergence {v : Function3} {e : Metric3} {Ω : Axis → Metric3} {ψ : SpinField}
    (hv : ContDiff ℝ 1 v) (he : MatSmooth 1 e) (hΩ : ∀ i, MatSmooth 1 (Ω i))
    (hskew : ∀ i x, (Ω i x)ᵀ = -Ω i x)
    (hψ : ∀ r, ContDiff ℝ 2 (fun x => ψ x r))
    (parallel : ∀ j x, (∑ i, (matD (bivectorDensity v e i j) i x +
        (spinLift (Ω i x) * bivectorDensity v e i j x -
          bivectorDensity v e i j x * spinLift (Ω i x)))) = 0)
    (x : Space3) :
    divergence (gravCurrent v e Ω ψ) x =
      v x * (spinSquare (frameSpin e Ω ψ x) +
        (∑ i, ∑ j, ∑ a, ∑ b, e x i a * e x j b * curvature Ω i j x a b) *
          (ψ x ⬝ᵥ ψ x) / 4) := by
  have hψ₁ := SpinSmooth.of_le hψ (by decide : 1 ≤ 2)
  have hd (i : Axis) :
      partialD (gravCurrent v e Ω ψ i) i x =
        ∑ j, (spinPair (covSpin Ω ψ i x) (bivectorDensity v e i j x) (covSpin Ω ψ j x) +
          spinPair (ψ x) (matD (bivectorDensity v e i j) i x +
            (spinLift (Ω i x) * bivectorDensity v e i j x -
              bivectorDensity v e i j x * spinLift (Ω i x))) (covSpin Ω ψ j x) +
          spinPair (ψ x) (bivectorDensity v e i j x) (covSpin Ω (covSpin Ω ψ j) i x)) := by
    rw [funext (gravCurrent_eq_density v e Ω ψ i)]
    rw [partialD_sum _ (f := fun j y => spinPair (ψ y) (bivectorDensity v e i j y) (covSpin Ω ψ j y))
      (fun j _ => (spinPair_smooth hψ₁ (bivectorDensity_smooth hv he i j)
        (covSpin_smooth hΩ hψ j)).differentiable one_ne_zero x)]
    exact Finset.sum_congr rfl fun j _ => partialD_spinPair_cov hψ₁
      (bivectorDensity_smooth hv he i j) (covSpin_smooth hΩ hψ j) i x (hskew i x)
  have hzero :
      (∑ i, ∑ j, spinPair (ψ x) (matD (bivectorDensity v e i j) i x +
        (spinLift (Ω i x) * bivectorDensity v e i j x -
          bivectorDensity v e i j x * spinLift (Ω i x))) (covSpin Ω ψ j x)) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← spinPair_sum_matrix, parallel j x]
    simp [spinPair]
  simp only [divergence, hd, Finset.sum_add_distrib, hzero, add_zero,
    density_pair_square, density_pair_second v e Ω ψ hΩ hskew hψ,
    density_pair_curvature v e Ω hskew]
  unfold frameSpin
  ring

end QG.Geometry
