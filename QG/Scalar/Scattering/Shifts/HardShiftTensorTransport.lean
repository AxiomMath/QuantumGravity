import QG.Scalar.Scattering.Shifts.HardShiftSpinMatrix
import Mathlib.LinearAlgebra.Matrix.Trace

/-! The Cartesian spin coefficients in the raising kernel act on
transverse, trace-free tensor fibres. Projecting the input coordinate
columns therefore leaves the canonical action unchanged. -/

noncomputable section

open Set
open scoped InnerProductSpace Matrix

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

private abbrev TensorMatrix := Matrix Axis Axis ℂ

private def hardShiftLinearMatrix (T : Space3 →ₗ[ℝ] Space3) : TensorMatrix :=
  Matrix.of fun i j => ((T (axis j) i : ℝ) : ℂ)

private def hardShiftTensorPart (f : Fibre) : TensorMatrix :=
  Matrix.of fun i j => f (tt i j)

private theorem hardShift_axis_expansion (w : Space3) : ∑ i, w i • axis i = w := by
  ext j
  change (∑ i, w i • axis i) j = w j
  simp [axis, Pi.single_apply, WithLp.ofLp_sum, Finset.sum_apply, mul_ite]

private theorem hardShiftLinearMatrix_comp (R T : Space3 →ₗ[ℝ] Space3) :
    hardShiftLinearMatrix (R.comp T) = hardShiftLinearMatrix R * hardShiftLinearMatrix T := by
  ext i j
  simp only [hardShiftLinearMatrix, Matrix.of_apply, LinearMap.comp_apply, Matrix.mul_apply,
    ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  congr 1
  calc
    _ = R (∑ k, T (axis j) k • axis k) i := by rw [hardShift_axis_expansion]
    _ = _ := by
      simp only [map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)

private theorem hardShiftScreenProjection_basis (p : Space3) (i j : Axis) :
    hardShiftScreenProjection p (axis j) i = (if i = j then 1 else 0) - p i * p j / ‖p‖ ^ 2 := by
  have h : ⟪p,axis j⟫_ℝ = p j := by
    rw [real_inner_comm]
    simp [axis, EuclideanSpace.inner_single_left]
  rw [hardShiftScreenProjection_apply, h]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, axis, PiLp.single_apply]
  ring

private theorem hardShiftProjection_symm (p : Space3) :
    (hardShiftLinearMatrix (hardShiftScreenProjection p))ᵀ =
      hardShiftLinearMatrix (hardShiftScreenProjection p) := by
  ext i j
  simp only [Matrix.transpose_apply, hardShiftLinearMatrix, Matrix.of_apply, hardShiftScreenProjection_basis]
  simp [eq_comm, mul_comm]

private theorem hardShiftProjection_mul {p : Space3} {f : Fibre} (hf : Screen p f) :
    hardShiftLinearMatrix (hardShiftScreenProjection p) * hardShiftTensorPart f =
      hardShiftTensorPart f := by
  ext i j
  simp only [hardShiftLinearMatrix, hardShiftTensorPart, Matrix.mul_apply, Matrix.of_apply,
    hardShiftScreenProjection_basis, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_pow, sub_mul, Finset.sum_sub_distrib]
  have h₁ : (∑ r, (((if i = r then 1 else 0 : ℝ) : ℂ)) * f (tt r j)) = f (tt i j) := by
    simp [apply_ite]
  have h₂ : (∑ r, (↑(p i) * ↑(p r) / (↑‖p‖ : ℂ) ^ 2) * f (tt r j)) = 0 := by
    calc
      _ = (↑(p i) / (↑‖p‖ : ℂ) ^ 2) * (∑ r, ↑(p r) * f (tt r j)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ => by ring
      _ = 0 := by rw [hf.2.2 j, mul_zero]
  rw [h₁,h₂,sub_zero]

private theorem hardShiftTensorPart_symm {p : Space3} {f : Fibre} (hf : Screen p f) :
    (hardShiftTensorPart f)ᵀ = hardShiftTensorPart f := by
  ext i j
  exact hf.1 j i

private theorem hardShiftTensor_mulProjection {p : Space3} {f : Fibre} (hf : Screen p f) :
    hardShiftTensorPart f * hardShiftLinearMatrix (hardShiftScreenProjection p) =
      hardShiftTensorPart f := by
  have h := congrArg Matrix.transpose (hardShiftProjection_mul hf)
  simpa only [Matrix.transpose_mul, hardShiftProjection_symm, hardShiftTensorPart_symm hf] using h

def hardShiftTransportFibre (T : Space3 →ₗ[ℝ] Space3) (f : Fibre) : Fibre :=
  Sum.elim (fun ij => (hardShiftLinearMatrix T * hardShiftTensorPart f *
    (hardShiftLinearMatrix T)ᵀ) ij.1 ij.2) (fun _ => f sc)

theorem hardShiftTransportFibre_tensor (T : Space3 →ₗ[ℝ] Space3) (f : Fibre) (a d : Axis) :
    hardShiftTransportFibre T f (tt a d) =
      ∑ i, ∑ j, ((T (axis i) a * T (axis j) d : ℝ) : ℂ) * f (tt i j) := by
  change (hardShiftLinearMatrix T * hardShiftTensorPart f * (hardShiftLinearMatrix T)ᵀ) a d = _
  simp only [Matrix.mul_apply, Matrix.transpose_apply, hardShiftLinearMatrix, hardShiftTensorPart,
    Matrix.of_apply, Finset.sum_mul, Complex.ofReal_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem hardShiftTransportFibre_projection (T : Space3 →ₗ[ℝ] Space3)
    {p : Space3} {f : Fibre} (hf : Screen p f) :
    hardShiftTransportFibre (T.comp (hardShiftScreenProjection p)) f = hardShiftTransportFibre T f := by
  ext s
  rcases s with ⟨a,d⟩ | ⟨⟩
  · change (hardShiftLinearMatrix (T.comp (hardShiftScreenProjection p)) * _ *
      (hardShiftLinearMatrix (T.comp (hardShiftScreenProjection p)))ᵀ) a d =
      (hardShiftLinearMatrix T * hardShiftTensorPart f * (hardShiftLinearMatrix T)ᵀ) a d
    rw [hardShiftLinearMatrix_comp, Matrix.transpose_mul, hardShiftProjection_symm,
      Matrix.mul_assoc (hardShiftLinearMatrix T), hardShiftProjection_mul hf, ← Matrix.mul_assoc,
      Matrix.mul_assoc (hardShiftLinearMatrix T), hardShiftTensor_mulProjection hf]
  · rfl

private theorem hardShiftProject_inner (p : Space3) (hp : p ≠ 0) (u v : Space3) :
    ⟪hardShiftScreenProjection p u,hardShiftScreenProjection p v⟫_ℝ =
      ⟪u,hardShiftScreenProjection p v⟫_ℝ := by
  rw [hardShiftScreenProjection_apply p u, inner_sub_left, real_inner_smul_left,
    hardShiftScreenProjection_orthogonal hp, mul_zero, sub_zero]

theorem hardShift_projectedTransport_gram (S Q P : Four) (hS : S ∈ futureCone)
    (hQ : Q ∈ futureCone) (hP : P ∈ futureCone) (n₀ n : Angle) (j : Fin 2) (u v : Space3)
    (hc : 1 + ⟪n₀.val,n.val⟫_ℝ ≠ 0) (hp : (boostTo S (restLeg S n₀.val j)).2 ≠ 0) :
    let p := (boostTo S (restLeg S n₀.val j)).2
    let T := hardShiftProjectedTransport S Q P hS hQ hP n₀ n j
    ⟪T u,T v⟫_ℝ = ⟪u,hardShiftScreenProjection p v⟫_ℝ := by
  let p := (boostTo S (restLeg S n₀.val j)).2
  let T := hardShiftProjectedTransport S Q P hS hQ hP n₀ n j
  have hnorm (w : Space3) : ‖T w‖ = ‖hardShiftScreenProjection p w‖ := by
    simp only [T, hardShiftProjectedTransport, LinearMap.comp_apply, hardShiftTransportLinear_apply]
    exact (hardShift_transport_screen S Q P hS hQ hP n₀ n j
      (hardShiftScreenProjection p w) hc (hardShiftScreenProjection_orthogonal hp w)).1
  have h := congrArg (fun a : ℝ => a^2) (hnorm (u+v))
  simp only [map_add, norm_add_sq_real, hnorm u, hnorm v] at h
  change ⟪T u,T v⟫_ℝ = _
  rw [← hardShiftProject_inner p hp u v]
  linarith only [h]

private theorem hardShiftTensorPart_transport (T : Space3 →ₗ[ℝ] Space3) (f : Fibre) :
    hardShiftTensorPart (hardShiftTransportFibre T f) =
      hardShiftLinearMatrix T * hardShiftTensorPart f * (hardShiftLinearMatrix T)ᵀ := rfl

private theorem hardShiftLinearMatrix_gram (T : Space3 →ₗ[ℝ] Space3) (p : Space3)
    (h : ∀ u v, ⟪T u,T v⟫_ℝ = ⟪u,hardShiftScreenProjection p v⟫_ℝ) :
    (hardShiftLinearMatrix T)ᵀ * hardShiftLinearMatrix T =
      hardShiftLinearMatrix (hardShiftScreenProjection p) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, hardShiftLinearMatrix, Matrix.of_apply,
    ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  congr 1
  calc
    _ = ⟪T (axis i),T (axis j)⟫_ℝ := by
      simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]
    _ = ⟪axis i,hardShiftScreenProjection p (axis j)⟫_ℝ := h _ _
    _ = _ := by simp [axis, EuclideanSpace.inner_single_left]

private def hardShiftNormalRow (q : Space3) : Matrix Unit Axis ℂ :=
  Matrix.of fun _ i => (q i : ℂ)

private theorem hardShiftNormalRow_mul (T : Space3 →ₗ[ℝ] Space3) (q : Space3)
    (h : ∀ u, ⟪q,T u⟫_ℝ = 0) : hardShiftNormalRow q * hardShiftLinearMatrix T = 0 := by
  ext a j
  simp only [Matrix.mul_apply, hardShiftNormalRow, hardShiftLinearMatrix, Matrix.of_apply,
    Matrix.zero_apply, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  rw [← Complex.ofReal_zero]
  congr 1
  simpa [PiLp.inner_apply, RCLike.inner_apply, mul_comm] using h (axis j)

theorem hardShiftTransportFibre_screen (T : Space3 →ₗ[ℝ] Space3) {p q : Space3}
    {f : Fibre} (hf : Screen p f)
    (hgram : ∀ u v, ⟪T u,T v⟫_ℝ = ⟪u,hardShiftScreenProjection p v⟫_ℝ)
    (hnormal : ∀ u, ⟪q,T u⟫_ℝ = 0) : Screen q (hardShiftTransportFibre T f) := by
  refine ⟨?_, ?_, ?_⟩
  · have hs : (hardShiftTensorPart (hardShiftTransportFibre T f))ᵀ =
        hardShiftTensorPart (hardShiftTransportFibre T f) := by
      rw [hardShiftTensorPart_transport, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_mul, hardShiftTensorPart_symm hf, Matrix.mul_assoc]
    intro i j
    exact congrArg (fun M : TensorMatrix => M j i) hs
  · change (hardShiftTensorPart (hardShiftTransportFibre T f)).trace = 0
    rw [hardShiftTensorPart_transport, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      hardShiftLinearMatrix_gram T p hgram, hardShiftProjection_mul hf]
    exact hf.2.1
  · intro j
    have ht : hardShiftNormalRow q * hardShiftTensorPart (hardShiftTransportFibre T f) = 0 := by
      rw [hardShiftTensorPart_transport, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        hardShiftNormalRow_mul T q hnormal, Matrix.zero_mul, Matrix.zero_mul]
    exact congrArg (fun M : Matrix Unit Axis ℂ => M () j) ht

private theorem hardShiftPairFibre_trace (f g : Fibre) :
    Boson.pairFibre f g = ((hardShiftTensorPart f)ᴴ * hardShiftTensorPart g).trace +
      star (f sc) * g sc := by
  rw [Boson.pairFibre, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_unique, hardShiftTensorPart, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply, sc, tt, starRingEnd_apply]
  rw [Finset.sum_comm]

private theorem hardShiftLinearMatrix_real (T : Space3 →ₗ[ℝ] Space3) :
    (hardShiftLinearMatrix T)ᴴ = (hardShiftLinearMatrix T)ᵀ := by
  ext i j
  simp [hardShiftLinearMatrix]

theorem hardShiftTransportFibre_pair (T : Space3 →ₗ[ℝ] Space3) {p : Space3}
    (f : Fibre) {g : Fibre} (hg : Screen p g)
    (hgram : ∀ u v, ⟪T u,T v⟫_ℝ = ⟪u,hardShiftScreenProjection p v⟫_ℝ) :
    Boson.pairFibre (hardShiftTransportFibre T f) (hardShiftTransportFibre T g) =
      Boson.pairFibre f g := by
  let M := hardShiftLinearMatrix T
  let P := hardShiftLinearMatrix (hardShiftScreenProjection p)
  have hG : Mᵀ * M = P := hardShiftLinearMatrix_gram T p hgram
  have hM : Mᴴ = Mᵀ := hardShiftLinearMatrix_real T
  have hMt : (Mᵀ)ᴴ = M := by
    simpa only [Matrix.conjTranspose_conjTranspose] using congrArg Matrix.conjTranspose hM.symm
  rw [hardShiftPairFibre_trace, hardShiftPairFibre_trace,
    hardShiftTensorPart_transport, hardShiftTensorPart_transport]
  congr 1
  change ((M * hardShiftTensorPart f * Mᵀ)ᴴ * (M * hardShiftTensorPart g * Mᵀ)).trace = _
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hM, hMt]
  calc
    _ = (M * (hardShiftTensorPart f)ᴴ * (Mᵀ * M) * hardShiftTensorPart g * Mᵀ).trace := by
      simp only [Matrix.mul_assoc]
    _ = (M * (hardShiftTensorPart f)ᴴ * hardShiftTensorPart g * Mᵀ).trace := by
      rw [hG, Matrix.mul_assoc (M * (hardShiftTensorPart f)ᴴ) P, hardShiftProjection_mul hg]
    _ = _ := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hG]
      calc
        _ = (hardShiftTensorPart g * (P * (hardShiftTensorPart f)ᴴ)).trace :=
          Matrix.trace_mul_comm _ _
        _ = _ := by rw [← Matrix.mul_assoc, hardShiftTensor_mulProjection hg, Matrix.trace_mul_comm]

end QG.Scalar.Scattering
