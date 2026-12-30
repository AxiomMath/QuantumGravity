import QG.Recognition.Normal
import QG.Recognition.Normalize

/-! Free preparation of a fixed normal state and conditioning on an
event of positive probability, on the global algebras of the given spaces. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
namespace QG.Recognition
open ScalarModel

open scoped ComplexOrder

variable {H K : Hilbert} {n : ℕ} {T : Fin n → Fin n → Op K}

theorem readOne (ρ : Density H.E) : ρ.read 1 = 1 := by
  simpa only [Density.read, one_apply_eq_self, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_one, ← Complex.ofReal_pow] using
    (Complex.hasSum_ofReal.mpr ρ.trace_one).tsum_eq

def readFunctional (ρ : Density H.E) : Op H →L[ℂ] ℂ :=
  let L : Op H →ₗ[ℂ] ℂ := {
    toFun := ρ.read
    map_add' := readAdd ρ
    map_smul' := readScale ρ }
  L.mkContinuous 1 fun B => (readBound ρ B).trans_eq (one_mul _).symm

theorem scalarMatrixPositive (σ : Density K.E) (ht : MatrixPositive T) (z : Fin n → ℂ) :
    0 ≤ ∑ i, ∑ j, σ.read (T i j) * (conj (z i) * z j) := by
  have hs := hasSum_sum (s := Finset.univ) fun i _ => hasSum_sum (s := Finset.univ) fun j _ =>
    (readSum σ (T i j)).mul_right (conj (z i) * z j)
  apply hs.nonneg
  intro m
  have h := ht (fun i => z i • σ.vec m)
  simp only [map_smul, inner_smul_left, inner_smul_right] at h
  simpa only [mul_assoc, mul_left_comm, mul_comm] using h

theorem prepareCP (σ : Density K.E) (ht : MatrixPositive T) :
    MatrixPositive (H := H) (fun i j => σ.read (T i j) • (1 : Op H)) := by
  intro v
  simp only [smul_apply, one_apply_eq_self, inner_smul_right]
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ H.E
  have hs := hasSum_sum (s := Finset.univ) fun i _ => hasSum_sum (s := Finset.univ) fun j _ =>
    (b.hasSum_inner_mul_inner (v i) (v j)).mul_left (σ.read (T i j))
  apply hs.nonneg
  intro k
  simpa only [inner_conj_symm] using scalarMatrixPositive σ ht (fun i => ⟪b k, v i⟫_ℂ)

def prepare (H : Hilbert) (σ : Density K.E) : Channel H K where
  pull := (readFunctional σ).smulRight (1 : Op H)
  cp _ _ ht := prepareCP σ ht
  normal ρ := by
    refine ⟨σ.vec, σ.trace_one.summable, σ.trace_one.tsum_eq.le, fun B => ?_⟩
    change ρ.read (σ.read B • (1 : Op H)) = σ.read B
    rw [readScale, readOne, mul_one]
  total := by
    change σ.read 1 • (1 : Op H) = 1
    rw [readOne, one_smul]

theorem prepareReplacement (H : Hilbert) (σ : Density K.E) : Replacement (prepare H σ) σ :=
  fun _ => rfl

theorem operationMass (M : Operation H K) (ρ : Density H.E) :
    ∃ v : ℕ → K.E, HasSum (fun n => ‖v n‖ ^ 2) (M.probability ρ) ∧
      M.probability ρ ≤ 1 ∧ ∀ T, ρ.read (M.pull T) = ∑' n, ⟪v n, T (v n)⟫_ℂ := by
  obtain ⟨v, hs, hb, he⟩ := M.normal ρ
  have hm : M.probability ρ = ∑' n, ‖v n‖ ^ 2 := by
    rw [Operation.probability, he]
    simp only [one_apply_eq_self, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, ← Complex.ofReal_tsum, Complex.ofReal_re]
  exact ⟨v, hm.symm ▸ hs.hasSum, hm.trans_le hb, he⟩

theorem conditionalOfPositive (M : Operation H K) (ρ : Density H.E) (hp : 0 < M.probability ρ) :
    ∃ σ : Density K.E, M.conditionalState ρ σ := by
  obtain ⟨v, hs, _, he⟩ := operationMass M ρ
  let a := (Real.sqrt (M.probability ρ))⁻¹
  have ha : a ^ 2 * M.probability ρ = 1 := by
    unfold a
    rw [inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  let σ : Density K.E := {
    vec := fun n => (a : ℂ) • v n
    trace_one := by
      have h := hs.mul_left (a ^ 2)
      rw [ha] at h
      simpa only [normScaled] using h }
  refine ⟨σ, hp, fun T => ?_⟩
  rw [he, Complex.real_smul]
  simp only [σ, Density.read, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    tsum_mul_left, ← mul_assoc, ← sq]
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, mul_comm (M.probability ρ), ha,
    Complex.ofReal_one, one_mul]

end QG.Recognition
