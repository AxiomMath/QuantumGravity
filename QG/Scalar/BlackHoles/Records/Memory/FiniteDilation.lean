import QG.Scalar.BlackHoles.Records.Memory.Reference
import QG.Scalar.BlackHoles.Records.Memory.Spectral

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records
open QG.ScalarModel QG.Witness QG.Recognition

variable {α β : Type} [Fintype α] [Fintype β] [Nonempty α]

/-- The normalized Choi spectral ensemble realizes a channel by an isometry with finite environment. -/
theorem finite_channel_isometry (A : Channel (Register α) (Register β)) :
    ∃ (n : ℕ) (M : Hilbert) (J : Split (Register β) (Dits n) M)
      (V : Iso (Register α) M), ∀ T, A.pull T = isometry V (J.left.pull T) := by
  obtain ⟨σ, hσ, _⟩ := extendedState A (bellDensity α)
  have hblock (T : Op (Register β)) (j k : α) :
      ⟪ket j, A.pull T (ket k)⟫_ℂ = (Fintype.card α : ℂ) * σ.read (unitBlock j k T) := by
    rw [← show block σ j k T = σ.read (unitBlock j k T) from (readBlock σ j k T).symm,hσ]
    exact bell_block j k (A.pull T)
  let : FiniteDimensional ℂ (joint (Register β) α).E := choi_finite α β
  obtain ⟨e, p, hp, _, hspec⟩ := finiteSpectral (H := joint (Register β) α) σ
  let n := Module.finrank ℂ (joint (Register β) α).E
  obtain ⟨M, ⟨J⟩⟩ := hasSplit (Register β) (Dits n)
  let c (i : Fin n) := Real.sqrt (p i * Fintype.card α)
  let q (i : Fin n) (j : α) : (Register β).E := (c i : ℂ) • e i j
  let w (j : α) : M.E := ∑ i : Fin n, J.pair (q i j) (ket i)
  have hmatrix (T : Op (Register β)) (j k : α) :
      ⟪w j, J.left.pull T (w k)⟫_ℂ = ⟪ket j, A.pull T (ket k)⟫_ℂ := by
    calc
      _ = ∑ i : Fin n, ⟪q i j, T (q i k)⟫_ℂ := by
        simp only [w, map_sum, J.first, sum_inner, inner_sum, J.inner]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single i]
        · rw [ket_inner, ite_eq_left rfl, mul_one]
        · intro k _ hki
          rw [ket_inner, ite_eq_right hki, mul_zero]
        · simp
      _ = (Fintype.card α : ℂ) * σ.read (unitBlock j k T) := by
        rw [hspec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hc : c i * c i = p i * Fintype.card α :=
          Real.mul_self_sqrt (mul_nonneg (hp i) (Nat.cast_nonneg _))
        change ⟪(c i : ℂ) • e i j, T ((c i : ℂ) • e i k)⟫_ℂ = _
        rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
          ← mul_assoc, ← Complex.ofReal_mul, hc, Complex.ofReal_mul, Complex.ofReal_natCast,
          unitBlockEntry, mul_assoc, mul_left_comm]
      _ = _ := (hblock T j k).symm
  have hw : Orthonormal ℂ w := by
    rw [orthonormal_iff_ite]
    intro j k
    have hjk := hmatrix (1 : Op (Register β)) j k
    rw [J.left.total, A.total, one_apply_eq_self, one_apply_eq_self, ket_inner] at hjk
    exact hjk
  let b : OrthonormalBasis α ℂ (Register α).E := EuclideanSpace.basisFun α ℂ
  let f : (Register α).E →ₗ[ℂ] M.E := b.toBasis.constr ℂ w
  have hf : f ∘ b.toBasis = w := funext fun i => b.toBasis.constr_basis ℂ w i
  let V : Iso (Register α) M := f.isometryOfOrthonormal (v := b.toBasis) b.orthonormal
    (by rw [hf]; exact hw)
  have hV (j : α) : V (ket j) = w j := b.toBasis.constr_basis ℂ w j
  refine ⟨n, M, J, V, fun T => ?_⟩
  apply op_ext_ket (ι := α)
  intro j k
  change ⟪ket j, A.pull T (ket k)⟫_ℂ =
    ⟪ket j, sandwich V.toContinuousLinearMap (J.left.pull T) (ket k)⟫_ℂ
  rw [sandwichEntry]
  change _ = ⟪V (ket j), J.left.pull T (V (ket k))⟫_ℂ
  rw [hV, hV]
  exact (hmatrix T j k).symm

end QG.Scalar.Records
