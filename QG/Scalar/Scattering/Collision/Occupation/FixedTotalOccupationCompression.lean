import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationForm

/-! Riesz realization of the bounded fixed-total Wick compressions. -/

noncomputable section
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

variable {P : Four} {hP : P ∈ futureCone}

/-- The uniform bilinear bound for one occupation cutoff at a fixed total. -/
def FixedTotalCompressionBound (M : BlockLaw) (P : Four) (hP : P ∈ futureCone)
    (N : ℕ) (C : ℝ) : Prop :=
  ∀ u v : FixedTotalOccupationSum P hP,
    ‖fixedTotalLiftElement M P N (fixedTotalOccupationSumWave u) (fixedTotalOccupationSumWave v)‖ ≤
      C * ‖u‖ * ‖v‖

private def occupationCompressionFunctional (M : BlockLaw) (hs : SymmetricBlocks M) (N : ℕ)
    (hI : FixedTotalCompressionIntegrable M P hP N) (u : FixedTotalOccupationSum P hP) :
    FixedTotalOccupationSum P hP →ₗ[ℂ] ℂ where
  toFun v := conj (fixedTotalOccupationForm M hs N hI u v)
  map_add' v w := by rw [map_add, map_add]
  map_smul' z v := by simp [map_smulₛₗ, smul_eq_mul]

private def occupationCompressionDual (M : BlockLaw) (hs : SymmetricBlocks M) (N : ℕ)
    (hI : FixedTotalCompressionIntegrable M P hP N) {C : ℝ}
    (hC : FixedTotalCompressionBound M P hP N C) (u : FixedTotalOccupationSum P hP) :
    StrongDual ℂ (FixedTotalOccupationSum P hP) :=
  (occupationCompressionFunctional M hs N hI u).mkContinuous (C * ‖u‖) fun v => by
    change ‖conj (fixedTotalOccupationForm M hs N hI u v)‖ ≤ _
    rw [Complex.norm_conj, fixedTotalOccupationForm_apply]
    exact hC u v

private def occupationCompressionVector (M : BlockLaw) (hs : SymmetricBlocks M) (N : ℕ)
    (hI : FixedTotalCompressionIntegrable M P hP N) {C : ℝ}
    (hC : FixedTotalCompressionBound M P hP N C) (u : FixedTotalOccupationSum P hP) :
    FixedTotalOccupationSum P hP :=
  (InnerProductSpace.toDual ℂ _).symm (occupationCompressionDual M hs N hI hC u)

private theorem inner_occupationCompressionVector (M : BlockLaw) (hs : SymmetricBlocks M) (N : ℕ)
    (hI : FixedTotalCompressionIntegrable M P hP N) {C : ℝ}
    (hC : FixedTotalCompressionBound M P hP N C) (u v : FixedTotalOccupationSum P hP) :
    ⟪v, occupationCompressionVector M hs N hI hC u⟫_ℂ = fixedTotalOccupationForm M hs N hI u v := by
  rw [← inner_conj_symm, occupationCompressionVector, InnerProductSpace.toDual_symm_apply]
  exact Complex.conj_conj _

/-- Bounded self-adjoint realization of a finite-count fixed-total Wick form. -/
def fixedTotalOccupationCompression (M : BlockLaw) (hs : SymmetricBlocks M) (N : ℕ)
    (hI : FixedTotalCompressionIntegrable M P hP N) {C : ℝ} (hC₀ : 0 ≤ C)
    (hC : FixedTotalCompressionBound M P hP N C) : Op (fixedTotalOccupationSumHilbert P hP) := by
  let L : FixedTotalOccupationSum P hP →ₗ[ℂ] FixedTotalOccupationSum P hP := {
    toFun := occupationCompressionVector M hs N hI hC
    map_add' := fun u v => by
      apply ext_inner_left ℂ
      intro w
      change ⟪w, occupationCompressionVector M hs N hI hC (u+v)⟫_ℂ =
        ⟪w, occupationCompressionVector M hs N hI hC u + occupationCompressionVector M hs N hI hC v⟫_ℂ
      simp only [inner_add_right, inner_occupationCompressionVector, map_add, LinearMap.add_apply]
    map_smul' := fun z u => by
      apply ext_inner_left ℂ
      intro w
      change ⟪w, occupationCompressionVector M hs N hI hC (z • u)⟫_ℂ =
        ⟪w, z • occupationCompressionVector M hs N hI hC u⟫_ℂ
      simp only [inner_smul_right, inner_occupationCompressionVector, map_smul, LinearMap.smul_apply,
        smul_eq_mul] }
  refine L.mkContinuous C fun u => ?_
  change ‖(InnerProductSpace.toDual ℂ _).symm (occupationCompressionDual M hs N hI hC u)‖ ≤ C * ‖u‖
  rw [LinearIsometryEquiv.norm_map]
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC₀ (norm_nonneg u))
  intro v
  change ‖conj (fixedTotalOccupationForm M hs N hI u v)‖ ≤ _
  rw [Complex.norm_conj, fixedTotalOccupationForm_apply]
  exact hC u v

theorem fixedTotalOccupationCompression_inner (M : BlockLaw) (hs : SymmetricBlocks M) (N : ℕ)
    (hI : FixedTotalCompressionIntegrable M P hP N) {C : ℝ} (hC₀ : 0 ≤ C)
    (hC : FixedTotalCompressionBound M P hP N C) (u v : FixedTotalOccupationSum P hP) :
    ⟪v, fixedTotalOccupationCompression M hs N hI hC₀ hC u⟫_ℂ =
      fixedTotalLiftElement M P N (fixedTotalOccupationSumWave u) (fixedTotalOccupationSumWave v) :=
  inner_occupationCompressionVector M hs N hI hC u v

theorem fixedTotalOccupationCompression_selfAdjoint (M : BlockLaw) (hs : SymmetricBlocks M) (N : ℕ)
    (hI : FixedTotalCompressionIntegrable M P hP N) {C : ℝ} (hC₀ : 0 ≤ C)
    (hC : FixedTotalCompressionBound M P hP N C) :
    IsSelfAdjoint (fixedTotalOccupationCompression M hs N hI hC₀ hC) := by
  let B := fixedTotalOccupationCompression M hs N hI hC₀ hC
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  change B.adjoint = B
  apply DFunLike.ext
  intro u
  apply ext_inner_left ℂ
  intro v
  rw [B.adjoint_inner_right, ← inner_conj_symm (B v) u]
  rw [show ⟪u, B v⟫_ℂ = _ from
      fixedTotalOccupationCompression_inner M hs N hI hC₀ hC v u,
    show ⟪v, B u⟫_ℂ = _ from fixedTotalOccupationCompression_inner M hs N hI hC₀ hC u v,
    fixedTotalLiftElement_adjoint M hs P N _ _, Complex.conj_conj]

end QG.Scalar.Scattering
