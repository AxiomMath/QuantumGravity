import QG.Scalar.Measurements.NullFaces.Operators.RealNuclear
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The dyadic master approximation is transposed through the signed
half-order pairing before passing to the screened Green columns. -/

noncomputable section

open scoped InnerProduct InnerProductSpace

namespace QG.Scalar.Laboratory

variable {V K E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace V] in
/-- The skew Green test becomes a real inner product on the rotated local
input space. The signed master label map includes the factor `-1/2`. -/
theorem faceGreenTranspose_eq (T : V →L[ℝ] K) (A : K →L[ℝ] E) (B : V →L[ℝ] E)
    (hPair : ∀ w v, ⟪w, T v⟫_ℝ = ⟪A w, B v⟫_ℝ) : T = A† ∘L B := by
  ext v
  apply ext_inner_left ℝ
  intro w
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, hPair]

/-- A dyadic approximation in the localized master output can be
transposed before taking nuclear columns. Its ranks are unchanged and its
operator errors gain only the signed label map's norm. -/
theorem faceGreenTranspose_nuclear_of_dyadic (A : K →L[ℝ] E) (B : V →L[ℝ] E)
    (M : ℕ → Submodule ℝ E) [∀ j, FiniteDimensional ℝ (M j)]
    (Aₙ : ∀ j, K →L[ℝ] M j) (C : ℕ) {D : ℝ} (hD : 0 ≤ D)
    (hRank : ∀ j, Module.finrank ℝ (M j) ≤ C * 8 ^ j)
    (hErr : ∀ j, ‖A - (M j).subtypeL ∘L Aₙ j‖ ≤ D * ((1 : ℝ) / 32) ^ j) :
    ∃ (r : ℕ → ℕ) (u : (Σ j, Fin (r j)) → K) (v : (Σ j, Fin (r j)) → V),
      (∀ i, ‖u i‖ = 1) ∧ Summable (fun i => ‖v i‖) ∧
      (∑' i, ‖v i‖) ≤ (C : ℝ) * (‖A† ∘L B‖ + 25 * (D * ‖B‖)) ∧
      HasSum (fun i => InnerProductSpace.rankOne ℝ (u i) (v i)) (A† ∘L B) := by
  let _ (j : ℕ) : CompleteSpace (M j) := FiniteDimensional.complete ℝ (M j)
  let Tₙ (j : ℕ) := ((M j).subtypeL ∘L Aₙ j)† ∘L B
  let N (j : ℕ) := ((Aₙ j)†).toLinearMap.range
  let _ (j : ℕ) : FiniteDimensional ℝ (N j) := LinearMap.finiteDimensional_range _
  have hN (j : ℕ) (v : V) : Tₙ j v ∈ N j := by
    refine ⟨(((M j).subtypeL)†) (B v), ?_⟩
    simp only [ContinuousLinearMap.coe_coe, Tₙ, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_comp]
  have hNrank (j : ℕ) : Module.finrank ℝ (N j) ≤ C * 8 ^ j :=
    ((Aₙ j)†).toLinearMap.finrank_range_le.trans (hRank j)
  have hNErr (j : ℕ) : ‖A† ∘L B - Tₙ j‖ ≤ (D * ‖B‖) * ((1 : ℝ) / 32) ^ j := by
    have h := (ContinuousLinearMap.adjoint (A - (M j).subtypeL ∘L Aₙ j)).opNorm_comp_le B
    rw [ContinuousLinearMap.adjoint.norm_map, map_sub, ContinuousLinearMap.sub_comp] at h
    refine h.trans ?_
    calc
      _ ≤ (D * ((1 : ℝ) / 32) ^ j) * ‖B‖ :=
        mul_le_mul_of_nonneg_right (hErr j) (norm_nonneg B)
      _ = _ := mul_right_comm _ _ _
  obtain ⟨r, u, v, -, -, hu, hv, hMass, hT⟩ := realNuclearExpansion_of_dyadic_subspaces
    (A† ∘L B) Tₙ N C (mul_nonneg hD (norm_nonneg B)) hN hNrank hNErr
  exact ⟨r, u, v, hu, hv, hMass, hT⟩

end QG.Scalar.Laboratory
