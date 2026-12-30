import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDatePhysicalCappedTransport

/-! Capped one-particle energy conjugation coefficients for the exact
phase transport. -/

noncomputable section

open ContinuousLinearMap
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

set_option maxHeartbeats 1600000

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- The part of a real-linear map commuting with multiplication by `-I`. -/
def oneDatePhaseEven (J A : G →L[ℝ] G) : G →L[ℝ] G :=
  (1 / 2 : ℝ) • (A - J * A * J)

/-- The part of a real-linear map anticommuting with multiplication by `-I`. -/
def oneDatePhaseOdd (J A : G →L[ℝ] G) : G →L[ℝ] G :=
  (1 / 2 : ℝ) • (A + J * A * J)

private theorem skewSandwich_norm (J A : G →L[ℝ] G) (hJ : ‖J‖ ≤ 1) :
    ‖J * A * J‖ ≤ ‖A‖ := by
  calc
    ‖J * A * J‖ ≤ ‖J * A‖ * ‖J‖ := norm_mul_le _ _
    _ ≤ ‖J * A‖ := mul_le_of_le_one_right (norm_nonneg _) hJ
    _ ≤ ‖J‖ * ‖A‖ := norm_mul_le _ _
    _ ≤ ‖A‖ := mul_le_of_le_one_left (norm_nonneg _) hJ

theorem oneDatePhaseEven_norm (J A : G →L[ℝ] G) (hJ : ‖J‖ ≤ 1) :
    ‖oneDatePhaseEven J A‖ ≤ ‖A‖ := by
  have h := skewSandwich_norm J A hJ
  have h' : ‖A - J * A * J‖ ≤ ‖A‖ + ‖A‖ :=
    (norm_sub_le _ _).trans (add_le_add_right h ‖A‖)
  rw [oneDatePhaseEven, norm_smul, show ‖(1 / 2 : ℝ)‖ = 1 / 2 by norm_num]
  linarith only [h']

theorem oneDatePhaseOdd_norm (J A : G →L[ℝ] G) (hJ : ‖J‖ ≤ 1) :
    ‖oneDatePhaseOdd J A‖ ≤ ‖A‖ := by
  have h := skewSandwich_norm J A hJ
  have h' : ‖A + J * A * J‖ ≤ ‖A‖ + ‖A‖ :=
    (norm_add_le _ _).trans (add_le_add_right h ‖A‖)
  rw [oneDatePhaseOdd, norm_smul, show ‖(1 / 2 : ℝ)‖ = 1 / 2 by norm_num]
  linarith only [h']

private theorem cappedDefect_cancel (W R δ : G →L[ℝ] G) (hRW : R * W = 1) (hWR : W * R = 1) :
    R * (W * δ * W) * R = δ := by
  calc
    _ = (R * W) * δ * (W * R) := by noncomm_ring
    _ = δ := by rw [hRW, hWR, one_mul, mul_one]

variable [CompleteSpace G]

private theorem cappedAdjoint_mul (A B : G →L[ℝ] G) :
    (A * B).adjoint = B.adjoint * A.adjoint := by
  simp only [mul_def, adjoint_comp]

/-- Orders of the cap enter only through the displayed ratios. The
unweighted energy is `H`, the output weight is `P`, and the stronger
weight `W` controls the two-sided phase defect. -/
theorem oneDateCappedEnergyConjugation_bound
    (J H P W R δ : G →L[ℝ] G) (hJ : ‖J‖ ≤ 1) (hJP : J * P = P * J)
    (hH : H.adjoint = H) (hP : P.adjoint = P)
    (hRW : R * W = 1) (hWR : W * R = 1)
    (hR : ‖R‖ ≤ 1) (hRP : ‖R * P‖ ≤ 1)
    {κ ε : ℝ} (hHR : ‖H * R‖ ≤ κ) (hPHR : ‖P * H * R‖ ≤ κ)
    (hδ : ‖W * δ * W‖ ≤ ε) :
    let K := (1 + δ).adjoint * H * (1 + δ) - H
    ‖P * K * P‖ ≤ κ * (2 * ε + ε^2) ∧
    ‖P * oneDatePhaseEven J K * P‖ ≤ κ * (2 * ε + ε^2) ∧
    ‖P * oneDatePhaseOdd J K * P‖ ≤ κ * (2 * ε + ε^2) := by
  intro K
  let X := W * δ * W
  have hδε : δ = R * X * R := (cappedDefect_cancel W R δ hRW hWR).symm
  have he₀ : 0 ≤ ε := (norm_nonneg _).trans hδ
  have hk₀ : 0 ≤ κ := (norm_nonneg _).trans hHR
  have hmul (C : G →L[ℝ] G) {b : ℝ} (hC : ‖C‖ ≤ b) :
      ‖C * X * (R * P)‖ ≤ b * ε := by
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hRP).trans
      ((norm_mul_le _ _).trans (mul_le_mul hC hδ (norm_nonneg _) ((norm_nonneg _).trans hC))))
  have hFirst : ‖P * H * δ * P‖ ≤ κ * ε := by
    rw [hδε]
    convert hmul (P * H * R) hPHR using 1
    noncomm_ring
  have hSecond : ‖H * δ * P‖ ≤ κ * ε := by
    rw [hδε]
    convert hmul (H * R) hHR using 1
    noncomm_ring
  have hSmall : ‖δ * P‖ ≤ ε := by
    rw [hδε, show (R * X * R) * P = R * X * (R * P) by noncomm_ring]
    exact (hmul R hR).trans_eq (one_mul _)
  have hFront : ‖P * δ.adjoint * H * P‖ ≤ κ * ε := by
    have hAdj : (P * H * δ * P).adjoint = P * δ.adjoint * H * P := by
      simp only [cappedAdjoint_mul, hP, hH, mul_assoc]
    rw [← hAdj, adjoint.norm_map]
    exact hFirst
  have hSquare : ‖P * (δ.adjoint * H * δ) * P‖ ≤ κ * ε^2 := by
    have hAdj : (δ * P).adjoint * (H * δ * P) = P * (δ.adjoint * H * δ) * P := by
      rw [cappedAdjoint_mul, hP]
      noncomm_ring
    rw [← hAdj]
    refine (norm_mul_le _ _).trans ?_
    rw [adjoint.norm_map]
    exact (mul_le_mul hSmall hSecond (norm_nonneg _) he₀).trans_eq (by ring)
  have hK : K = (H * δ + δ.adjoint * H) + δ.adjoint * H * δ := by
    dsimp only [K]
    rw [map_add, ContinuousLinearMap.adjoint_one]
    noncomm_ring
  have hB : ‖P * K * P‖ ≤ κ * (2 * ε + ε^2) := by
    rw [hK, show P * (H * δ + δ.adjoint * H + δ.adjoint * H * δ) * P =
      P * H * δ * P + P * δ.adjoint * H * P + P * (δ.adjoint * H * δ) * P by noncomm_ring]
    exact ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add hFirst hFront)) hSquare)).trans_eq (by ring)
  have hComm : P * J * K * J * P = J * (P * K * P) * J := by
    calc
      _ = (P * J) * K * (J * P) := by noncomm_ring
      _ = (J * P) * K * (P * J) := by rw [hJP]
      _ = _ := by noncomm_ring
  have hEven : P * oneDatePhaseEven J K * P = oneDatePhaseEven J (P * K * P) := by
    rw [oneDatePhaseEven, oneDatePhaseEven, mul_smul_comm, smul_mul_assoc]
    congr 1
    rw [mul_sub, sub_mul, ← hComm]
    noncomm_ring
  have hOdd : P * oneDatePhaseOdd J K * P = oneDatePhaseOdd J (P * K * P) := by
    rw [oneDatePhaseOdd, oneDatePhaseOdd, mul_smul_comm, smul_mul_assoc]
    congr 1
    rw [mul_add, add_mul, ← hComm]
    noncomm_ring
  refine ⟨hB, ?_, ?_⟩
  · rw [hEven]
    exact (oneDatePhaseEven_norm J _ hJ).trans hB
  · rw [hOdd]
    exact (oneDatePhaseOdd_norm J _ hJ).trans hB

/-- An exact finite rank-one expansion gives a sum of row norm products
bounded by the rank of the chosen output space times the operator norm. -/
theorem oneDateCappedKernel_finiteRows (S : Submodule ℝ G) [FiniteDimensional ℝ S]
    (A : G →L[ℝ] G) (hA : ∀ x, A x ∈ S) :
    let b := stdOrthonormalBasis ℝ S
    A = ∑ i, InnerProductSpace.rankOne ℝ (b i : G) (A.adjoint (b i : G)) ∧
      ∑ i, ‖(b i : G)‖ * ‖A.adjoint (b i : G)‖ ≤ (Module.finrank ℝ S : ℝ) * ‖A‖ := by
  intro b
  constructor
  · apply ContinuousLinearMap.ext
    intro x
    change A x = (∑ i, InnerProductSpace.rankOne ℝ (b i : G) (A.adjoint (b i : G))) x
    simp only [sum_apply, InnerProductSpace.rankOne_apply, adjoint_inner_left]
    let y : S := ⟨A x, hA x⟩
    have hy := b.sum_repr y
    simp only [OrthonormalBasis.repr_apply_apply] at hy
    have hi (i : Fin (Module.finrank ℝ S)) : ⟪b i, y⟫_ℝ = ⟪(b i : G), A x⟫_ℝ := by
      rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
        real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two]
      rfl
    simpa only [map_sum, map_smul, Submodule.subtype_apply, hi] using (congrArg S.subtype hy).symm
  · have hn (i : Fin (Module.finrank ℝ S)) : ‖(b i : G)‖ = 1 := b.orthonormal.norm_eq_one i
    calc
      _ ≤ ∑ _i : Fin (Module.finrank ℝ S), ‖A‖ := by
        apply Finset.sum_le_sum
        intro i _
        rw [hn, one_mul]
        simpa only [hn, adjoint.norm_map, mul_one] using A.adjoint.le_opNorm (b i : G)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]


end QG.Scalar.Laboratory
