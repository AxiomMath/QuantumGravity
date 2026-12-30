import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalFrameInterpolation

/-! Extend the derivative of the corrected symplectic frame to a bounded
Hamiltonian generator on the ambient one-particle space. -/

noncomputable section

namespace QG.Scalar.Evaporation.TerminalSymplecticPath

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Left inverse of a symplectic frame, taken with respect to the original
coefficient form and the ambient form. -/
def frameLeftInverse (J : F →L[ℝ] F) (J₀ : (E →L[ℝ] E)ˣ)
    (L : E →L[ℝ] F) : F →L[ℝ] E :=
  (↑J₀⁻¹ : E →L[ℝ] E).comp (L.adjoint.comp J)

theorem frameLeftInverse_comp {J : F →L[ℝ] F} {J₀ : (E →L[ℝ] E)ˣ} {L : E →L[ℝ] F}
    (hL : frameForm J L = J₀) : (frameLeftInverse J J₀ L).comp L = 1 := by
  change ((↑J₀⁻¹ : E →L[ℝ] E).comp (L.adjoint.comp J)).comp L = 1
  rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc]
  change (↑J₀⁻¹ : E →L[ℝ] E) * frameForm J L = 1
  rw [hL, J₀.inv_mul]

theorem frameLeftInverse_norm (J : F →L[ℝ] F) (J₀ : (E →L[ℝ] E)ˣ)
    (L : E →L[ℝ] F) :
    ‖frameLeftInverse J J₀ L‖ ≤ ‖(↑J₀⁻¹ : E →L[ℝ] E)‖ * (‖L‖ * ‖J‖) := by
  refine ((↑J₀⁻¹ : E →L[ℝ] E).opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact (L.adjoint.opNorm_comp_le J).trans_eq (by rw [ContinuousLinearMap.adjoint.norm_map])

/-- Symmetric quadratic coefficient for the ambient transport. The
three terms factor through the original detector coefficient space. -/
def transportQuadratic (J : F →L[ℝ] F) (L V : E →L[ℝ] F) (Q : F →L[ℝ] E) :
    F →L[ℝ] F :=
  let W := J.comp (V.comp Q)
  W + W.adjoint - Q.adjoint.comp ((L.adjoint.comp (J.comp V)).comp Q)

/-- The prescribed derivative of the frame is realized by the ambient
quadratic, with the ambient skew form removed on the left. -/
def transportGenerator (J : (F →L[ℝ] F)ˣ) (L V : E →L[ℝ] F) (Q : F →L[ℝ] E) :
    F →L[ℝ] F :=
  (↑J⁻¹ : F →L[ℝ] F) * transportQuadratic ↑J L V Q

private theorem transportTangent {J : F →L[ℝ] F} (hJ : J.adjoint = -J)
    {L V : E →L[ℝ] F} (hV : frameFormSlope J L V = 0) :
    (L.adjoint.comp (J.comp V)).adjoint = L.adjoint.comp (J.comp V) := by
  have hv : -(V.adjoint.comp (J.comp L)) = L.adjoint.comp (J.comp V) :=
    (eq_neg_of_add_eq_zero_left hV).symm
  simpa only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint, hJ,
    ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_assoc] using hv

theorem transportQuadratic_selfAdjoint {J : F →L[ℝ] F} (hJ : J.adjoint = -J)
    {L V : E →L[ℝ] F} (hV : frameFormSlope J L V = 0) (Q : F →L[ℝ] E) :
    (transportQuadratic J L V Q).adjoint = transportQuadratic J L V Q := by
  let W := J.comp (V.comp Q)
  let M := L.adjoint.comp (J.comp V)
  have hM : M.adjoint = M := transportTangent hJ hV
  have hLift : (Q.adjoint.comp (M.comp Q)).adjoint = Q.adjoint.comp (M.comp Q) := by
    simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      hM, ContinuousLinearMap.comp_assoc]
  change (W + W.adjoint - Q.adjoint.comp (M.comp Q)).adjoint =
    W + W.adjoint - Q.adjoint.comp (M.comp Q)
  rw [map_sub, map_add, ContinuousLinearMap.adjoint_adjoint, hLift, add_comm W.adjoint W]

theorem transportQuadratic_comp {J : F →L[ℝ] F} (hJ : J.adjoint = -J)
    {L V : E →L[ℝ] F} (hV : frameFormSlope J L V = 0) {Q : F →L[ℝ] E}
    (hQ : Q.comp L = 1) : (transportQuadratic J L V Q).comp L = J.comp V := by
  have hR : V.adjoint.comp (J.adjoint.comp L) = L.adjoint.comp (J.comp V) := by
    simpa only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      ContinuousLinearMap.comp_assoc] using transportTangent hJ hV
  simp only [transportQuadratic, ContinuousLinearMap.sub_comp, ContinuousLinearMap.add_comp,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc, hQ,
    ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id, hR, add_sub_cancel_right]

theorem transportGenerator_comp {J : (F →L[ℝ] F)ˣ} (hJ : (↑J : F →L[ℝ] F).adjoint = -↑J)
    {L V : E →L[ℝ] F} (hV : frameFormSlope ↑J L V = 0) {Q : F →L[ℝ] E}
    (hQ : Q.comp L = 1) : (transportGenerator J L V Q).comp L = V := by
  rw [transportGenerator, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc,
    transportQuadratic_comp hJ hV hQ, ← ContinuousLinearMap.comp_assoc]
  change ((↑J⁻¹ : F →L[ℝ] F) * ↑J).comp V = V
  rw [J.inv_mul, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]

theorem transportGenerator_skew {J : (F →L[ℝ] F)ˣ} (hJ : (↑J : F →L[ℝ] F).adjoint = -↑J)
    {L V : E →L[ℝ] F} (hV : frameFormSlope ↑J L V = 0) (Q : F →L[ℝ] E) :
    (transportGenerator J L V Q).adjoint * ↑J + ↑J * transportGenerator J L V Q = 0 := by
  let K := transportGenerator J L V Q
  have hEq : (↑J : F →L[ℝ] F) * K = transportQuadratic ↑J L V Q := by
    dsimp only [K, transportGenerator]
    rw [← mul_assoc, J.mul_inv, one_mul]
  have hStar := congrArg star hEq
  rw [star_mul, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
    hJ, mul_neg, ContinuousLinearMap.star_eq_adjoint, transportQuadratic_selfAdjoint hJ hV] at hStar
  change K.adjoint * ↑J + ↑J * K = 0
  rw [hEq, ← hStar, add_neg_cancel]

theorem transportQuadratic_norm (J : F →L[ℝ] F) (L V : E →L[ℝ] F) (Q : F →L[ℝ] E) :
    ‖transportQuadratic J L V Q‖ ≤ ‖J‖ * ‖V‖ * (2 * ‖Q‖ + ‖Q‖ ^ 2 * ‖L‖) := by
  let W := J.comp (V.comp Q)
  let M := L.adjoint.comp (J.comp V)
  have hw : ‖W‖ ≤ ‖J‖ * (‖V‖ * ‖Q‖) :=
    (J.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left (V.opNorm_comp_le _) (norm_nonneg _))
  have hm : ‖M‖ ≤ ‖L‖ * (‖J‖ * ‖V‖) := by
    exact (L.adjoint.opNorm_comp_le _).trans (by
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact mul_le_mul_of_nonneg_left (J.opNorm_comp_le _) (norm_nonneg _))
  have hmq : ‖Q.adjoint.comp (M.comp Q)‖ ≤ ‖Q‖ * ((‖L‖ * (‖J‖ * ‖V‖)) * ‖Q‖) := by
    refine (Q.adjoint.opNorm_comp_le _).trans ?_
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact mul_le_mul_of_nonneg_left
      ((M.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _))) (norm_nonneg _)
  change ‖W + W.adjoint - Q.adjoint.comp (M.comp Q)‖ ≤ _
  have hSum : ‖W + W.adjoint‖ ≤ ‖J‖ * (‖V‖ * ‖Q‖) + ‖J‖ * (‖V‖ * ‖Q‖) := by
    exact (norm_add_le _ _).trans (by rw [ContinuousLinearMap.adjoint.norm_map]; exact add_le_add hw hw)
  exact ((norm_sub_le _ _).trans (add_le_add hSum hmq)).trans_eq (by ring)

theorem transportGenerator_norm (J : (F →L[ℝ] F)ˣ) (L V : E →L[ℝ] F) (Q : F →L[ℝ] E) :
    ‖transportGenerator J L V Q‖ ≤
      ‖(↑J⁻¹ : F →L[ℝ] F)‖ * (‖(↑J : F →L[ℝ] F)‖ * ‖V‖ * (2 * ‖Q‖ + ‖Q‖ ^ 2 * ‖L‖)) := by
  let H := transportQuadratic (↑J : F →L[ℝ] F) L V Q
  let B := (↑J⁻¹ : F →L[ℝ] F)
  change ‖B.comp H‖ ≤ ‖B‖ * (‖(↑J : F →L[ℝ] F)‖ * ‖V‖ * (2 * ‖Q‖ + ‖Q‖ ^ 2 * ‖L‖))
  exact (B.opNorm_comp_le H).trans
    (mul_le_mul_of_nonneg_left (transportQuadratic_norm (↑J : F →L[ℝ] F) L V Q) (norm_nonneg B))

end QG.Scalar.Evaporation.TerminalSymplecticPath
