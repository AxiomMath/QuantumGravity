import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalSymplecticPath

/-! Apply the symplectic correction to the straight interpolation between
the ordinary detector frame and its compact physical approximants. -/

noncomputable section

open Set
open scoped NNReal

namespace QG.Scalar.Evaporation.TerminalSymplecticPath

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

private def frameAdjoint : (E →L[ℝ] F) →L[ℝ] (F →L[ℝ] E) where
  toFun := ContinuousLinearMap.adjoint
  map_add' := map_add ContinuousLinearMap.adjoint
  map_smul' := fun r A => by simp
  cont := ContinuousLinearMap.adjoint.continuous

/-- The pulled-back symplectic form on the real detector coefficients. -/
def frameForm (J : F →L[ℝ] F) (A : E →L[ℝ] F) : E →L[ℝ] E :=
  A.adjoint.comp (J.comp A)

/-- The two differentiated slots of the pulled-back form. -/
def frameFormSlope (J : F →L[ℝ] F) (A dA : E →L[ℝ] F) : E →L[ℝ] E :=
  A.adjoint.comp (J.comp dA) + dA.adjoint.comp (J.comp A)

theorem frameForm_hasDerivAt (J : F →L[ℝ] F) {A : ℝ → E →L[ℝ] F}
    {dA : E →L[ℝ] F} {t : ℝ} (hA : HasDerivAt A dA t) :
    HasDerivAt (fun s => frameForm J (A s)) (frameFormSlope J (A t) dA) t := by
  have hAdj : HasDerivAt (fun s => (A s).adjoint) dA.adjoint t :=
    (frameAdjoint (E := E) (F := F)).hasFDerivAt.comp_hasDerivAt t hA
  have h := hAdj.clm_comp ((hasDerivAt_const t J).clm_comp hA)
  apply h.congr_deriv
  simp only [frameFormSlope, ContinuousLinearMap.zero_comp, zero_add]
  exact add_comm _ _

theorem frameForm_skew {J : F →L[ℝ] F} (hJ : J.adjoint = -J) (A : E →L[ℝ] F) :
    (frameForm J A).adjoint = - frameForm J A := by
  simp only [frameForm, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    hJ, ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_assoc]

theorem frameFormSlope_skew {J : F →L[ℝ] F} (hJ : J.adjoint = -J) (A dA : E →L[ℝ] F) :
    (frameFormSlope J A dA).adjoint = - frameFormSlope J A dA := by
  simp only [frameFormSlope, map_add, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, hJ, ContinuousLinearMap.neg_comp,
    ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_assoc, neg_add_rev]

private theorem frameTerm_norm (J : F →L[ℝ] F) (A B : E →L[ℝ] F) :
    ‖A.adjoint.comp (J.comp B)‖ ≤ ‖A‖ * (‖J‖ * ‖B‖) := by
  exact ((A.adjoint).opNorm_comp_le _).trans (by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact mul_le_mul_of_nonneg_left (J.opNorm_comp_le B) (norm_nonneg _))

theorem frameFormSlope_norm (J : F →L[ℝ] F) (A dA : E →L[ℝ] F) :
    ‖frameFormSlope J A dA‖ ≤ 2 * ‖J‖ * ‖A‖ * ‖dA‖ := by
  exact ((norm_add_le _ _).trans (add_le_add (frameTerm_norm J A dA) (frameTerm_norm J dA A))).trans_eq
    (by ring)

theorem frameForm_sub_norm (J : F →L[ℝ] F) (A B : E →L[ℝ] F) :
    ‖frameForm J A - frameForm J B‖ ≤ ‖J‖ * (‖A‖ + ‖B‖) * ‖A - B‖ := by
  have h : frameForm J A - frameForm J B =
      (A - B).adjoint.comp (J.comp A) + B.adjoint.comp (J.comp (A - B)) := by
    simp only [frameForm, map_sub, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
    abel
  rw [h]
  exact ((norm_add_le _ _).trans (add_le_add (frameTerm_norm J (A - B) A)
    (frameTerm_norm J B (A - B)))).trans_eq (by ring)

omit [CompleteSpace E] [CompleteSpace F] in
private theorem affine_norm (A Δ : E →L[ℝ] F) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖A + t • Δ‖ ≤ ‖A‖ + ‖Δ‖ := by
  exact (norm_add_le _ _).trans (by
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) ht.2))

/-- With a uniformly small form defect there is a correction on the exact
line segment to the compact frame. The endpoint estimates use the original
operator norm on the coefficients. -/
private theorem exists_affine_correction_with_derivative (J : F →L[ℝ] F) (hJ : J.adjoint = -J)
    (A Δ : E →L[ℝ] F) (J₀ : (E →L[ℝ] E)ˣ) (hStart : frameForm J A = J₀)
    (hSmall : ‖(↑J₀⁻¹ : E →L[ℝ] E)‖ * (‖J‖ * (2 * ‖A‖ + ‖Δ‖) * ‖Δ‖) ≤ 1 / 2) :
    let a := 2 * ‖J‖ * (‖A‖ + ‖Δ‖) * ‖Δ‖
    let c := ‖(↑J₀⁻¹ : E →L[ℝ] E)‖ * a
    ∃ D D' : ℝ → E →L[ℝ] E, D 0 = 1 ∧ ContinuousOn D' (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt D (D' t) t ∧
        ‖D t‖ ≤ 1 + gronwallBound 0 c c t ∧ ‖D' t‖ ≤ c * (1 + gronwallBound 0 c c t)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, frameForm J ((A + t • Δ).comp (D t)) = J₀) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(A + t • Δ).comp (D t) - A‖ ≤ (‖A‖ + ‖Δ‖) * gronwallBound 0 c c t + ‖Δ‖ := by
  let B (t : ℝ) := A + t • Δ
  let Ω (t : ℝ) := frameForm J (B t)
  let Ω' (t : ℝ) := frameFormSlope J (B t) Δ
  let a : ℝ≥0 := ⟨2 * ‖J‖ * (‖A‖ + ‖Δ‖) * ‖Δ‖, by positivity⟩
  have hDeriv (t : ℝ) : HasDerivAt B Δ t := by
    simpa only [B, id_eq, one_smul] using ((hasDerivAt_id t).smul_const Δ).const_add A
  have hCont : Continuous Ω' := by
    have hB : Continuous B := continuous_const.add (continuous_id.smul continuous_const)
    have hAdj : Continuous (fun t => (B t).adjoint) := frameAdjoint.continuous.comp hB
    exact (hAdj.clm_comp continuous_const).add
      (continuous_const.clm_comp (continuous_const.clm_comp hB))
  have hNear (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖(↑J₀⁻¹ : E →L[ℝ] E) * (Ω t - J₀)‖ ≤ 1 / 2 := by
    have hDiff : ‖B t - A‖ ≤ ‖Δ‖ := by
      change ‖A + t • Δ - A‖ ≤ ‖Δ‖
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    have hForm : ‖Ω t - (J₀ : E →L[ℝ] E)‖ ≤ ‖J‖ * (2 * ‖A‖ + ‖Δ‖) * ‖Δ‖ := by
      rw [← hStart]
      refine (frameForm_sub_norm J (B t) A).trans ?_
      have hSum : ‖B t‖ + ‖A‖ ≤ 2 * ‖A‖ + ‖Δ‖ := by linarith [affine_norm A Δ ht]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hSum (norm_nonneg _)) hDiff (norm_nonneg _)
        (by positivity)
    exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left hForm (norm_nonneg _)).trans hSmall)
  obtain ⟨D, hD0, hD, hPreserve, hSize⟩ := exists_correction J₀ Ω Ω' a
    (by simpa only [Ω, B, zero_smul, add_zero] using hStart)
    (fun t _ => frameForm_hasDerivAt J (hDeriv t)) hCont.continuousOn
    (fun t _ => ⟨frameForm_skew hJ _, frameFormSlope_skew hJ _ _⟩) hNear
    (fun t ht => (frameFormSlope_norm J (B t) Δ).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (affine_norm A Δ ht) (by positivity))
        (norm_nonneg _)))
  let c : ℝ := ‖(↑J₀⁻¹ : E →L[ℝ] E)‖ * a
  let K (t : ℝ) := (-(1 / 2) : ℝ) • (Ring.inverse (Ω t) * Ω' t)
  let D' (t : ℝ) := K t * D t
  have hInv : ContinuousOn (fun t => Ring.inverse (Ω t)) (Icc (0 : ℝ) 1) := by
    intro t ht
    obtain ⟨u, hu⟩ := (unit_and_inverse_bound J₀ (Ω t) (hNear t ht)).1
    have h := NormedRing.inverse_continuousAt u
    rw [hu] at h
    exact h.comp_continuousWithinAt
      ((frameForm_hasDerivAt J (hDeriv t)).continuousAt.continuousWithinAt)
  have hK : ContinuousOn K (Icc (0 : ℝ) 1) :=
    (hInv.mul hCont.continuousOn).const_smul (-(1 / 2) : ℝ)
  have hKBound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖K t‖ ≤ c := by
    have hslope : ‖Ω' t‖ ≤ a :=
      (frameFormSlope_norm J (B t) Δ).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (affine_norm A Δ ht) (by positivity))
          (norm_nonneg _))
    have hNorm : ‖Ring.inverse (Ω t) * Ω' t‖ ≤ (2 * ‖(↑J₀⁻¹ : E →L[ℝ] E)‖) * a :=
      (norm_mul_le _ _).trans
        (mul_le_mul (unit_and_inverse_bound J₀ (Ω t) (hNear t ht)).2 hslope (norm_nonneg _) (by positivity))
    dsimp only [K]
    rw [norm_smul, Real.norm_eq_abs, show |(-(1 / 2) : ℝ)| = 1 / 2 by norm_num]
    exact (mul_le_mul_of_nonneg_left hNorm (by norm_num)).trans_eq (by dsimp only [c]; ring)
  have hDc : ContinuousOn D (Icc (0 : ℝ) 1) :=
    fun t ht => (hD t ht).continuousAt.continuousWithinAt
  refine ⟨D, D', hD0, hK.mul hDc, fun t ht => ⟨hD t ht, ?_⟩, fun t ht => ?_, fun t ht => ?_⟩
  · have hOne : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have hNormD : ‖D t‖ ≤ 1 + gronwallBound 0 c c t := by
      calc
        ‖D t‖ = ‖1 + (D t - 1)‖ := congrArg norm (by abel)
        _ ≤ ‖(1 : E →L[ℝ] E)‖ + ‖D t - 1‖ := norm_add_le _ _
        _ ≤ _ := add_le_add hOne (hSize t ht)
    exact ⟨hNormD, (norm_mul_le (K t) (D t)).trans
      (mul_le_mul (hKBound t ht) hNormD (norm_nonneg _) (by positivity))⟩
  · simpa only [Ω, B, frameForm, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc] using hPreserve t ht
  · change ‖(B t).comp (D t) - A‖ ≤ _
    have he : (B t).comp (D t) - A = (B t).comp (D t - 1) + t • Δ := by
      rw [ContinuousLinearMap.comp_sub]
      change (B t).comp (D t) - A = (B t).comp (D t) - B t + t • Δ
      dsimp only [B]
      abel
    rw [he]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact ((B t).opNorm_comp_le _).trans
        (mul_le_mul (affine_norm A Δ ht) (hSize t ht) (norm_nonneg _) (by positivity))
    · rw [norm_smul, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2

/-- Correct the affine frame while preserving the original symplectic form. -/
theorem exists_affine_correction (J : F →L[ℝ] F) (hJ : J.adjoint = -J)
    (A Δ : E →L[ℝ] F) (J₀ : (E →L[ℝ] E)ˣ) (hStart : frameForm J A = J₀)
    (hSmall : ‖(↑J₀⁻¹ : E →L[ℝ] E)‖ * (‖J‖ * (2 * ‖A‖ + ‖Δ‖) * ‖Δ‖) ≤ 1 / 2) :
    let a := 2 * ‖J‖ * (‖A‖ + ‖Δ‖) * ‖Δ‖
    let c := ‖(↑J₀⁻¹ : E →L[ℝ] E)‖ * a
    ∃ D : ℝ → E →L[ℝ] E, D 0 = 1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ D t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, frameForm J ((A + t • Δ).comp (D t)) = J₀) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(A + t • Δ).comp (D t) - A‖ ≤ (‖A‖ + ‖Δ‖) * gronwallBound 0 c c t + ‖Δ‖ := by
  obtain ⟨D, _, hD0, _, hD, hForm, hClose⟩ :=
    exists_affine_correction_with_derivative J hJ A Δ J₀ hStart hSmall
  exact ⟨D, hD0, fun t ht => (hD t ht).1.differentiableAt, hForm, hClose⟩

/-- The differentiated bound applies to the compact frame itself and
uses the same solution throughout the interpolation. -/
theorem exists_differentiated_affine_frame (J : F →L[ℝ] F) (hJ : J.adjoint = -J)
    (A Δ : E →L[ℝ] F) (J₀ : (E →L[ℝ] E)ˣ) (hStart : frameForm J A = J₀)
    (hSmall : ‖(↑J₀⁻¹ : E →L[ℝ] E)‖ * (‖J‖ * (2 * ‖A‖ + ‖Δ‖) * ‖Δ‖) ≤ 1 / 2) :
    let a := 2 * ‖J‖ * (‖A‖ + ‖Δ‖) * ‖Δ‖
    let c := ‖(↑J₀⁻¹ : E →L[ℝ] E)‖ * a
    ∃ D : ℝ → E →L[ℝ] E, ∃ L V : ℝ → E →L[ℝ] F,
      L 0 = A ∧ ContinuousOn V (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        L t = (A + t • Δ).comp (D t) ∧
        HasDerivAt L (V t) t ∧ frameForm J (L t) = J₀ ∧
        ‖L t - A‖ ≤ (‖A‖ + ‖Δ‖) * gronwallBound 0 c c t + ‖Δ‖ ∧
        ‖V t‖ ≤ (‖Δ‖ + (‖A‖ + ‖Δ‖) * c) * (1 + gronwallBound 0 c c t) := by
  let a := 2 * ‖J‖ * (‖A‖ + ‖Δ‖) * ‖Δ‖
  let c := ‖(↑J₀⁻¹ : E →L[ℝ] E)‖ * a
  let B (t : ℝ) := A + t • Δ
  obtain ⟨D, D', hD0, hD'c, hD, hPreserve, hSize⟩ :=
    exists_affine_correction_with_derivative J hJ A Δ J₀ hStart hSmall
  let L (t : ℝ) := (B t).comp (D t)
  let V (t : ℝ) := Δ.comp (D t) + (B t).comp (D' t)
  have hB (t : ℝ) : HasDerivAt B Δ t := by
    simpa only [B, id_eq, one_smul] using ((hasDerivAt_id t).smul_const Δ).const_add A
  have hBc : Continuous B := continuous_const.add (continuous_id.smul continuous_const)
  have hDc : ContinuousOn D (Icc (0 : ℝ) 1) :=
    fun t ht => (hD t ht).1.continuousAt.continuousWithinAt
  refine ⟨D, L, V, ?_, (continuousOn_const.clm_comp hDc).add (hBc.continuousOn.clm_comp hD'c),
    fun t ht => ⟨rfl, (hB t).clm_comp (hD t ht).1, hPreserve t ht, hSize t ht, ?_⟩⟩
  · simp only [L, B, zero_smul, add_zero, hD0, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]
  · have hDb := (hD t ht).2.1
    calc
      ‖V t‖ ≤ ‖Δ‖ * ‖D t‖ + ‖B t‖ * ‖D' t‖ :=
        (norm_add_le _ _).trans (add_le_add (Δ.opNorm_comp_le _) ((B t).opNorm_comp_le _))
      _ ≤ ‖Δ‖ * (1 + gronwallBound 0 c c t) +
          (‖A‖ + ‖Δ‖) * (c * (1 + gronwallBound 0 c c t)) := by
        exact add_le_add (mul_le_mul_of_nonneg_left hDb (norm_nonneg _))
          (mul_le_mul (affine_norm A Δ ht) (hD t ht).2.2 (norm_nonneg _) (by positivity))
      _ = _ := by ring

end QG.Scalar.Evaporation.TerminalSymplecticPath
