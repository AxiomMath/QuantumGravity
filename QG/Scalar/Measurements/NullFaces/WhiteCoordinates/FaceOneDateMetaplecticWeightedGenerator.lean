import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalAmbientGenerator

/-! Put the physical weight on both legs of the actual quadratic generator. -/

noncomputable section

namespace QG.Scalar.Laboratory

open QG.Scalar.Evaporation.TerminalSymplecticPath
open ContinuousLinearMap
open scoped InnerProductSpace

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- Evaluate the weighted map only on the original coefficient axes.
The physical target space may contain linearly dependent weighted rows. -/
theorem oneDateWeightedFrame_bound {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (A : E →L[ℝ] F) (W : F →L[ℝ] G) :
    ‖W.comp A‖ ≤ ∑ i, ‖W (A (b i))‖ := by
  apply opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  intro x
  let T := W.comp A
  have hExp : T x = ∑ i, (b.repr x i) • T (b i) := by
    conv_lhs => rw [← b.sum_repr x]
    rw [map_sum]
    simp only [map_smul]
  change ‖T x‖ ≤ (∑ i, ‖T (b i)‖) * ‖x‖
  rw [hExp, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, OrthonormalBasis.repr_apply_apply, Real.norm_eq_abs, mul_comm]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa only [b.orthonormal.norm_eq_one i, one_mul] using abs_real_inner_le_norm (b i) x

/-- Propagate the original weighted endpoints and signed omissions to the
affine corrected frame and its physical velocity by the product rule. -/
theorem oneDateWeightedFrame_deriv_bound (A Δ : E →L[ℝ] F) (W : F →L[ℝ] G)
    (D : ℝ → E →L[ℝ] E) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {d : E →L[ℝ] E} (hD : HasDerivAt D d t)
    {V : E →L[ℝ] F} (hV : HasDerivAt (fun r : ℝ => (A + r • Δ).comp (D r)) V t) :
    ‖W.comp ((A + t • Δ).comp (D t))‖ ≤ (‖W.comp A‖ + ‖W.comp Δ‖) * ‖D t‖ ∧
    ‖W.comp V‖ ≤ ‖W.comp Δ‖ * ‖D t‖ + (‖W.comp A‖ + ‖W.comp Δ‖) * ‖d‖ := by
  have hB : ‖W.comp (A + t • Δ)‖ ≤ ‖W.comp A‖ + ‖W.comp Δ‖ := by
    rw [comp_add, comp_smul]
    apply (norm_add_le _ _).trans
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact add_le_add (le_refl _) (mul_le_of_le_one_left (norm_nonneg (W.comp Δ)) ht.2)
  have hAffine : HasDerivAt (fun r : ℝ => A + r • Δ) Δ t := by
    simpa only [id, one_smul] using ((hasDerivAt_id t).smul_const Δ).const_add A
  have hVelocity := hV.unique (hAffine.clm_comp hD)
  constructor
  · rw [← comp_assoc]
    exact ((W.comp (A + t • Δ)).opNorm_comp_le _).trans
      (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
  · rw [hVelocity, comp_add]
    simp only [← comp_assoc]
    calc
      _ ≤ ‖W.comp Δ‖ * ‖D t‖ + ‖W.comp (A + t • Δ)‖ * ‖d‖ := by
        apply (norm_add_le _ _).trans
        exact add_le_add ((W.comp Δ).opNorm_comp_le _) ((W.comp (A + t • Δ)).opNorm_comp_le _)
      _ ≤ _ := add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hB (norm_nonneg d))

variable [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]

/-- Two-sided capped multiplier on the finite-rank generator used to
transport the corrected frame. The bound uses weighted original frame
and velocity maps. It requires no weighted estimate on the orthonormal
coordinates of the joint complex span. -/
theorem oneDateMetaplecticWeightedGenerator_bound
    (J : (F →L[ℝ] F)ˣ) (J₀ : (E →L[ℝ] E)ˣ) (L V : E →L[ℝ] F)
    (W : F →L[ℝ] G) (K : (G →L[ℝ] G)ˣ)
    (hJ : W.comp (↑J : F →L[ℝ] F) = (↑K : G →L[ℝ] G).comp W)
    (hJAdj : W.comp (↑J : F →L[ℝ] F).adjoint = (↑K : G →L[ℝ] G).adjoint.comp W)
    (hInv : W.comp (↑J⁻¹ : F →L[ℝ] F) = (↑K⁻¹ : G →L[ℝ] G).comp W) :
    let Q := frameLeftInverse (↑J : F →L[ℝ] F) J₀ L
    let v := ‖(↑K : G →L[ℝ] G)‖ * ‖W.comp V‖
    let l := ‖(↑K : G →L[ℝ] G)‖ * (‖W.comp L‖ * ‖(↑J₀⁻¹ : E →L[ℝ] E)‖)
    ‖W.comp ((transportGenerator J L V Q).comp W.adjoint)‖ ≤ ‖(↑K⁻¹ : G →L[ℝ] G)‖ *
      (2 * (v * l) + l^2 * (‖L‖ * (‖(↑J : F →L[ℝ] F)‖ * ‖V‖))) := by
  intro Q v l
  let j := (↑J : F →L[ℝ] F)
  let k := (↑K : G →L[ℝ] G)
  let kinv := (↑K⁻¹ : G →L[ℝ] G)
  let A := W.comp (j.comp V)
  let B := W.comp Q.adjoint
  let M := L.adjoint.comp (j.comp V)
  have hA : ‖A‖ ≤ v := by
    change ‖W.comp (j.comp V)‖ ≤ ‖k‖ * ‖W.comp V‖
    rw [← comp_assoc, hJ, comp_assoc]
    exact k.opNorm_comp_le _
  have hB : ‖B‖ ≤ l := by
    change ‖W.comp Q.adjoint‖ ≤ ‖k‖ * (‖W.comp L‖ * ‖(↑J₀⁻¹ : E →L[ℝ] E)‖)
    simp only [Q, frameLeftInverse, adjoint_comp, adjoint_adjoint, comp_assoc]
    rw [← comp_assoc W j.adjoint, hJAdj, comp_assoc]
    refine (k.adjoint.opNorm_comp_le _).trans ?_
    rw [adjoint.norm_map, ← comp_assoc W L]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [adjoint.norm_map] using
        ((W.comp L).opNorm_comp_le (↑J₀⁻¹ : E →L[ℝ] E).adjoint)) (norm_nonneg _)
  have hv : 0 ≤ v := (norm_nonneg _).trans hA
  have hl : 0 ≤ l := (norm_nonneg _).trans hB
  have hM : ‖M‖ ≤ ‖L‖ * (‖j‖ * ‖V‖) := by
    refine (L.adjoint.opNorm_comp_le _).trans ?_
    rw [adjoint.norm_map]
    exact mul_le_mul_of_nonneg_left (j.opNorm_comp_le V) (norm_nonneg _)
  have hAB : ‖A.comp B.adjoint‖ ≤ v * l := by
    refine (A.opNorm_comp_le _).trans ?_
    rw [adjoint.norm_map]
    exact mul_le_mul hA hB (norm_nonneg _) hv
  have hBAB : ‖B.comp (M.comp B.adjoint)‖ ≤ l^2 * (‖L‖ * (‖j‖ * ‖V‖)) := by
    calc
      _ ≤ ‖B‖ * ‖M.comp B.adjoint‖ := B.opNorm_comp_le _
      _ ≤ l * ((‖L‖ * (‖j‖ * ‖V‖)) * l) := by
        apply mul_le_mul hB _ (norm_nonneg _) hl
        refine (M.opNorm_comp_le _).trans ?_
        rw [adjoint.norm_map]
        exact mul_le_mul hM hB (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hEq : W.comp ((transportGenerator J L V Q).comp W.adjoint) =
      kinv.comp (A.comp B.adjoint + (A.comp B.adjoint).adjoint - B.comp (M.comp B.adjoint)) := by
    unfold transportGenerator transportQuadratic
    rw [ContinuousLinearMap.mul_def, comp_assoc, ← comp_assoc W (↑J⁻¹ : F →L[ℝ] F), hInv, comp_assoc]
    congr 1
    simp only [A, B, M, j, add_comp, sub_comp, comp_add, comp_sub, adjoint_comp,
      adjoint_adjoint, comp_assoc]
  rw [hEq]
  refine (kinv.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  refine (norm_sub_le _ _).trans (add_le_add ?_ hBAB)
  rw [two_mul]
  exact (norm_add_le _ _).trans (by rw [adjoint.norm_map]; exact add_le_add hAB hAB)

end QG.Scalar.Laboratory
