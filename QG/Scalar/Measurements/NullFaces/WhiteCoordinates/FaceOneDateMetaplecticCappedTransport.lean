import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateMetaplecticWeightedGenerator
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalQuadraticCompactTransport

/-! Integrate the two physical weights along the same corrected classical
path that supplies the ordered oscillator lift. -/

noncomputable section

open Set ContinuousLinearMap Matrix
open scoped Matrix.Norms.L2Operator NNReal

namespace QG.Scalar.Laboratory

open QG.Scalar.Evaporation.TerminalSymplecticPath
open QG.Scalar.Evaporation.TerminalQuadraticGraph
open QG.Scalar.Evaporation.TerminalQuadraticCompactTransport
open QG.Scalar.Geometry.PriorGaussian (positionMomentumJ)

variable {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

omit [CompleteSpace F] [CompleteSpace G] in
/-- A physical weight restricted to a finite phase chart may have its
range outside that chart. An expansive weight still has a contractive
left inverse on the full output space. -/
theorem oneDateCappedWeight_has_leftInverse [FiniteDimensional ℝ F] (W : F →L[ℝ] G)
    (hW : ∀ x, ‖x‖ ≤ ‖W x‖) :
    ∃ R : G →L[ℝ] F, R.comp W = ContinuousLinearMap.id ℝ F ∧ ‖R‖ ≤ 1 := by
  have hinj : Function.Injective W := by
    intro x y h
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    have hh := hW (x - y)
    rw [map_sub, h, sub_self, norm_zero] at hh
    exact le_antisymm hh (norm_nonneg _)
  let S := W.toLinearMap.range
  let e : F ≃ₗ[ℝ] S := LinearEquiv.ofInjective W.toLinearMap hinj
  have hnorm (x : S) : ‖e.symm x‖ ≤ 1 * ‖x‖ := by
    rw [one_mul]
    have he : W (e.symm x) = (x : G) :=
      congrArg Subtype.val (e.apply_symm_apply x)
    exact (hW _).trans_eq (congrArg norm he)
  let B := e.symm.toLinearMap.mkContinuous 1 hnorm
  have hB : ‖B‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one hnorm
  let R := B.comp S.orthogonalProjectionOnto
  refine ⟨R, ?_, ?_⟩
  · ext x
    change B (S.orthogonalProjectionOnto (W x)) = x
    change B (S.orthogonalProjectionOnto ((e x : S) : G)) = x
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    exact e.symm_apply_apply x
  · exact (B.opNorm_comp_le _).trans
      ((mul_le_mul hB S.orthogonalProjectionOnto_norm_le (norm_nonneg S.orthogonalProjectionOnto) zero_le_one).trans_eq
        (one_mul 1))

/-- A two-sided capped bound on the actual generator gives the same type
of bound on the transported defect. The estimate uses the norm of the
left inverse of the cap and never the operator norm of the cap itself. -/
theorem oneDateCappedFlow_difference (W : F →L[ℝ] G) (R : G →L[ℝ] F)
    (hR : R.comp W = ContinuousLinearMap.id ℝ F) (hRn : ‖R‖ ≤ 1)
    (M A : ℝ → F →L[ℝ] F) (h0 : M 0 = 1)
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt M (A t * M t) t)
    {C : ℝ} (hC : ∀ t ∈ Icc (0 : ℝ) 1, ‖W.comp ((A t).comp W.adjoint)‖ ≤ C)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖W.comp ((M t - 1).comp W.adjoint)‖ ≤ gronwallBound 0 C C t := by
  let D (s : ℝ) := W.comp ((M s - 1).comp W.adjoint)
  let B (s : ℝ) := W.comp ((A s).comp W.adjoint)
  let Q := R.adjoint.comp R
  have hD0 : D 0 = 0 := by simp [D, h0]
  have hQ : ‖Q‖ ≤ 1 := by
    refine (R.adjoint.opNorm_comp_le R).trans ?_
    rw [adjoint.norm_map]
    nlinarith [norm_nonneg R, mul_le_mul_of_nonneg_left hRn (norm_nonneg R)]
  have hRStar : W.adjoint.comp R.adjoint = ContinuousLinearMap.id ℝ F := by
    rw [← adjoint_comp, hR, adjoint_id]
  have hPull (s : ℝ) : R.comp (D s) = (M s - 1).comp W.adjoint := by
    dsimp only [D]
    rw [← comp_assoc R W, hR, id_comp]
  have hDiff (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivAt D ((B s).comp (Q.comp (D s)) + B s) s := by
    have hd := (hasDerivAt_const s W).clm_comp
      (((hM s hs).sub_const (1 : F →L[ℝ] F)).clm_comp (hasDerivAt_const s W.adjoint))
    simp only [zero_comp, comp_zero, add_zero, zero_add] at hd
    convert hd using 1
    have hCross : W.adjoint.comp (Q.comp (D s)) = (M s - 1).comp W.adjoint := by
      dsimp only [Q]
      rw [comp_assoc, ← comp_assoc W.adjoint R.adjoint, hRStar, id_comp, hPull]
    dsimp only [B]
    rw [comp_assoc, comp_assoc, hCross, ← comp_add]
    simp only [mul_def, comp_sub, sub_comp, comp_assoc, one_def, id_comp,
      sub_add_cancel]
  have hBound (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) :
      ‖(B s).comp (Q.comp (D s)) + B s‖ ≤ C * ‖D s‖ + C := by
    have hBs := hC s ⟨hs.1, hs.2.le⟩
    have hC₀ : 0 ≤ C := (norm_nonneg _).trans hBs
    have hQD : ‖Q.comp (D s)‖ ≤ ‖D s‖ := by
      exact (Q.opNorm_comp_le _).trans (mul_le_of_le_one_left (norm_nonneg _) hQ)
    refine (norm_add_le _ _).trans (add_le_add ?_ hBs)
    exact ((B s).opNorm_comp_le _).trans (mul_le_mul hBs hQD (norm_nonneg _) hC₀)
  have h := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun s hs => (hDiff s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hDiff s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt) (by rw [hD0, norm_zero]) hBound t ht
  simpa only [D, sub_zero] using h

/-- The symplectic inverse defect has the same two physical weights.
The complex structures act on the full weighted target and the original
phase chart, respectively. -/
theorem oneDateCappedFlow_inverse (J U : (F →L[ℝ] F)ˣ) (K : (G →L[ℝ] G)ˣ)
    (W : F →L[ℝ] G)
    (hU : (↑U : F →L[ℝ] F).adjoint * ↑J * ↑U = ↑J)
    (hJAdj : W.comp (↑J : F →L[ℝ] F).adjoint = (↑K : G →L[ℝ] G).adjoint.comp W)
    (hInv : W.comp (↑J⁻¹ : F →L[ℝ] F) = (↑K⁻¹ : G →L[ℝ] G).comp W) :
    ‖W.comp (((↑U⁻¹ : F →L[ℝ] F) - 1).comp W.adjoint)‖ ≤
      ‖(↑K⁻¹ : G →L[ℝ] G)‖ * ‖W.comp (((↑U : F →L[ℝ] F) - 1).comp W.adjoint)‖ *
        ‖(↑K : G →L[ℝ] G)‖ := by
  let u := (↑U : F →L[ℝ] F)
  let j := (↑J : F →L[ℝ] F)
  let k := (↑K : G →L[ℝ] G)
  let kInv := (↑K⁻¹ : G →L[ℝ] G)
  let D := W.comp ((u - 1).comp W.adjoint)
  have hInvEq : (↑U⁻¹ : F →L[ℝ] F) - 1 =
      (↑J⁻¹ : F →L[ℝ] F) * (u - 1).adjoint * j := by
    have hJ' : u.adjoint * j = j * (↑U⁻¹ : F →L[ℝ] F) := by
      simpa only [u, j, mul_assoc, Units.mul_inv, mul_one] using
        congrArg (· * (↑U⁻¹ : F →L[ℝ] F)) hU
    rw [map_sub, ContinuousLinearMap.adjoint_one, mul_sub, sub_mul, mul_one,
      mul_assoc, hJ', ← mul_assoc, show (↑J⁻¹ : F →L[ℝ] F) * j = 1 from Units.inv_mul J, one_mul]
  have hRight : j.comp W.adjoint = W.adjoint.comp k := by
    simpa only [adjoint_comp, adjoint_adjoint, j, k] using
      (congrArg (fun B : F →L[ℝ] G => B.adjoint) hJAdj)
  have hEq : W.comp (((↑U⁻¹ : F →L[ℝ] F) - 1).comp W.adjoint) =
      (kInv.comp D.adjoint).comp k := by
    rw [hInvEq]
    simp only [mul_def, comp_assoc, hRight]
    rw [← comp_assoc W (↑J⁻¹ : F →L[ℝ] F), hInv, comp_assoc]
    simp only [D, adjoint_comp, adjoint_adjoint, comp_assoc, kInv]
  rw [hEq]
  have hNorm : ‖kInv.comp D.adjoint‖ ≤ ‖kInv‖ * ‖D‖ := by
    simpa only [adjoint.norm_map] using kInv.opNorm_comp_le D.adjoint
  exact ((kInv.comp D.adjoint).opNorm_comp_le _).trans
    (mul_le_mul_of_nonneg_right hNorm (norm_nonneg k))

section Classical

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Weighted forward and inverse defects of the exact classical matrix
of the ordered lift, along the same corrected path. -/
theorem oneDateMetaplecticCappedTransport_path
    {J : (Phase n →L[ℝ] Phase n)ˣ} {J₀ : (E →L[ℝ] E)ˣ} {A Δ : E →L[ℝ] Phase n}
    (T : CompactTransport J J₀ A Δ)
    (hJ₀ : (↑J : Phase n →L[ℝ] Phase n) = phaseMap n positionMomentumJ)
    (hNear : gronwallBound 0 (transportMajorant J J₀ A Δ) (transportMajorant J J₀ A Δ) 1 < 1)
    (W : Phase n →L[ℝ] G) (K : (G →L[ℝ] G)ˣ) (hW : ∀ x, ‖x‖ ≤ ‖W x‖)
    (hJ : W.comp (↑J : Phase n →L[ℝ] Phase n) = (↑K : G →L[ℝ] G).comp W)
    (hJAdj : W.comp (↑J : Phase n →L[ℝ] Phase n).adjoint = (↑K : G →L[ℝ] G).adjoint.comp W)
    (hInv : W.comp (↑J⁻¹ : Phase n →L[ℝ] Phase n) = (↑K⁻¹ : G →L[ℝ] G).comp W)
    {C : ℝ}
    (hC : ∀ t ∈ Icc (0 : ℝ) 1,
      let L := T.frame t
      let V := T.velocity t
      let v := ‖(↑K : G →L[ℝ] G)‖ * ‖W.comp V‖
      let l := ‖(↑K : G →L[ℝ] G)‖ * (‖W.comp L‖ * ‖(↑J₀⁻¹ : E →L[ℝ] E)‖)
      ‖(↑K⁻¹ : G →L[ℝ] G)‖ *
        (2 * (v * l) + l^2 * (‖L‖ * (‖(↑J : Phase n →L[ℝ] Phase n)‖ * ‖V‖))) ≤ C)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ U : (Phase n →L[ℝ] Phase n)ˣ, (↑U : Phase n →L[ℝ] Phase n) =
      phaseMap n (T.classical.matrix t) ∧
      ‖W.comp (((↑U : Phase n →L[ℝ] Phase n) - 1).comp W.adjoint)‖ ≤ gronwallBound 0 C C t ∧
      ‖W.comp (((↑U⁻¹ : Phase n →L[ℝ] Phase n) - 1).comp W.adjoint)‖ ≤
        ‖(↑K⁻¹ : G →L[ℝ] G)‖ * gronwallBound 0 C C t * ‖(↑K : G →L[ℝ] G)‖ := by
  let M (s : ℝ) := phaseMap n (T.classical.matrix s)
  let B (s : ℝ) := transportGenerator J (T.frame s) (T.velocity s)
    (frameLeftInverse ↑J J₀ (T.frame s))
  obtain ⟨R, hR, hRn⟩ := oneDateCappedWeight_has_leftInverse W hW
  have hD s (hs : s ∈ Icc (0 : ℝ) 1) : ‖W.comp ((B s).comp W.adjoint)‖ ≤ C :=
    (oneDateMetaplecticWeightedGenerator_bound J J₀ (T.frame s) (T.velocity s) W K hJ hJAdj hInv).trans
      (hC s hs)
  have h0 : M 0 = 1 := by simp only [M, T.classical.initial, map_one]
  have hFor := oneDateCappedFlow_difference W R hR hRn M B h0 T.classical.tangent hD ht
  have hNt : ‖T.classical.matrix t - 1‖ < 1 :=
    ((T.classical.near t ht).trans
      (gronwallBound_mono le_rfl (transportMajorant J J₀ A Δ).coe_nonneg
        (transportMajorant J J₀ A Δ).coe_nonneg ht.2)).trans_lt hNear
  have hUnit : IsUnit (M t) := by
    have h := isUnit_one_sub_of_norm_lt_one (show ‖1 - T.classical.matrix t‖ < 1 by
      rwa [norm_sub_rev])
    exact (show IsUnit (T.classical.matrix t) by simpa only [sub_sub_cancel] using h).map (phaseMap n)
  obtain ⟨U, hU⟩ := hUnit
  have hSymp : (↑U : Phase n →L[ℝ] Phase n).adjoint * ↑J * ↑U = ↑J := by
    rw [hU, hJ₀]
    dsimp only [M]
    rw [← star_eq_adjoint, ← map_star, ← map_mul, ← map_mul, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, T.classical.symplectic t ht]
  refine ⟨U, hU, by rwa [hU], (oneDateCappedFlow_inverse J U K W hSymp hJAdj hInv).trans ?_⟩
  rw [hU]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFor (norm_nonneg _)) (norm_nonneg _)

end Classical

end QG.Scalar.Laboratory
