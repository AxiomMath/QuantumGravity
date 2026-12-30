import QG.Scalar.Integration.Shapes.RegisteredShapeOldCoefficients
import QG.Scalar.Integration.Shapes.RegisteredShapeOldRead

/-! The conjugate orientation action on the original labelled section adjoints. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH
open QG.Witness (pairWith)
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open private sectionPair_ae from QG.Scalar.Integration.Shapes.RegisteredShapeSectionKernel
open private paired_inner from QG.Scalar.Integration.Shapes.RegisteredShapeOldRead
open private recoilTurn recoilTurn_preserving from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalFrozenOpticalActions

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 470000

variable {c : Constants} {x : Realized c} {n : ℕ} {μ : Measure Front.Fine}
    [SFinite μ] [IsSeparable μ]
    (R : Split x.H x.H x.H) (rows : (Dits n).E →ₗᵢ[ℂ] Lp x.H.E 2 μ)
    (U : Unitary x.H x.H) (D : Unitary (Dits n) (Dits n))
    (σ : Front.Fine → Front.Fine) (L : Space3 ≃ₗᵢ[ℝ] Space3)

local notation "release" => μ.prod (volume : Measure Four)

/-- A unitary on the paired release and the original ordered kets
induces the conjugate orientation matrix on the complementary reads. -/
theorem sectionOld_action (preserve : MeasurePreserving σ μ μ) (invol : Function.Involutive σ)
    (pair : ∀ y z, U (R.pair y z) = R.pair (U y) (U z))
    (kets : ∀ i, ∀ᵐ t ∂μ, rows (D (ket i)) (σ t) = U (rows (ket i) t))
    (u v : Lp x.H.E 2 release)
    (action : ∀ᵐ q : Four ∂volume, ∀ᵐ t ∂μ, v (σ t, q) = U (u (t, recoilTurn L q))) :
    ∀ᵐ q : Four ∂volume, ∀ j, sectionOld R rows j v q =
      ∑ i, conj ⟪ket i, D.symm (ket j)⟫_ℂ • U (sectionOld R rows i u (recoilTurn L q)) := by
  let test (z : x.H.E) : (Dits n).E →L[ℂ] Lp x.H.E 2 μ :=
    ((pairWith R z).compLpL 2 μ).comp rows.toContinuousLinearMap
  have test_ae (z : x.H.E) (y : (Dits n).E) :
      test z y =ᵐ[μ] fun t => R.pair (rows y t) z :=
    sectionPair_ae R (rows y) z
  let turn := (recoilTurn_preserving L).quasiMeasurePreserving
  filter_upwards [action, recoilSections_ae v, turn.ae (recoilSections_ae u),
    ae_all_iff.mpr (fun j => sectionOld_ae R rows j v),
    turn.ae (ae_all_iff.mpr (fun i => sectionOld_ae R rows i u))]
    with q hAction hV hU hReadV hReadU j
  let V := recoilSections x.H μ v q
  let W := recoilSections x.H μ u (recoilTurn L q)
  have hColumn : ∀ᵐ t ∂μ, V (σ t) = U (W t) := by
    filter_upwards [preserve.quasiMeasurePreserving.ae hV, hU, hAction] with t hv hu ha
    exact hv.trans (ha.trans (congrArg (fun a => U a) hu.symm))
  have hInner (z : x.H.E) (i : Fin n) :
      ⟪test z (D (ket i)), V⟫_ℂ = ⟪sectionKernel R rows i (U.symm z), W⟫_ℂ := by
    refine paired_inner U preserve invol _ _ _ _ ?_ hColumn
    filter_upwards [preserve.quasiMeasurePreserving.ae (test_ae z (D (ket i))),
      sectionKernel_ae R rows i (U.symm z), kets i] with t ht ht' hk
    change test z (D (ket i)) (σ t) = R.pair (rows (D (ket i)) (σ t)) z at ht
    rw [ht, ht', pair, U.apply_symm_apply, hk]
  let α (i : Fin n) := ⟪ket i, D.symm (ket j)⟫_ℂ
  have expand : (∑ i, α i • D (ket i)) = ket j := by
    have basis : (∑ i, α i • ket i) = D.symm (ket j) :=
      (EuclideanSpace.basisFun (Fin n) ℂ).sum_repr' _
    calc
      _ = D (∑ i, α i • ket i) := by rw [map_sum]; simp only [map_smul]
      _ = _ := by rw [basis, D.apply_symm_apply]
  apply ext_inner_left ℂ
  intro z
  rw [hReadV j, ContinuousLinearMap.adjoint_inner_right, inner_sum]
  change ⟪test z (ket j), V⟫_ℂ = ∑ i, ⟪z, conj (α i) •
    U (sectionOld R rows i u (recoilTurn L q))⟫_ℂ
  rw [← expand, map_sum, sum_inner]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, inner_smul_left, hInner, inner_smul_right, hReadU i]
  let A := (sectionKernel R rows i).toContinuousLinearMap
  apply congrArg (conj (α i) * ·)
  change ⟪A (U.symm z), W⟫_ℂ = ⟪z, U (A.adjoint W)⟫_ℂ
  refine (A.adjoint_inner_right (U.symm z) W).symm.trans ?_
  simpa only [U.apply_symm_apply] using (U.inner_map_map (U.symm z) (A.adjoint W)).symm

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
