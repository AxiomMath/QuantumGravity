import QG.Scalar.Scattering.Reserves.PhysicalDirectionNormalization
import QG.Scalar.Scattering.Reserves.ReturningOverlapPolar
import QG.Scalar.Scattering.Reserves.MeasuredFourReserveCellSplice

/-! Naturality of the prescribed overlap polar under directional transport
and under the fixed returning conjugation. -/

noncomputable section
open Set Filter MeasureTheory QG.ScalarModel QG.Canonical QG.Recognition QG.Spectral QG.Scalar.Binding
open scoped Classical Topology InnerProductSpace

namespace QG.Scalar.Scattering

open UpperClock
open BindingSourceBundle (InternalFibre)
open BindingInternalRotation (representation)
open private Disk spectrumToDisk fitTest norm_fitTest_le fitTest_tendsto
  from QG.Scalar.Scattering.Reserves.MeasuredOverlapPolar
open private overlapResolution overlapResolution_coordinate overlapInverseRoot overlapInverseRoot_bb
  from QG.Scalar.Scattering.UpperClock.Operators.UpperFitPolar
open private spectralContinuousHom spectralContinuousHom_continuous continuousSymbol_bounded
  from QG.Scalar.Scattering.UpperClock.Operators.RetainedAxialPolar

local notation "IH" => internalFibreHilbert

private theorem continuous_directionUnitaryConjugation (U : InternalFibre ≃ₗᵢ[ℂ] InternalFibre) :
    Continuous U.conjStarAlgEquiv := by
  apply (LipschitzWith.of_dist_le_mul (K := 1) ?_).continuous
  intro T S
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, U.norm_map, ← U.symm.norm_map v]
  exact (T - S).le_opNorm (U.symm v)

set_option maxHeartbeats 700000 in
/-- Unitary transport preserves both operators of the exact overlap polar. -/
theorem directionUnitaryConjugation_overlap (U : InternalFibre ≃ₗᵢ[ℂ] InternalFibre)
    (X Z X' Z' : Op IH)
    (hX : CellFrame.IsProjection X) (hZ : CellFrame.IsProjection Z)
    (hX' : CellFrame.IsProjection X') (hZ' : CellFrame.IsProjection Z')
    (hXX : U.conjStarAlgEquiv X = X') (hZZ : U.conjStarAlgEquiv Z = Z')
    {a : ℝ} (ha : 0 < a) :
    U.conjStarAlgEquiv (goodOverlap X Z hX hZ a) = goodOverlap X' Z' hX' hZ' a ∧
    U.conjStarAlgEquiv (fittedPartial X Z hX hZ a) = fittedPartial X' Z' hX' hZ' a := by
  let hom (A B : Op IH) (hA : CellFrame.IsProjection A) (hB : CellFrame.IsProjection B) :
      C(Disk, ℂ) →⋆ₐ[ℂ] Op IH :=
    (spectralContinuousHom (overlapResolution A B hA hB)).comp
      (ContinuousMap.compStarAlgHom' ℂ ℂ (spectrumToDisk A B hA hB))
  have hc (A B : Op IH) (hA : CellFrame.IsProjection A) (hB : CellFrame.IsProjection B) :
      Continuous (hom A B hA hB) := by
    let : CompactSpace (spectrum ℂ (A * B * A)) := isCompact_iff_compactSpace.mp
      (ContinuousFunctionalCalculus.isCompact_spectrum (R := ℂ) (A * B * A))
    exact (spectralContinuousHom_continuous _).comp
      (ContinuousMap.continuous_precomp (spectrumToDisk A B hA hB))
  let h := hom X Z hX hZ
  let h' := hom X' Z' hX' hZ'
  let ψ := U.conjStarAlgEquiv.toStarAlgHom.comp h
  have hId (A B : Op IH) (hA : CellFrame.IsProjection A) (hB : CellFrame.IsProjection B) :
      hom A B hA hB (.restrict Disk (.id ℂ)) = A * B * A :=
    overlapResolution_coordinate A B hA hB
  have hEq : ψ = h' := by
    apply ContinuousMap.starAlgHom_ext_map_X
    · exact (continuous_directionUnitaryConjugation U).comp (hc X Z hX hZ)
    · exact hc X' Z' hX' hZ'
    simp only [Polynomial.toContinuousMapOnAlgHom_apply, Polynomial.toContinuousMapOn_X_eq_restrict_id]
    change U.conjStarAlgEquiv (h (.restrict Disk (.id ℂ))) =
      hom X' Z' hX' hZ' (.restrict Disk (.id ℂ))
    rw [show h (.restrict Disk (.id ℂ)) = X * Z * X from hId X Z hX hZ,
      map_mul, map_mul, hXX, hZZ, hId]
  have hlim (A B : Op IH) (hA : CellFrame.IsProjection A) (hB : CellFrame.IsProjection B)
      (v : InternalFibre) :
      Tendsto (fun n => hom A B hA hB (fitTest a ha n) v) atTop
        (𝓝 ((overlapResolution A B hA hB).bounded (overlapInverseRoot a) v)) := by
    let S := overlapResolution A B hA hB
    let D := spectrumToDisk A B hA hB
    let : CompactSpace (spectrum ℂ (A * B * A)) := isCompact_iff_compactSpace.mp
      (ContinuousFunctionalCalculus.isCompact_spectrum (R := ℂ) (A * B * A))
    exact boundedTendsto S (fun n => continuousSymbol_bounded ((fitTest a ha n).comp D))
      (overlapInverseRoot_bb ha) v (C := (Real.sqrt a)⁻¹)
      (Eventually.of_forall fun n => ae_of_all _ fun z => norm_fitTest_le ha n (D z))
      (ae_of_all _ (fitTest_tendsto A B hA hB ha))
  have hRoot : U.conjStarAlgEquiv ((overlapResolution X Z hX hZ).bounded (overlapInverseRoot a)) =
      (overlapResolution X' Z' hX' hZ').bounded (overlapInverseRoot a) := by
    apply ContinuousLinearMap.ext
    intro v
    have hl := (U.continuous.tendsto _).comp (hlim X Z hX hZ (U.symm v))
    have hr := hlim X' Z' hX' hZ' v
    apply tendsto_nhds_unique hl
    convert hr using 1
    funext n
    exact DFunLike.congr_fun (DFunLike.congr_fun hEq (fitTest a ha n)) v
  have hPolar : U.conjStarAlgEquiv (fittedPartial X Z hX hZ a) = fittedPartial X' Z' hX' hZ' a := by
    simp only [fittedPartial, map_mul, hXX, hZZ, hRoot]
  refine ⟨?_, hPolar⟩
  have hs (T : Op IH) : U.conjStarAlgEquiv T.adjoint = (U.conjStarAlgEquiv T).adjoint :=
    map_star U.conjStarAlgEquiv.toStarAlgHom T
  rw [← fittedPartial_initial X Z hX hZ ha, ← fittedPartial_initial X' Z' hX' hZ' ha,
    map_mul, hs, hPolar]

/-- Operator conjugation by the fixed directional mate. -/
def directionMateConjugation (T : Op IH) : Op IH :=
  (representation physicalDirectionFlip).conjStarAlgEquiv (conjugateInternal T)

theorem directionMateConjugation_apply (T : Op IH) (x : InternalFibre) :
    directionMateConjugation T x = physicalDirectionMate (T (physicalDirectionMate x)) := by
  have hInv (v : InternalFibre) :
      (representation physicalDirectionFlip).symm v = representation physicalDirectionFlip v := by
    rw [← directionRepresentation_inv, inv_eq_of_mul_eq_one_left physicalDirectionFlip_mul_self]
  rw [directionMateConjugation, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    conjugateInternal_apply, hInv, physicalDirectionMate_apply, physicalDirectionMate_apply,
    internalFibreMate_rotation]

theorem directionMateConjugation_eq_iff (T : Op IH) :
    directionMateConjugation T = T ↔ Function.Commute physicalDirectionMate T := by
  constructor
  · intro h u
    have hv := DFunLike.congr_fun h (physicalDirectionMate u)
    rwa [directionMateConjugation_apply, physicalDirectionMate_involutive] at hv
  · intro h
    apply ContinuousLinearMap.ext
    intro u
    rw [directionMateConjugation_apply, h, physicalDirectionMate_involutive]

/-- The exact overlap polar commutes with the fixed returning conjugation
whenever both its input projections do. -/
theorem directionMate_overlap (X Z : Op IH) (hX : CellFrame.IsProjection X) (hZ : CellFrame.IsProjection Z)
    (hXX : Function.Commute physicalDirectionMate X) (hZZ : Function.Commute physicalDirectionMate Z)
    {a : ℝ} (ha : 0 < a) :
    Function.Commute physicalDirectionMate (goodOverlap X Z hX hZ a) ∧
    Function.Commute physicalDirectionMate (fittedPartial X Z hX hZ a) := by
  let hXC := conjugateInternal X
  let hZC := conjugateInternal Z
  have hProj (T : Op IH) (hT : CellFrame.IsProjection T) :
      CellFrame.IsProjection (conjugateInternal T) := by
    refine ⟨?_, ?_⟩
    · change (conjugateInternal T).adjoint = conjugateInternal T
      rw [conjugateInternal_adjoint, show T.adjoint = T from hT.1.star_eq]
    · rw [← conjugateInternal_mul, hT.2]
  have hX' : CellFrame.IsProjection hXC := hProj X hX
  have hZ' : CellFrame.IsProjection hZC := hProj Z hZ
  obtain ⟨hQ, hF⟩ := conjugateInternal_overlap X Z hXC hZC hX hZ hX' hZ' rfl rfl ha
  obtain ⟨hQ', hF'⟩ := directionUnitaryConjugation_overlap (representation physicalDirectionFlip)
    hXC hZC X Z hX' hZ' hX hZ
    ((directionMateConjugation_eq_iff X).mpr hXX)
    ((directionMateConjugation_eq_iff Z).mpr hZZ) ha
  refine ⟨(directionMateConjugation_eq_iff _).mp ?_, (directionMateConjugation_eq_iff _).mp ?_⟩
  · rw [directionMateConjugation, hQ, hQ']
  · rw [directionMateConjugation, hF, hF']

/-- The directional normalization is conjugation by the inverse frame. -/
theorem physicalDirectionNormalize_eq_conj (T : Space3 → Op IH) (P : Space3) :
    physicalDirectionNormalize T P = (physicalDirectionRotation P).symm.conjStarAlgEquiv (T P) := by
  apply ContinuousLinearMap.ext
  intro v
  apply (physicalDirectionRotation P).injective
  rw [physicalDirectionNormalize_apply, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.symm_symm, LinearIsometryEquiv.apply_symm_apply]

/-- The Cartesian lift is conjugation by the oriented frame. -/
theorem physicalDirectionLift_eq_conj (T : Space3 → Op IH) (P : Space3) :
    physicalDirectionLift T P = (physicalDirectionRotation P).conjStarAlgEquiv (T P) := by
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨u, rfl⟩ := (physicalDirectionRotation P).surjective v
  rw [physicalDirectionLift_apply, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.symm_apply_apply]

end QG.Scalar.Scattering
