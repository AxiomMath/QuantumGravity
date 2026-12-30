import QG.Scalar.Scattering.Reserves.MeasuredOverlapPolar
import QG.Scalar.Scattering.Reserves.ReturnedCellSplice

/-! Returning covariance of the prescribed upper-cell spectral polar. -/

noncomputable section
open Set Filter MeasureTheory QG.ScalarModel QG.Canonical QG.Recognition QG.Spectral QG.Scalar.Binding
open scoped Classical Topology ComplexConjugate

namespace QG.Scalar.Scattering

open UpperClock BindingSourceBundle
open private Disk diskCompact spectrumToDisk fitTest norm_fitTest_le fitTest_tendsto
  from QG.Scalar.Scattering.Reserves.MeasuredOverlapPolar
open private overlapResolution overlapResolution_coordinate overlap_selfAdjoint
  overlapInverseRoot overlapInverseRoot_bb from QG.Scalar.Scattering.UpperClock.Operators.UpperFitPolar
open private spectralContinuousHom spectralContinuousHom_continuous continuousSymbol_bounded
  from QG.Scalar.Scattering.UpperClock.Operators.RetainedAxialPolar

local notation "IH" => internalFibreHilbert

private theorem continuous_conjugateInternal : Continuous conjugateInternal := by
  apply (LipschitzWith.of_dist_le_mul (K := 1) ?_).continuous
  intro T U
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  change ‖internalFibreMate (T (internalFibreMate v)) -
    internalFibreMate (U (internalFibreMate v))‖ ≤ ‖T - U‖ * ‖v‖
  rw [← map_sub, norm_internalFibreMate, ← norm_internalFibreMate v]
  exact (T - U).le_opNorm (internalFibreMate v)

private theorem conjugateInternal_sub' (T U : Op IH) :
    conjugateInternal (T - U) = conjugateInternal T - conjugateInternal U := by
  apply ContinuousLinearMap.ext
  intro v
  change internalFibreMate (T (internalFibreMate v) - U (internalFibreMate v)) =
    internalFibreMate (T (internalFibreMate v)) - internalFibreMate (U (internalFibreMate v))
  exact map_sub internalFibreMate _ _

set_option maxHeartbeats 800000 in
/-- Returning covariance of both exact overlap operators follows from that
of the two projections defining the overlap. -/
theorem conjugateInternal_overlap (X Z X' Z' : Op IH)
    (hX : CellFrame.IsProjection X) (hZ : CellFrame.IsProjection Z)
    (hX' : CellFrame.IsProjection X') (hZ' : CellFrame.IsProjection Z')
    (hXX : conjugateInternal X = X') (hZZ : conjugateInternal Z = Z')
    {a : ℝ} (ha : 0 < a) :
    conjugateInternal (goodOverlap X Z hX hZ a) = goodOverlap X' Z' hX' hZ' a ∧
    conjugateInternal (fittedPartial X Z hX hZ a) = fittedPartial X' Z' hX' hZ' a := by
  let hom (U V : Op IH) (hU : CellFrame.IsProjection U) (hV : CellFrame.IsProjection V) :
      C(Disk, ℂ) →⋆ₐ[ℂ] Op IH :=
    (spectralContinuousHom (overlapResolution U V hU hV)).comp
      (ContinuousMap.compStarAlgHom' ℂ ℂ (spectrumToDisk U V hU hV))
  have hc (U V : Op IH) (hU : CellFrame.IsProjection U) (hV : CellFrame.IsProjection V) :
      Continuous (hom U V hU hV) := by
    let : CompactSpace (spectrum ℂ (U * V * U)) := isCompact_iff_compactSpace.mp
      (ContinuousFunctionalCalculus.isCompact_spectrum (R := ℂ) (U * V * U))
    exact (spectralContinuousHom_continuous _).comp
      (ContinuousMap.continuous_precomp (spectrumToDisk U V hU hV))
  let h := hom X Z hX hZ
  let h' := hom X' Z' hX' hZ'
  let ψ : C(Disk, ℂ) →⋆ₐ[ℂ] Op IH :=
    { toFun f := conjugateInternal (h (star f))
      map_one' := by
        rw [star_one, map_one]
        apply ContinuousLinearMap.ext
        intro v
        exact internalFibreMate_involutive v
      map_zero' := by
        rw [star_zero, map_zero]
        apply ContinuousLinearMap.ext
        intro v
        change internalFibreMate 0 = 0
        exact map_zero internalFibreMate
      map_mul' f g := by rw [star_mul, mul_comm, map_mul, conjugateInternal_mul]
      map_add' f g := by
        rw [star_add, map_add]
        apply ContinuousLinearMap.ext
        intro v
        change internalFibreMate (h (star f) (internalFibreMate v) + h (star g) (internalFibreMate v)) =
          internalFibreMate (h (star f) (internalFibreMate v)) +
            internalFibreMate (h (star g) (internalFibreMate v))
        exact map_add internalFibreMate _ _
      commutes' z := by
        have hs : star (algebraMap ℂ C(Disk, ℂ) z) = algebraMap ℂ C(Disk, ℂ) (conj z) := by
          ext w
          rfl
        rw [hs, AlgHomClass.commutes]
        apply ContinuousLinearMap.ext
        intro v
        change internalFibreMate (conj z • internalFibreMate v) = z • v
        rw [map_smulₛₗ, internalFibreMate_involutive]
        change (star (star z)) • v = z • v
        rw [star_star]
      map_star' f := by
        rw [star_star, show star (conjugateInternal (h (star f))) =
          conjugateInternal (star (h (star f))) from conjugateInternal_adjoint _,
          ← map_star h, star_star] }
  have hId (U V : Op IH) (hU : CellFrame.IsProjection U) (hV : CellFrame.IsProjection V) :
      hom U V hU hV (.restrict Disk (.id ℂ)) = U * V * U :=
    overlapResolution_coordinate U V hU hV
  have hEq : ψ = h' := by
    apply ContinuousMap.starAlgHom_ext_map_X
    · exact continuous_conjugateInternal.comp ((hc X Z hX hZ).comp continuous_star)
    · exact hc X' Z' hX' hZ'
    simp only [Polynomial.toContinuousMapOnAlgHom_apply, Polynomial.toContinuousMapOn_X_eq_restrict_id]
    change conjugateInternal (h (star (.restrict Disk (.id ℂ)))) =
      hom X' Z' hX' hZ' (.restrict Disk (.id ℂ))
    rw [map_star, show h (.restrict Disk (.id ℂ)) = X * Z * X from hId X Z hX hZ,
      (overlap_selfAdjoint X Z hX hZ).star_eq, conjugateInternal_mul, conjugateInternal_mul,
      hXX, hZZ, hId]
  have hRamp (n : ℕ) : conjugateInternal (h (fitTest a ha n)) = h' (fitTest a ha n) := by
    have hReal : star (fitTest a ha n) = fitTest a ha n := by
      ext z
      exact Complex.conj_ofReal _
    have he := DFunLike.congr_fun hEq (fitTest a ha n)
    change conjugateInternal (h (star (fitTest a ha n))) = _ at he
    rwa [hReal] at he
  have hlim (U V : Op IH) (hU : CellFrame.IsProjection U) (hV : CellFrame.IsProjection V)
      (v : InternalFibre) :
      Tendsto (fun n => hom U V hU hV (fitTest a ha n) v) atTop
        (𝓝 ((overlapResolution U V hU hV).bounded (overlapInverseRoot a) v)) := by
    let S := overlapResolution U V hU hV
    let D := spectrumToDisk U V hU hV
    let : CompactSpace (spectrum ℂ (U * V * U)) := isCompact_iff_compactSpace.mp
      (ContinuousFunctionalCalculus.isCompact_spectrum (R := ℂ) (U * V * U))
    exact boundedTendsto S (fun n => continuousSymbol_bounded ((fitTest a ha n).comp D))
      (overlapInverseRoot_bb ha) v (C := (Real.sqrt a)⁻¹)
      (Eventually.of_forall fun n => ae_of_all _ fun z => norm_fitTest_le ha n (D z))
      (ae_of_all _ (fitTest_tendsto U V hU hV ha))
  have hRoot : conjugateInternal ((overlapResolution X Z hX hZ).bounded (overlapInverseRoot a)) =
      (overlapResolution X' Z' hX' hZ').bounded (overlapInverseRoot a) := by
    apply ContinuousLinearMap.ext
    intro v
    have hl := (internalFibreMate.continuous.tendsto _).comp
      (hlim X Z hX hZ (internalFibreMate v))
    have hr := hlim X' Z' hX' hZ' v
    apply tendsto_nhds_unique hl
    convert hr using 1
    funext n
    exact DFunLike.congr_fun (hRamp n) v
  have hPolar : conjugateInternal (fittedPartial X Z hX hZ a) =
      fittedPartial X' Z' hX' hZ' a := by
    simp only [fittedPartial, conjugateInternal_mul, hXX, hZZ, hRoot]
  refine ⟨?_, hPolar⟩
  rw [← fittedPartial_initial X Z hX hZ ha, ← fittedPartial_initial X' Z' hX' hZ' ha,
    conjugateInternal_mul, ← conjugateInternal_adjoint, hPolar]


end QG.Scalar.Scattering
