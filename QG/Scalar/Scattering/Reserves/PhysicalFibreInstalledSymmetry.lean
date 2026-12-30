import QG.Scalar.Scattering.Reserves.PhysicalFibreClassReduction
import QG.Scalar.Scattering.Reserves.PhysicalFibreClassMate
import QG.Scalar.Scattering.Reserves.PhysicalFibreSymmetryTransfer
import QG.Scalar.Scattering.Reserves.PhysicalFibrePositiveActions
import QG.Scalar.Scattering.Reserves.FourReserveSpanMate

/-! Transfer the global Fock symmetries to the axial and returning laws
required of any measurable field of an installed fitted operator. -/

noncomputable section
open Set Filter MeasureTheory QG.ScalarModel QG.Canonical QG.Scalar.Binding
open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering

open BindingSourceBundle (InternalFibre MomentumBundle)
open BindingInternalRotation (representation spatial)
open private internalFibreMateEquiv from QG.Scalar.Scattering.Reserves.FourReserveSpanMate
open private internalFibreMate_inner from QG.Scalar.Scattering.Reserves.ReturnedCellSplice

variable {c : Constants} (x : Realized c) (T : Op x.H)
    (hVac : Commute T (x.F.number.P {(0 : ℝ)}))
    (X : Space3 → InternalFibre →L[ℂ] InternalFibre)
    (hRep : ∀ u : MomentumBundle, trialBundleLift x (trialPositiveRestrict x T hVac) u
      =ᵐ[volume] fun P => X P (u P))

include hRep

theorem ae_installedFibre_rotation (g : VacancySO3)
    (hGlobal : Commute T (unitaryOp (x.F.boost (physicalRotationLorentz g)))) :
    ∀ᵐ P : Space3 ∂volume, ∀ u,
      X (spatial g P) (representation g u) = representation g (X P u) := by
  let R := spatial g
  let B := R.symm.toMeasurableEquiv
  let V := trialPositiveRotation x g
  let U := trialPositiveRestrict x T hVac
  let A := (representation g).toContinuousLinearEquiv
  have hUV : Function.Commute U V := fun v =>
    Subtype.ext (DFunLike.congr_fun hGlobal.eq v.val)
  have hVInner (v w : trialPositive x) : ⟪V v, V w⟫_ℂ = ⟪v, w⟫_ℂ :=
    (x.F.boost (physicalRotationLorentz g)).inner_map_map v.val w.val
  have h := ae_fibre_covariance_of_trialPositive x U X hRep B R.symm.measurePreserving A V
    (trialPositiveRotation_surjective x g) (ContinuousLinearMap.id ℝ ℂ)
    (fun u v => (representation g).inner_map_map u v) hVInner (trialPositiveBundle_rotation x g) hUV
  filter_upwards [R.measurePreserving.quasiMeasurePreserving.ae h] with P hP u
  have hp := hP u
  change X (R P) (representation g u) = representation g (X (R.symm (R P)) u) at hp
  rwa [R.symm_apply_apply] at hp

theorem ae_installedFibre_sign (hGlobal : Commute T (unitaryOp x.θ.boundary.symmetry.sign)) :
    ∀ᵐ P : Space3 ∂volume, ∀ u, X P (internalScalarSign u) = internalScalarSign (X P u) := by
  let V := trialPositiveSign x
  let U := trialPositiveRestrict x T hVac
  let A := internalScalarSign.toContinuousLinearEquiv
  have hUV : Function.Commute U V := fun v =>
    Subtype.ext (DFunLike.congr_fun hGlobal.eq v.val)
  have hVInner (v w : trialPositive x) : ⟪V v, V w⟫_ℂ = ⟪v, w⟫_ℂ :=
    x.θ.boundary.symmetry.sign.inner_map_map v.val w.val
  exact ae_fibre_covariance_of_trialPositive x U X hRep (MeasurableEquiv.refl _)
    (MeasurePreserving.id _) A V (trialPositiveSign_surjective x) (ContinuousLinearMap.id ℝ ℂ)
    (fun u v => internalScalarSign.inner_map_map u v) hVInner (trialPositiveBundle_sign x) hUV

theorem ae_installedFibre_mate (hGlobal : Function.Commute T x.θ.boundary.symmetry.mate) :
    ∀ᵐ P : Space3 ∂volume, conjugateInternal (X (-P)) = X P := by
  let V := trialPositiveMate x
  let U := trialPositiveRestrict x T hVac
  let N : Space3 ≃ₗᵢ[ℝ] Space3 := LinearIsometryEquiv.neg ℝ
  have hUV : Function.Commute U V := fun v => Subtype.ext (hGlobal v.val)
  have hVInner (v w : trialPositive x) : ⟪V v, V w⟫_ℂ = Complex.conjCLE ⟪v, w⟫_ℂ :=
    x.θ.boundary.symmetry.anti v.val w.val
  have h := ae_fibre_covariance_of_trialPositive x U X hRep N.toMeasurableEquiv N.measurePreserving
    internalFibreMateEquiv V (trialPositiveMate_surjective x) Complex.conjCLE.toContinuousLinearMap
    internalFibreMate_inner hVInner (trialPositiveBundle_mate x) hUV
  filter_upwards [h] with P hP
  apply ContinuousLinearMap.ext
  intro v
  have he := hP (internalFibreMate v)
  change X P (internalFibreMate (internalFibreMate v)) =
    internalFibreMate (X (-P) (internalFibreMate v)) at he
  rw [internalFibreMate_involutive] at he
  exact he.symm

/-- Global rotation, scalar reflection and returning laws supply both
class premises of the fitted reserve splice for a represented operator. -/
theorem ae_installedFibre_class_symmetry
    (hX : ∀ u, StronglyMeasurable (fun P => X P u))
    (hRot : ∀ g : VacancySO3, Commute T (unitaryOp (x.F.boost (physicalRotationLorentz g))))
    (hSign : Commute T (unitaryOp x.θ.boundary.symmetry.sign))
    (hMate : Function.Commute T x.θ.boundary.symmetry.mate) :
    ∀ᵐ P : Space3 ∂volume, ∀ s odd,
      Commute ((physicalAxialAction P).classProjection s odd) (X P) ∧
      (P ≠ 0 → conjugateInternal ((physicalAxialAction (-P)).classProjection s odd * X (-P)) =
        (physicalAxialAction P).classProjection s odd * X P) := by
  have hR := ae_physicalClass_reduction X hX
    (fun g => ae_installedFibre_rotation x T hVac X hRep g (hRot g))
    (ae_installedFibre_sign x T hVac X hRep hSign)
  have hM := ae_installedFibre_mate x T hVac X hRep hMate
  filter_upwards [hR, hM] with P hP hm s odd
  exact ⟨hP s odd, fun h0 => by rw [conjugateInternal_mul, physicalClassProjection_mate h0, hm]⟩

end QG.Scalar.Scattering
