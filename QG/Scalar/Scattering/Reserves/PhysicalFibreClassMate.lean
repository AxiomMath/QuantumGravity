import QG.Scalar.Scattering.Reserves.ReturnedCellSplice
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceMate

/-! The physical axial direction reverses with momentum. Returning
conjugation preserves the axial weight and scalar parity together. -/

noncomputable section
open Set Filter MeasureTheory QG.ScalarModel QG.Scalar.Binding
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering

open BindingSourceBundle (InternalFibre)
open BindingSourceRotation (spinMix spinWeight)
open BindingInternalRotation (representation spatial)
open private spatial_axis from QG.Scalar.BlackHoles.Binding.Vacancies.BindingInternalRotation
open private spinWeight_conj from QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceMate
open private shellNeg_measurePreserving from QG.Scalar.Scattering.Reserves.FourReserveInternalMate
open private internalFibreMate_inner from QG.Scalar.Scattering.Reserves.ReturnedCellSplice
open private physicalAxialFrame physicalAxialFrame_spatial from QG.Scalar.Scattering.Reserves.PhysicalAxialAction
open private reserveMomentumAxes from QG.Scalar.Scattering.Reserves.ReserveAxialMeasurableFrame
open private vacancyAxes vacancyFrameBasis from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyRotationFrame

private theorem axialCircle_neg_conjugate (a : AxialParameter) :
    (axialCircle (-a) : ℂ) = conj (axialCircle a : ℂ) := by
  rw [axialCircle, AddCircle.toCircle_neg]
  exact Circle.coe_inv_eq_conj (axialCircle a)

private theorem physicalAxial_opposite {P : Space3} (hP : P ≠ 0) (a : AxialParameter) :
    physicalAxial (-P) a = physicalAxial P (-a) := by
  let B := vacancyFrameBasis.toBasis.map (spatial (physicalAxialFrame P)).toLinearEquiv
  have hB (i : Axis) : B i = reserveMomentumAxes P i := by
    change spatial (physicalAxialFrame P) (vacancyFrameBasis.toBasis i) = _
    rw [show vacancyFrameBasis.toBasis i = axis i from EuclideanSpace.basisFun_apply _ _ i]
    exact physicalAxialFrame_spatial P hP i
  have hspatial : spatial (physicalAxial (-P) a) = spatial (physicalAxial P (-a)) := by
    apply B.ext_linearIsometryEquiv
    intro i
    rw [hB]
    have hneg := physicalAxial_transverse (-P) (neg_ne_zero.mpr hP) a
    have hpos := physicalAxial_transverse P hP (-a)
    rw [reservePlaneE_neg, reservePlaneF_neg] at hneg
    rw [axialCircle_neg_conjugate, Complex.conj_re, Complex.conj_im] at hpos
    fin_cases i
    · change spatial (physicalAxial (-P) a) (NormedSpace.normalize P) =
        spatial (physicalAxial P (-a)) (NormedSpace.normalize P)
      have ha : spatial (physicalAxial (-P) a) P = P := by
        have h := physicalAxial_fixes (-P) a
        rw [map_neg, neg_inj] at h
        exact h
      simp only [NormedSpace.normalize, map_smul, ha, physicalAxial_fixes]
    · change spatial (physicalAxial (-P) a) (reservePlaneE P) =
        spatial (physicalAxial P (-a)) (reservePlaneE P)
      rw [hneg.1, hpos.1, smul_neg, neg_smul]
    · change spatial (physicalAxial (-P) a) (reservePlaneF P) =
        spatial (physicalAxial P (-a)) (reservePlaneF P)
      rw [map_neg] at hneg
      apply neg_injective
      simp only [hneg.2, hpos.2, neg_neg, neg_add, smul_neg, neg_smul]
  apply Subtype.ext
  ext i j
  simpa only [spatial_axis] using congrArg (fun R : Space3 ≃ₗᵢ[ℝ] Space3 => R (axis j) i) hspatial

theorem internalFibreMate_rotation (g : VacancySO3) (v : InternalFibre) :
    internalFibreMate (representation g v) = representation g (internalFibreMate v) := by
  apply lp.ext
  funext n
  apply lp.ext
  funext σ
  apply Lp.ext
  let R := spatial g
  let S := vacancyShellIsometry R.symm n
  have hMate (τ : Spins (n+1)) :=
    (vacancyShellIsometry_measurePreserving R.symm n).quasiMeasurePreserving.ae (internalFibreMate_ae v n τ)
  filter_upwards [internalFibreMate_ae (representation g v) n σ,
    (shellNeg_measurePreserving n).quasiMeasurePreserving.ae (BindingInternalRotation.representation_ae g v n σ),
    BindingInternalRotation.representation_ae g (internalFibreMate v) n σ,
    ae_all_iff.mpr hMate] with q h₁ h₂ h₃ h₄
  change representation g v n σ (-q) = spinMix R (fun τ => v n τ (S (-q))) σ at h₂
  change representation g (internalFibreMate v) n σ q =
    spinMix R (fun τ => internalFibreMate v n τ (S q)) σ at h₃
  have he (τ : Spins (n+1)) : internalFibreMate v n τ (S q) = conj (v n τ (-(S q))) := h₄ τ
  rw [h₁, h₂, h₃, map_neg S]
  simp only [spinMix, he, map_sum, map_mul, spinWeight_conj]

theorem internalFibreMate_sign (v : InternalFibre) :
    internalFibreMate (internalScalarSign v) = internalScalarSign (internalFibreMate v) := by
  apply lp.ext
  funext n
  apply lp.ext
  funext σ
  apply Lp.ext
  have hSign (w : InternalFibre) : ∀ᵐ q : Shell n ∂volume,
      internalScalarSign w n σ q = RowSign.weight σ * w n σ q := by
    rw [internalScalarSign_apply]
    exact Lp.coeFn_smul _ _
  filter_upwards [internalFibreMate_ae (internalScalarSign v) n σ,
    (shellNeg_measurePreserving n).quasiMeasurePreserving.ae (hSign v),
    hSign (internalFibreMate v), internalFibreMate_ae v n σ] with q h₁ h₂ h₃ h₄
  change internalScalarSign v n σ (-q) = RowSign.weight σ * v n σ (-q) at h₂
  rw [h₁, h₂, h₃, h₄, map_mul]
  congr 1
  dsimp [RowSign.weight]
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i _
  split <;> simp

private theorem internalFibreMate_mem_oppositeClass {P : Space3} (hP : P ≠ 0)
    (s : ℤ) (odd : Bool) (v : InternalFibre) (hv : v ∈ (physicalAxialAction (-P)).classSpace s odd) :
    internalFibreMate v ∈ (physicalAxialAction P).classSpace s odd := by
  obtain ⟨hrot, hsign⟩ := ((physicalAxialAction (-P)).mem_classSpace s odd v).mp hv
  apply ((physicalAxialAction P).mem_classSpace s odd _).mpr
  constructor
  · intro a
    have ha := hrot (-a)
    change representation (physicalAxial (-P) (-a)) v = AxialAction.character s (-a) • v at ha
    rw [physicalAxial_opposite hP, neg_neg] at ha
    change representation (physicalAxial P a) (internalFibreMate v) = _
    rw [← internalFibreMate_rotation, ha, map_smulₛₗ]
    have hc : conj (AxialAction.character s (-a)) = AxialAction.character s a := by
      rw [axialCharacter_power, axialCharacter_power, axialCircle_neg_conjugate]
      let z : ℂ := axialCircle a
      change conj ((conj z) ^ s) = z ^ s
      rw [map_zpow₀ (starRingEnd ℂ), Complex.conj_conj]
    exact congrArg (· • internalFibreMate v) hc
  · change internalScalarSign v = _ at hsign
    change internalScalarSign (internalFibreMate v) = _
    rw [← internalFibreMate_sign, hsign, map_smulₛₗ]
    cases odd <;> simp [AxialAction.paritySign]

/-- Conjugate reversal transports the class projection at negative momentum
to exactly the same axial weight and parity at positive momentum. -/
theorem physicalClassProjection_mate {P : Space3} (hP : P ≠ 0) (s : ℤ) (odd : Bool) :
    conjugateInternal ((physicalAxialAction (-P)).classProjection s odd) =
      (physicalAxialAction P).classProjection s odd := by
  apply ContinuousLinearMap.ext
  intro v
  rw [conjugateInternal_apply, AxialAction.classProjection_eq_starProjection,
    AxialAction.classProjection_eq_starProjection]
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact internalFibreMate_mem_oppositeClass hP s odd _
      (((physicalAxialAction (-P)).classSpace s odd).starProjection_apply_mem _)
  · intro w hw
    have hw' := internalFibreMate_mem_oppositeClass (neg_ne_zero.mpr hP) s odd w (by simpa only [neg_neg] using hw)
    let B := (physicalAxialAction (-P)).classSpace s odd
    have hz := B.starProjection_inner_eq_zero (internalFibreMate v) (internalFibreMate w) hw'
    have he := internalFibreMate_inner (internalFibreMate v - B.starProjection (internalFibreMate v))
      (internalFibreMate w)
    rw [map_sub, internalFibreMate_involutive, internalFibreMate_involutive, hz, map_zero] at he
    exact he

/-- Returning covariance of the uncompressed field passes to its physical
class restriction. -/
theorem ae_physicalClass_restriction_mate (X : Space3 → Op internalFibreHilbert)
    (hX : ∀ᵐ P : Space3 ∂volume, conjugateInternal (X (-P)) = X P)
    (s : ℤ) (odd : Bool) :
    ∀ᵐ P : Space3 ∂volume, P ≠ 0 →
      conjugateInternal ((physicalAxialAction (-P)).classProjection s odd * X (-P)) =
        (physicalAxialAction P).classProjection s odd * X P := by
  filter_upwards [hX] with P hP hn
  rw [conjugateInternal_mul, physicalClassProjection_mate hn, hP]

end QG.Scalar.Scattering
