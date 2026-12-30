import QG.Scalar.Scattering.AnnularFrames.CellAnnularRegularOrbit
import QG.Scalar.Scattering.AnnularFrames.CellAnnularHalfTurnReality
import Mathlib.Analysis.Complex.Basic

/-! Complex regular waves and their right-involution real form. -/

noncomputable section
open Filter Function MeasureTheory Set
open scoped ComplexConjugate ENNReal

namespace QG.Scalar.Scattering.AnnularFrame
open QG.Scalar.Binding

open private vacancySO3_univ from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyFrameHaar

/-- Right translations preserve the normalized Haar measure as well. -/
theorem regularHaar_right (k : VacancySO3) :
    MeasurePreserving (· * k) vacancySO3Haar vacancySO3Haar := by
  let μ := vacancySO3Haar
  have hm : Measurable (fun g : VacancySO3 => g * k) := measurable_id.mul_const k
  refine ⟨hm, ?_⟩
  let ν := Measure.map (· * k) μ
  let _ : IsFiniteMeasure ν := μ.isFiniteMeasure_map (· * k)
  have h := Measure.haarMeasure_unique ν vacancySO3_univ
  change ν = ν univ • μ at h
  have hν : ν univ = 1 := by
    change Measure.map (· * k) vacancySO3Haar univ = 1
    rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, vacancySO3Haar_univ]
  change ν = μ
  simpa only [hν, one_smul] using h

/-- The complex unitary form of the left regular action. -/
def regularComplexRotation (h : VacancySO3) : RotationWaves ℂ ≃ₗᵢ[ℂ] RotationWaves ℂ where
  toEquiv := (regularRotation h).toEquiv
  map_add' := (regularRotation h).map_add
  map_smul' := (Lp.compMeasurePreservingₗᵢ ℂ _
    (measurePreserving_mul_left vacancySO3Haar h⁻¹)).map_smul
  norm_map' := (regularRotation h).norm_map

theorem ae_regularComplexRotation (h : VacancySO3) (f : RotationWaves ℂ) :
    ⇑(regularComplexRotation h f) =ᵐ[vacancySO3Haar] fun g => f (h⁻¹ * g) :=
  ae_regularRotate h f

private def rightRegular (k : VacancySO3) : RotationWaves ℂ →ₗᵢ[ℂ] RotationWaves ℂ :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (regularHaar_right k)

private theorem ae_rightRegular (k : VacancySO3) (f : RotationWaves ℂ) :
    ⇑(rightRegular k f) =ᵐ[vacancySO3Haar] fun g => f (g * k) :=
  Lp.coeFn_compMeasurePreserving f (regularHaar_right k)

private theorem rightRegular_involutive (k : VacancySO3) (hk : k * k = 1) :
    Involutive (rightRegular k) := by
  intro f
  apply Lp.ext
  filter_upwards [ae_rightRegular k (rightRegular k f),
    (regularHaar_right k).quasiMeasurePreserving.ae (ae_rightRegular k f)] with g h₁ h₂
  rw [h₁, show rightRegular k f (g * k) = f ((g * k) * k) from h₂, mul_assoc, hk, mul_one]

/-- A right translation of order two on the complex regular carrier. -/
def regularRightInvolution (k : VacancySO3) (hk : k * k = 1) :
    RotationWaves ℂ ≃ₗᵢ[ℂ] RotationWaves ℂ :=
  LinearIsometryEquiv.ofSurjective (rightRegular k) (rightRegular_involutive k hk).surjective

theorem ae_regularRightInvolution (k : VacancySO3) (hk : k * k = 1) (f : RotationWaves ℂ) :
    ⇑(regularRightInvolution k hk f) =ᵐ[vacancySO3Haar] fun g => f (g * k) :=
  ae_rightRegular k f

/-- Conjugation of coefficients on the normalized Haar carrier. -/
def regularConjugation : RotationWaves ℂ →+ RotationWaves ℂ :=
  (Complex.conjCLE.toContinuousLinearMap.compLpL 2 vacancySO3Haar).toLinearMap.toAddMonoidHom

theorem ae_regularConjugation (f : RotationWaves ℂ) :
    ⇑(regularConjugation f) =ᵐ[vacancySO3Haar] fun g => conj (f g) :=
  Complex.conjCLE.toContinuousLinearMap.coeFn_compLp' f

theorem regularConjugation_smul (a : ℂ) (f : RotationWaves ℂ) :
    regularConjugation (a • f) = conj a • regularConjugation f := by
  apply Lp.ext
  filter_upwards [ae_regularConjugation (a • f), ae_regularConjugation f, Lp.coeFn_smul a f,
    Lp.coeFn_smul (conj a) (regularConjugation f)] with g h₁ h₂ h₃ h₄
  rw [h₁, h₄, Pi.smul_apply, h₂, h₃, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul]

private theorem regularConjugation_commutes (k : VacancySO3) (hk : k * k = 1) :
    Function.Commute regularConjugation (regularRightInvolution k hk) := by
  intro f
  apply Lp.ext
  filter_upwards [ae_regularConjugation (regularRightInvolution k hk f),
    ae_regularRightInvolution k hk (regularConjugation f),
    ae_regularRightInvolution k hk f,
    (regularHaar_right k).quasiMeasurePreserving.ae (ae_regularConjugation f)]
    with g h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃]
  exact h₄.symm

private theorem regularLeft_commutes_right (h k : VacancySO3) (hk : k * k = 1) :
    Function.Commute (regularComplexRotation h) (regularRightInvolution k hk) := by
  intro f
  apply Lp.ext
  filter_upwards [ae_regularComplexRotation h (regularRightInvolution k hk f),
    ae_regularRightInvolution k hk (regularComplexRotation h f),
    (measurePreserving_mul_left vacancySO3Haar h⁻¹).quasiMeasurePreserving.ae
      (ae_regularRightInvolution k hk f),
    (regularHaar_right k).quasiMeasurePreserving.ae (ae_regularComplexRotation h f)]
    with g h₁ h₂ h₃ h₄
  rw [h₁, h₂, show regularRightInvolution k hk f (h⁻¹ * g) = _ from h₃,
    show regularComplexRotation h f (g * k) = _ from h₄, mul_assoc]

/-- The Haar phase change intertwining conjugation and right-translated
conjugation, while preserving the left action. -/
def regularReversalPhase (k : VacancySO3) (hk : k * k = 1) :
    RotationWaves ℂ ≃ₗᵢ[ℂ] RotationWaves ℂ :=
  halfTurnRealStructure (regularRightInvolution k hk) (rightRegular_involutive k hk)

theorem regularReversalPhase_rotation (k : VacancySO3) (hk : k * k = 1)
    (h : VacancySO3) (f : RotationWaves ℂ) :
    regularReversalPhase k hk (regularComplexRotation h f) =
      regularComplexRotation h (regularReversalPhase k hk f) :=
  halfTurnRealStructure_commutes _ _ _ (regularLeft_commutes_right h k hk) f

theorem regularReversalPhase_conjugation (k : VacancySO3) (hk : k * k = 1) (f : RotationWaves ℂ) :
    regularRightInvolution k hk (regularConjugation (regularReversalPhase k hk f)) =
      regularReversalPhase k hk (regularConjugation f) :=
  halfTurnRealStructure_reversal _ _ _ regularConjugation_smul (regularConjugation_commutes k hk) f

end QG.Scalar.Scattering.AnnularFrame
