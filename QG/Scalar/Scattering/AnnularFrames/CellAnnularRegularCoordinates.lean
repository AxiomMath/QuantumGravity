import QG.Scalar.Scattering.AnnularFrames.CellAnnularRegularReversal
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Scalar coordinates for vector-valued regular waves on normalized Haar measure. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace QG.Scalar.Scattering.AnnularFrame
open QG.Scalar.Binding

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem regularWave_norm_sq (f : RotationWaves H) :
    ‖f‖ ^ 2 = ∫ g, ‖f g‖ ^ 2 ∂vacancySO3Haar := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) f f)]
  exact integral_congr_ae (ae_of_all _ fun g => (norm_sq_eq_re_inner (𝕜 := ℂ) (f g)).symm)

variable (B : HilbertBasis I ℂ H)

private def regularCoordinate (i : I) : RotationWaves H →L[ℂ] RotationWaves ℂ :=
  (innerSL ℂ (B i)).compLpL 2 vacancySO3Haar

private theorem ae_regularCoordinate (i : I) (f : RotationWaves H) :
    ⇑(regularCoordinate B i f) =ᵐ[vacancySO3Haar] fun g => ⟪B i, f g⟫_ℂ :=
  (innerSL ℂ (B i)).coeFn_compLp' f

variable [Countable I]

private theorem regularCoordinate_hasSum (f : RotationWaves H) :
    HasSum (fun i => ‖regularCoordinate B i f‖ ^ 2) (‖f‖ ^ 2) := by
  have hpoint (g : VacancySO3) : HasSum (fun i => ‖⟪B i, f g⟫_ℂ‖ ^ 2) (‖f g‖ ^ 2) := by
    simpa only [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two, B.repr.norm_map,
      B.repr_apply_apply] using lp.hasSum_norm (p := (2 : ℝ≥0∞)) (by norm_num) (B.repr (f g))
  have hmeas (i : I) : AEStronglyMeasurable (fun g => ‖⟪B i, f g⟫_ℂ‖ ^ 2) vacancySO3Haar :=
    ((Lp.aestronglyMeasurable (regularCoordinate B i f)).norm.pow 2).congr
      ((ae_regularCoordinate B i f).mono fun g hg => congrArg (fun z : ℂ => ‖z‖ ^ 2) hg)
  have hnorm (i : I) : ‖regularCoordinate B i f‖ ^ 2 = ∫ g, ‖⟪B i, f g⟫_ℂ‖ ^ 2 ∂vacancySO3Haar := by
    rw [regularWave_norm_sq]
    exact integral_congr_ae ((ae_regularCoordinate B i f).mono fun g hg => congrArg (fun z : ℂ => ‖z‖ ^ 2) hg)
  have hfi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)
  simp_rw [hnorm]
  rw [regularWave_norm_sq]
  refine hasSum_integral_of_dominated_convergence (fun i g => ‖⟪B i, f g⟫_ℂ‖ ^ 2) hmeas ?_
    (ae_of_all _ fun g => (hpoint g).summable) ?_ (ae_of_all _ hpoint)
  · intro i
    exact ae_of_all _ fun _ => (Real.norm_of_nonneg (sq_nonneg _)).le
  · exact hfi.congr (ae_of_all _ fun g => (hpoint g).tsum_eq.symm)

private def regularCoordinateSequence (f : RotationWaves H) :
    lp (fun _ : I => RotationWaves ℂ) 2 :=
  ⟨fun i => regularCoordinate B i f,
    memℓp_gen (by simpa only [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two]
      using (regularCoordinate_hasSum B f).summable)⟩

/-- Extract scalar Haar waves along a countable Hilbert basis. The integrated
Parseval identity gives an isometry with the exact Hilbert sum norm. -/
def regularCoordinates : RotationWaves H →ₗᵢ[ℂ] lp (fun _ : I => RotationWaves ℂ) 2 where
  toFun := regularCoordinateSequence B
  map_add' f g := by
    apply lp.ext
    funext i
    exact (regularCoordinate B i).map_add f g
  map_smul' a f := by
    apply lp.ext
    funext i
    exact (regularCoordinate B i).map_smul a f
  norm_map' f := by
    change ‖regularCoordinateSequence B f‖ = ‖f‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    calc
      ‖regularCoordinateSequence B f‖ ^ 2 = ∑' i, ‖regularCoordinate B i f‖ ^ 2 := by
        have hn := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
          (regularCoordinateSequence B f)
        simp only [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two] at hn
        exact hn
      _ = ‖f‖ ^ 2 := (regularCoordinate_hasSum B f).tsum_eq

theorem ae_regularCoordinates (f : RotationWaves H) (i : I) :
    ⇑(regularCoordinates B f i) =ᵐ[vacancySO3Haar] fun g => ⟪B i, f g⟫_ℂ :=
  ae_regularCoordinate B i f

theorem regularCoordinates_rotation (h : VacancySO3) (f : RotationWaves H) (i : I) :
    regularCoordinates B (regularRotate h f) i = regularComplexRotation h (regularCoordinates B f i) := by
  apply Lp.ext
  filter_upwards [ae_regularCoordinates B (regularRotate h f) i, ae_regularRotate h f,
    ae_regularComplexRotation h (regularCoordinates B f i),
    (measurePreserving_mul_left vacancySO3Haar h⁻¹).quasiMeasurePreserving.ae
      (ae_regularCoordinates B f i)] with g h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃]
  exact h₄.symm

/-- In a basis fixed by a conjugation, the induced operation on every
coordinate is ordinary complex conjugation. -/
theorem regularCoordinates_reversal (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ x y : H, ⟪C x, C y⟫_ℂ = conj ⟪x, y⟫_ℂ) (hb : ∀ i, C (B i) = B i)
    (f : RotationWaves H) (i : I) :
    regularCoordinates B (C.toContinuousLinearEquiv.toContinuousLinearMap.compLp f) i =
      regularConjugation (regularCoordinates B f i) := by
  apply Lp.ext
  filter_upwards [ae_regularCoordinates B (C.toContinuousLinearEquiv.toContinuousLinearMap.compLp f) i,
    C.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLp' f,
    ae_regularCoordinates B f i, ae_regularConjugation (regularCoordinates B f i)] with g h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₄, h₃]
  change ⟪B i, C (f g)⟫_ℂ = conj ⟪B i, f g⟫_ℂ
  simpa only [hb i] using hC (B i) (f g)

end QG.Scalar.Scattering.AnnularFrame
