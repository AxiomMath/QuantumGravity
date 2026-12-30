import QG.Scalar.Scattering.Delay.DelayFockTransfer

/-! Fourier transport on the Euclidean space of all legs of one occupation.
The density argument follows the one-particle covariance in
`QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingGateCovariance`. -/

noncomputable section

open Filter FourierTransform Function Set MeasureTheory
open scoped ComplexConjugate ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace QG.Scalar.Scattering.RadialMotion

open private lpMultiplier from QG.Canonical.RadialDelay
open private lpMultiplier_ae from QG.Scalar.Scattering.Delay.DelayFockTransfer

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "vol" => (volume : Measure E)
private abbrev Spatial (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] := Lp ℂ 2 (volume : Measure E)
private local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem motion_measurePreserving (R : E ≃ₗᵢ[ℝ] E) (y : E) :
    MeasurePreserving (fun x => R.symm (x - y)) vol vol := by
  simpa only [Function.comp_def, sub_eq_add_neg] using
    R.symm.measurePreserving.comp (measurePreserving_add_right vol (-y))

private def positionMotion (R : E ≃ₗᵢ[ℝ] E) (y : E) : (Spatial E) →ₗᵢ[ℂ] (Spatial E) :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x => R.symm (x - y)) (motion_measurePreserving R y)

private theorem positionMotion_ae (R : E ≃ₗᵢ[ℝ] E) (y : E) (u : (Spatial E)) :
    (positionMotion R y u : E → ℂ) =ᵐ[vol] fun x => u (R.symm (x - y)) :=
  Lp.coeFn_compMeasurePreserving u (motion_measurePreserving R y)

private def translationPhase (y p : E) : ℂ :=
  Complex.exp (↑(-2 * Real.pi * ⟪y,p⟫_ℝ) * Complex.I)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem translationPhase_continuous (y : E) : Continuous (translationPhase y) := by
  unfold translationPhase
  fun_prop

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem translationPhase_norm (y p : E) : ‖translationPhase y p‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem fourier_motion_fun (f : E → ℂ) (R : E ≃ₗᵢ[ℝ] E)
    (y p : E) :
    𝓕 (fun x => f (R.symm (x-y))) p = translationPhase y p * 𝓕 f (R.symm p) := by
  let D (x : E) := translationPhase x (R.symm p) * f x
  have hme : MeasurableEmbedding (fun x : E => R.symm (x-y)) :=
    ((Homeomorph.subRight y).trans R.symm.toHomeomorph).measurableEmbedding
  calc
    _ = translationPhase y p * ∫ x, D (R.symm (x-y)) := by
      rw [Real.fourier_eq', ← integral_const_mul]
      apply integral_congr_ae
      apply ae_of_all
      intro x
      change translationPhase x p * f (R.symm (x-y)) =
        translationPhase y p * (translationPhase (R.symm (x-y)) (R.symm p) * f (R.symm (x-y)))
      rw [← mul_assoc]
      congr 1
      have hi : ⟪x,p⟫_ℝ = ⟪y,p⟫_ℝ + ⟪R.symm (x-y),R.symm p⟫_ℝ := by
        rw [R.symm.inner_map_map, inner_sub_left]
        ring
      unfold translationPhase
      rw [hi, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    _ = _ := by rw [(motion_measurePreserving R y).integral_comp hme D, Real.fourier_eq']; rfl

private theorem fourier_conjugate_fun (f : E → ℂ) (p : E) :
    𝓕 (fun x => conj (f x)) p = conj (𝓕 f (-p)) := by
  rw [Real.fourier_eq', Real.fourier_eq', ← integral_conj]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    simp [smul_eq_mul, ← Complex.exp_conj, map_ofNat]

private def spectralMotion (R : E ≃ₗᵢ[ℝ] E) (y : E) : (Spatial E) →L[ℂ] (Spatial E) :=
  (lpMultiplier (μ := vol) (translationPhase y)
    ⟨(translationPhase_continuous y).measurable, 1, fun p => (translationPhase_norm y p).le⟩
    (fun p => (translationPhase_norm y p).le)).comp (positionMotion R 0).toContinuousLinearMap

private theorem spectralMotion_ae (R : E ≃ₗᵢ[ℝ] E) (y : E) (u : (Spatial E)) :
    (spectralMotion R y u : E → ℂ) =ᵐ[vol] fun p => translationPhase y p * u (R.symm p) := by
  have h := lpMultiplier_ae (μ := vol) (f := translationPhase y)
    ⟨(translationPhase_continuous y).measurable, 1, fun p => (translationPhase_norm y p).le⟩
    (fun p => (translationPhase_norm y p).le) (positionMotion R 0 u)
  filter_upwards [h, positionMotion_ae R 0 u] with p h₁ h₂
  change _ = u (R.symm (p-0)) at h₂
  change spectralMotion R y u p = _ at h₁
  rw [h₁, Pi.mul_apply, h₂, sub_zero]

private def moveTest (R : E ≃ₗᵢ[ℝ] E) (y : E) (f : 𝓢(E, ℂ)) : 𝓢(E, ℂ) :=
  SchwartzMap.compCLMOfAntilipschitz ℂ (g := fun x => x-y)
    (Function.HasTemperateGrowth.id.sub (Function.HasTemperateGrowth.const y))
    (by simpa only [sub_eq_add_neg] using (isometry_add_right (-y)).antilipschitzWith)
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ R.symm.toContinuousLinearEquiv f)

private theorem motion_toLp (R : E ≃ₗᵢ[ℝ] E) (y : E) (f : 𝓢(E, ℂ)) :
    positionMotion R y (f.toLp 2 vol) = (moveTest R y f).toLp 2 vol := by
  apply Lp.ext
  filter_upwards [positionMotion_ae R y (f.toLp 2 vol),
    (motion_measurePreserving R y).quasiMeasurePreserving.ae (f.coeFn_toLp 2 vol),
    (moveTest R y f).coeFn_toLp 2 vol] with p h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  rfl

private theorem fourier_positionMotion_eq (R : E ≃ₗᵢ[ℝ] E) (y : E) (u : (Spatial E)) :
    (𝓕 (positionMotion R y u) : (Spatial E)) = spectralMotion R y (𝓕 u) := by
  let F := Lp.fourierTransformₗᵢ E ℂ
  change F (positionMotion R y u) = spectralMotion R y (F u)
  apply (SchwartzMap.denseRange_toLpCLM (E := E) (F := ℂ) (μ := vol)
    (p := 2) ENNReal.ofNat_ne_top).induction_on (p := fun v =>
      F (positionMotion R y v) = spectralMotion R y (F v)) u
  · exact isClosed_eq (F.continuous.comp (positionMotion R y).continuous)
      ((spectralMotion R y).continuous.comp F.continuous)
  intro f
  change (𝓕 (positionMotion R y (f.toLp 2 vol)) : (Spatial E)) = spectralMotion R y (𝓕 (f.toLp 2 vol))
  rw [motion_toLp, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
  apply Lp.ext
  filter_upwards [(𝓕 (moveTest R y f)).coeFn_toLp 2 vol,
    spectralMotion_ae R y ((𝓕 f).toLp 2 vol),
    R.symm.measurePreserving.quasiMeasurePreserving.ae ((𝓕 f).coeFn_toLp 2 vol)] with p h₁ h₂ h₃
  rw [h₁, h₂, h₃, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
  exact fourier_motion_fun f R y p

/-- A rotation pulls back the momentum by its inverse, and translation
contributes precisely the Fourier phase. -/
private theorem fourier_positionMotion_ae (R : E ≃ₗᵢ[ℝ] E) (y : E) (u : (Spatial E)) :
    (𝓕 (positionMotion R y u) : (Spatial E)) =ᵐ[vol] fun p =>
      translationPhase y p * (𝓕 u : (Spatial E)) (R.symm p) := by
  rw [fourier_positionMotion_eq]
  exact spectralMotion_ae R y (𝓕 u)

private def positionMate : (Spatial E) →L[ℝ] (Spatial E) :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 vol

private theorem positionMate_ae (u : (Spatial E)) :
    (positionMate u : E → ℂ) =ᵐ[vol] fun x => conj (u x) :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).coeFn_compLpL u

private def reflectPosition : (Spatial E) →ₗᵢ[ℂ] (Spatial E) :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x : E => -x) (Measure.measurePreserving_neg vol)

private theorem spectralMate_ae (u : (Spatial E)) :
    (positionMate (reflectPosition u) : E → ℂ) =ᵐ[vol] fun p => conj (u (-p)) := by
  filter_upwards [positionMate_ae (reflectPosition u),
    Lp.coeFn_compMeasurePreserving u (Measure.measurePreserving_neg vol)] with x h₁ h₂
  change reflectPosition u x = u (-x) at h₂
  rw [h₁, h₂]

private def conjugateTest (f : 𝓢(E, ℂ)) : 𝓢(E, ℂ) :=
  SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap f

private theorem conjugation_toLp (f : 𝓢(E, ℂ)) :
    positionMate (f.toLp 2 vol) = (conjugateTest f).toLp 2 vol := by
  apply Lp.ext
  filter_upwards [positionMate_ae (f.toLp 2 vol), f.coeFn_toLp 2 vol, (conjugateTest f).coeFn_toLp 2 vol]
    with x h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  rfl

private theorem fourier_positionMate_eq (u : (Spatial E)) :
    (𝓕 (positionMate u) : (Spatial E)) = positionMate (reflectPosition (𝓕 u)) := by
  let F := Lp.fourierTransformₗᵢ E ℂ
  change F (positionMate u) = positionMate (reflectPosition (F u))
  apply (SchwartzMap.denseRange_toLpCLM (E := E) (F := ℂ) (μ := vol)
    (p := 2) ENNReal.ofNat_ne_top).induction_on (p := fun v =>
      F (positionMate v) = positionMate (reflectPosition (F v))) u
  · exact isClosed_eq (F.continuous.comp positionMate.continuous)
      (positionMate.continuous.comp (reflectPosition.continuous.comp F.continuous))
  intro f
  change (𝓕 (positionMate (f.toLp 2 vol)) : (Spatial E)) = positionMate (reflectPosition (𝓕 (f.toLp 2 vol)))
  rw [conjugation_toLp, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
  apply Lp.ext
  filter_upwards [(𝓕 (conjugateTest f)).coeFn_toLp 2 vol, spectralMate_ae ((𝓕 f).toLp 2 vol),
    (Measure.measurePreserving_neg vol).quasiMeasurePreserving.ae ((𝓕 f).coeFn_toLp 2 vol)] with p h₁ h₂ h₃
  rw [h₁, h₂, h₃, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
  exact fourier_conjugate_fun f p

/-- Complex conjugation in position is the reflected Fourier conjugation. -/
private theorem fourier_positionConjugation_ae (u : (Spatial E)) :
    (𝓕 (positionMate u) : (Spatial E)) =ᵐ[vol] fun p => conj ((𝓕 u : (Spatial E)) (-p)) := by
  rw [fourier_positionMate_eq]
  exact spectralMate_ae (𝓕 u)

end QG.Scalar.Scattering.RadialMotion
