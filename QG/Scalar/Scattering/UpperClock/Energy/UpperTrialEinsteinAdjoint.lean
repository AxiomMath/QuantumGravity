import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinAdjointRiesz
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinTaylorGradient

/-! The adjoint in the physical pairing of the differential of the
uncut quadratic Einstein shear. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry.Dirichlet
open private strongWeight from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShearKernel
open private mulPhase_apply mulAmp_X from QG.Scalar.Geometry.Flow.CutFlowMultiplier
open private weightedAmp_X from QG.Scalar.Geometry.Dirichlet.SpectralLoad
open private trialEinsteinStrongForm trialStrongRieszBilinear_inner
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShear
open private trialEinsteinPermutedForm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinAdjointRiesz

private abbrev H := ↥realFrameSpace

private def trialRotatePhase : Phase →L[ℝ] Phase :=
  mulPhase (w := fun _ => Complex.I) measurable_const (fun _ => le_of_eq Complex.norm_I)

private theorem trialRotate_X {y : Amp} (hy : X 2 y) : X 2 (Complex.I • y) :=
  mulAmp_X (w := fun _ => Complex.I) hy measurable_const (fun _ => le_of_eq Complex.norm_I)

private theorem trialRotatePhase_apply {y : Amp} (hy : X 2 y) :
    trialRotatePhase (coordinates 2 y) = coordinates 2 (Complex.I • y) :=
  mulPhase_apply (w := fun _ => Complex.I) measurable_const (fun _ => le_of_eq Complex.norm_I) hy

private theorem pairWeight_eq (k : Space3) : trialShearPairWeight k = (bracket k ^ 2)⁻¹ ^ 2 := by
  rw [trialShearPairWeight, ← inv_pow, bracket, Real.sq_sqrt (by positivity)]
  rfl

private theorem pairWeight_amplitude_X {y : Amp} (hy : X 2 y) :
    X 2 (weightedAmp y trialShearPairWeight) := by
  apply weightedAmp_X hy (B := 1)
  · unfold trialShearPairWeight strongWeight
    fun_prop
  · intro k
    rw [pairWeight_eq, abs_of_nonneg (sq_nonneg _)]
    have h : 1 ≤ bracket k := by
      unfold bracket
      exact Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
    exact pow_le_one₀ (inv_nonneg.mpr (by positivity)) (inv_le_one_of_one_le₀ (one_le_pow₀ h))

private theorem pairWeight_shiftAmp (f : Amp) :
    shiftAmp (weightedAmp f trialShearPairWeight) = weightedAmp (shiftAmp f) trialShearPairWeight := by
  funext k i
  have he : trialShearPairWeight (-k) = trialShearPairWeight k := by
    simp [trialShearPairWeight, strongWeight, norm_neg]
  by_cases hi : i = sc <;>
    simp [shiftAmp, rotateScalar, signAmp, undoScalar, realMate, weightedAmp, hi, he,
      Complex.real_smul, smul_eq_mul] <;> ring

private theorem trialStrongWhiteInput_pairWeight {y : Amp} (hy : X 2 y) :
    frameRep (trialStrongWhiteInput (coordinates 2 (weightedAmp y trialShearPairWeight))) =ᵐ[volume]
      weightedAmp (frameRep (trialStrongWhiteInput (coordinates 2 y))) trialShearPairWeight := by
  rw [trialStrongWhiteInput_coordinates (pairWeight_amplitude_X hy), trialStrongWhiteInput_coordinates hy]
  have he : xWeight 2 (weightedAmp y trialShearPairWeight) =
      weightedAmp (xWeight 2 y) trialShearPairWeight := by
    funext k
    exact smul_comm _ _ _
  refine (shift_rep (pairWeight_amplitude_X hy)).trans ?_
  rw [he, pairWeight_shiftAmp]
  filter_upwards [shift_rep hy] with k hk
  simp only [weightedAmp, hk]

private theorem configuration_pairWeight (w : H) (y : Amp) :
    pairAmp (configuration w) (xWeight 2 (weightedAmp y trialShearPairWeight)) =
      pairAmp (trialEnergyConfiguration w) y := by
  unfold pairAmp
  apply integral_congr_ae
  filter_upwards with k
  apply Finset.sum_congr rfl
  intro a _
  have h : 0 < bracket k := by unfold bracket; positivity
  simp only [trialEnergyConfiguration, xWeight, weightedAmp, Pi.smul_apply, Complex.real_smul,
    map_mul, Complex.conj_ofReal, pairWeight_eq]
  push_cast
  field_simp [h.ne']

private theorem configuration_pair_right (w : H) {y : Amp} (hy : X 2 y) :
    2 * (pairAmp (trialEnergyConfiguration w) y).re =
      ⟪w, trialStrongWhiteInput
        (coordinates 2 (weightedAmp (Complex.I • y) trialShearPairWeight))⟫_ℝ := by
  rw [trialStrongWhiteInput_coordinates (pairWeight_amplitude_X (trialRotate_X hy)),
    shift_inner w (pairWeight_amplitude_X (trialRotate_X hy)), configuration_pairWeight, pair_smul_right]
  simp [Complex.mul_im]

private theorem configuration_pair_left (w : H) {y : Amp} (hy : X 2 y) :
    2 * (pairAmp (Complex.I • trialEnergyConfiguration w) y).re =
      ⟪w, trialStrongWhiteInput (coordinates 2 (weightedAmp y trialShearPairWeight))⟫_ℝ := by
  rw [trialStrongWhiteInput_coordinates (pairWeight_amplitude_X hy),
    shift_inner w (pairWeight_amplitude_X hy), configuration_pairWeight, pair_smul_left]
  simp [Complex.mul_re]

private theorem strongRiesz_eq_form (c : Constants) (u v w : H) :
    ⟪trialEinsteinStrongRiesz c u v, w⟫_ℝ =
      (3 / (2 * Real.sqrt 2)) * trialEinsteinStrongForm c ![u, v, w] := by
  rw [trialEinsteinStrongRiesz]
  exact (real_inner_smul_left _ _ _).trans (congrArg (_ * ·)
    (trialStrongRieszBilinear_inner (trialEinsteinStrongForm c) u v w))

private def trialEinsteinStrongAdjointRiesz (c : Constants) : Phase →L[ℝ] Phase →L[ℝ] H :=
  (trialEinsteinAdjointRiesz c (Equiv.swap 1 2)).bilinearComp trialStrongWhiteInput
    (trialStrongWhiteInput ∘L trialRotatePhase) +
  ((trialEinsteinAdjointRiesz c (Equiv.swap 0 2)).flip).bilinearComp trialStrongWhiteInput
    (trialStrongWhiteInput ∘L trialRotatePhase)

/-- Adjoint of the full quadratic differential, as a bounded bilinear
map in the order-two coordinates. -/
def trialEinsteinStrongAdjoint (c : Constants) : Phase →L[ℝ] Phase →L[ℝ] Phase :=
  ((ContinuousLinearMap.compL ℝ Phase H Phase) (trialRotatePhase ∘L trialConfigurationCoordinates)) ∘L
    trialEinsteinStrongAdjointRiesz c

private theorem trialEinsteinStrongAdjointRiesz_left (c : Constants)
    {z g v : Amp} (hg : X 2 g) (hv : X 2 v) :
    ⟪trialEinsteinAdjointRiesz c (Equiv.swap 1 2) (trialStrongWhiteInput (coordinates 2 z))
        (trialStrongWhiteInput (trialRotatePhase (coordinates 2 g))),
      trialStrongWhiteInput (coordinates 2 (weightedAmp v trialShearPairWeight))⟫_ℝ =
    ⟪trialEinsteinStrongRiesz c (trialStrongWhiteInput (coordinates 2 z))
        (trialStrongWhiteInput (coordinates 2 v)),
      trialStrongWhiteInput (coordinates 2 (weightedAmp (Complex.I • g) trialShearPairWeight))⟫_ℝ := by
  rw [trialEinsteinAdjointRiesz_inner, strongRiesz_eq_form, trialRotatePhase_apply hg]
  congr 1
  let s : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let u := trialStrongWhiteInput (coordinates 2 (weightedAmp v trialShearPairWeight))
  let w := trialStrongWhiteInput (coordinates 2 (weightedAmp (Complex.I • g) trialShearPairWeight))
  let V : Fin 3 → H := ![trialStrongWhiteInput (coordinates 2 z),
    trialStrongWhiteInput (coordinates 2 (Complex.I • g)), trialStrongWhiteInput (coordinates 2 v)]
  have hu : frameRep u =ᵐ[volume] weightedAmp (frameRep (V 2)) trialShearPairWeight :=
    trialStrongWhiteInput_pairWeight hv
  have hw : frameRep w =ᵐ[volume] weightedAmp (frameRep (V (s 2))) trialShearPairWeight :=
    trialStrongWhiteInput_pairWeight (trialRotate_X hg)
  have h := trialEinsteinAdjoint_form_eq c s V u w hu hw
  have h₁ : Function.update V 2 u = ![V 0, V 1, u] := by
    funext j
    fin_cases j <;> rfl
  have h₂ : Function.update V (s 2) w ∘ s = ![V 0, V 2, w] := by
    funext j
    fin_cases j <;> rfl
  rw [h₁, h₂] at h
  exact h

private theorem trialEinsteinStrongAdjointRiesz_right (c : Constants)
    {z g v : Amp} (hg : X 2 g) (hv : X 2 v) :
    ⟪trialEinsteinAdjointRiesz c (Equiv.swap 0 2)
        (trialStrongWhiteInput (trialRotatePhase (coordinates 2 g))) (trialStrongWhiteInput (coordinates 2 z)),
      trialStrongWhiteInput (coordinates 2 (weightedAmp v trialShearPairWeight))⟫_ℝ =
    ⟪trialEinsteinStrongRiesz c (trialStrongWhiteInput (coordinates 2 v))
        (trialStrongWhiteInput (coordinates 2 z)),
      trialStrongWhiteInput (coordinates 2 (weightedAmp (Complex.I • g) trialShearPairWeight))⟫_ℝ := by
  rw [trialEinsteinAdjointRiesz_inner, strongRiesz_eq_form, trialRotatePhase_apply hg]
  congr 1
  let s : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let u := trialStrongWhiteInput (coordinates 2 (weightedAmp v trialShearPairWeight))
  let w := trialStrongWhiteInput (coordinates 2 (weightedAmp (Complex.I • g) trialShearPairWeight))
  let V : Fin 3 → H := ![trialStrongWhiteInput (coordinates 2 (Complex.I • g)),
    trialStrongWhiteInput (coordinates 2 z), trialStrongWhiteInput (coordinates 2 v)]
  have hu : frameRep u =ᵐ[volume] weightedAmp (frameRep (V 2)) trialShearPairWeight :=
    trialStrongWhiteInput_pairWeight hv
  have hw : frameRep w =ᵐ[volume] weightedAmp (frameRep (V (s 2))) trialShearPairWeight :=
    trialStrongWhiteInput_pairWeight (trialRotate_X hg)
  have h := trialEinsteinAdjoint_form_eq c s V u w hu hw
  have h₁ : Function.update V 2 u = ![V 0, V 1, u] := by
    funext j
    fin_cases j <;> rfl
  have h₂ : Function.update V (s 2) w ∘ s = ![V 2, V 1, w] := by
    funext j
    fin_cases j <;> rfl
  rw [h₁, h₂] at h
  exact h

/-- The bounded adjoint has screened output and agrees in the exact
unweighted real Fourier pairing with both differentiated slots. -/
theorem trialEinsteinStrongAdjoint_physical (c : Constants) {z g v : Amp}
    (hg : X 2 g) (hv : X 2 v) :
    let R := trialEinsteinStrongAdjointRiesz c (coordinates 2 z) (coordinates 2 g)
    let S₁ := trialEinsteinStrongRiesz c (trialStrongWhiteInput (coordinates 2 z))
      (trialStrongWhiteInput (coordinates 2 v))
    let S₂ := trialEinsteinStrongRiesz c (trialStrongWhiteInput (coordinates 2 v))
      (trialStrongWhiteInput (coordinates 2 z))
    X 2 (Complex.I • trialEnergyConfiguration R) ∧
      coordinates 2 (Complex.I • trialEnergyConfiguration R) =
        trialEinsteinStrongAdjoint c (coordinates 2 z) (coordinates 2 g) ∧
      (pairAmp (Complex.I • trialEnergyConfiguration R) v).re =
        (pairAmp (trialEnergyConfiguration S₁) g).re + (pairAmp (trialEnergyConfiguration S₂) g).re := by
  dsimp only
  refine ⟨trialRotate_X (trialEnergyConfiguration_X _), ?_, ?_⟩
  · rw [← trialRotatePhase_apply (trialEnergyConfiguration_X _), trialEnergyConfiguration_coordinates]
    rfl
  · apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num)
    rw [mul_add, configuration_pair_left _ hv, configuration_pair_right _ hg, configuration_pair_right _ hg]
    simp only [trialEinsteinStrongAdjointRiesz, add_apply, ContinuousLinearMap.bilinearComp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply, inner_add_left,
      trialEinsteinStrongAdjointRiesz_left c hg hv, trialEinsteinStrongAdjointRiesz_right c hg hv]

end QG.Scalar.Scattering
