import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterMultiplier

/-! Physical gradient of the center integral through the original
center-wave pullback and the adjoint of the translated localization. -/

noncomputable section
open MeasureTheory Filter

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open private centerPair intensity localDensity localDensityDeriv
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterJets

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

private local instance : CompleteSpace freeSpace := freeSpace_closed.completeSpace_coe

private abbrev E := ↥freeSpace
private local instance : NormedAddCommGroup (Space3 →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (Space3 →L[ℝ] E) := ContinuousLinearMap.toNormedSpace

/-- The original center wave pullback is characterized against the weak
physical pairing by the adjoint identity. The localization adjoint uses
that same pairing on the screened phase chart. -/
structure TrialEinsteinCenterPullback {η θ θ' : Space3 → ℝ} {A R : ℝ}
    (L : TrialEinsteinCenterOperators η θ θ' A R) where
  wavePullback : (Space3 → ℝ) → E → E
  localizeAdjoint : Space3 → E →L[ℝ] E
  wave_identity : ∀ f : Space3 → ℝ, ∀ x v : E,
    (∃ B, trialEinsteinMultiplierBound f B) →
    trialWeakPhasePair (wavePullback f x) v =
      ∫ b, f b * centerPair (L.wave b) x v
  localize_identity : ∀ b g v,
    trialWeakPhasePair (localizeAdjoint b g) v = trialWeakPhasePair g (L.localize b v)

section Gradient

variable {η θ θ' : Space3 → ℝ} {A R : ℝ} {L : TrialEinsteinCenterOperators η θ θ' A R}
variable (P : TrialEinsteinCenterPullback L) (c : Constants) (N : ℕ) (β : ℝ) (x : E)

private def localizeGradient (b : Space3) : E :=
  intensity (L.wave b) x • P.localizeAdjoint b (trialEinsteinDensityGradient c N β (L.localize b x))

def trialEinsteinCenterGradient : E :=
  P.wavePullback (fun b => trialEinsteinDensity c N β (L.localize b x)) x +
    ∫ b, localizeGradient P c N β x b

theorem trialEinsteinCenterGradient_pair (v : E)
    (hDerivative : fderiv ℝ (trialEinsteinCenterMass L c N β) x v =
      ∫ b, trialEinsteinCenterDeriv L c N β x b v)
    (hMultiplier : ∃ B, trialEinsteinMultiplierBound
      (fun b => trialEinsteinDensity c N β (L.localize b x)) B)
    (hWave : Integrable (fun b => localDensity c N β (L.localize b) x * centerPair (L.wave b) x v))
    (hLocal : Integrable (localizeGradient P c N β x)) :
    trialWeakPhasePair (trialEinsteinCenterGradient P c N β x) v =
      fderiv ℝ (trialEinsteinCenterMass L c N β) x v := by
  let test := trialWeakPhasePair.flip v
  have hmove := test.integral_comp_comm hLocal
  have hId (b : Space3) :
      test (localizeGradient P c N β x b) =
        intensity (L.wave b) x * localDensityDeriv c N β (L.localize b) x v := by
    simp only [test, localizeGradient, ContinuousLinearMap.flip_apply, map_smul, smul_eq_mul,
      P.localize_identity, localDensityDeriv, ContinuousLinearMap.comp_apply]
  have hI : Integrable (fun b => intensity (L.wave b) x * localDensityDeriv c N β (L.localize b) x v) := by
    have hm := test.integrable_comp hLocal
    simpa only [Function.comp_apply, hId] using hm
  rw [trialEinsteinCenterGradient, map_add, add_apply, P.wave_identity _ _ _ hMultiplier, hDerivative]
  change _ + test (∫ b, localizeGradient P c N β x b) = _
  rw [← hmove]
  simp only [hId, trialEinsteinCenterDeriv, add_apply, smul_apply, smul_eq_mul]
  rw [integral_add hI hWave, add_comm]
  rfl

end Gradient

/-- The scalar multiplier costs five powers of the smallness scale
and the input costs one. The Bochner term costs four powers from the
density gradient and two from the center intensity. -/
theorem trialEinsteinCenterGradient_bound (c : Constants) {K D : ℝ} (hK : 1 ≤ K) (hD : 0 ≤ D) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ {η θ θ' : Space3 → ℝ} {A R : ℝ}
      {L : TrialEinsteinCenterOperators η θ θ' A R} (P : TrialEinsteinCenterPullback L)
      (N : ℕ) {t β : ℝ} {y : Amp} (hy : X 2 y) (J : TrialEinsteinWindowPositionJets L hy),
      0 ≤ β → β ≤ t → K * t ≤ r → ‖trialStrongPoint hy‖ ≤ t →
      (∀ b, ‖L.localize b (trialStrongPoint hy)‖ ≤ K * t ∧
        ‖J.first b‖ ≤ K * t ∧ ‖J.second b‖ ≤ K * t) →
      (∀ b, ‖P.localizeAdjoint b‖ ≤ K) →
      (∀ (f : Space3 → ℝ) (B : ℝ), trialEinsteinMultiplierBound f B →
        ‖P.wavePullback f (trialStrongPoint hy)‖ ≤ K * B * ‖trialStrongPoint hy‖) →
      Integrable (fun b => intensity (L.wave b) (trialStrongPoint hy)) →
      (∫ b, intensity (L.wave b) (trialStrongPoint hy)) ≤ D * t ^ 2 →
      AEStronglyMeasurable (localizeGradient P c N β (trialStrongPoint hy)) volume →
      ‖trialEinsteinCenterGradient P c N β (trialStrongPoint hy)‖ ≤ C * t ^ 6 := by
  obtain ⟨r₁, C₁, hr₁, hC₁, hMultip⟩ := trialEinsteinDensity_positionBounds c
  obtain ⟨r₂, C₂, hr₂, hC₂, hDensity⟩ := trialEinsteinDensity_bounds c
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  let C := K ^ 6 * C₁ + D * K ^ 5 * C₂
  refine ⟨min r₁ r₂, C, lt_min hr₁ hr₂, by dsimp [C]; positivity, ?_⟩
  intro η θ θ' A R L P N t β y hy J hβ hβt htR hxt hWin hAdj hPull hIntensity hTotal hMeas
  let x := trialStrongPoint hy
  let q (b : Space3) := L.localize b x
  let f (b : Space3) := trialEinsteinDensity c N β (q b)
  have ht := hβ.trans hβt
  have hβKt : β ≤ K * t := hβt.trans (le_mul_of_one_le_left ht hK)
  have hMult := hMultip N (K * t) β q J.first J.second hβ hβKt
    (htR.trans (min_le_left _ _)) J.first_rule J.second_rule hWin
  have hW : ‖P.wavePullback f x‖ ≤ (K ^ 6 * C₁) * t ^ 6 :=
    (hPull f _ hMult).trans
      ((mul_le_mul_of_nonneg_left hxt (by positivity)).trans_eq (by ring))
  let A₀ := K ^ 5 * C₂ * t ^ 4
  have hA₀ : 0 ≤ A₀ := by dsimp [A₀]; positivity
  have hPoint (b : Space3) :
      ‖localizeGradient P c N β x b‖ ≤ A₀ * intensity (L.wave b) x := by
    have hG := (hDensity N (K * t) β (q b) hβ hβKt (hWin b).1
      (htR.trans (min_le_right _ _))).2.1
    have hAg : ‖P.localizeAdjoint b (trialEinsteinDensityGradient c N β (q b))‖ ≤ A₀ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        ((mul_le_mul (hAdj b) hG (norm_nonneg _) hK₀.le).trans_eq (by dsimp [A₀]; ring))
    rw [localizeGradient, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ intensity (L.wave b) x from sq_nonneg _), mul_comm]
    exact mul_le_mul_of_nonneg_right hAg (sq_nonneg _)
  have hB := hIntensity.const_mul A₀
  have hI := hB.mono' hMeas (Eventually.of_forall hPoint)
  have hLocalized : ‖∫ b, localizeGradient P c N β x b‖ ≤ (D * K ^ 5 * C₂) * t ^ 6 := calc
    _ ≤ ∫ b, ‖localizeGradient P c N β x b‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ b, A₀ * intensity (L.wave b) x := integral_mono hI.norm hB hPoint
    _ = A₀ * (∫ b, intensity (L.wave b) x) := integral_const_mul _ _
    _ ≤ A₀ * (D * t ^ 2) := mul_le_mul_of_nonneg_left hTotal hA₀
    _ = _ := by dsimp [A₀]; ring
  exact (norm_add_le _ _).trans ((add_le_add hW hLocalized).trans_eq (by dsimp [C]; ring))

/-- Realize the gradient representative in the physical screened Fourier
space, with the explicit comparison from the chart norm to the X₂ norm. -/
theorem trialEinsteinCenterGradient_realize
    {η θ θ' : Space3 → ℝ} {A R : ℝ} {L : TrialEinsteinCenterOperators η θ θ' A R}
    (P : TrialEinsteinCenterPullback L) (c : Constants) (N : ℕ) (β : ℝ) (x : E) :
    ∃ g : Amp, ∃ _hg : X 2 g,
      xNorm 2 g ≤ Real.sqrt (Fintype.card Component) * ‖trialEinsteinCenterGradient P c N β x‖ ∧
      ∀ v : Amp, ∀ hv : X 2 v, trialWeakPhasePair (trialEinsteinCenterGradient P c N β x)
        (trialStrongPoint hv) = 2 * (pairAmp g v).re := by
  let z := trialEinsteinCenterGradient P c N β x
  obtain ⟨g, hg, he⟩ := freeSpace_realize z.property
  have hp : trialStrongPoint hg = z := Subtype.ext he
  refine ⟨g, hg, ?_, fun v hv => ?_⟩
  · change xNorm 2 g ≤ _ * ‖(z : Phase)‖
    rw [← he]
    exact xNorm_le_coordinates hg
  · change trialWeakPhasePair z (trialStrongPoint hv) = _
    rw [← hp]
    exact trialWeakPhasePair_physical hg hv

end QG.Scalar.Scattering
