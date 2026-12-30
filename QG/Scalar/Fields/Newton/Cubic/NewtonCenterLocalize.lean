import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledLocalizer

/-! Realization of the localized energy wave on the strong free space. -/

noncomputable section

open Filter MeasureTheory Set Metric
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering Canonical.BH.RegularFlow QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Records (rotorSpatialInverse)
open private weakHilbert from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private weakHilbert_coordinates localInput_integrable localizedWave_congr_ae
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledLocalizer
open private trialStrongCoordinates_ae from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinColumns
open private trialLocalInputTaper from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalHilbert
open private trialLocalScalarMultiplier from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalFourierNorm
open private trialScreenEntry from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalScreenL2
open private complexAngularForward from QG.Scalar.Fields.Peierls.WaitAngularInverse
open private coordinates_ae from QG.Scalar.Geometry.Flow.CutFlowMultiplier

set_option autoImplicit false
set_option synthInstance.maxSize 2048

variable {g θ θ' : Space3 → ℝ} (hg : Measurable g) (hG : ∀ k, |g k| ≤ 1)
    (hθ : Measurable θ) (hθ₁ : ∀ k, θ k ∈ Icc 0 1)
    (hθ' : Measurable θ') (hθ'₁ : ∀ k, θ' k ∈ Icc 0 1) (b : Space3)

private def centerLocalHilbertLinear : TrialColumnSpace →ₗ[ℝ] TrialColumnSpace where
  toFun := trialLocalHilbert hg hG hθ hθ₁ hθ' hθ'₁ b
  map_add' u v := by
    funext a
    simp only [trialLocalHilbert, trialLocalScreenL2, trialLocalScalarWindow, Pi.add_apply,
      map_add, Finset.sum_add_distrib]
  map_smul' t u := by
    funext a
    simp only [trialLocalHilbert, trialLocalScreenL2, trialLocalScalarWindow,
      RingHom.id_apply, Pi.smul_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro d _
    rw [map_real_smul _ (trialLocalInputTaper hθ hθ₁).continuous,
      map_real_smul _ (rotorSpatialInverse ℂ).continuous,
      map_real_smul _ (trialLocalScalarMultiplier hg hG b).continuous,
      map_smul, map_real_smul _ (trialScreenEntry hθ' hθ'₁ a d).continuous]

private def centerLocalHilbert : TrialColumnSpace →L[ℝ] TrialColumnSpace :=
  (centerLocalHilbertLinear hg hG hθ hθ₁ hθ' hθ'₁ b).mkContinuous
    (Real.sqrt (Fintype.card Component)) fun v => by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a => ?_
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc
      _ ≤ ∑ d, ‖trialLocalHilbert hg hG hθ hθ₁ hθ' hθ'₁ b v d‖ ^ 2 :=
        Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
      _ ≤ ∑ d, ‖v d‖ ^ 2 := trialLocalHilbert_norm_sq hg hG hθ hθ₁ hθ' hθ'₁ b v
      _ ≤ ∑ _d : Component, ‖v‖ ^ 2 := by
        exact Finset.sum_le_sum fun d _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v d) 2
      _ = _ := by simp

/-- A compact outgoing taper upgrades the screened Hilbert localizer to a
bounded operator on the order-two free space. -/
theorem newton_center_localize {g θ θ' : Space3 → ℝ} {R : ℝ}
    (hg : Measurable g) (hG : ∀ k, |g k| ≤ 1) (hgi : Integrable g)
    (hθ : Measurable θ) (hθ₁ : ∀ k, θ k ∈ Icc 0 1)
    (hθR : ∀ k ∉ closedBall (0 : Space3) R, θ k = 0)
    (hθ' : Measurable θ') (hθ'₁ : ∀ k, θ' k ∈ Icc 0 1)
    (hθ'R : ∀ k ∉ closedBall (0 : Space3) R, θ' k = 0) (b : Space3) :
    ∃ L : ↥freeSpace →L[ℝ] ↥freeSpace, ∀ {y : Amp} (hy : X 2 y),
      ∃ hl : X 2 (trialLocalizedWave g θ θ' b y),
        trialStrongPoint hl = L (trialStrongPoint hy) ∧
          ∀ᵐ k ∂volume, k ∉ closedBall (0 : Space3) R → trialLocalizedWave g θ θ' b y k = 0 := by
  let J := centerLocalHilbert hg hG hθ hθ₁ hθ' hθ'₁ b
  let T := trialStrongCoordinates R ∘L J ∘L phaseEquiv.toContinuousLinearMap ∘L weakHilbert
  have hSupport (y : Amp) (k : Space3) (hk : k ∉ closedBall (0 : Space3) R) :
      trialLocalizedWave g θ θ' b y k = 0 := by
    funext a
    simp only [trialLocalizedWave, hθ'R k hk, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero,
      Pi.zero_apply]
  have hPhysical {y : Amp} (hy : X 2 y) :
      ∃ hl : X 2 (trialLocalizedWave g θ θ' b y),
        coordinates 2 (trialLocalizedWave g θ θ' b y) = T (trialStrongPoint hy) := by
    let x := trialStrongPoint hy
    let p := weakHilbert x
    let w := J (phaseEquiv p)
    let z := trialLocalizedWave g θ θ' b y
    have hActual := trialLocalHilbert_ae hg hG hθ hθ₁ hθ' hθ'₁ b hgi
      (fun i : Component => p.ofLp i) (localInput_integrable hθ hθ₁ hθR p)
    have hw : ∀ᵐ k ∂volume, ∀ i, w i k = z k i := by
      filter_upwards [hActual] with k hk i
      change trialLocalHilbert hg hG hθ hθ₁ hθ' hθ'₁ b (fun i => p.ofLp i) i k = _
      rw [hk i, localizedWave_congr_ae g θ θ' b (fun d => weakHilbert_coordinates hy d)]
    have hwSupport (i : Component) :
        ∀ᵐ k ∂volume, k ∉ closedBall (0 : Space3) R → w i k = 0 := by
      filter_upwards [hw] with k hk hOut
      exact (hk i).trans (congrFun (hSupport y k hOut) i)
    have hStrong (i : Component) :
        ⇑(trialStrongCoordinates R w i) =ᵐ[volume] fun k => xWeight 2 z k i := by
      filter_upwards [trialStrongCoordinates_ae w i (hwSupport i), hw] with k hCoord hk
      change trialStrongCoordinates R w i k = (bracket k ^ 2 : ℝ) • z k i
      rw [hCoord, hk i]
    have hl : X 2 z := by
      refine ⟨fun i => (memLp_congr_ae (hStrong i)).mp (Lp.memLp _), ?_⟩
      exact Eventually.of_forall fun k => by
        simpa only [xWeight, weightedAmp, Complex.coe_smul] using
          screen_smul ((bracket k ^ 2 : ℝ) : ℂ) (trialLocalizedWave_screen g θ θ' b y k)
    refine ⟨hl, ?_⟩
    funext i
    exact Lp.ext ((coordinates_ae hl i).trans (hStrong i).symm)
  have hRange (x : ↥freeSpace) : T x ∈ freeSpace := by
    obtain ⟨y, hy, hxy⟩ := freeSpace_realize x.property
    rw [← (Subtype.ext hxy : trialStrongPoint hy = x)]
    obtain ⟨hl, he⟩ := hPhysical hy
    rw [← he]
    exact coordinates_mem_freeSpace hl
  refine ⟨T.codRestrict freeSpace hRange, ?_⟩
  intro y hy
  obtain ⟨hl, he⟩ := hPhysical hy
  exact ⟨hl, Subtype.ext he, Eventually.of_forall (hSupport y)⟩

end QG.Scalar.Fields
