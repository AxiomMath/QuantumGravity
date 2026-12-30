import QG.Scalar.Fields.Newton.Cubic.NewtonCenterLocalize
import QG.Scalar.Laboratory.Newton.Densities.NewtonWindowScreen

/-! Realization of the localized strong phase by a linear map in the position window. -/

noncomputable section

open Filter MeasureTheory Set Metric
open scoped BoundedContinuousFunction

namespace QG.Scalar.Laboratory

open ScalarModel Boson Scattering Canonical.BH.RegularFlow Geometry.Dirichlet
open private weakHilbert from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private weakHilbert_coordinates localInput_integrable localizedWave_congr_ae
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledLocalizer
open private trialStrongCoordinates_ae from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinColumns
open private trialScreen trialScreen_physical from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private coordinates_ae from QG.Scalar.Geometry.Flow.CutFlowMultiplier

set_option autoImplicit false
set_option synthInstance.maxSize 2048

private theorem localizedWave_window_smul (t : ℝ) (g θ θ' : Space3 → ℝ) (b : Space3) (y : Amp) :
    trialLocalizedWave (fun p => t * g p) θ θ' b y = t • trialLocalizedWave g θ θ' b y := by
  have hKernel (p k : Space3) :
      trialWindowKernel (fun s => t * g s) b p k = (t : ℂ) * trialWindowKernel g b p k := by
    unfold trialWindowKernel
    simp only [Complex.ofReal_mul, mul_assoc, integral_const_mul]
    ring
  funext p a
  simp only [trialLocalizedWave, hKernel, Pi.smul_apply, Complex.real_smul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  have hIntegral :
      (∫ k, ((t : ℂ) * trialWindowKernel g b p k) * ((θ k : ℂ) * y k d)) =
        (t : ℂ) * ∫ k, trialWindowKernel g b p k * ((θ k : ℂ) * y k d) := by
    simp only [mul_assoc, integral_const_mul]
  rw [hIntegral]
  ring

/-- At fixed order-two input and fixed tapers, the localized phase depends
continuously and linearly on the translated window in its supremum norm. -/
theorem newton_window_localize {θ θ' : Space3 → ℝ} {R : ℝ}
    (hθ : Measurable θ) (hθ₁ : ∀ k, θ k ∈ Icc 0 1)
    (hθR : ∀ k ∉ closedBall (0 : Space3) R, θ k = 0)
    (hθ' : Measurable θ') (hθ'₁ : ∀ k, θ' k ∈ Icc 0 1)
    (hθ'R : ∀ k ∉ closedBall (0 : Space3) R, θ' k = 0)
    {y : Amp} (hy : X 2 y) :
    ∃ T : (Space3 →ᵇ ℝ) →L[ℝ] ↥freeSpace,
      ∀ (g : Space3 → ℝ), Measurable g → Integrable g →
        ∀ (b : Space3) (f : Space3 →ᵇ ℝ), (∀ p, f p = g (p - b)) →
          ∃ hz : X 2 (trialLocalizedWave g θ θ' b y), trialStrongPoint hz = T f := by
  let p := weakHilbert (trialStrongPoint hy)
  let J := newtonWindowScreen hθ hθ₁ hθ' hθ'₁ (phaseEquiv p)
  let T := trialScreen ∘L trialStrongCoordinates R ∘L J
  have hUnit (g : Space3 → ℝ) (hg : Measurable g) (hG : ∀ k, |g k| ≤ 1)
      (hgi : Integrable g) (b : Space3) (f : Space3 →ᵇ ℝ) (hf : ∀ k, f k = g (k - b)) :
      ∃ hz : X 2 (trialLocalizedWave g θ θ' b y), trialStrongPoint hz = T f := by
    let w := J f
    let z := trialLocalizedWave g θ θ' b y
    have hwEq : w = trialLocalHilbert hg hG hθ hθ₁ hθ' hθ'₁ b (fun i => p.ofLp i) :=
      newton_window_screen_eq hg hG hθ hθ₁ hθ' hθ'₁ b _ f hf
    have hActual := trialLocalHilbert_ae hg hG hθ hθ₁ hθ' hθ'₁ b hgi
      (fun i => p.ofLp i) (localInput_integrable hθ hθ₁ hθR p)
    have hw : ∀ᵐ k ∂volume, ∀ i, w i k = z k i := by
      filter_upwards [hActual] with k hk i
      rw [hwEq, hk i, localizedWave_congr_ae g θ θ' b (fun d => weakHilbert_coordinates hy d)]
    have hwSupport (i : Component) : ∀ᵐ k ∂volume, k ∉ closedBall (0 : Space3) R → w i k = 0 := by
      filter_upwards [hw] with k hk hOut
      rw [hk i]
      simp only [z, trialLocalizedWave, hθ'R k hOut, Complex.ofReal_zero, zero_mul,
        Finset.sum_const_zero]
    have hStrong (i : Component) :
        ⇑(trialStrongCoordinates R w i) =ᵐ[volume] fun k => xWeight 2 z k i := by
      filter_upwards [trialStrongCoordinates_ae w i (hwSupport i), hw] with k hCoord hk
      change trialStrongCoordinates R w i k = (bracket k ^ 2 : ℝ) • z k i
      rw [hCoord, hk i]
    have hz : X 2 z := by
      refine ⟨fun i => (memLp_congr_ae (hStrong i)).mp (Lp.memLp _), ?_⟩
      exact Eventually.of_forall fun k => by
        simpa only [xWeight, weightedAmp, Complex.coe_smul] using
          screen_smul ((bracket k ^ 2 : ℝ) : ℂ) (trialLocalizedWave_screen g θ θ' b y k)
    have hCoords : coordinates 2 z = trialStrongCoordinates R w := by
      funext i
      exact Lp.ext ((coordinates_ae hz i).trans (hStrong i).symm)
    refine ⟨hz, ?_⟩
    change trialStrongPoint hz = trialScreen (trialStrongCoordinates R w)
    rw [← hCoords, trialScreen_physical hz]
  refine ⟨T, ?_⟩
  intro g hg hgi b f hf
  let B := max 1 ‖f‖
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  let g₁ (k : Space3) := B⁻¹ * g k
  let f₁ : Space3 →ᵇ ℝ := B⁻¹ • f
  have hCap (k : Space3) : |g₁ k| ≤ 1 := by
    have hk : |g k| ≤ B := by
      rw [← show f (k + b) = g k by rw [hf, add_sub_cancel_right], ← Real.norm_eq_abs]
      exact (f.norm_coe_le_norm _).trans (le_max_right _ _)
    dsimp only [g₁]
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hB.le)]
    exact (mul_le_mul_of_nonneg_left hk (inv_nonneg.mpr hB.le)).trans_eq (inv_mul_cancel₀ hB.ne')
  have hf₁ (k : Space3) : f₁ k = g₁ (k - b) := by
    change B⁻¹ * f k = B⁻¹ * g (k - b)
    rw [hf]
  obtain ⟨hz₁, hEq⟩ := hUnit g₁ (measurable_const.mul hg) hCap (hgi.const_mul B⁻¹) b f₁ hf₁
  have hWave : B • trialLocalizedWave g₁ θ θ' b y = trialLocalizedWave g θ θ' b y := by
    dsimp only [g₁]
    rw [localizedWave_window_smul, smul_smul, mul_inv_cancel₀ hB.ne', one_smul]
  have hfScale : B • f₁ = f := by
    dsimp only [f₁]
    rw [smul_smul, mul_inv_cancel₀ hB.ne', one_smul]
  refine ⟨hWave ▸ Geometry.x_smul B hz₁, Subtype.ext ?_⟩
  change coordinates 2 (trialLocalizedWave g θ θ' b y) = (T f).val
  calc
    _ = B • coordinates 2 (trialLocalizedWave g₁ θ θ' b y) := by
      rw [← hWave, Geometry.coordinates_smul B hz₁]
    _ = B • (T f₁).val := congrArg (fun z : ↥freeSpace => B • z.val) hEq
    _ = _ := congrArg Subtype.val ((T.map_smul B f₁).symm.trans (congrArg T hfScale))

end QG.Scalar.Laboratory
