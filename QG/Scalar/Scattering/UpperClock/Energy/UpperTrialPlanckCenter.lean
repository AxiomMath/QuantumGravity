import QG.Scalar.Fields.Newton.Activation.NewtonOrderedValue
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedConeSum

/-! The ordered Newton center in the measured Planck coordinates of one edge. -/

noncomputable section
open MeasureTheory Set

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields Canonical.CellRegion Canonical.RadialDelay

open private trialOrderedSq_smul trialOrderedSq_dilate from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedConeSum
open private angularDensity_cut_split angularDensityIntegrand_integrable
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedMeasured
open private omega_measurable from QG.Scalar.Scattering.UpperClock.Operators.UpperActiveCarrier
open private window_weight_pair from QG.Scalar.Fields.Newton.Profiles.NewtonEnergyAnnuli
open private energy_density from QG.Scalar.Fields.Newton.Activation.NewtonReadingEnergy
open private orderedVector from QG.Scalar.Fields.Newton.Activation.NewtonOrderedLeg

private theorem trialPlanckCenter_density_dilate {s : ℝ} (hs : 0 < s)
    (g : Amp) (w : Space3 → ℝ) :
    (∫ k, w k * ScalarModel.sq (trialOrderedShellAmplitude s g) k) =
      s⁻¹ * ∫ k, w (s • k) * ScalarModel.sq g k := by
  let F (k : Space3) := w (s • k) * ScalarModel.sq g k
  have hCoef : (Real.sqrt s)⁻¹ ^ 2 = s⁻¹ := by rw [inv_pow, Real.sq_sqrt hs.le]
  have hPull : (fun k => w k * ScalarModel.sq (trialOrderedShellAmplitude s g) k) =
      fun k => (s⁻¹ * (s⁻¹)^3) * F (s⁻¹ • k) := by
    funext k
    rw [trialOrderedShellAmplitude, trialOrderedSq_smul, hCoef, trialOrderedSq_dilate (inv_pos.mpr hs)]
    dsimp only [F]
    rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    ring
  rw [hPull, integral_const_mul, Measure.integral_comp_smul_of_nonneg volume F s⁻¹
    (hR := inv_nonneg.mpr hs.le), finrank_euclideanSpace_fin, smul_eq_mul]
  calc
    _ = (s⁻¹ * ((s⁻¹)^3 * ((s⁻¹)^3)⁻¹)) * ∫ k, F k := by ring
    _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero _ (inv_ne_zero hs.ne')), mul_one]

private theorem trialPlanckCenter_reading (c : Constants) (f : Amp) {L r : ℝ}
    (hL : 0 < L) (hr : 0 < r) (w : Space3 → ℝ) :
    newtonReading f L r (fun k => legEnergy c k * w (r • k)) =
      c.mass⁻¹ * ∫ k, w k * ScalarModel.sq (trialOrderedShellAmplitude (r/L) (toEnergy c f)) k := by
  have hc : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  rw [newtonReading, window_weight_pair, trialPlanckCenter_density_dilate (div_pos hr hL),
    ← mul_assoc, ← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun k => by
    dsimp only [newtonPulledWeight]
    rw [smul_smul, ← div_eq_mul_inv, energy_density, legEnergy, norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr hL).le]
    field_simp [hL.ne', hr.ne', hc.ne']

/-- The energy and spatial norm read at the Newton center are exactly
the measured shell coordinates divided by the Planck mass. -/
theorem trialPlanckCenter (c : Constants) (F : Profiles) (j : ℕ) (q h : ℝ)
    {f : Amp} (hf : Amplitude (toEnergy c f)) {L r : ℝ} (hL : 0 < L) (hr : 0 < r) :
    let z := newtonOrderedCenter c F j q r h f L
    let y := trialOrderedShellAmplitude (r/L) (toEnergy c f)
    let θ := fun k => trialThetaAtLowerEdge F j q (omega c 1 k)
    z.1 = c.mass⁻¹ * trialOrderedMeasuredV y θ ∧
      z.2.1 = c.mass⁻¹ * ‖trialOrderedMeasuredB y θ‖ := by
  intro z y θ
  let p (i : Fin 5) := newtonReading f L r (newtonOrderedLeg c F j q r h i)
  let ρ (k : Space3) := θ k ^ 2 * ScalarModel.sq y k
  let J (k : Space3) := (ρ k / ‖k‖) • k
  let B := trialOrderedMeasuredB y θ
  have hθ (k : Space3) : θ (r • k) = trialThetaAtLowerEdge F j q (omega c r k) := by
    simp only [θ, omega, one_mul, norm_smul, Real.norm_of_nonneg hr.le]
    congr 1
    ring
  have hDir (k : Space3) : unitDirection (r • k) = unitDirection k := by
    unfold unitDirection
    rw [norm_smul, Real.norm_of_nonneg hr.le, mul_inv, smul_smul]
    congr 1
    rw [mul_comm r⁻¹, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]
  have hy : Amplitude y := trialOrderedShellAmplitude_valid (div_pos hr hL) hf
  have hDensity : Integrable (ScalarModel.sq y) volume :=
    integrable_finsetSum _ fun i _ => Recognition.sqInt (hy.1 i)
  have hNonneg (k : Space3) : 0 ≤ ScalarModel.sq y k := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hθMeas : Measurable θ :=
    (trialThetaAtLowerEdge_continuous F j q).measurable.comp (omega_measurable c 1)
  have hθRange (k : Space3) : θ k ∈ Icc (0 : ℝ) 1 :=
    trialThetaAtLowerEdge_range F j q (omega c 1 k)
  have hρ : Integrable ρ := (angularDensity_cut_split hDensity hNonneg hθMeas hθRange).1
  have hJ : Integrable J := angularDensityIntegrand_integrable hρ
  have hBCoordinate (i : Fin 3) : B i = ∫ k, (θ k ^ 2 * unitDirection k i) * ScalarModel.sq y k := by
    let proj := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i
    change proj (∫ k, J k) = _
    rw [← proj.integral_comp_comm hJ]
    apply integral_congr_ae
    exact ae_of_all _ fun k => by
      change (ρ k / ‖k‖) * k i = (θ k ^ 2 * (‖k‖⁻¹ * k i)) * ScalarModel.sq y k
      rw [div_eq_mul_inv]
      dsimp only [ρ]
      ring
  have hEnergy : p 0 = c.mass⁻¹ * trialOrderedMeasuredV y θ := by
    calc
      p 0 = newtonReading f L r (fun k => legEnergy c k * θ (r • k)^2) := by
        dsimp only [p]
        congr 1
        funext k
        rw [hθ]
        rfl
      _ = _ := trialPlanckCenter_reading c f hL hr (fun k => θ k^2)
  have hMomentum (i : Fin 3) : p i.succ.castSucc = c.mass⁻¹ * B i := by
    rw [hBCoordinate i, ← trialPlanckCenter_reading c f hL hr (fun k => θ k^2 * unitDirection k i)]
    dsimp only [p]
    congr 1
    funext k
    rw [hθ, hDir]
    fin_cases i <;> rfl
  have hVector : orderedVector p = c.mass⁻¹ • B := by
    apply PiLp.ext
    intro i
    fin_cases i
    · exact hMomentum 0
    · exact hMomentum 1
    · exact hMomentum 2
  change p 0 = _ ∧ ‖orderedVector p‖ = c.mass⁻¹ * ‖B‖
  refine ⟨hEnergy, ?_⟩
  have hc : 0 ≤ c.mass := (Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)).le
  rw [hVector, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc)]

end QG.Scalar.Scattering
