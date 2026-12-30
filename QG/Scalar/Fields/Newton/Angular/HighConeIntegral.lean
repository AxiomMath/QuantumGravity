import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledCenterMass
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedMeasured

/-! Integrating the pointwise cone price for the installed Einstein center. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering Canonical.BH.RegularFlow Geometry.Dirichlet
open private weakNorm weakNorm_nonneg weakNorm_physical
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private remainderCut strongFree_weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private taper_abs from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledLocalizer

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

variable {η θ θ' : Space3 → ℝ} {A R : ℝ} (L : TrialEinsteinCenterOperators η θ θ' A R)
  (hη : ContDiff ℝ 2 η) (hηc : HasCompactSupport η) (hη₀ : ∀ b, |η b| ≤ 1)
  (hA : 1 ≤ A) (hθ : Measurable θ) (hθ₁ : ∀ k, θ k ∈ Icc 0 1)
  (hθR : ∀ k ∉ Metric.closedBall (0 : Space3) R, θ k = 0)
  (hθ' : Measurable θ') (hθ'₁ : ∀ k, θ' k ∈ Icc 0 1)

include hη hηc hη₀ hA hθ hθ₁ hθR hθ' hθ'₁

/-- Both weak energy factors of the center integral cost at most the
input energy. The finite Taylor polynomial is bounded on the installed
localizer's strong ball, so the integral exists at every strong input. -/
theorem high_cone_integral (c : Constants) (N : ℕ) (β : ℝ) (x : ↥freeSpace) {d : ℝ}
    (hd : 0 ≤ d)
    (hLower : ∀ b, -d ≤ remainderCut c N (L.localize b x) + β * strongFree (L.localize b x)) :
    -(strongFree x ^ 2 * d) ≤ trialEinsteinCenterMass L c N β x := by
  obtain ⟨K, _, hInstalled⟩ := trialEinsteinInstalledLocalizer_bounds hη hηc hη₀
  obtain ⟨_, hLocal⟩ := hInstalled L hA hθ hθ₁ hθR hθ' hθ'₁
  let e := strongFree x
  have hEnergy (z : ↥freeSpace) : 0 ≤ strongFree z := by rw [strongFree_weakNorm]; positivity
  have hContract (b : Space3) : strongFree (L.localize b x) ≤ e := by
    rw [show e = strongFree x from rfl, strongFree_weakNorm, strongFree_weakNorm]
    exact pow_le_pow_left₀ (weakNorm_nonneg _) ((hLocal b).2.2 x) 2
  let I (b : Space3) := ‖L.wave b x‖ ^ 2
  have hPair := trialEinsteinTaperedPosition_pair L hθ (taper_abs hθ₁) hθR x x
  have hI : Integrable I := by simpa only [I, pow_two] using hPair.1
  have hTotal : (∫ b, I b) ≤ e := by
    simpa only [I, e, strongFree_weakNorm, pow_two] using hPair.2
  let M := K * ‖x‖
  have hStrong (b : Space3) : ‖L.localize b x‖ ≤ M :=
    ((L.localize b).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hLocal b).1 (norm_nonneg _))
  let coeff (m : ℕ) := iteratedFDeriv ℝ m (trialEinsteinPhysicalRemainder c) 0
  let C := ∑ m ∈ Finset.range (N + 3), ‖(m.factorial : ℝ)⁻¹‖ * (‖coeff m‖ * M ^ m)
  have hCut (b : Space3) : ‖remainderCut c N (L.localize b x)‖ ≤ C := by
    rw [remainderCut, trialTaylorCutoff]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    rw [norm_smul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have hTerm : ‖coeff m (fun _ => L.localize b x)‖ ≤ ‖coeff m‖ * ‖L.localize b x‖ ^ m := by
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        (coeff m).le_opNorm (fun _ => L.localize b x)
    exact hTerm.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hStrong b) _) (norm_nonneg _))
  let Q := e * (C + ‖β‖ * e)
  let F (b : Space3) := trialEinsteinCenterIntegrand L c N β x b
  have hFCont : Continuous F :=
    ((trialEinsteinInstalledWave_continuous L hθ hθ₁ hθR x).norm.pow 2).mul
      ((continuous_iff_continuousAt.mpr
        (fun z => (trialEinsteinDensity_hasFDerivAt c N β z).continuousAt)).comp
          (trialEinsteinInstalledLocalizer_continuous L hη hηc hη₀ hA hθ hθ₁ hθR hθ' hθ'₁ x))
  have hFInt : Integrable F := by
    refine (hI.const_mul Q).mono' hFCont.aestronglyMeasurable (.of_forall fun b => ?_)
    let z := L.localize b x
    change ‖I b * trialEinsteinDensity c N β z‖ ≤ Q * I b
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _), mul_comm Q]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [trialEinsteinDensity, norm_mul, Real.norm_of_nonneg (hEnergy z)]
    have hSum : ‖remainderCut c N z + β * strongFree z‖ ≤ C + ‖β‖ * e := by
      refine (norm_add_le _ _).trans (add_le_add (hCut b) ?_)
      rw [norm_mul, Real.norm_of_nonneg (hEnergy z)]
      exact mul_le_mul_of_nonneg_left (hContract b) (norm_nonneg _)
    exact mul_le_mul (hContract b) hSum (norm_nonneg _) (hEnergy x)
  have hPoint (b : Space3) : (-(e * d)) * I b ≤ F b := by
    let z := L.localize b x
    have hDensity : -(e * d) ≤ trialEinsteinDensity c N β z := by
      unfold trialEinsteinDensity
      exact (neg_le_neg (mul_le_mul_of_nonneg_right (hContract b) hd)).trans
        (by simpa only [mul_neg] using mul_le_mul_of_nonneg_left (hLower b) (hEnergy z))
    change (-(e * d)) * I b ≤ I b * trialEinsteinDensity c N β z
    rw [mul_comm (-(e * d))]
    exact mul_le_mul_of_nonneg_left hDensity (sq_nonneg _)
  calc
    -(strongFree x ^ 2 * d) = (-(e * d)) * e := by dsimp only [e]; ring
    _ ≤ (-(e * d)) * (∫ b, I b) :=
      mul_le_mul_of_nonpos_left hTotal (neg_nonpos.mpr (mul_nonneg (hEnergy x) hd))
    _ = ∫ b, (-(e * d)) * I b := (integral_const_mul _ _).symm
    _ ≤ trialEinsteinCenterMass L c N β x := integral_mono (hI.const_mul _) hFInt hPoint

/-- The full angular defect of the physical input pays the integrated
center loss when it pays the biased remainder at each center. -/
theorem high_cone_integral_physical (c : Constants) (N : ℕ) (β : ℝ) {y : Amp} (hy : X 2 y)
    (hLower : ∀ b, -trialOrderedPhysicalDefect y ≤
      remainderCut c N (L.localize b (trialStrongPoint hy)) +
        β * strongFree (L.localize b (trialStrongPoint hy))) :
    -((normAmp y ^ 2) ^ 2 * trialOrderedPhysicalDefect y) ≤
      trialEinsteinCenterMass L c N β (trialStrongPoint hy) := by
  have hd : 0 ≤ trialOrderedPhysicalDefect y :=
    (trialOrderedMeasured_bounds (Θ := fun _ => 0) (amplitude_norm_of_X hy).1 measurable_const
      (fun _ => ⟨le_rfl, zero_le_one⟩)).2.1.1
  simpa only [strongFree_weakNorm, weakNorm_physical hy] using
    high_cone_integral L hη hηc hη₀ hA hθ hθ₁ hθR hθ' hθ'₁ c N β (trialStrongPoint hy) hd hLower

end QG.Scalar.Fields
