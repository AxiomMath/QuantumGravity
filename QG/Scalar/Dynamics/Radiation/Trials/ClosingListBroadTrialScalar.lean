import QG.Scalar.Dynamics.Radiation.Trials.BroadTrialGradient
import QG.Scalar.Dynamics.Radiation.Trials.SharpBroadTrialEnergy
import QG.Scalar.Dynamics.Radiation.Counting.LargeClassicalEndpoint
import QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyLabel

/-! The scalar trial estimate from the gradient estimate on the full segment. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Scattering Fields
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open QG.Scalar.Geometry (x_smul xNorm_smul xNorm_nonneg)
open QG.Scalar.Geometry.Dirichlet (amplitude_norm_of_order pair_sub_left xNorm_zero_eq_normAmp)
open QG.Scalar.Laboratory (newton_energy_label)
open private free_energy_ray_derivative from QG.Scalar.Dynamics.Radiation.Counting.LargeClassicalEndpoint

set_option autoImplicit false

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)

/-- The gradient estimate on the scaling segment bounds the trial scalar
relative to the free energy at its endpoint. -/
theorem broad_trial_scalar (hG : BroadTrialEstimate S trial) :
    ∃ k : ℕ, ∃ K ≥ (0 : ℝ), ∃ ε > (0 : ℝ), ∀ᶠ l : ℝ in atTop, ∀ {x : Amp},
      Amplitude x → (∀ m, Amplitude (weightAmp (labelWeight m) x)) →
      xNorm k (toEnergy c x) ≤ ε →
      (∀ t ∈ Icc (0 : ℝ) 1, ∃ g, BroadTrialGradient c (broadTrialEnergy S trial l) (t • toEnergy c x) g) →
      |broadTrialEnergy S trial l (toEnergy c x) - xNorm 0 (toEnergy c x)^2| ≤
        K * (xNorm k (toEnergy c x))^2 * xNorm 0 (toEnergy c x) := by
  obtain ⟨k, K, hK, ε, hε, hEstimate⟩ := hG 0
  refine ⟨k, 2 * K, mul_nonneg (by norm_num) hK, ε, hε, ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ), hEstimate] with l hl hEstimate
  intro x hx hxW hxSmall hGrad
  let z := toEnergy c x
  have hz : SmoothEnergy z := fun m => (newton_energy_label c m hx (hxW (m + 1))).1
  have hzAmp : Amplitude z := (amplitude_norm_of_order (hz 0)).1
  let E (t : ℝ) := broadTrialEnergy S trial l (t • z) - normAmp (t • z) ^ 2
  have hStep (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ∃ d, HasDerivAt E d t ∧ ‖d‖ ≤ (2 * K) * (xNorm k z)^2 * normAmp z := by
    obtain ⟨g, hg⟩ := hGrad t ht
    have hScaled : SmoothEnergy (t • z) := fun m => x_smul t (hz m)
    have hScaleNorm : xNorm k (t • z) ≤ xNorm k z := by
      rw [xNorm_smul t (hz k), abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (xNorm_nonneg _ _) ht.2
    have hGradSize : xNorm 0 (g - t • z) ≤ K * (xNorm k z)^2 :=
      (hEstimate _ _ hScaled hg (hScaleNorm.trans hxSmall)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (xNorm_nonneg _ _) hScaleNorm 2) hK)
    have hLocal := hg.2 x hx hxW
    have hShift : HasDerivAt (fun u : ℝ => u - t) 1 t := (hasDerivAt_id' t).sub_const t
    have hRay (u : ℝ) : t • z + (u - t) • z = u • z := by
      rw [← add_smul, show t + (u - t) = u by ring]
    have hDer : HasDerivAt (fun u : ℝ => broadTrialEnergy S trial l (u • z))
        (2 * (pairAmp g z).re) t := by
      simpa only [Function.comp_def, hRay, mul_one, z] using
        hLocal.comp_of_eq t hShift (sub_self t).symm
    have hgAmp : Amplitude g := (amplitude_norm_of_order (hg.1 0)).1
    have htAmp : Amplitude (t • z) := (amplitude_norm_of_order (hScaled 0)).1
    refine ⟨2 * (pairAmp (g - t • z) z).re, ?_, ?_⟩
    · convert hDer.sub (free_energy_ray_derivative hzAmp t) using 1
      rw [pair_sub_left hgAmp htAmp hzAmp, Complex.sub_re, mul_sub]
    · rw [xNorm_zero_eq_normAmp] at hGradSize
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      calc
        _ ≤ 2 * (normAmp (g - t • z) * normAmp z) :=
          mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
            (pair_bound (amplitude_sub hgAmp htAmp) hzAmp)) (by norm_num)
        _ ≤ 2 * ((K * (xNorm k z)^2) * normAmp z) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hGradSize (Real.sqrt_nonneg _)) (by norm_num)
        _ = _ := by ring
  have hCost := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun t ht => by
      obtain ⟨_, hd, _⟩ := hStep t ht
      exact hd.differentiableAt)
    (fun t ht => by
      obtain ⟨_, hd, hBound⟩ := hStep t ht
      rwa [hd.deriv])
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simp only [xNorm_zero_eq_normAmp]
  simpa only [E, one_smul, zero_smul, broad_trial_energy_zero S trial hl, normAmp_zero,
    zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero, Real.norm_eq_abs, abs_one, mul_one, z] using hCost

end QG.Scalar.Dynamics.Radiation
