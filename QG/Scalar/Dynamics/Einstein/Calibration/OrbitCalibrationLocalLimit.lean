import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationWindowLimit
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledLocalizer
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationFiveValue

/-! Strong convergence of the screened calibration localizer on one annulus. -/

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Scattering.ParticleCalibration
open private calibration_patch_abs_le_one from
  QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationWindowLimit
open private responseCalibrationChi_measurable responseCalibrationChi_mem
  responseCalibrationChi_integrable calibration_normAmp_sq from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationFiveValue
open private trialScreenProject trialScreenProject_screen from
  QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalScreenNorm
open private trialScreenEntry from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalScreenL2
open private trialLocalInputTaper from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalHilbert
open private localizedWave_congr_ae fibreScreen_inner from
  QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledLocalizer
open private trialLp_norm_sq from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialColumnHilbert

set_option autoImplicit false

private theorem calibration_screen_fix {k : Space3} (hk : k ≠ 0) {w : Fibre}
    (hw : Screen k w) : trialScreenProject k w = w := by
  let v : EuclideanSpace ℂ Component := WithLp.toLp 2 w
  let P : EuclideanSpace ℂ Component := WithLp.toLp 2 (trialScreenProject k w)
  have hd : Screen k (P - v).ofLp := by
    change Screen k (trialScreenProject k w - w)
    rw [sub_eq_add_neg, ← neg_one_smul ℂ w]
    exact screen_add (trialScreenProject_screen k w) (screen_smul (-1 : ℂ) hw)
  have hOrth : ⟪P,P-v⟫_ℝ = ⟪v,P-v⟫_ℝ := fibreScreen_inner k hk v (P-v) hd
  have hSq : ‖P-v‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, hOrth, sub_self]
  exact congrArg WithLp.ofLp (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hSq)))

private theorem calibration_chi_mul (s : ℝ) (k : Space3) :
    responseCalibrationChi s k * responseCalibrationChi s k = responseCalibrationChi s k := by
  by_cases hk : ‖k‖ ∈ Ico s (2*s) <;> simp [responseCalibrationChi, hk]

/-- For a fixed positive annulus and position, the actual screened wave
with expanding position patch converges to the annular input in the
physical amplitude norm. -/
theorem orbit_calibration_local_tendsto {s : ℝ} (hs : 0 < s) (p : Space3)
    {z : Amp} (hz : Amplitude z) :
    Tendsto (fun ℓ : ℝ => normAmp (trialLocalizedWave (patch ℓ) (responseCalibrationChi s)
      (responseCalibrationChi s) p z - weightAmp (responseCalibrationChi s) z)) atTop (𝓝 0) := by
  let χ := responseCalibrationChi s
  let hχ := responseCalibrationChi_measurable s
  let hχ₁ := responseCalibrationChi_mem s
  let v : TrialColumnSpace := fun a => (hz.1 a).toLp (fun k => z k a)
  let I (a : Component) := trialLocalInputTaper hχ hχ₁ (v a)
  let L (ℓ : ℝ) := trialLocalizedWave (patch ℓ) χ χ p z
  let w := weightAmp χ z
  let H (ℓ : ℝ) := trialLocalHilbert (patch_measurable ℓ) (calibration_patch_abs_le_one ℓ)
    hχ hχ₁ hχ hχ₁ p v
  let Z := trialLocalScreenL2 hχ hχ₁ I
  have hIncoming (a : Component) : (fun k => v a k) =ᵐ[volume] fun k => z k a :=
    (hz.1 a).coeFn_toLp
  have hTaper (a : Component) : (fun k => I a k) =ᵐ[volume] fun k => (χ k : ℂ) * z k a := by
    have hI : (fun k => I a k) =ᵐ[volume] fun k => (χ k : ℂ) * v a k :=
      waveL2Multiplier_ae _ _ _
    filter_upwards [hI, hIncoming a] with k hi hv
    exact hi.trans (congrArg (fun u : ℂ => (χ k : ℂ) * u) hv)
  have hZ : ∀ᵐ k ∂volume, ∀ a, Z a k = w k a := by
    filter_upwards [trialLocalScreenL2_ae hχ hχ₁ I, ae_all_iff.mpr hTaper, hz.2]
      with k hOut hIn hScreen a
    change Z a k = (χ k : ℂ) * z k a
    rw [hOut a]
    by_cases hk : k = 0
    · subst k
      have hχ0 : χ 0 = 0 := by simp [χ, responseCalibrationChi, not_le_of_gt hs]
      change (χ 0 : ℂ) * trialScreenProject 0 (fun d => I d 0) a = (χ 0 : ℂ) * z 0 a
      simp only [hχ0, Complex.ofReal_zero, zero_mul]
    · have hFibre : (fun d => I d k) = (χ k : ℂ) • z k := funext hIn
      rw [hFibre, calibration_screen_fix hk (screen_smul _ hScreen)]
      change (χ k : ℂ) * ((χ k : ℂ) * z k a) = (χ k : ℂ) * z k a
      rw [← mul_assoc, ← Complex.ofReal_mul]
      exact congrArg (fun r : ℝ => (r : ℂ) * z k a) (calibration_chi_mul s k)
  have hw : Amplitude w := ⟨fun a => (memLp_congr_ae (hZ.mono fun k hk => hk a)).mp
    (Lp.memLp (Z a)), hz.2.mono fun k hk => screen_smul (χ k : ℂ) hk⟩
  have hH {ℓ : ℝ} (hℓ : 0 < ℓ) : ∀ᵐ k ∂volume, ∀ a, H ℓ a k = L ℓ k a := by
    filter_upwards [trialLocalHilbert_ae (patch_measurable ℓ) (calibration_patch_abs_le_one ℓ)
      hχ hχ₁ hχ hχ₁ p (patch_integrable hℓ) v
      (fun a => responseCalibrationChi_integrable s (Lp.memLp (v a)))] with k hk a
    exact (hk a).trans (localizedWave_congr_ae (patch ℓ) χ χ p hIncoming k a)
  have hComponent (a : Component) : Tendsto (fun ℓ : ℝ => H ℓ a) atTop (𝓝 (Z a)) := by
    change Tendsto (fun ℓ : ℝ => ∑ d, trialScreenEntry hχ hχ₁ a d
      (trialLocalScalarWindow (patch_measurable ℓ) (calibration_patch_abs_le_one ℓ) p (I d)))
        atTop (𝓝 (∑ d, trialScreenEntry hχ hχ₁ a d (I d)))
    exact tendsto_finsetSum _ fun d _ =>
      ((trialScreenEntry hχ hχ₁ a d).continuous.tendsto (I d)).comp
        (orbit_calibration_window_tendsto p (I d))
  have hSum : Tendsto (fun ℓ : ℝ => ∑ a, ‖H ℓ a - Z a‖ ^ 2) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun a _ => ((hComponent a).sub_const (Z a)).norm.pow 2)
  have hNorm := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hSum
  rw [Real.sqrt_zero] at hNorm
  refine hNorm.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with ℓ hℓ
  have hℓ₀ : 0 < ℓ := zero_lt_one.trans_le hℓ
  have hl : Amplitude (L ℓ) :=
    (responseCalibration_localize_bound (patch_measurable ℓ) (calibration_patch_abs_le_one ℓ)
      (patch_integrable hℓ₀) p s hz).1
  change Real.sqrt (∑ a, ‖H ℓ a - Z a‖ ^ 2) = normAmp (L ℓ - w)
  have hSq (a : Component) : ‖H ℓ a - Z a‖ ^ 2 = ∫ k, ‖(L ℓ - w) k a‖ ^ 2 := by
    rw [trialLp_norm_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (H ℓ a) (Z a), hH hℓ₀, hZ] with k hSub hL hW
    change ‖(H ℓ a - Z a) k‖ ^ 2 = ‖(L ℓ - w) k a‖ ^ 2
    rw [hSub, Pi.sub_apply, hL a, hW a]
    rfl
  simp_rw [hSq]
  rw [← calibration_normAmp_sq (amplitude_sub hl hw)]
  exact Real.sqrt_sq (show 0 ≤ normAmp (L ℓ - w) from Real.sqrt_nonneg _)

end QG.Scalar.Dynamics.Einstein
