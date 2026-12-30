import QG.Scalar.Fields.Newton.Angular.HighWindowOperators
import QG.Scalar.Laboratory.Newton.Densities.NewtonEdgeScreenLimit

/-! The rescaled lower-edge tapers converge on a moving strong phase. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Scattering Canonical.CellRegion Canonical.RadialDelay Canonical.CellFrame Geometry.Dirichlet
open private weakHilbert weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private taper_abs from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledLocalizer
open private positionBump_abs_le_one from QG.Scalar.Fields.Newton.Angular.NewtonEdgeOperators
open private CenterWaveLp from QG.Scalar.Fields.Newton.Activation.NewtonIntensityLimit
open private omega_one_pos bandPower_tendsto_atTop from QG.Scalar.Fields.Newton.Angular.NewtonTaperLimit

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

private theorem share_screen_tapers {c : Constants} {q K : ℝ} (hq : 1 ≤ q)
    {j : ℕ → ℕ} {s : ℕ → ℝ} (hs : ∀ n, 1 ≤ s n)
    (hCap : ∀ n, s n ≤ K * (j n : ℝ)^2) (hjt : Tendsto j atTop atTop)
    {k : Space3} (hk : k ≠ 0) :
    ∀ᶠ n in atTop,
      trialThetaAtLowerEdge trialProfiles (j n) q (omega c 1 ((s n)⁻¹ • k)) = 1 ∧
      trialPrimeThetaAtLowerEdge (j n) q (omega c 1 ((s n)⁻¹ • k)) = 1 := by
  let w := omega c 1 k
  have hw : 0 < w := omega_one_pos c hk
  have hs₀ (n : ℕ) : 0 < s n := zero_lt_one.trans_le (hs n)
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  have hOmega (n : ℕ) : omega c 1 ((s n)⁻¹ • k) = w / s n := by
    simp only [w, omega, one_mul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hs₀ n).le)]
    rw [div_eq_mul_inv]
    ring
  have hSquare : Tendsto (fun n => (j n : ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp (tendsto_natCast_atTop_atTop.comp hjt)
  have hBand := bandPower_tendsto_atTop.comp hjt
  have hUpper : Tendsto (fun n => 8 * (j n : ℝ) ^ (3 / 4 : ℝ)) atTop atTop :=
    hBand.const_mul_atTop (by norm_num)
  have hPrimeUpper : Tendsto (fun n => bandScale (j n)^16) atTop atTop :=
    (tendsto_pow_atTop (by decide : (16 : ℕ) ≠ 0)).comp (Real.tendsto_exp_atTop.comp hBand)
  filter_upwards [hSquare.eventually_ge_atTop (2 * q * K / w),
    hUpper.eventually_ge_atTop (Real.log (max 1 w)), hPrimeUpper.eventually_ge_atTop w]
    with n hLower hUpperN hPrimeUpperN
  have hwUpper : w / s n ≤ w := by
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_right hw.le (inv_le_one_of_one_le₀ (hs n))
  have hLo : 2 * q ≤ (w / s n) * Real.exp ((j n : ℝ)^4) := by
    have hPrice : 2 * q * K ≤ w * (j n : ℝ)^2 := by
      simpa only [mul_comm w] using (div_le_iff₀ hw).mp hLower
    have hExp : (j n : ℝ)^4 ≤ Real.exp ((j n : ℝ)^4) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    calc
      _ ≤ (w * Real.exp ((j n : ℝ)^4)) / s n := by
        apply (le_div_iff₀ (hs₀ n)).mpr
        calc
          _ ≤ 2 * q * (K * (j n : ℝ)^2) :=
            mul_le_mul_of_nonneg_left (hCap n) (by positivity)
          _ = (2 * q * K) * (j n : ℝ)^2 := by ring
          _ ≤ (w * (j n : ℝ)^2) * (j n : ℝ)^2 :=
            mul_le_mul_of_nonneg_right hPrice (sq_nonneg _)
          _ = w * (j n : ℝ)^4 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hExp hw.le
      _ = _ := by simp only [div_eq_mul_inv]; ring
  rw [hOmega]
  constructor
  · have hLog : Real.log (max 1 (w / s n)) ≤ Real.log (max 1 w) :=
      Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _))
        (max_le (le_max_left _ _) (hwUpper.trans (le_max_right _ _)))
    have hTurn : (Real.log (max 1 (w / s n)) - 8 * (j n : ℝ) ^ (3 / 4 : ℝ)) /
        (8 * (j n : ℝ) ^ (3 / 4 : ℝ)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hLog.trans hUpperN)) (by positivity)
    rw [trialThetaAtLowerEdge, trialProfiles.stepUpper _ ((le_div_iff₀ hq₀).mpr hLo),
      one_mul, trialUpperEdge, bandScale, Real.log_exp, trialProfiles.turnLower _ hTurn, Real.cos_zero]
  · apply trialPrimeThetaAtLowerEdge_core _ hq₀
    refine ⟨?_, hwUpper.trans hPrimeUpperN⟩
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact (div_le_iff₀ (Real.exp_pos _)).mpr ((by linarith only [hq] : q ≤ 2 * q).trans hLo)

/-- At widths tending to infinity after rescaling, the installed wave converges
in position L² and the localizer converges in the strong phase at every center. -/
theorem high_share_screen_limit (c : Constants) {q K : ℝ} (hq : 1 ≤ q)
    (j : ℕ → ℕ) (hj : ∀ n, 3 ≤ j n) (ℓ s : ℕ → ℝ) (hs : ∀ n, 1 ≤ s n)
    (hCap : ∀ n, s n ≤ K * (j n : ℝ)^2) (hsℓ : ∀ n, s n ≤ ℓ n)
    (hjt : Tendsto j atTop atTop) (hWidth : Tendsto (fun n => ℓ n / s n) atTop atTop)
    {u : ℕ → ↥freeSpace} {x : ↥freeSpace} (hu : Tendsto u atTop (𝓝 x)) :
    let L n := highWindowOperators c trialProfiles (j n) (hj n) hq (ℓ n)
      (zero_lt_one.trans_le ((hs n).trans (hsℓ n))) (zero_lt_one.trans_le (hs n))
    (∃ (w : ℕ → CenterWaveLp) (w₀ : CenterWaveLp), Tendsto w atTop (𝓝 w₀) ∧
      ‖w₀‖ = weakNorm x ∧ ∀ n, ⇑(w n) =ᵐ[volume] fun b => (L n).wave b (u n)) ∧
      ∀ b, Tendsto (fun n => (L n).localize b (u n)) atTop (𝓝 x) := by
  intro L
  let A (n : ℕ) := ℓ n / s n
  have hs₀ (n : ℕ) : 0 < s n := zero_lt_one.trans_le (hs n)
  have hA (n : ℕ) : 1 ≤ A n := (one_le_div (hs₀ n)).mpr (hsℓ n)
  let θ (n : ℕ) (k : Space3) := trialThetaAtLowerEdge trialProfiles (j n) q (omega c 1 ((s n)⁻¹ • k))
  let θ' (n : ℕ) (k : Space3) := trialPrimeThetaAtLowerEdge (j n) q (omega c 1 ((s n)⁻¹ • k))
  have hTaper (n : ℕ) := high_window_taper_hypotheses c trialProfiles (j n) (hj n) hq (hs₀ n)
  have hθ (n : ℕ) : Measurable (θ n) := (hTaper n).1
  have hθ₁ (n : ℕ) (k : Space3) : θ n k ∈ Icc (0 : ℝ) 1 := (hTaper n).2.1 k
  have hθR (n : ℕ) := (hTaper n).2.2.1
  have hθ' (n : ℕ) : Measurable (θ' n) := (hTaper n).2.2.2.1
  have hθ'₁ (n : ℕ) (k : Space3) : θ' n k ∈ Icc (0 : ℝ) 1 := (hTaper n).2.2.2.2.1 k
  have hθt : ∀ᵐ k ∂(volume : Measure Space3), Tendsto (fun n => θ n k) atTop (𝓝 1) := by
    filter_upwards [Measure.ae_ne volume (0 : Space3)] with k hk
    exact tendsto_const_nhds.congr' ((share_screen_tapers (c := c) hq hs hCap hjt hk).mono
      fun _ hn => hn.1.symm)
  have hθ't : ∀ᵐ k ∂(volume : Measure Space3), Tendsto (fun n => θ' n k) atTop (𝓝 1) := by
    filter_upwards [Measure.ae_ne volume (0 : Space3)] with k hk
    exact tendsto_const_nhds.congr' ((share_screen_tapers (c := c) hq hs hCap hjt hk).mono
      fun _ hn => hn.2.symm)
  obtain ⟨w₀, hwt, hw₀⟩ := newton_tapered_position_tendsto θ hθ (fun n => taper_abs (hθ₁ n))
    hθt ((weakHilbert.continuous.tendsto _).comp hu)
  refine ⟨⟨_, w₀, hwt, hw₀, fun n => trialEinsteinTaperedPosition_ae (L n) (hθ n)
    (taper_abs (hθ₁ n)) (hθR n) (u n)⟩, ?_⟩
  obtain ⟨B, _, hB⟩ := newton_bump_bound
  intro b
  apply newton_strong_screen A hA hWidth b θ θ' hθ (fun n => taper_abs (hθ₁ n))
    hθ' (fun n => taper_abs (hθ'₁ n)) hθt hθ't hu
  intro n
  exact trialEinsteinInstalledLocalizer_eq (L n)
    (((trialPositionBump_contDiff 0).continuous.comp (continuous_id.const_smul (A n)⁻¹)).measurable)
    (fun k => positionBump_abs_le_one ((A n)⁻¹ • k))
    (trialPositionBump_scaled_integrable _ (zero_lt_one.trans_le (hA n)))
    (hθ n) (hθ₁ n) (hθR n) (hθ' n) (hθ'₁ n) b (hB _ (hA n) b) (u n)

end QG.Scalar.Fields
