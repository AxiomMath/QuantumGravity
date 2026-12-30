import QG.Scalar.Dynamics.Radiation.Trials.ClosingListBroadTrialScalar
import QG.Scalar.Dynamics.Radiation.Trials.SharpBroadTrialEnergy

/-! A positive cone defect supplies the live trial margin. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering QG.Spectral QG.Scalar.Laboratory
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open QG.Scalar.Geometry (xNorm_nonneg)
open QG.Scalar.Geometry.Dirichlet (xNorm_zero_eq_normAmp)

set_option autoImplicit false

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)

/-- On a live collar, the quadratic cone defect dominates both the cubic
trial scalar error and the required subleading margin. -/
theorem broad_trial_margin (hG : BroadTrialEstimate S trial) {L b d : ℕ → ℝ}
    {x : ℕ → Amp} {B : ℕ → Finset ℕ}
    (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0))
    (hx : ∀ n, Amplitude (x n)) (hw : ∀ n m, Amplitude (weightAmp (labelWeight m) (x n)))
    (hSize : ∀ m, ∃ C ≥ (0 : ℝ), ∀ᶠ n in atTop, xNorm m (toEnergy c (x n)) ≤ C * |b n|)
    (hDef : ∃ η > (0 : ℝ), ∀ᶠ n in atTop,
      η * (b n)^2 ≤ xNorm 0 (toEnergy c (x n))^2 - ‖flux (toEnergy c (x n))‖)
    (hBand : ∀ᶠ n in atTop, L n^(99/100 : ℝ) ≤ d n ∧
      HighLive (c.mass * S.blocks.a) (d n) (B n) ∧
      L n * xNorm 0 (toEnergy c (x n))^2 ∈ Icc (31/32 * d n) (33/32 * d n))
    (hRay : ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ∃ g, BroadTrialGradient c (broadTrialEnergy S trial (L n)) (t • toEnergy c (x n)) g) :
    ∀ᶠ n in atTop, let y := toEnergy c (x n)
      ‖L n • flux y‖ + 2 * (L n)^(9/10 : ℝ) ≤
        L n * xNorm 0 y^2 + L n * (∑ i ∈ B n, newtonSignedValue S.design trial.stages
          (toAmp c y) (L n) i) := by
  obtain ⟨k, K, hK, ε, hε, hScalar⟩ := broad_trial_scalar S trial hG
  obtain ⟨Ck, hCk, hSizek⟩ := hSize k
  obtain ⟨Cz, hCz, hSizez⟩ := hSize 0
  obtain ⟨η, hη, hGap⟩ := hDef
  let D := 1 + Ck + Cz
  have hD : 0 < D := by dsimp only [D]; positivity
  have hDk : Ck ≤ D := by dsimp only [D]; linarith only [hCz]
  have hDz : Cz ≤ D := by dsimp only [D]; linarith only [hCk]
  let P := K * D^3
  have hAbs : Tendsto (fun n => |b n|) atTop (𝓝 0) := by simpa only [abs_zero] using hb.abs
  have hSmall : ∀ᶠ n in atTop, D * |b n| ≤ ε := by
    simpa only [mul_zero] using ((hAbs.const_mul D).eventually_le_const
      (show D * 0 < ε by rwa [mul_zero]))
  have hCubic : ∀ᶠ n in atTop, P * |b n| ≤ η / 2 := by
    simpa only [mul_zero] using ((hAbs.const_mul P).eventually_le_const
      (show P * 0 < η / 2 by simpa only [mul_zero] using half_pos hη))
  let Q := (η / 2) * (31 / 32 : ℝ)
  have hQ : 0 < Q := mul_pos (half_pos hη) (by norm_num)
  have hGrow : ∀ᶠ n in atTop, 2 * D^2 / Q ≤ L n^(9/100 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9/100)).comp hL).eventually_ge_atTop _
  filter_upwards [hL.eventually_gt_atTop 0, hL.eventually hScalar, hSizek, hSizez, hGap,
    hBand, hRay, hSmall, hCubic, hGrow] with n hl hScalarN hkn hzn hGapN
      ⟨hdFloor, hLive, hCollar⟩ hRayN hSmallN hCubicN hGrowN
  let y := toEnergy c (x n)
  have hSizeK : xNorm k y ≤ D * |b n| :=
    hkn.trans (mul_le_mul_of_nonneg_right hDk (abs_nonneg _))
  have hSize0 : xNorm 0 y ≤ D * |b n| :=
    hzn.trans (mul_le_mul_of_nonneg_right hDz (abs_nonneg _))
  have hError : |broadTrialEnergy S trial (L n) y - xNorm 0 y^2| ≤ (η / 2) * (b n)^2 := calc
    _ ≤ K * (xNorm k y)^2 * xNorm 0 y :=
      hScalarN (hx n) (hw n) (hSizeK.trans hSmallN) hRayN
    _ ≤ (K * (D * |b n|)^2) * (D * |b n|) :=
      mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (xNorm_nonneg _ _) hSizeK 2) hK)
        hSize0 (xNorm_nonneg _ _) (mul_nonneg hK (sq_nonneg _))
    _ = (P * |b n|) * (b n)^2 := by rw [← sq_abs (b n)]; dsimp only [P]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hCubicN (sq_nonneg _)
  have hRoom : ‖flux y‖ + (η / 2) * (b n)^2 ≤ broadTrialEnergy S trial (L n) y := by
    change η * (b n)^2 ≤ xNorm 0 y^2 - ‖flux y‖ at hGapN
    linarith only [hGapN, (abs_le.mp hError).1]
  have hScale : (31/32 : ℝ) * L n^(99/100 : ℝ) ≤ D^2 * (L n * (b n)^2) := calc
    _ ≤ (31/32 : ℝ) * d n := mul_le_mul_of_nonneg_left hdFloor (by norm_num)
    _ ≤ L n * xNorm 0 y^2 := hCollar.1
    _ ≤ L n * (D * |b n|)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (xNorm_nonneg _ _) hSize0 2) hl.le
    _ = _ := by rw [mul_pow, sq_abs]; ring
  have hMargin : 2 * (L n)^(9/10 : ℝ) ≤ (η / 2) * (L n * (b n)^2) := by
    have hProd := (div_le_iff₀ hQ).mp hGrowN
    have hPower : L n^(9/100 : ℝ) * L n^(9/10 : ℝ) = L n^(99/100 : ℝ) := by
      rw [← Real.rpow_add hl]
      norm_num
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hD)
    calc
      _ = (2 * D^2) * L n^(9/10 : ℝ) := by ring
      _ ≤ (L n^(9/100 : ℝ) * Q) * L n^(9/10 : ℝ) :=
        mul_le_mul_of_nonneg_right hProd (Real.rpow_nonneg hl.le _)
      _ = (η / 2) * ((31/32 : ℝ) * L n^(99/100 : ℝ)) := by
        rw [← hPower]
        dsimp only [Q]
        ring
      _ ≤ (η / 2) * (D^2 * (L n * (b n)^2)) :=
        mul_le_mul_of_nonneg_left hScale (half_pos hη).le
      _ = _ := by ring
  have hdPos : 0 < d n := (Real.rpow_pos_of_pos hl _).trans_le hdFloor
  change ‖L n • flux y‖ + 2 * (L n)^(9/10 : ℝ) ≤
    L n * xNorm 0 y^2 + L n * (∑ i ∈ B n, newtonSignedValue S.design trial.stages
      (toAmp c y) (L n) i)
  calc
    _ = L n * ‖flux y‖ + 2 * (L n)^(9/10 : ℝ) := by rw [norm_smul, Real.norm_of_nonneg hl.le]
    _ ≤ L n * ‖flux y‖ + (η / 2) * (L n * (b n)^2) := add_le_add le_rfl hMargin
    _ = L n * (‖flux y‖ + (η / 2) * (b n)^2) := by ring
    _ ≤ L n * broadTrialEnergy S trial (L n) y := mul_le_mul_of_nonneg_left hRoom hl.le
    _ = _ := by
      rw [broad_trial_energy_live S trial hl.le hdPos hLive hCollar, xNorm_zero_eq_normAmp, mul_add]

end QG.Scalar.Dynamics.Radiation
