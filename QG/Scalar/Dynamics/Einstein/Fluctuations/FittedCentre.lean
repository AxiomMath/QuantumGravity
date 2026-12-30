import QG.Scalar.Dynamics.Einstein.Fluctuations.WaitPowers
import QG.Scalar.Dynamics.Einstein.Fluctuations.JointDrift
import QG.Scalar.Dynamics.Einstein.Fluctuations.JointSquare

/-! The moment bounds needed at a fitted cut. The energy norms can
grow subpolynomially. At zero momentum only the original amplitude
norm is used, also after the quadratic drift. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Einstein
open ScalarModel Boson Fields Radiation
open QG.Scalar.Measurements.Laboratory (jointLabelWeight)
open private weightAmp_budget from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {c : Constants} {L : ℕ → ℝ} {y : ℕ → Amp}

/-- The moment part of `sp:II:dy:fit`, at a moving centre. -/
structure FittedCentre (c : Constants) (L : ℕ → ℝ) (y : ℕ → Amp) : Prop where
  smooth : ∀ n, SmoothEnergy (y n)
  valid : ∀ n, Amplitude (toAmp c (y n))
  size : ∀ m, subpower atTop L (fun n => normAmp (toAmp c (y n)) + xNorm m (y n)) 0

namespace FittedCentre

theorem moments (hy : FittedCentre c L y) : CentreMoments c L y := by
  intro m
  filter_upwards [hy.size m 1 zero_lt_one] with n hn
  exact ⟨hy.smooth n m, hy.valid n, (le_abs_self _).trans (by
    simpa only [zero_add, Real.rpow_one] using hn)⟩

private theorem weight_price (c : Constants) (m : ℕ) :
    ∃ C > (0 : ℝ), ∀ {f : Amp}, X m f → Amplitude (toAmp c f) →
      Amplitude (weightAmp (jointLabelWeight m) (toAmp c f)) ∧
      normAmp (weightAmp (jointLabelWeight m) (toAmp c f)) ≤
        C * (normAmp (toAmp c f) + xNorm m f) := by
  obtain ⟨C,hC,h⟩ := centre_moment c m
  refine ⟨C,hC,fun {f} hf ha => ?_⟩
  have hd : dilate 1 (toAmp c f) = toAmp c f := by
    funext k i
    simp [dilate]
  simpa only [hd, one_smul, mul_one] using
    h hf ha (le_refl (1 : ℝ)) (show |(1 : ℝ)| ≤ 1 by simp)

theorem weighted (hy : FittedCentre c L y) (n m : ℕ) :
    Amplitude (weightAmp (jointLabelWeight m) (toAmp c (y n))) :=
  let ⟨_,_,h⟩ := weight_price c m
  (h (hy.smooth n m) (hy.valid n)).1

theorem weight_size (hy : FittedCentre c L y) (hL : Tendsto L atTop atTop)
    (m : ℕ) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop,
      normAmp (weightAmp (jointLabelWeight m) (toAmp c (y n))) ≤ L n ^ ε := by
  obtain ⟨C,hC,h⟩ := weight_price c m
  filter_upwards [hL.eventually_ge_atTop (1 : ℝ), hy.size m (ε/2) (half_pos hε),
      ((tendsto_rpow_atTop (half_pos hε)).comp hL).eventually_ge_atTop C]
    with n hLn hSize hLarge
  rw [zero_add] at hSize
  have hLp := zero_lt_one.trans_le hLn
  refine (h (hy.smooth n m) (hy.valid n)).2.trans ?_
  conv_rhs => rw [← add_halves ε, Real.rpow_add hLp]
  exact mul_le_mul hLarge ((le_abs_self _).trans hSize)
    (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by positivity)

private theorem soft_budget (c : Constants) (m : ℕ) {f : Amp} (hf : Amplitude f)
    (hw : Amplitude (weightAmp (jointLabelWeight (m+1)) f)) :
    Amplitude (weightAmp (softConcentrationWeight c m) f) ∧
      normAmp (weightAmp (softConcentrationWeight c m) f) ≤
        Real.sqrt c.hbar * normAmp (weightAmp (jointLabelWeight (m+1)) f) := by
  refine weightAmp_budget hf (by unfold softConcentrationWeight; fun_prop) hw
    (Real.sqrt_nonneg _) (fun k => ?_)
  have hk : Real.sqrt ‖k‖ ≤ 1 + ‖k‖ := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith [norm_nonneg k]
  rw [abs_of_nonneg (by unfold softConcentrationWeight; positivity),
    abs_of_nonneg (by unfold jointLabelWeight; positivity),
    softConcentrationWeight, jointLabelWeight, Real.sqrt_mul c.quantum.le, pow_succ]
  rw [mul_left_comm (Real.sqrt c.hbar)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk (Real.sqrt_nonneg _))
    (by positivity)

/-- The displaced centre in the exact factorization satisfies the
positive soft moments of the square test. -/
theorem soft (hy : FittedCentre c L y) (A : Shear c)
    (hL : Tendsto L atTop atTop) (hp : ∀ n, 0 < L n) (m : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, let f := responseLargeKickCenterLabel A (hp n) (toAmp c (y n))
      Amplitude (weightAmp (softConcentrationWeight c m) f) ∧
      normAmp (weightAmp (softConcentrationWeight c m) f) ≤ L n ^ ε := by
  let δ := ε / 4
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨C,hC,hDrift⟩ := joint_dilated_center A (m+1) hδ
  filter_upwards [hL.eventually_ge_atTop (1 : ℝ), hy.weight_size hL (m+1) δ hδ,
    hy.weight_size hL (2*(m+1)+2) δ hδ,
    ((tendsto_rpow_atTop hδ).comp hL).eventually_ge_atTop (Real.sqrt c.hbar * (1+C))]
    with n hn hLow hHigh hConst
  let f := responseLargeKickCenterLabel A (hp n) (toAmp c (y n))
  have hf : Amplitude f := amplitude_add (hy.valid n) (amplitude_smul _ (config_valid _))
  obtain ⟨hw, hW⟩ := hDrift hn (hy.valid n) (hy.weighted n _) (hy.weighted n _)
  obtain ⟨ha,hPrice⟩ := soft_budget c m hf hw
  refine ⟨ha,hPrice.trans ?_⟩
  let d := L n ^ δ
  have hd : 1 ≤ d := Real.one_le_rpow hn hδ.le
  have hd₀ := zero_le_one.trans hd
  have hBound : normAmp (weightAmp (jointLabelWeight (m+1)) f) ≤ (1+C)*d^3 := by
    refine hW.trans ?_
    calc
      _ ≤ d^3 + C*d*d^2 := add_le_add
        (hLow.trans (le_self_pow₀ hd (by decide : (3 : ℕ) ≠ 0)))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hHigh 2) (by positivity))
      _ = _ := by ring
  calc
    _ ≤ Real.sqrt c.hbar * ((1+C)*d^3) := mul_le_mul_of_nonneg_left hBound (Real.sqrt_nonneg _)
    _ ≤ d * d^3 := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hConst (by positivity)
    _ = L n ^ ε := by
      rw [show d * d^3 = d^4 by ring, ← Real.rpow_natCast d, ← Real.rpow_mul (hp n).le]
      congr 1
      dsimp only [δ]
      norm_num

end FittedCentre
end QG.Scalar.Dynamics.Einstein
