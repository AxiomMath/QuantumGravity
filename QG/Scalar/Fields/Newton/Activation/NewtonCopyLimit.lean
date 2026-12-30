import QG.Scalar.Fields.Newton.Activation.NewtonEnergyCopy
import QG.Scalar.Scattering.UpperClock.Calibration.ControlledGramStage

/-! Uniform convergence of the two scalar ordered copies to the Taylor mass. -/

noncomputable section

open Filter Set
open scoped Topology Polynomial

namespace QG.Scalar.Fields

open ScalarModel Scattering Canonical.CellRegion
open private trialOrderedHeight trialOrderedBiasCorrection trialOrderedDamping trialOrderedGuard
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick
open private trialOrderedMeasuredAngle from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedMeasurements
open private trialOrderedAbsDefect trialOrderedAbsSubtraction
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedSoft

set_option autoImplicit false
set_option maxRecDepth 4096

private theorem abs_difference_le (x y : ℝ) : |x - y| ≤ |x| + |y| := by
  simpa only [sub_eq_add_neg, abs_neg] using abs_add_le x (-y)

private theorem copy_error_bound {bias damping guard m gate s u v x : ℝ}
    (hgate : gate ∈ Icc (0 : ℝ) 1) (hs : |s| ≤ 1) :
    |newtonCopyValue bias damping guard m gate s u v - x| ≤
      |m - x| + (|bias| + |damping|) * |m| + |guard| * |u| + |v| := by
  have hg₀ : |gate| ≤ 1 := by
    rw [abs_of_nonneg hgate.1]
    exact hgate.2
  have hg₁ : |1 - gate| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hgate.2)]
    exact sub_le_self _ hgate.1
  have hg := (pow_le_pow_left₀ (abs_nonneg _) hg₀ 2).trans_eq (one_pow 2)
  have hg' := (pow_le_pow_left₀ (abs_nonneg _) hg₁ 2).trans_eq (one_pow 2)
  have hs' := (pow_le_pow_left₀ (abs_nonneg _) hs 2).trans_eq (one_pow 2)
  have hcut : |damping * ((1 - gate) ^ 2 * m)| ≤ |damping| * |m| := by
    rw [abs_mul, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) hg') (abs_nonneg _)
  have hsecond : |gate ^ 2 * (bias * m - guard * u - s ^ 2 * v)| ≤
      |bias| * |m| + |guard| * |u| + |v| := calc
    _ ≤ |bias * m - guard * u - s ^ 2 * v| := by
      rw [abs_mul, abs_pow]
      exact mul_le_of_le_one_left (abs_nonneg _) hg
    _ ≤ (|bias * m| + |guard * u|) + |s ^ 2 * v| :=
      (abs_difference_le _ _).trans (add_le_add (abs_difference_le _ _) le_rfl)
    _ ≤ _ := by
      rw [abs_mul, abs_mul, abs_mul, abs_pow]
      exact add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) hs')
  have heq : newtonCopyValue bias damping guard m gate s u v - x =
      ((m - x) - damping * ((1 - gate) ^ 2 * m)) + gate ^ 2 * (bias * m - guard * u - s ^ 2 * v) := by
    unfold newtonCopyValue
    ring
  rw [heq]
  exact ((abs_add_le _ _).trans (add_le_add
    ((abs_difference_le _ _).trans (add_le_add le_rfl hcut)) hsecond)).trans_eq
    (by ring)

set_option maxHeartbeats 800000 in
/-- For each tolerance the stage, reserve and raw-value error thresholds
work for all controlled polynomials and both copies on the bounded data. -/
theorem newton_copy_limit {c : Constants} {a b₀ C₀ : ℝ}
    (ha : 0 < a) (hb₀ : 0 < b₀) (hC₀ : 0 < C₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ J : ℕ, ∃ B > (0 : ℝ), ∃ η > (0 : ℝ),
      ∀ (j : ℕ), J ≤ j → ∀ (b : ℝ), B ≤ b →
        ∀ {x : Realized c} {F : Profiles} {εstage : ℝ}
          {hj : 3 ≤ j} {hb : 0 < b} {hbj : b ≤ (j : ℝ)^18}
          {L : ℝ} {hL : 0 < L} {ps : List TrialRealTaylorTerm}
          (W : TrialOrderedGramStageData x F ha C₀ b₀ εstage hj hb hbj hL ps), W.controls →
          ∀ (z w : ℝ × ℝ × ℝ) (δ : ℝ), δ ≤ η → ‖z‖ ≤ 16*a → |w.1| ≤ b₀*a^3/2 →
            |w.2.1| ≤ (4*c.mass*a)^3 + δ → |w.2.2| ≤ b⁻¹*(4*c.mass*a)^3 + δ →
            |newtonBiasedCopyValue c a j b W.saturation W.slack z w - w.1| ≤ ε := by
  let S := b₀ * a^3
  let K := (4 * c.mass * a)^3
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  let E (j : ℕ) := Real.exp (-8*(j : ℝ)^4) * S + 3 * Real.exp (-(j : ℝ)) * (2*S) +
    (|trialOrderedBiasCorrection j| + |trialOrderedDamping j|) * (2*S) + |trialOrderedGuard a j| * (K+1)
  have hCast : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hExp : Tendsto (fun j : ℕ => Real.exp (-(j : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hCast)
  have hSat : Tendsto (fun j : ℕ => Real.exp (-8*(j : ℝ)^4)) atTop (𝓝 0) := by
    have hPow := ((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp hCast).const_mul_atTop
      (by norm_num : 0 < (8 : ℝ))
    simpa only [Function.comp_def, neg_mul] using
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hPow)
  have hBias : Tendsto trialOrderedBiasCorrection atTop (𝓝 0) := by
    change Tendsto (fun j : ℕ => 3 * Real.exp (-(j : ℝ)) / (1 - 3 * Real.exp (-(j : ℝ)))) atTop (𝓝 0)
    have h := hExp.const_mul 3
    simpa only [Pi.div_def, mul_zero, sub_zero, zero_div] using
      h.div ((tendsto_const_nhds (x := (1 : ℝ))).sub h) (by norm_num : (1 : ℝ) - 3 * 0 ≠ 0)
  have hDamp : Tendsto trialOrderedDamping atTop (𝓝 0) := by
    have hBand : Tendsto bandScale atTop atTop :=
      Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop (by norm_num : 0 < (3/4 : ℝ))).comp hCast)
    exact tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by decide : 500 ≠ 0)).comp hBand)
  have hGuard : Tendsto (trialOrderedGuard a) atTop (𝓝 0) := by
    change Tendsto (fun j : ℕ => Real.sqrt a * Real.exp (-(j : ℝ)/2)) atTop (𝓝 0)
    have hHalf := (tendsto_div_const_atTop_of_pos (by norm_num : 0 < (2 : ℝ))).mpr hCast
    have h : Tendsto (fun j : ℕ => Real.exp (-(j : ℝ)/2)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, neg_div] using
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hHalf)
    simpa only [mul_zero] using h.const_mul (Real.sqrt a)
  have hE : Tendsto E atTop (𝓝 0) := by
    simpa only [E, mul_zero, abs_zero, zero_add, zero_mul] using
      (((hSat.mul_const S).add ((hExp.const_mul 3).mul_const (2*S))).add
        ((hBias.abs.add hDamp.abs).mul_const (2*S))).add (hGuard.abs.mul_const (K+1))
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (hE.eventually (eventually_lt_nhds (half_pos hε)))
  let B := max 1 (4*K/ε)
  let η := min 1 (ε/4)
  refine ⟨J, B, zero_lt_one.trans_le (le_max_left _ _), η, lt_min zero_lt_one (by positivity), ?_⟩
  intro j hjJ b hbB x F εstage hj hb hbj L hL ps W hW z w δ hδ hz hw hw₀ hwν
  let m := (1 - 3 * Real.exp (-(j : ℝ))) * W.saturation.eval w.1
  let gate := newtonGateValue a (trialOrderedHeight b) W.slack z (c.mass⁻¹ ^ 3 * m)
  have hwI : w.1 ∈ Icc (-S) S := abs_le.mp (hw.trans (by change S/2 ≤ S; linarith))
  obtain ⟨_, hMargin, hSlack, C, hC, hpBound, _⟩ := hW
  have hp : |W.saturation.eval w.1| ≤ 2*S :=
    hpBound _ (Icc_subset_Icc (neg_le_neg hC) hC hwI)
  have hpApprox : |W.saturation.eval w.1 - w.1| ≤ Real.exp (-8*(j : ℝ)^4) * S := by
    have h := W.saturation_jets 0 (Nat.zero_le j) w.1 hwI
    simpa only [S, iteratedDeriv_zero, id_eq, mul_assoc] using h
  have hjThree : 3 ≤ (j : ℝ) := by exact_mod_cast hj
  have hExpSmall : Real.exp (-(j : ℝ)) ≤ 4⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by norm_num) (by linarith only [Real.add_one_le_exp (j : ℝ), hjThree])
  have hmBound : |m| ≤ 2*S := by
    have hCoef : |1 - 3 * Real.exp (-(j : ℝ))| ≤ 1 := by
      rw [abs_of_nonneg (by linarith only [hExpSmall])]
      linarith only [Real.exp_pos (-(j : ℝ))]
    dsimp only [m]
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hCoef).trans hp
  have hmError : |m - w.1| ≤ Real.exp (-8*(j : ℝ)^4) * S + 3 * Real.exp (-(j : ℝ)) * (2*S) := by
    have he : m - w.1 = (W.saturation.eval w.1 - w.1) - 3 * Real.exp (-(j : ℝ)) * W.saturation.eval w.1 := by
      dsimp only [m]
      ring
    rw [he]
    refine (abs_difference_le _ _).trans (add_le_add hpApprox ?_)
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 * Real.exp (-(j : ℝ)))]
    exact mul_le_mul_of_nonneg_left hp (by positivity)
  have hh : 1 ≤ trialOrderedHeight b := (by norm_num : (1 : ℝ) ≤ 4).trans (le_max_left _ _)
  have hNorm : 0 ≤ c.mass⁻¹ ^ 3 := pow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) _
  have hCentre : |c.mass⁻¹ ^ 3 * m + trialOrderedLengthSymbol a (trialOrderedHeight b) z| ≤ C₀ := by
    refine (abs_add_le _ _).trans ((add_le_add ?_ (newton_length_bound ha hh hz).2).trans (hMargin hC₀))
    rw [abs_mul, abs_of_nonneg hNorm]
    exact mul_le_mul_of_nonneg_left hmBound hNorm
  have hGate : gate ∈ Icc (0 : ℝ) 1 :=
    newton_slack_scalar (Real.sin_sq_add_cos_sq (trialOrderedMeasuredAngle a z))
      (trialOrderedAbsDefect (trialOrderedHeight b) a z) (hSlack _ (abs_le.mp hCentre))
  have hUnit := mul_le_mul_of_nonneg_left (hw₀.trans (add_le_add (le_refl K) (hδ.trans (min_le_left _ _))))
    (abs_nonneg (trialOrderedGuard a j))
  have hReserve : K/b ≤ ε/4 := by
    have hbLarge : 4*K/ε ≤ b := (le_max_right _ _).trans hbB
    apply (div_le_iff₀ hb).mpr
    have h := (div_le_iff₀ hε).mp hbLarge
    linarith only [h]
  change |newtonCopyValue (trialOrderedBiasCorrection j) (trialOrderedDamping j) (trialOrderedGuard a j)
    m gate (trialOrderedSubtractionSymbol a z) w.2.1 w.2.2 - w.1| ≤ ε
  calc
    _ ≤ |m - w.1| + (|trialOrderedBiasCorrection j| + |trialOrderedDamping j|) * |m| +
        |trialOrderedGuard a j| * |w.2.1| + |w.2.2| :=
      copy_error_bound hGate (trialOrderedAbsSubtraction a z)
    _ ≤ E j + K/b + δ := by
      have hCoeff := mul_le_mul_of_nonneg_left hmBound (add_nonneg
        (abs_nonneg (trialOrderedBiasCorrection j)) (abs_nonneg (trialOrderedDamping j)))
      have hν : |w.2.2| ≤ K/b + δ := by simpa only [div_eq_mul_inv, mul_comm _ b⁻¹] using hwν
      dsimp only [E]
      linarith only [hmError, hCoeff, hUnit, hν]
    _ ≤ ε := by linarith only [hJ j hjJ, hReserve, hδ.trans (min_le_right _ _)]

end QG.Scalar.Fields
