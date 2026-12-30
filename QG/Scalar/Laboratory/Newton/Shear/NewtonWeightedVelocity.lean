import QG.Scalar.Laboratory.Newton.Shear.NewtonShellWeight

/-! A uniform first-label norm and clipping error for Hamiltonian velocities. -/

noncomputable section

open Filter MeasureTheory Set Metric

namespace QG.Scalar.Laboratory

open ScalarModel Boson
open QG.Scalar.Geometry.Dirichlet (amplitude_norm_of_order)
open private pointMul pointMul_comp pointMul_bound from QG.Scalar.Fields.Operators.Infrared

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The first label weight on energy amplitudes. -/
def newtonFirstWeight (c : Constants) (k : Space3) : ℝ :=
  labelWeight 1 k * (Real.sqrt (c.hbar * ‖k‖))⁻¹

theorem newtonFirstWeight_nonneg (c : Constants) (k : Space3) : 0 ≤ newtonFirstWeight c k := by
  unfold newtonFirstWeight labelWeight
  positivity

theorem newtonFirstWeight_measurable (c : Constants) : Measurable (newtonFirstWeight c) :=
  (LabelBounds.measurable_labelWeight 1).mul
    ((Real.continuous_sqrt.measurable.comp (measurable_const.mul measurable_norm)).inv)

private def weightScale (c : Constants) : ℝ := 4 * (Real.sqrt c.hbar)⁻¹

private theorem weightScale_nonneg (c : Constants) : 0 ≤ weightScale c := by
  unfold weightScale
  positivity

private theorem first_weight_factor (c : Constants) (k : Space3) :
    newtonFirstWeight c k = (Real.sqrt c.hbar)⁻¹ *
      ((1 + ‖k‖) * (1 + ‖k‖ ^ (-3 / 4 : ℝ)) * ‖k‖ ^ (-1 / 2 : ℝ)) := by
  rw [newtonFirstWeight, labelWeight, pow_one, Real.sqrt_mul c.quantum.le,
    mul_inv_rev, Real.sqrt_eq_rpow ‖k‖, ← Real.rpow_neg (norm_nonneg k)]
  ring

private theorem first_weight_low (c : Constants) (k : Space3) (hk : 0 < ‖k‖) (h₁ : ‖k‖ ≤ 1) :
    newtonFirstWeight c k ≤ weightScale c * ‖k‖ ^ (-5 / 4 : ℝ) := by
  have hIR : 1 ≤ ‖k‖ ^ (-3 / 4 : ℝ) := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge hk h₁ (show (-3 / 4 : ℝ) ≤ 0 by norm_num)
  rw [first_weight_factor]
  calc
    _ ≤ (Real.sqrt c.hbar)⁻¹ * (2 * (2 * ‖k‖ ^ (-3 / 4 : ℝ)) * ‖k‖ ^ (-1 / 2 : ℝ)) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
      exact mul_le_mul (by linarith only [h₁]) (by linarith only [hIR])
        (by positivity) (by norm_num)
    _ = _ := by
      rw [weightScale, show (-5 / 4 : ℝ) = -3 / 4 + -1 / 2 by norm_num, Real.rpow_add hk]
      ring

private theorem first_weight_high (c : Constants) (k : Space3) (h₁ : 1 ≤ ‖k‖) :
    newtonFirstWeight c k ≤ weightScale c * ‖k‖ ^ (1 / 2 : ℝ) := by
  have hk : 0 < ‖k‖ := zero_lt_one.trans_le h₁
  have hIR := Real.rpow_le_one_of_one_le_of_nonpos h₁ (show (-3 / 4 : ℝ) ≤ 0 by norm_num)
  rw [first_weight_factor]
  calc
    _ ≤ (Real.sqrt c.hbar)⁻¹ * ((2 * ‖k‖) * 2 * ‖k‖ ^ (-1 / 2 : ℝ)) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
      exact mul_le_mul (by linarith only [h₁]) (by linarith only [hIR])
        (by positivity) (by positivity)
    _ = _ := by
      rw [weightScale, show (1 / 2 : ℝ) = 1 + -1 / 2 by norm_num, Real.rpow_add hk, Real.rpow_one]
      ring

private theorem first_weight_velocity_power (c : Constants) (k : Space3)
    {p : ℝ} (hp : 0 ≤ p) (hP : p ≤ 21 / 20) :
    newtonFirstWeight c k ^ p * ‖k‖ ≤
      weightScale c ^ p * (bracket k ^ 2 + ‖k‖ ^ (-5 / 16 : ℝ)) := by
  have hScale : 0 ≤ weightScale c ^ p := Real.rpow_nonneg (weightScale_nonneg c) _
  by_cases hk : k = 0
  · simp only [hk, norm_zero, mul_zero]
    exact mul_nonneg hScale (add_nonneg (sq_nonneg _) (Real.rpow_nonneg le_rfl _))
  have hx := norm_pos_iff.mpr hk
  by_cases h₁ : ‖k‖ ≤ 1
  · have h := Real.rpow_le_rpow (newtonFirstWeight_nonneg c k) (first_weight_low c k hx h₁) hp
    rw [Real.mul_rpow (weightScale_nonneg c) (by positivity), ← Real.rpow_mul hx.le] at h
    calc
      _ ≤ weightScale c ^ p * ‖k‖ ^ ((-5 / 4 : ℝ) * p) * ‖k‖ :=
        mul_le_mul_of_nonneg_right h hx.le
      _ = weightScale c ^ p * ‖k‖ ^ ((-5 / 4 : ℝ) * p + 1) := by
        rw [Real.rpow_add hx, Real.rpow_one, mul_assoc]
      _ ≤ weightScale c ^ p * ‖k‖ ^ (-5 / 16 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hx h₁ (by linarith)) hScale
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) hScale
  · have h₁' : 1 ≤ ‖k‖ := le_of_lt (lt_of_not_ge h₁)
    have h := Real.rpow_le_rpow (newtonFirstWeight_nonneg c k) (first_weight_high c k h₁') hp
    rw [Real.mul_rpow (weightScale_nonneg c) (by positivity), ← Real.rpow_mul hx.le] at h
    calc
      _ ≤ weightScale c ^ p * ‖k‖ ^ ((1 / 2 : ℝ) * p) * ‖k‖ :=
        mul_le_mul_of_nonneg_right h hx.le
      _ = weightScale c ^ p * ‖k‖ ^ ((1 / 2 : ℝ) * p + 1) := by
        rw [Real.rpow_add hx, Real.rpow_one, mul_assoc]
      _ ≤ weightScale c ^ p * ‖k‖ ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h₁' (by linarith)) hScale
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hScale
        rw [bracket, Real.sq_sqrt (by positivity)]
        exact (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (by positivity))

private theorem first_weight_clip_le {w K : ℝ} (hw : 0 ≤ w) (hK : 0 < K) :
    w - min K w ≤ K ^ (-1 / 20 : ℝ) * w ^ (21 / 20 : ℝ) := by
  by_cases h : w ≤ K
  · rw [min_eq_right h, sub_self]
    positivity
  have hw₀ : 0 < w := hK.trans (lt_of_not_ge h)
  have hW : 1 ≤ K ^ (-1 / 20 : ℝ) * w ^ (1 / 20 : ℝ) := by
    rw [show (-1 / 20 : ℝ) = -(1 / 20) by norm_num, Real.rpow_neg hK.le, inv_mul_eq_div,
      one_le_div₀ (Real.rpow_pos_of_pos hK _)]
    exact Real.rpow_le_rpow hK.le (le_of_lt (lt_of_not_ge h)) (by norm_num)
  calc
    _ ≤ w := sub_le_self _ (le_min hK.le hw)
    _ ≤ (K ^ (-1 / 20 : ℝ) * w ^ (1 / 20 : ℝ)) * w := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hW hw
    _ = _ := by
      rw [mul_assoc, ← Real.rpow_add_one hw₀.ne']
      norm_num

/-- The same first-label norm bound and clipping threshold work for every
energy gradient with the advertised norm and low ball bounds. -/
theorem newton_weighted_velocity (c : Constants) {B : ℝ} (hB : 0 ≤ B) :
    ∃ M ≥ (0 : ℝ), ∀ ε > (0 : ℝ), ∃ K ≥ (0 : ℝ), ∀ {g : Amp}, X 2 g → xNorm 2 g ≤ B →
      (∀ u ∈ Ioc (0 : ℝ) 1, normAmp ((ball (0 : Space3) u).indicator g) ≤ B * Real.sqrt u) →
      let w := newtonFirstWeight c
      let v := vectorField g
      Amplitude (weightAmp w v) ∧ normAmp (weightAmp w v) ≤ M ∧
        normAmp (weightAmp (fun k => w k - min K (w k)) v) ≤ ε := by
  obtain ⟨C, hC, hShell⟩ := newton_shell_weight
  let A := weightScale c
  let M := A * ((1 + C) * B)
  let F := A ^ (21 / 20 : ℝ) * ((1 + C) * B)
  have hA : 0 ≤ A := weightScale_nonneg c
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  refine ⟨M, by dsimp only [M]; positivity, fun ε hε => ?_⟩
  let K := ((F + ε) / ε) ^ (20 : ℕ)
  have hPos : 0 < F + ε := add_pos_of_nonneg_of_pos hF hε
  have hK : 0 < K := pow_pos (div_pos hPos hε) _
  have hSmall : K ^ (-1 / 20 : ℝ) * F ≤ ε := by
    dsimp only [K]
    rw [← Real.rpow_natCast_mul (div_nonneg hPos.le hε.le),
      show ((20 : ℕ) : ℝ) * (-1 / 20) = -1 by norm_num, Real.rpow_neg_one, inv_div]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hε.le) (by positivity)).trans_eq
      (div_mul_cancel₀ _ hPos.ne')
  refine ⟨K, hK.le, ?_⟩
  intro g hg hgB hBall
  dsimp only
  let R (k : Space3) : ℝ := bracket k ^ 2 + ‖k‖ ^ (-5 / 16 : ℝ)
  obtain ⟨hLow, hLowNorm⟩ := hShell hB hg hgB hBall
  have hMajor : pointMul (fun k => (R k : ℂ)) g =
      xWeight 2 g + weightAmp (fun k => ‖k‖ ^ (-5 / 16 : ℝ)) g := by
    funext k i
    simp only [pointMul, R, Complex.ofReal_add, Pi.smul_apply, smul_eq_mul,
      xWeight, weightedAmp, Pi.add_apply, Complex.real_smul, weightAmp, add_mul]
  have hMajorA : Amplitude (pointMul (fun k => (R k : ℂ)) g) := by
    rw [hMajor]
    exact amplitude_add hg hLow
  have hMajorN : normAmp (pointMul (fun k => (R k : ℂ)) g) ≤ (1 + C) * B := by
    rw [hMajor, ← ampLp_norm (amplitude_add hg hLow), ampLp_add hg hLow]
    refine (norm_add_le _ _).trans ?_
    rw [ampLp_norm hg, ampLp_norm hLow, add_mul, one_mul]
    exact add_le_add hgB hLowNorm
  have hVel {q : Space3 → ℝ} (hMeas : Measurable q) (hNonneg : ∀ k, 0 ≤ q k)
      {L : ℝ} (hL : 0 ≤ L) (hPoint : ∀ k, q k * ‖k‖ ≤ L * R k) :
      Amplitude (weightAmp q (vectorField g)) ∧ normAmp (weightAmp q (vectorField g)) ≤ L * ((1 + C) * B) := by
    have hEq : weightAmp q (vectorField g) =
        pointMul (fun k => (q k : ℂ) * (-Complex.I * (‖k‖ : ℂ))) g :=
      pointMul_comp _ _ _
    rw [hEq]
    have hm : Measurable (fun k => (q k : ℂ) * (-Complex.I * (‖k‖ : ℂ))) := by
      fun_prop
    obtain ⟨hAmp, hNorm⟩ := pointMul_bound (amplitude_norm_of_order hg).1 hm hMajorA (K := L)
      (fun k => by
        have hR : 0 ≤ R k := by unfold R; positivity
        simpa only [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (hNonneg k), Real.norm_of_nonneg (norm_nonneg k), Real.norm_of_nonneg hR]
          using hPoint k)
    exact ⟨hAmp, hNorm.trans (mul_le_mul_of_nonneg_left hMajorN hL)⟩
  obtain ⟨hAmp, hNorm⟩ := hVel (newtonFirstWeight_measurable c) (newtonFirstWeight_nonneg c) hA
    (fun k => by simpa only [Real.rpow_one] using
      first_weight_velocity_power c k (p := 1) (by norm_num) (by norm_num))
  refine ⟨hAmp, hNorm, ?_⟩
  let w := newtonFirstWeight c
  let q (k : Space3) := w k - min K (w k)
  have hMeas : Measurable q := (newtonFirstWeight_measurable c).sub
    (measurable_const.min (newtonFirstWeight_measurable c))
  have hNonneg (k : Space3) : 0 ≤ q k := sub_nonneg.mpr (min_le_right _ _)
  have hPoint (k : Space3) : q k * ‖k‖ ≤ (K ^ (-1 / 20 : ℝ) * A ^ (21 / 20 : ℝ)) * R k := by
    calc
      _ ≤ (K ^ (-1 / 20 : ℝ) * w k ^ (21 / 20 : ℝ)) * ‖k‖ :=
        mul_le_mul_of_nonneg_right (first_weight_clip_le (newtonFirstWeight_nonneg c k) hK) (norm_nonneg _)
      _ = K ^ (-1 / 20 : ℝ) * (w k ^ (21 / 20 : ℝ) * ‖k‖) := by ring
      _ ≤ K ^ (-1 / 20 : ℝ) * (A ^ (21 / 20 : ℝ) * R k) :=
        mul_le_mul_of_nonneg_left (first_weight_velocity_power c k (by norm_num) le_rfl) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ (K ^ (-1 / 20 : ℝ) * A ^ (21 / 20 : ℝ)) * ((1 + C) * B) :=
      (hVel hMeas hNonneg (by positivity) hPoint).2
    _ = K ^ (-1 / 20 : ℝ) * F := by
      dsimp only [F]
      rw [mul_assoc]
    _ ≤ ε := hSmall

end QG.Scalar.Laboratory
