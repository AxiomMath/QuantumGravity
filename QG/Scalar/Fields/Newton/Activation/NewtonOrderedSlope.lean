import QG.Scalar.Fields.Newton.Activation.NewtonMassSlope
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedMeasurements
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Uniform slopes for the measured symbols of an ordered lower-edge copy. -/

noncomputable section

namespace QG.Scalar.Fields

open Scattering
open private trialOrderedMeasuredAngle from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedMeasurements
open private softLambda from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialMultiplier

set_option autoImplicit false

private theorem ordered_coordinate_bounds (q : ℝ × ℝ × ℝ) :
    |q.1| ≤ ‖q‖ ∧ |q.2.1| ≤ ‖q‖ ∧ |q.2.2| ≤ ‖q‖ := by
  rw [Prod.norm_def, Prod.norm_def]
  simp only [Real.norm_eq_abs]
  exact ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩

private theorem ordered_square_bound {s t R : ℝ} (hs : |s| ≤ R) (ht : |t| ≤ R) :
    |s ^ 2 - t ^ 2| ≤ 2 * R * |s - t| := by
  rw [sq_sub_sq, abs_mul]
  exact mul_le_mul_of_nonneg_right
    ((abs_add_le _ _).trans (by linarith only [hs, ht])) (abs_nonneg _)

private theorem ordered_product_bound (s s' t t' : ℝ) :
    |s * t - s' * t'| ≤ |s| * |t - t'| + |s - s'| * |t'| := by
  rw [show s * t - s' * t' = s * (t - t') + (s - s') * t' by ring]
  simpa only [abs_mul] using abs_add_le (s * (t - t')) ((s - s') * t')

private theorem ordered_sqrt_bound (s t b : ℝ) :
    |Real.sqrt (s ^ 2 + b ^ 2) - Real.sqrt (t ^ 2 + b ^ 2)| ≤ |s - t| := by
  let c (x : ℝ) : ℂ := (x : ℂ) + (b : ℂ) * Complex.I
  have hNorm (x : ℝ) : ‖c x‖ = Real.sqrt (x ^ 2 + b ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp [c, pow_two]
  have hDiff : c s - c t = ((s - t : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub]
    dsimp only [c]
    ring
  simpa only [hNorm, hDiff, Complex.norm_real, Real.norm_eq_abs] using abs_norm_sub_norm_le (c s) (c t)

/-- One constant controls all five measured symbols when the input lies in
the energy-momentum cone and the reference has norm at most sixteen scales. -/
theorem newton_ordered_slope {a : ℝ} (ha : 0 < a) :
    ∃ K ≥ (0 : ℝ), ∀ h : ℝ, 1 ≤ h → ∀ z p : ℝ × ℝ × ℝ,
      0 ≤ z.2.1 → z.2.1 ≤ z.1 → ‖p‖ ≤ 16 * a →
      ∀ g ∈ [trialOrderedSineSymbol a, trialOrderedCosineSymbol a, trialOrderedDefectSymbol a h,
        trialOrderedSubtractionSymbol a, trialOrderedLengthSymbol a h],
        |g z - g p| ≤ K * h * ‖z - p‖ := by
  obtain ⟨T, hT, hSlope⟩ := newton_transition_slope
  let R := 16 * a + 1
  let C := 1 + (T / (4 * a)) * R
  let Q := 4 * R / a ^ 2
  let J := (Real.pi / 2) * (T * 16 * Q)
  let S := T * (8 / a)
  let W := R ^ 2 * (2 * C) + (2 * R * C) * (2 * R + a)
  let F := (8 * a) ^ 2 * (17 * a) + R ^ 2 * (2 * R + a)
  let K := 2 + J + T * Q + S + W + F
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hKBounds : 2 ≤ K ∧ J ≤ K ∧ T * Q ≤ K ∧ S ≤ K ∧ W ≤ K ∧ F ≤ K := by
    have hTQ := mul_nonneg hT hQ
    dsimp only [K]
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨hKTwo, hKAngle, hKDefect, hKSubtraction, hKLength, hKFar⟩ := hKBounds
  refine ⟨K, hK, ?_⟩
  intro h hh z p hzNonneg hzCone hp g hg
  have hhNonneg : 0 ≤ h := zero_le_one.trans hh
  let Δ := ‖z - p‖
  have hΔ : 0 ≤ Δ := norm_nonneg _
  have hDiff := ordered_coordinate_bounds (z - p)
  change |z.1 - p.1| ≤ Δ ∧ |z.2.1 - p.2.1| ≤ Δ ∧ |z.2.2 - p.2.2| ≤ Δ at hDiff
  have hpCoord := ordered_coordinate_bounds p
  have hpFirst : |p.1| ≤ R := (hpCoord.1.trans hp).trans (le_add_of_nonneg_right zero_le_one)
  have hpSecond : |p.2.1| ≤ R := (hpCoord.2.1.trans hp).trans (le_add_of_nonneg_right zero_le_one)
  have hScale {c : ℝ} (hc : c ≤ K) : c * Δ ≤ K * h * Δ :=
    mul_le_mul_of_nonneg_right (hc.trans (le_mul_of_one_le_right hK hh)) hΔ
  have hRamp (c s t : ℝ) (hc : 0 ≤ c) :
      |Real.smoothTransition (c * s - 1) - Real.smoothTransition (c * t - 1)| ≤ T * c * |s - t| := by
    have hBound := hSlope (c * s - 1) (c * t - 1)
    rw [show c * s - 1 - (c * t - 1) = c * (s - t) by ring,
      abs_mul, abs_of_nonneg hc, ← mul_assoc] at hBound
    exact hBound
  let b (s : ℝ) := 1 - Real.smoothTransition (s / (4 * a) - 1)
  have hb (s : ℝ) : |b s| ≤ 1 := by
    unfold b
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _))]
    exact sub_le_self _ (Real.smoothTransition.nonneg _)
  have hbDiff : |b z.1 - b p.1| ≤ T / (4 * a) * Δ := calc
    _ = |Real.smoothTransition (z.1 / (4 * a) - 1) -
        Real.smoothTransition (p.1 / (4 * a) - 1)| := by
      rw [show b z.1 - b p.1 =
        -(Real.smoothTransition (z.1 / (4 * a) - 1) -
          Real.smoothTransition (p.1 / (4 * a) - 1)) by dsimp only [b]; ring, abs_neg]
    _ ≤ T * |z.1 / (4 * a) - 1 - (p.1 / (4 * a) - 1)| := hSlope _ _
    _ = (T / (4 * a)) * |z.1 - p.1| := by
      rw [show z.1 / (4 * a) - 1 - (p.1 / (4 * a) - 1) = (z.1 - p.1) / (4 * a) by ring,
        abs_div, abs_of_pos (by positivity : 0 < 4 * a)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hDiff.1 (by positivity)
  have hCutDiff {s t : ℝ} (hst : |s - t| ≤ Δ) (ht : |t| ≤ R) :
      |b z.1 * s - b p.1 * t| ≤ C * Δ := calc
    _ ≤ |b z.1| * |s - t| + |b z.1 - b p.1| * |t| := ordered_product_bound _ _ _ _
    _ ≤ 1 * Δ + (T / (4 * a) * Δ) * R := add_le_add
      (mul_le_mul (hb _) hst (abs_nonneg _) zero_le_one)
      (mul_le_mul hbDiff ht (abs_nonneg _) (by positivity))
    _ = _ := by dsimp only [C]; ring
  let d := a / h ^ 2
  let V (q : ℝ × ℝ × ℝ) := b q.1 * q.1
  let P (q : ℝ × ℝ × ℝ) := b q.1 * q.2.1
  let U (q : ℝ × ℝ × ℝ) := Real.sqrt (P q ^ 2 + d ^ 2)
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have hdA : d ≤ a := div_le_self ha.le (one_le_pow₀ hh)
  have hCutBound (s t : ℝ) : |b s * t| ≤ |t| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hb _)
  have hRoot {q : ℝ × ℝ × ℝ} (hq : |q.2.1| ≤ R) : U q ≤ R + a := by
    have hP : |P q| ≤ R := (hCutBound _ _).trans hq
    change Real.sqrt (P q ^ 2 + d ^ 2) ≤ R + a
    refine (show Real.sqrt (P q ^ 2 + d ^ 2) ≤ |P q| + d from ?_).trans (add_le_add hP hdA)
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith only [sq_abs (P q), mul_nonneg (abs_nonneg (P q)) hd]⟩
  have hGapBound {q : ℝ × ℝ × ℝ} (hq₁ : |q.1| ≤ R) (hq₂ : |q.2.1| ≤ R) :
      |V q - U q| ≤ 2 * R + a := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    linarith only [(hCutBound q.1 q.1).trans hq₁, hRoot hq₂]
  have hLengthSymbol (q : ℝ × ℝ × ℝ) :
      trialOrderedLengthSymbol a h q = V q ^ 2 * (V q - U q) := rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  by_cases hNear : Δ ≤ 1
  · have hzFirst : |z.1| ≤ R := calc
      _ = |z.1 - p.1 + p.1| := by rw [sub_add_cancel]
      _ ≤ |z.1 - p.1| + |p.1| := abs_add_le _ _
      _ ≤ _ := by dsimp only [R]; linarith only [hDiff.1, hpCoord.1.trans hp, hNear]
    have hzSecond : |z.2.1| ≤ R := calc
      _ = |z.2.1 - p.2.1 + p.2.1| := by rw [sub_add_cancel]
      _ ≤ |z.2.1 - p.2.1| + |p.2.1| := abs_add_le _ _
      _ ≤ _ := by dsimp only [R]; linarith only [hDiff.2.1, hpCoord.2.1.trans hp, hNear]
    let q (x : ℝ × ℝ × ℝ) := (x.1 ^ 2 - x.2.1 ^ 2) / a ^ 2
    have hCone : |q z - q p| ≤ Q * Δ := by
      dsimp only [q, Q]
      rw [show (z.1 ^ 2 - z.2.1 ^ 2) / a ^ 2 - (p.1 ^ 2 - p.2.1 ^ 2) / a ^ 2 =
        ((z.1 ^ 2 - p.1 ^ 2) - (z.2.1 ^ 2 - p.2.1 ^ 2)) / a ^ 2 by ring,
        abs_div, abs_of_pos (sq_pos_of_pos ha)]
      calc
        _ ≤ (|z.1 ^ 2 - p.1 ^ 2| + |z.2.1 ^ 2 - p.2.1 ^ 2|) / a ^ 2 :=
          div_le_div_of_nonneg_right (abs_sub _ _) (sq_nonneg _)
        _ ≤ (2 * R * Δ + 2 * R * Δ) / a ^ 2 := div_le_div_of_nonneg_right
          (add_le_add
            ((ordered_square_bound hzFirst hpFirst).trans (mul_le_mul_of_nonneg_left hDiff.1 (by positivity)))
            ((ordered_square_bound hzSecond hpSecond).trans
              (mul_le_mul_of_nonneg_left hDiff.2.1 (by positivity)))) (sq_nonneg _)
        _ = _ := by ring
    have hAngle : |trialOrderedMeasuredAngle a z - trialOrderedMeasuredAngle a p| ≤ J * Δ := by
      change |(Real.pi / 2) * Real.smoothTransition (16 * q z - 1) -
        (Real.pi / 2) * Real.smoothTransition (16 * q p - 1)| ≤ _
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.pi / 2)]
      calc
        _ ≤ (Real.pi / 2) * (T * 16 * (Q * Δ)) := mul_le_mul_of_nonneg_left
          ((hRamp 16 _ _ (by norm_num)).trans (mul_le_mul_of_nonneg_left hCone (by positivity)))
          (by positivity)
        _ = _ := by dsimp only [J]; ring
    have hVDiff : |V z - V p| ≤ C * Δ := hCutDiff hDiff.1 hpFirst
    have hUDiff : |U z - U p| ≤ C * Δ :=
      (ordered_sqrt_bound (P z) (P p) d).trans (hCutDiff hDiff.2.1 hpSecond)
    have hLength : |trialOrderedLengthSymbol a h z - trialOrderedLengthSymbol a h p| ≤ W * Δ := by
      rw [hLengthSymbol, hLengthSymbol]
      have hVz : |V z| ≤ R := (hCutBound _ _).trans hzFirst
      have hVp : |V p| ≤ R := (hCutBound _ _).trans hpFirst
      have hBoth : |(V z - U z) - (V p - U p)| ≤ 2 * (C * Δ) := by
        rw [show (V z - U z) - (V p - U p) = (V z - V p) - (U z - U p) by ring, two_mul]
        exact (abs_sub _ _).trans (add_le_add hVDiff hUDiff)
      refine (ordered_product_bound _ _ _ _).trans ?_
      rw [abs_pow]
      calc
        _ ≤ R ^ 2 * (2 * (C * Δ)) + (2 * R * (C * Δ)) * (2 * R + a) :=
          add_le_add (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hVz 2) hBoth
            (abs_nonneg _) (sq_nonneg _))
            (mul_le_mul ((ordered_square_bound hVz hVp).trans
              (mul_le_mul_of_nonneg_left hVDiff (by positivity))) (hGapBound hpFirst hpSecond)
              (abs_nonneg _) (by positivity))
        _ = _ := by dsimp only [W]; ring
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact (Real.abs_sin_sub_sin_le _ _).trans (hAngle.trans (hScale hKAngle))
    · exact (Real.abs_cos_sub_cos_le _ _).trans (hAngle.trans (hScale hKAngle))
    · change |Real.smoothTransition (h * q z - 1) - Real.smoothTransition (h * q p - 1)| ≤ _
      calc
        _ ≤ T * h * (Q * Δ) :=
          (hRamp h _ _ hhNonneg).trans (mul_le_mul_of_nonneg_left hCone (by positivity))
        _ = (T * Q) * h * Δ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKDefect hhNonneg) hΔ
    · change |Real.smoothTransition (8 * z.2.2 / a - 1) -
        Real.smoothTransition (8 * p.2.2 / a - 1)| ≤ _
      rw [show 8 * z.2.2 / a = (8 / a) * z.2.2 by ring,
        show 8 * p.2.2 / a = (8 / a) * p.2.2 by ring]
      exact (hRamp (8 / a) _ _ (by positivity)).trans
        ((mul_le_mul_of_nonneg_left hDiff.2.2 hS).trans (hScale hKSubtraction))
    · exact hLength.trans (hScale hKLength)
  · have hFar : 1 ≤ Δ := (lt_of_not_ge hNear).le
    have hBudget {c : ℝ} (hc : 0 ≤ c) (hcK : c ≤ K) : c ≤ K * h * Δ :=
      (le_mul_of_one_le_right hc hFar).trans (hScale hcK)
    have hBounded (f : ℝ × ℝ × ℝ → ℝ) (hf : ∀ q, |f q| ≤ 1) :
        |f z - f p| ≤ K * h * Δ :=
      calc
        |f z - f p| ≤ |f z| + |f p| := abs_sub _ _
        _ ≤ (1 : ℝ) + 1 := add_le_add (hf z) (hf p)
        _ = 2 := by norm_num
        _ ≤ K * h * Δ := hBudget (by norm_num) hKTwo
    have hTransition (s : ℝ) : |Real.smoothTransition s| ≤ 1 := by
      rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact hBounded _ (fun _ => Real.abs_sin_le_one _)
    · exact hBounded _ (fun _ => Real.abs_cos_le_one _)
    · exact hBounded _ (fun _ => hTransition _)
    · exact hBounded _ (fun _ => hTransition _)
    · have hzBound : |trialOrderedLengthSymbol a h z| ≤ (8 * a) ^ 2 * (17 * a) :=
        (trialOrderedLengthSymbol_bound ha hzNonneg hzCone).trans
          (mul_le_mul_of_nonneg_left (by linarith only [hdA]) (sq_nonneg _))
      have hpBound : |trialOrderedLengthSymbol a h p| ≤ R ^ 2 * (2 * R + a) := by
        rw [hLengthSymbol, abs_mul, abs_pow]
        exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ((hCutBound _ _).trans hpFirst) 2)
          (hGapBound hpFirst hpSecond) (abs_nonneg _) (sq_nonneg _)
      exact (abs_sub _ _).trans ((add_le_add hzBound hpBound).trans (hBudget hF hKFar))

end QG.Scalar.Fields
