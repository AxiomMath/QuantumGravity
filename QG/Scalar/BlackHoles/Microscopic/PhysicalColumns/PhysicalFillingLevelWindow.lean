import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalFillingLevelGram

/-! Uniform calibrated filling bins at the original stationary spacing. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical
open scoped Topology

namespace QG.Scalar.Microscopic.PhysicalFillingLevelWindow

open QG.Canonical.BH.IdleLaw (Live)
open BodyPlacement (nearestScale)
open PhysicalFillingGeometry (scale)
open QG.Scalar.Binding.PressureFillingPriceChart (priceTarget priceTarget_charge price_kappa_pos)
open private nearestScale_div_tendsto from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateEquatorNativeLower
open private levelCut from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalFillingOpening

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F} {b : Radius} (p : Body.Calibration b)

private theorem tendsto_radius : Tendsto r atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by norm_num)

private theorem eventually_charge_error {C τ : ℝ} (hC : 0 < C)
    (hτ : τ ≤ 1 / 2048) :
    ∃ D > (0 : ℝ), ∀ᶠ m : ℝ in atTop, ∀ E ≥ 0,
      |E - priceTarget p true m| ≤ C * m ^ (-1 + 2 * τ) →
      |Body.charge p true (nearestScale m * E) - m| ≤ D * m ^ (-3 / 2 : ℝ) := by
  let K := (Body.kappa p true) ^ (-8 / 3 : ℝ)
  have hK : 0 < K := Real.rpow_pos_of_pos (price_kappa_pos p true) _
  refine ⟨2 * C / K, by positivity, ?_⟩
  filter_upwards [nearestScale_div_tendsto.eventually_const_lt (show (1 / 2 : ℝ) < 1 by norm_num),
    nearestScale_div_tendsto.eventually_lt_const (show (1 : ℝ) < 2 by norm_num),
    eventually_ge_atTop (1 : ℝ)] with m hLo hHi hm E hE hErr
  have hm₀ : 0 < m := zero_lt_one.trans_le hm
  have ha : 0 < nearestScale m := by
    have h := (lt_div_iff₀ hm₀).mp hLo
    linarith
  have ha₂ : nearestScale m ≤ 2 * m := ((div_lt_iff₀ hm₀).mp hHi).le
  let E₀ := priceTarget p true m
  have hE₀ : 0 < E₀ :=
    QG.Scalar.Binding.PressureFillingPriceChart.priceTarget_pos p true hm₀ ha
  have hLower : K * m ^ (5 / 3 : ℝ) / 2 ≤ E₀ := by
    have he : (m / Body.kappa p true) ^ (8 / 3 : ℝ) = K * m ^ (5 / 3 : ℝ) * m := by
      rw [Real.div_rpow hm₀.le (price_kappa_pos p true).le]
      unfold K
      rw [show (-8 / 3 : ℝ) = -(8 / 3) by ring,
        Real.rpow_neg (price_kappa_pos p true).le, div_eq_mul_inv]
      have hp : m ^ (5 / 3 : ℝ) * m = m ^ (8 / 3 : ℝ) := by
        simpa only [Real.rpow_one, show (5 / 3 : ℝ) + 1 = 8 / 3 by ring] using
          (Real.rpow_add hm₀ (5 / 3 : ℝ) 1).symm
      rw [mul_assoc, hp, mul_comm]
    change _ ≤ (m / Body.kappa p true) ^ (8 / 3 : ℝ) / nearestScale m
    rw [he]
    apply (le_div_iff₀ ha).mpr
    calc
      _ ≤ K * m ^ (5 / 3 : ℝ) / 2 * (2 * m) :=
        mul_le_mul_of_nonneg_left ha₂ (by positivity)
      _ = _ := by ring
  have hFinal : m * (C * m ^ (-1 + 2 * τ)) / (K * m ^ (5 / 3 : ℝ) / 2) =
      (2 * C / K) * m ^ (-5 / 3 + 2 * τ : ℝ) := by
    calc
      _ = (2 * C / K) * (m ^ (1 : ℝ) * m ^ (-1 + 2 * τ) / m ^ (5 / 3 : ℝ)) := by
        rw [Real.rpow_one]
        ring
      _ = _ := by
        rw [← Real.rpow_add hm₀, ← Real.rpow_sub hm₀]
        congr 2
        ring
  calc
    _ ≤ m * |E - E₀| / E₀ :=
      PhysicalFillingLevelGram.charge_error p ha hE hE₀ hm₀ (priceTarget_charge p true hm₀ ha)
    _ ≤ m * (C * m ^ (-1 + 2 * τ)) / E₀ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hErr hm₀.le) hE₀.le
    _ ≤ m * (C * m ^ (-1 + 2 * τ)) / (K * m ^ (5 / 3 : ℝ) / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hLower
    _ = (2 * C / K) * m ^ (-5 / 3 + 2 * τ : ℝ) := hFinal
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hm (by linarith [hτ])) (by positivity)

theorem eventually_spacing_of_massRange :
    ∀ᶠ j in atTop, ∀ l : IdleLaw.Setting, l.1 = j →
      l.2.1 ∈ QG.Canonical.Aperture.massRange j →
      (2 * Real.pi / 3) * r j ^ (-6 / 5 : ℝ) ≤ spacing l := by
  have h : Tendsto (fun j => (3 : ℝ) * r j) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 3)).mpr tendsto_radius
  have hLog := h.eventually
    ((isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 1 / 5)).bound
      (show 0 < (3 : ℝ) ^ (-1 / 5 : ℝ) by positivity))
  have hThird := Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 3) tendsto_radius
  filter_upwards [hLog, hThird.eventually_gt_atTop (1 : ℝ)] with j hLog hLarge l hl hRange
  have hR : 0 < r j := by unfold r; positivity
  have hMass : r j / 3 ≤ l.2.1 ∧ l.2.1 ≤ 3 * r j := by
    obtain ⟨hlo, hhi⟩ := hRange
    constructor <;> linarith only [hlo, hhi, hR]
  have hM : 1 < l.2.1 := hLarge.trans_le hMass.1
  have hL : 0 < length₂ l := sq_pos_of_pos (Real.log_pos hM)
  have hLog' : Real.log (3 * r j) ^ 2 ≤ r j ^ (1 / 5 : ℝ) := by
    have h' := hLog
    rw [show (Real.log (3 * r j)) ^ (2 : ℝ) = (Real.log (3 * r j)) ^ (2 : ℕ) by
      exact Real.rpow_two _,
      Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (by positivity), Real.mul_rpow (by norm_num) hR.le,
      ← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)] at h'
    norm_num at h'
    exact h'
  have hWidth : length₂ l ≤ r j ^ (1 / 5 : ℝ) :=
    (pow_le_pow_left₀ (Real.log_nonneg hM.le)
      (Real.log_le_log (zero_lt_one.trans hM) hMass.2) 2).trans hLog'
  have hDenom : l.2.1 * length₂ l ≤ 3 * r j ^ (6 / 5 : ℝ) := by
    calc
      _ ≤ (3 * r j) * r j ^ (1 / 5 : ℝ) :=
        mul_le_mul hMass.2 hWidth hL.le (by positivity)
      _ = _ := by
        have hp : r j * r j ^ (1 / 5 : ℝ) = r j ^ (6 / 5 : ℝ) := by
          simpa only [Real.rpow_one, show (1 : ℝ) + 1 / 5 = 6 / 5 by ring] using
            (Real.rpow_add hR 1 (1 / 5 : ℝ)).symm
        rw [mul_assoc, hp]
  calc
    _ = 2 * Real.pi / (3 * r j ^ (6 / 5 : ℝ)) := by
      rw [show (-6 / 5 : ℝ) = -(6 / 5) by ring, Real.rpow_neg hR.le (6 / 5 : ℝ)]
      ring
    _ ≤ spacing l :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos (zero_lt_one.trans hM) hL) hDenom

private theorem eventually_spacing :
    ∀ᶠ j in atTop, ∀ l : Live B, l.val.1 = j →
      (2 * Real.pi / 3) * r j ^ (-6 / 5 : ℝ) ≤ spacing l.val :=
  eventually_spacing_of_massRange.mono fun _ h l hl =>
    h l.val hl (hl ▸ l.property.2.1)

/-- One dyad floor pays the charge window for every high physical
level, uniformly in the actual live setting and filling energy. -/
theorem eventually_levelCut_of_massRange {C τ : ℝ} (hC : 0 < C) (hτ : τ ≤ 1 / 2048) :
    ∀ᶠ j in atTop, ∀ l : IdleLaw.Setting, l.1 = j →
      l.2.1 ∈ QG.Canonical.Aperture.massRange j →
      ∀ {m E : ℝ} {q : ℕ}, threshold l ≤ m → 0 ≤ E →
        scale q = nearestScale m →
        |E - priceTarget p true m| ≤ C * m ^ (-1 + 2 * τ) →
        E ∈ levelCut p q m (spacing l) := by
  obtain ⟨D, hD, hFar⟩ := eventually_charge_error p hC hτ
  obtain ⟨N, hN⟩ := eventually_atTop.mp hFar
  have hThreshold := (tendsto_rpow_atTop (show (0 : ℝ) < 9 / 10 by norm_num)).comp tendsto_radius
  have hMargin := ((tendsto_rpow_atTop (show (0 : ℝ) < 3 / 20 by norm_num)).comp
    tendsto_radius).eventually_gt_atTop (D / (2 * Real.pi / 9))
  filter_upwards [eventually_spacing_of_massRange, hThreshold.eventually_ge_atTop N, hMargin]
    with j hSp hN' hMargin l hl hRange m E q hm hE hq hErr
  have hR : 0 < r j := by unfold r; positivity
  have hTh : threshold l = r j ^ (9 / 10 : ℝ) := by rw [threshold, hl]
  have hm' : r j ^ (9 / 10 : ℝ) ≤ m := hTh ▸ hm
  have hLo : N ≤ m := hN'.trans hm'
  have hcap : m ^ (-3 / 2 : ℝ) ≤ r j ^ (-27 / 20 : ℝ) := by
    have hh := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hR (9 / 10)) hm'
      (by norm_num : (-3 / 2 : ℝ) ≤ 0)
    rwa [← Real.rpow_mul hR.le, show (9 / 10 : ℝ) * (-3 / 2) = -27 / 20 by norm_num] at hh
  have hD' : D < (2 * Real.pi / 9) * r j ^ (3 / 20 : ℝ) := by
    have h := (div_lt_iff₀ (show 0 < 2 * Real.pi / 9 by positivity)).mp hMargin
    simpa only [Function.comp_apply, mul_comm (r j ^ (3 / 20 : ℝ))] using h
  change |Body.charge p true (scale q * E) - m| < spacing l / 3
  rw [hq]
  calc
    _ ≤ D * m ^ (-3 / 2 : ℝ) := hN m hLo E hE hErr
    _ ≤ D * r j ^ (-27 / 20 : ℝ) := mul_le_mul_of_nonneg_left hcap hD.le
    _ < (2 * Real.pi / 9) * r j ^ (3 / 20 : ℝ) * r j ^ (-27 / 20 : ℝ) :=
      mul_lt_mul_of_pos_right hD' (Real.rpow_pos_of_pos hR _)
    _ = ((2 * Real.pi / 3) * r j ^ (-6 / 5 : ℝ)) / 3 := by
      rw [mul_assoc, ← Real.rpow_add hR, show (3 / 20 : ℝ) + (-27 / 20) = -6 / 5 by norm_num]
      ring
    _ ≤ _ := div_le_div_of_nonneg_right (hSp l hl hRange) (by norm_num)

theorem eventually_levelCut {C τ : ℝ} (hC : 0 < C) (hτ : τ ≤ 1 / 2048) :
    ∀ᶠ j in atTop, ∀ l : Live B, l.val.1 = j →
      ∀ {m E : ℝ} {q : ℕ}, threshold l.val ≤ m → 0 ≤ E →
        scale q = nearestScale m →
        |E - priceTarget p true m| ≤ C * m ^ (-1 + 2 * τ) →
        E ∈ levelCut p q m (spacing l.val) :=
  (eventually_levelCut_of_massRange p hC hτ).mono fun _ h l hl =>
    h l.val hl (hl ▸ l.property.2.1)

end QG.Scalar.Microscopic.PhysicalFillingLevelWindow
