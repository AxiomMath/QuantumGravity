import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateEquatorNativeLower
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateEquatorPrefilter
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateWindowExterior

/-! The calibrated chart and physical width for either kinetic price. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.BH QG.Scalar.Laboratory
open scoped Topology

namespace QG.Scalar.Binding.PressureFillingPriceChart

open QG.Canonical.BodyPlacement (nearestScale)

variable {radius : Radius}

/-- The Bose chart size for the kinetic energy priced with the selected
soft or hard coefficient. -/
def priceChart (p : Body.Calibration radius) (hard : Bool) (m : ℝ) : ℝ :=
  (p.κ / Body.kappa p hard) * m

/-- The exact kinetic target on the actual closest fourth-power chart. -/
def priceTarget (p : Body.Calibration radius) (hard : Bool) (m : ℝ) : ℝ :=
  (m / Body.kappa p hard) ^ (8 / 3 : ℝ) / nearestScale m

theorem price_kappa_pos (p : Body.Calibration radius) (hard : Bool) : 0 < Body.kappa p hard := by
  have hχ : 0 < p.χ := zero_lt_one.trans_le p.volume.1.1
  have hκ := p.price.1
  cases hard <;> simp only [Body.kappa, Bool.false_eq_true, ↓reduceIte, mul_one] <;> positivity

theorem priceChart_pos (p : Body.Calibration radius) (hard : Bool) {m : ℝ} (hm : 0 < m) :
    0 < priceChart p hard m :=
  mul_pos (div_pos p.price.1 (price_kappa_pos p hard)) hm

theorem priceTarget_pos (p : Body.Calibration radius) (hard : Bool) {m : ℝ}
    (hm : 0 < m) (ha : 0 < nearestScale m) : 0 < priceTarget p hard m :=
  div_pos (Real.rpow_pos_of_pos (div_pos hm (price_kappa_pos p hard)) _) ha

theorem priceChart_div_kappa (p : Body.Calibration radius) (hard : Bool) (m : ℝ) :
    priceChart p hard m / p.κ = m / Body.kappa p hard := by
  unfold priceChart
  field_simp [p.price.1.ne', (price_kappa_pos p hard).ne']

theorem priceChart_scale (p : Body.Calibration radius) (hard : Bool) (m : ℝ) :
    oneDatePrefilterScale p (priceChart p hard m) = (m / Body.kappa p hard) ^ (2 / 3 : ℝ) := by
  rw [oneDatePrefilterScale, priceChart_div_kappa]

theorem priceChart_scale_atTop (p : Body.Calibration radius) (hard : Bool) :
    Tendsto (fun m => oneDatePrefilterScale p (priceChart p hard m)) atTop atTop :=
  (oneDate_prefilterScale_atTop p).comp
    ((tendsto_const_mul_atTop_of_pos (div_pos p.price.1 (price_kappa_pos p hard))).mpr tendsto_id)

/-- The quartic chart energy has the normalization of the selected price. -/
theorem priceChart_quartic (p : Body.Calibration radius) (hard : Bool) {m : ℝ} (hm : 0 < m) :
    (oneDatePrefilterScale p (priceChart p hard m)) ^ (4 : ℕ) =
      (m / Body.kappa p hard) ^ (8 / 3 : ℝ) := by
  rw [(oneDate_prefilterScale_normalization p (priceChart_pos p hard hm)).2.1, priceChart_div_kappa]

/-- The ratio between the physical target and the upper calibrated kinetic
endpoint is exactly the ratio of the two chart sizes. -/
theorem priceTarget_ratio (p : Body.Calibration radius) (hard : Bool) {m : ℝ}
    (hm : 0 < m) (ha : 0 < nearestScale m) :
    let A := priceChart p hard m
    let K := oneDatePrefilterScale p A
    priceTarget p hard m / (K ^ (4 : ℕ) / A) = A / nearestScale m := by
  intro A K
  have hA : 0 < A := priceChart_pos p hard hm
  have hK : 0 < K := Real.rpow_pos_of_pos (div_pos hA p.price.1) _
  have hQuartic : K ^ (4 : ℕ) = (m / Body.kappa p hard) ^ (8 / 3 : ℝ) := priceChart_quartic p hard hm
  unfold priceTarget
  rw [← hQuartic]
  field_simp [ha.ne', hA.ne', hK.ne']

theorem priceTarget_charge (p : Body.Calibration radius) (hard : Bool) {m : ℝ}
    (hm : 0 < m) (ha : 0 < nearestScale m) :
    Body.charge p hard (nearestScale m * priceTarget p hard m) = m := by
  unfold priceTarget Body.charge
  rw [mul_div_cancel₀ _ ha.ne', ← Real.rpow_mul (div_nonneg hm.le (price_kappa_pos p hard).le),
    show (8 / 3 : ℝ) * (3 / 8) = 1 by norm_num, Real.rpow_one, mul_div_cancel₀ _ (price_kappa_pos p hard).ne']

/-- Every dilation above the target-to-endpoint ratio contracts the
calibrated chart to at most the physical closest fourth-power size. -/
theorem priceChart_contracted_le (p : Body.Calibration radius) (hard : Bool) {m s : ℝ}
    (hm : 0 < m) (ha : 0 < nearestScale m) (hs : priceChart p hard m / nearestScale m ≤ s) :
    priceChart p hard m / s ≤ nearestScale m := by
  have hA := priceChart_pos p hard hm
  have hsPos := (div_pos hA ha).trans_le hs
  exact (div_le_iff₀ hsPos).mpr (by simpa only [mul_comm] using (div_le_iff₀ ha).mp hs)

/-- The calibrated count in the chart `A` has the selected price coefficient
in mass `m`. A chart slack is multiplied by the square of the chart ratio. -/
theorem priceChart_quadratic (p : Body.Calibration radius) (hard : Bool) (b slack m : ℝ) :
    (4 * Body.boseScale b / (3 * p.κ ^ 2) - slack) * (priceChart p hard m) ^ 2 =
      (4 * Body.boseScale b / (3 * (Body.kappa p hard) ^ 2) -
        slack * (p.κ / Body.kappa p hard) ^ 2) * m ^ 2 := by
  unfold priceChart
  field_simp [p.price.1.ne', (price_kappa_pos p hard).ne']

/-- Choose the slack in the chart so that its translated value is the
prescribed slack in the physical mass coefficient. -/
theorem priceChart_quadratic_slack (p : Body.Calibration radius) (hard : Bool) (b slack m : ℝ) :
    (4 * Body.boseScale b / (3 * p.κ ^ 2) -
        slack * (Body.kappa p hard / p.κ) ^ 2) * (priceChart p hard m) ^ 2 =
      (4 * Body.boseScale b / (3 * (Body.kappa p hard) ^ 2) - slack) * m ^ 2 := by
  rw [priceChart_quadratic]
  field_simp [p.price.1.ne', (price_kappa_pos p hard).ne']

/-- Both ratios between the Bose chart and the physical nearest chart
have positive reciprocal limits. -/
theorem priceChart_ratio_limits (p : Body.Calibration radius) (hard : Bool) :
    let r := p.κ / Body.kappa p hard
    Tendsto nearestScale atTop atTop ∧
    Tendsto (fun m => priceChart p hard m / nearestScale m) atTop (𝓝 r) ∧
    Tendsto (fun m => nearestScale m / priceChart p hard m) atTop (𝓝 r⁻¹) := by
  intro r
  have hr : 0 < r := div_pos p.price.1 (price_kappa_pos p hard)
  have hMass : Tendsto (fun m => priceChart p hard m / m) atTop (𝓝 r) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
    exact (mul_div_cancel_right₀ r hm.ne').symm
  obtain ⟨_, hScale, hRatio, _⟩ :=
    oneDate_nearestScale_limits (y := 1) (by norm_num) hMass
  have hRatio' : Tendsto (fun m => priceChart p hard m / nearestScale m) atTop (𝓝 r) := by
    simpa only [one_mul, div_one] using hRatio
  refine ⟨?_, hRatio', ?_⟩
  · simpa only [one_mul] using hScale
  · simpa only [inv_div] using hRatio'.inv₀ hr.ne'

/-- The physical and calibrated charts are positive and comparable by
fixed bounds for each price choice. -/
theorem eventually_priceChart_comparable (p : Body.Calibration radius) (hard : Bool) :
    let r := p.κ / Body.kappa p hard
    ∀ᶠ m : ℝ in atTop,
      0 < m ∧ 0 < nearestScale m ∧
      priceChart p hard m / nearestScale m ∈ Icc (r / 2) (2 * r) ∧
      nearestScale m / priceChart p hard m ∈ Icc (r⁻¹ / 2) (2 * r⁻¹) := by
  intro r
  have hr : 0 < r := div_pos p.price.1 (price_kappa_pos p hard)
  have hrInv : 0 < r⁻¹ := inv_pos.mpr hr
  obtain ⟨hScale, hForwards, hBackwards⟩ := priceChart_ratio_limits p hard
  filter_upwards [eventually_gt_atTop (0 : ℝ), hScale.eventually_gt_atTop (0 : ℝ),
    hForwards.eventually_const_lt (show r / 2 < r by linarith),
    hForwards.eventually_lt_const (show r < 2 * r by linarith),
    hBackwards.eventually_const_lt (show r⁻¹ / 2 < r⁻¹ by linarith),
    hBackwards.eventually_lt_const (show r⁻¹ < 2 * r⁻¹ by linarith)] with m hm ha hL hU hL' hU'
  exact ⟨hm, ha, ⟨hL.le, hU.le⟩, hL'.le, hU'.le⟩

/-- For the physical width at mass `m`, any `δ < 3τ` fits the collar power at the
calibrated chart size. The fixed width factor may be any positive real. -/
theorem eventually_priceChart_window (p : Body.Calibration radius) (hard : Bool)
    {widthFactor τ δ : ℝ} (hWidthFactor : 0 < widthFactor) (hExponent : δ < 3 * τ) :
    ∀ᶠ m : ℝ in atTop,
      let A := priceChart p hard m
      let K := oneDatePrefilterScale p A
      let σ := widthFactor * m ^ (-1 + 2 * τ)
      0 < σ ∧ K ^ δ ≤ A * σ := by
  let κ := Body.kappa p hard
  let r := p.κ / κ
  let e := (2 / 3 : ℝ) * δ
  have hκ : 0 < κ := price_kappa_pos p hard
  have hr : 0 < r := div_pos p.price.1 hκ
  have hPower : 0 < 2 * τ - e := by dsimp [e]; linarith
  have hCoeff : 0 < r * widthFactor * κ ^ e :=
    mul_pos (mul_pos hr hWidthFactor) (Real.rpow_pos_of_pos hκ _)
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop hPower).eventually_ge_atTop (r * widthFactor * κ ^ e)⁻¹] with m hm hLarge
  intro A K σ
  have hσ : 0 < σ := mul_pos hWidthFactor (Real.rpow_pos_of_pos hm _)
  have hWidth : A * σ = (r * widthFactor) * m ^ (2 * τ) := calc
    _ = (r * widthFactor) * (m * m ^ (-1 + 2 * τ)) := by dsimp [A, σ, priceChart, r, κ]; ring
    _ = _ := by rw [oneDate_window_collar_scale hm]
  have hK : K ^ δ = m ^ e / κ ^ e := by
    rw [show K = (m / κ) ^ (2 / 3 : ℝ) from priceChart_scale p hard m,
      ← Real.rpow_mul (div_nonneg hm.le hκ.le), Real.div_rpow hm.le hκ.le]
  refine ⟨hσ, ?_⟩
  rw [hK, hWidth]
  have hCoeffBound : 1 ≤ (r * widthFactor * κ ^ e) * m ^ (2 * τ - e) := calc
    1 = (r * widthFactor * κ ^ e) * (r * widthFactor * κ ^ e)⁻¹ := (mul_inv_cancel₀ hCoeff.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hLarge hCoeff.le
  have hκpow : 0 < κ ^ e := Real.rpow_pos_of_pos hκ e
  apply (div_le_iff₀ hκpow).mpr
  calc
    m ^ e = 1 * m ^ e := (one_mul _).symm
    _ ≤ ((r * widthFactor * κ ^ e) * m ^ (2 * τ - e)) * m ^ e :=
      mul_le_mul_of_nonneg_right hCoeffBound (Real.rpow_nonneg hm.le e)
    _ = _ := by
      rw [mul_assoc (r * widthFactor * κ ^ e), ← Real.rpow_add hm, sub_add_cancel]
      ring

end QG.Scalar.Binding.PressureFillingPriceChart
