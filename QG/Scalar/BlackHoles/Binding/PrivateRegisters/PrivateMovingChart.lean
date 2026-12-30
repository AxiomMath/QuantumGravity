import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFilling
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingLocalizedFamily
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingPriceChart

/-! The hard kinetic chart at the original moving-cell midpoint and fourth-root scale. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.BH QG.Scalar.Laboratory
open scoped Topology SchwartzMap

namespace QG.Scalar.Binding.PrivateMovingChart

open QG.Canonical.MovingProduct (Cell)
open QG.Canonical.BindingRanges (scale)
open PressureFillingCalibratedRank (BoseKineticOutcome)
open PressureFillingLocalizedFamily (LocalizedKineticShell oneDate_localized_kinetic_shell)
open PressureFillingLocalizedRange (attained_calibrated_rank)
open PressureFillingPriceChart
open private mid_pos from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFilling

local notation "largeCells" => Filter.comap Cell.scaleIndex atTop

variable {c : Constants} {radius : Radius}

private theorem scaleIndex_atTop : Tendsto Cell.scaleIndex largeCells atTop :=
  tendsto_comap

private theorem scaleIndex_real_atTop :
    Tendsto (fun a : Cell => (a.scaleIndex : ℝ)) largeCells atTop :=
  tendsto_natCast_atTop_atTop.comp scaleIndex_atTop

private theorem scale_atTop : Tendsto Cell.scale largeCells atTop :=
  (tendsto_pow_atTop (n := 4) (by decide)).comp scaleIndex_real_atTop

private theorem midpoint_root_four (a : Cell) : (a.mid ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = a.mid := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (mid_pos a).le]
  norm_num

/-- The exact rounding interval controls the midpoint relative to the cell's fourth-power scale. -/
theorem midpoint_div_scale_tendsto :
    Tendsto (fun a : Cell => a.mid / a.scale) largeCells (𝓝 1) := by
  let error (a : Cell) := (1 / 2 : ℝ) / (a.scaleIndex : ℝ)
  let rootRatio (a : Cell) := a.mid ^ (1 / 4 : ℝ) / (a.scaleIndex : ℝ)
  have hError : Tendsto error largeCells (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp scaleIndex_real_atTop).const_mul (1 / 2 : ℝ)
    simpa only [mul_zero, error, div_eq_mul_inv, Function.comp_apply] using h
  have hLower : Tendsto (fun a => 1 - error a) largeCells (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hError
  have hUpper : Tendsto (fun a => 1 + error a) largeCells (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hError
  have hBounds : ∀ᶠ a in largeCells, 1 - error a ≤ rootRatio a ∧ rootRatio a ≤ 1 + error a := by
    filter_upwards [scaleIndex_atTop.eventually_gt_atTop 0] with a ha
    have hpos : (0 : ℝ) < a.scaleIndex := Nat.cast_pos.mpr ha
    have h := MovingFilling.midpoint_rounding a ha
    have hlow : 1 - error a = ((a.scaleIndex : ℝ) - 1 / 2) / (a.scaleIndex : ℝ) := by
      rw [sub_div, div_self hpos.ne']
    have hhigh : 1 + error a = ((a.scaleIndex : ℝ) + 1 / 2) / (a.scaleIndex : ℝ) := by
      rw [add_div, div_self hpos.ne']
    rw [hlow, hhigh]
    exact ⟨div_le_div_of_nonneg_right h.1.le hpos.le, div_le_div_of_nonneg_right h.2 hpos.le⟩
  have hRatio : Tendsto rootRatio largeCells (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hLower hUpper
      (hBounds.mono fun _ h => h.1) (hBounds.mono fun _ h => h.2)
  have hPow : Tendsto (fun a => rootRatio a ^ (4 : ℕ)) largeCells (𝓝 1) := by
    simpa only [one_pow] using hRatio.pow 4
  apply hPow.congr'
  exact Eventually.of_forall fun a => by
    dsimp only [rootRatio, Cell.scale, scale]
    rw [div_pow, midpoint_root_four]

/-- Moving-cell midpoints escape uniformly as the scale index grows. -/
theorem midpoint_atTop : Tendsto Cell.mid largeCells atTop := by
  have hhalf := (tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).mpr scale_atTop
  apply tendsto_atTop_mono' largeCells _ hhalf
  filter_upwards [midpoint_div_scale_tendsto.eventually_const_lt (by norm_num : (1 / 2 : ℝ) < 1),
    scale_atTop.eventually_gt_atTop 0] with a hRatio ha
  exact ((lt_div_iff₀ ha).mp hRatio).le

private theorem priceChart_atTop (p : Body.Calibration radius) :
    Tendsto (fun a : Cell => priceChart p true a.mid) largeCells atTop :=
  (tendsto_const_mul_atTop_of_pos (div_pos p.price.1 (price_kappa_pos p true))).mpr midpoint_atTop

/-- The hard chart and the physical cell scale are eventually comparable in both directions. -/
theorem eventually_chart_comparable (p : Body.Calibration radius) :
    let r := p.κ / Body.kappa p true
    ∀ᶠ a : Cell in largeCells, 0 < a.scale ∧
      priceChart p true a.mid / a.scale ∈ Icc (r / 2) (2 * r) ∧
      a.scale / priceChart p true a.mid ∈ Icc (r⁻¹ / 2) (2 * r⁻¹) := by
  intro r
  have hr : 0 < r := div_pos p.price.1 (price_kappa_pos p true)
  have hri := inv_pos.mpr hr
  have hForward : Tendsto (fun a : Cell => priceChart p true a.mid / a.scale) largeCells (𝓝 r) := by
    have h := midpoint_div_scale_tendsto.const_mul r
    simpa only [mul_one, priceChart, r, mul_div_assoc] using h
  have hBackward : Tendsto (fun a : Cell => a.scale / priceChart p true a.mid) largeCells (𝓝 r⁻¹) := by
    simpa only [inv_div] using hForward.inv₀ hr.ne'
  filter_upwards [scale_atTop.eventually_gt_atTop (0 : ℝ),
    hForward.eventually_const_lt (show r / 2 < r by linarith only [hr]),
    hForward.eventually_lt_const (show r < 2*r by linarith only [hr]),
    hBackward.eventually_const_lt (show r⁻¹ / 2 < r⁻¹ by linarith only [hri]),
    hBackward.eventually_lt_const (show r⁻¹ < 2*r⁻¹ by linarith only [hri])]
    with a ha hL hU hL' hU'
  exact ⟨ha, ⟨hL.le, hU.le⟩, hL'.le, hU'.le⟩

private theorem target_ratio (p : Body.Calibration radius) (a : Cell) (ha : 0 < a.scale) :
    let A := priceChart p true a.mid
    MovingFilling.target p a / ((oneDatePrefilterScale p A) ^ 4 / A) = A / a.scale := by
  intro A
  have hA : 0 < A := priceChart_pos p true (mid_pos a)
  have hK : 0 < oneDatePrefilterScale p A := Real.rpow_pos_of_pos (div_pos hA p.price.1) _
  have hQuartic : (oneDatePrefilterScale p A) ^ (4 : ℕ) =
      (a.mid / Body.kappa p true) ^ (8 / 3 : ℝ) :=
    priceChart_quartic p true (mid_pos a)
  unfold MovingFilling.target
  rw [← hQuartic]
  field_simp [ha.ne', hA.ne', hK.ne']

private theorem target_charge (p : Body.Calibration radius) (a : Cell) (ha : 0 < a.scale) :
    Body.charge p true (a.scale * MovingFilling.target p a) = a.mid := by
  have hκ := price_kappa_pos p true
  unfold MovingFilling.target Body.charge
  rw [mul_div_cancel₀ _ ha.ne', ← Real.rpow_mul (div_nonneg (mid_pos a).le hκ.le),
    show (8 / 3 : ℝ) * (3 / 8) = 1 by norm_num, Real.rpow_one, mul_div_cancel₀ _ hκ.ne']

/-- The physical width at the rounded cell scale pays the calibrated collar power. -/
theorem eventually_chart_width (p : Body.Calibration radius) {τ δ : ℝ}
    (hδ : 0 < δ) (hexponent : δ < 3 * τ) :
    ∀ᶠ a : Cell in largeCells,
      let A := priceChart p true a.mid
      let σ := a.scale ^ (-1 + 2*τ : ℝ)
      0 < σ ∧ (oneDatePrefilterScale p A) ^ δ ≤ A * σ := by
  let κ := Body.kappa p true
  let r := p.κ / κ
  let e := (2 / 3 : ℝ)*δ
  let C := (2 / κ)^e
  have hκ := price_kappa_pos p true
  have hr : 0 < r := div_pos p.price.1 hκ
  have he : 0 < e := mul_pos (by norm_num) hδ
  have hpow : 0 < 2*τ-e := by dsimp only [e]; linarith only [hexponent]
  have hLarge := ((tendsto_rpow_atTop hpow).comp scale_atTop).eventually_ge_atTop (C / (r / 2))
  filter_upwards [eventually_chart_comparable p,
    midpoint_div_scale_tendsto.eventually_lt_const (by norm_num : (1 : ℝ) < 2), hLarge]
    with a hCompare hMid hBig
  intro A σ
  obtain ⟨ha, hForward, _⟩ := hCompare
  have hσ : 0 < σ := Real.rpow_pos_of_pos ha _
  have hMidBound : a.mid ≤ 2*a.scale := ((div_lt_iff₀ ha).mp hMid).le
  have hK : (oneDatePrefilterScale p A) ^ δ ≤ C * a.scale ^ e := by
    rw [priceChart_scale, ← Real.rpow_mul (div_nonneg (mid_pos a).le hκ.le)]
    calc
      _ ≤ ((2 / κ)*a.scale)^e := by
        apply Real.rpow_le_rpow (div_nonneg (mid_pos a).le hκ.le) _ he.le
        calc
          a.mid / κ ≤ (2*a.scale) / κ := div_le_div_of_nonneg_right hMidBound hκ.le
          _ = (2 / κ)*a.scale := by ring
      _ = _ := Real.mul_rpow (div_nonneg (by norm_num) hκ.le) ha.le
  have hW : (r / 2) * a.scale ^ (2*τ) ≤ A * σ := by
    rw [← oneDate_window_collar_scale ha, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀ ha).mp hForward.1) hσ.le
  have hBridge : C * a.scale^e ≤ (r / 2) * a.scale^(2*τ) := by
    change C / (r / 2) ≤ a.scale ^ (2*τ-e) at hBig
    have hCoeff := (div_le_iff₀ (half_pos hr)).mp hBig
    calc
      _ ≤ ((r / 2) * a.scale^(2*τ-e)) * a.scale^e := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg ha.le _)
        simpa only [mul_comm (r / 2)] using hCoeff
      _ = _ := by rw [mul_assoc, ← Real.rpow_add ha, sub_add_cancel]
  exact ⟨hσ, hK.trans (hBridge.trans hW)⟩

private theorem eventually_rank_translation (p : Body.Calibration radius) (b : ℝ)
    {slack : ℝ} (hSlack : 0 < slack) :
    ∀ᶠ a : Cell in largeCells,
      (4 * Body.boseScale b / (3 * (Body.kappa p true)^2) - slack) * a.scale^2 ≤
        (4 * Body.boseScale b / (3 * p.κ^2) -
          (slack / 2) * (Body.kappa p true / p.κ)^2) * (priceChart p true a.mid)^2 := by
  let R := 4 * Body.boseScale b / (3 * (Body.kappa p true)^2)
  have hRatio : Tendsto (fun a : Cell => (R - slack / 2) * (a.mid / a.scale)^2)
      largeCells (𝓝 (R - slack / 2)) := by
    simpa only [one_pow, mul_one] using (midpoint_div_scale_tendsto.pow 2).const_mul (R - slack / 2)
  filter_upwards [scale_atTop.eventually_gt_atTop (0 : ℝ),
    hRatio.eventually_const_lt (show R - slack < R - slack / 2 by linarith only [hSlack])]
    with a ha hRank
  have h := mul_le_mul_of_nonneg_right hRank.le (sq_nonneg a.scale)
  rw [mul_assoc, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ ha.ne')] at h
  rw [priceChart_quadratic_slack]
  exact h

private theorem eventually_to_floor {P : Cell → Prop} (h : ∀ᶠ a in largeCells, P a) :
    ∃ first : ℕ, ∀ a : Cell, first ≤ a.scaleIndex → P a := by
  obtain ⟨first, hf⟩ := eventually_atTop.mp (eventually_comap.mp h)
  exact ⟨first, fun a ha => hf a.scaleIndex ha a rfl⟩

set_option maxHeartbeats 1600000 in
/-- A common Bose design and exterior envelope give the localized shell on the
hard-priced moving cells, with rank measured at their actual rounded scales. -/
theorem eventually_localized_kinetic_shell (x : Realized c) (p : Body.Calibration radius)
    {b lower slack ε τ exteriorRadius : ℝ}
    (hb : 0 < b) (hLower : 0 < lower) (hUpper : lower < 1) (hSlack : 0 < slack) (hε : 0 < ε)
    (hτ : 0 < τ) (hExterior : b < exteriorRadius) :
    ∃ chartSlack > 0, ∃ β, Body.boseScale b < β ∧ β < Body.boseScale b + ε ∧
      ∃ D : OneDateFillingBinDesign (b ^ 3 / Real.pi) (oneDateBosePopulation β) (oneDateBinEntropy 1)
        lower 1 (4 * Body.boseScale b / 3 - (chartSlack / 2) * p.κ ^ 2),
      ∃ ξ ∈ Ioo (0 : ℝ) 1, ∃ time displacement mass : Fin D.size → ℝ,
      ∃ tail : Fin D.size → ℕ → ℝ,
      ∃ (r : ℝ) (η : 𝓢(ℝ, ℂ)) (penalty q pull : ℝ) (bound : ℕ → ℝ),
        (∀ n, 0 ≤ bound n) ∧
        ∃ first : ℕ, ∀ a : Cell, first ≤ a.scaleIndex →
          let A := priceChart p true a.mid
          let σ := a.scale ^ (-1 + 2*τ : ℝ)
          ∃ O : BoseKineticOutcome x p D ξ time displacement mass tail A r η penalty q pull
              (4 * Body.boseScale b / (3 * p.κ ^ 2) - chartSlack),
            ∃ W : LocalizedKineticShell O (MovingFilling.target p a) σ a.scale exteriorRadius bound,
              0 < σ ∧
              Body.charge p true (a.scale * MovingFilling.target p a) = a.mid ∧
              A / W.attained.scale ≤ a.scale ∧
              (4 * Body.boseScale b / (3 * (Body.kappa p true)^2) - slack) * a.scale^2 ≤
                Real.log (Module.finrank ℂ W.attained.install.toLinearMap.range : ℝ) := by
  let r₀ := p.κ / Body.kappa p true
  have hr := div_pos p.price.1 (price_kappa_pos p true)
  let chartSlack := (slack / 2) * (Body.kappa p true / p.κ)^2
  have hChartSlack : 0 < chartSlack :=
    mul_pos (half_pos hSlack) (pow_pos (div_pos (price_kappa_pos p true) p.price.1) _)
  obtain ⟨β, hβ, hβUpper, D, ξ, hξ, time, displacement, mass, tail, r, η, penalty, q, pull,
    bound, hBound, hShell⟩ :=
    oneDate_localized_kinetic_shell x p hb hLower hUpper hChartSlack hε hτ hExterior
      (γ := r₀⁻¹ / 2) (Γ := 2 * r₀⁻¹) (d₀ := r₀ / 2) (d₁ := 2 * r₀)
      (half_pos (inv_pos.mpr hr)) (mul_pos two_pos (inv_pos.mpr hr)) (half_pos hr) (mul_pos two_pos hr)
  refine ⟨chartSlack, hChartSlack, β, hβ, hβUpper, D, ξ, hξ, time, displacement, mass, tail,
    r, η, penalty, q, pull, bound, hBound, ?_⟩
  apply eventually_to_floor
  filter_upwards [(priceChart_atTop p).eventually hShell, eventually_chart_comparable p,
    eventually_chart_width p hτ (show τ < 3*τ by linarith only [hτ]),
    eventually_rank_translation p b hSlack] with a hShellAt hCompare hWidth hRank
  intro A σ
  obtain ⟨ha, hForward, hBackward⟩ := hCompare
  obtain ⟨hσ, hσPower⟩ := hWidth
  have hA : 0 < A := priceChart_pos p true (mid_pos a)
  have hPhysical : a.scale ∈ Icc (r₀⁻¹ / 2 * A) (2 * r₀⁻¹ * A) :=
    ⟨(le_div_iff₀ hA).mp hBackward.1, (div_le_iff₀ hA).mp hBackward.2⟩
  have hRatio := target_ratio p a ha
  have hTarget : MovingFilling.target p a / ((oneDatePrefilterScale p A)^4 / A) ∈
      Icc (r₀ / 2) (2*r₀) := by
    rw [hRatio]
    exact hForward
  obtain ⟨O, hAt⟩ := hShellAt
  obtain ⟨W⟩ := hAt a.scale hPhysical (MovingFilling.target p a) hTarget σ hσPower
  have hContract : A / W.attained.scale ≤ a.scale := by
    apply (div_le_iff₀ W.attained.scale_positive).mpr
    rw [mul_comm]
    exact (div_le_iff₀ ha).mp (hRatio.symm.trans_le W.attained.scale_mem.1)
  exact ⟨O, W, hσ, target_charge p a ha, hContract,
    hRank.trans (attained_calibrated_rank O W.attained)⟩


end QG.Scalar.Binding.PrivateMovingChart
