import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingLocalizedFamily
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingPriceChart

/-! The common Bose design at the exact two kinetic prices. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Scalar.Laboratory
open scoped SchwartzMap

namespace QG.Scalar.Binding.PressureFillingPhysicalPrices

open QG.Canonical.BodyPlacement (nearestScale)
open PressureFillingCalibratedRank (BoseKineticOutcome)
open PressureFillingLocalizedFamily (LocalizedKineticShell oneDate_localized_kinetic_shell)
open PressureFillingLocalizedRange (attained_calibrated_rank)
open PressureFillingPriceChart

variable {c : Constants} {radius : Radius}

private theorem chart_atTop (p : Body.Calibration radius) (hard : Bool) :
    Tendsto (priceChart p hard) atTop atTop :=
  (tendsto_const_mul_atTop_of_pos (div_pos p.price.1 (price_kappa_pos p hard))).mpr tendsto_id

set_option maxHeartbeats 1400000 in
/-- One Bose design and exterior envelope work at both physical prices.
The retained shell uses the actual nearest size and the prescribed width.
Its log rank is measured in the physical mass rather than the bank size. -/
theorem oneDate_localized_physical_prices (x : Realized c) (p : Body.Calibration radius)
    {b lower slack ε δ exteriorRadius widthFactor τ : ℝ}
    (hb : 0 < b) (hLower : 0 < lower) (hUpper : lower < 1) (hSlack : 0 < slack) (hε : 0 < ε)
    (hδ : 0 < δ) (hδτ : δ < 3 * τ) (hExterior : b < exteriorRadius) (hWidth : 0 < widthFactor) :
    ∃ chartSlack > 0, ∃ β, Body.boseScale b < β ∧ β < Body.boseScale b + ε ∧
      ∃ D : OneDateFillingBinDesign (b ^ 3 / Real.pi) (oneDateBosePopulation β) (oneDateBinEntropy 1)
        lower 1 (4 * Body.boseScale b / 3 - (chartSlack / 2) * p.κ ^ 2),
      ∃ ξ ∈ Ioo (0 : ℝ) 1, ∃ time displacement mass : Fin D.size → ℝ,
      ∃ tail : Fin D.size → ℕ → ℝ,
      ∃ (r : ℝ) (η : 𝓢(ℝ, ℂ)) (penalty q pull : ℝ) (bound : ℕ → ℝ),
        (∀ n, 0 ≤ bound n) ∧
        ∀ᶠ m : ℝ in atTop, ∀ hard : Bool,
          let A := priceChart p hard m
          let σ := widthFactor * m ^ (-1 + 2 * τ)
          ∃ O : BoseKineticOutcome x p D ξ time displacement mass tail A r η penalty q pull
              (4 * Body.boseScale b / (3 * p.κ ^ 2) - chartSlack),
            ∃ W : LocalizedKineticShell O (priceTarget p hard m) σ (nearestScale m) exteriorRadius bound,
              0 < σ ∧
              Body.charge p hard (nearestScale m * priceTarget p hard m) = m ∧
              A / W.attained.scale ≤ nearestScale m ∧
              (4 * Body.boseScale b / (3 * (Body.kappa p hard) ^ 2) - slack) * m ^ 2 ≤
                Real.log (Module.finrank ℂ W.attained.install.toLinearMap.range : ℝ) := by
  let r₀ := p.κ / Body.kappa p false
  let r₁ := p.κ / Body.kappa p true
  have hr₀ : 0 < r₀ := div_pos p.price.1 (price_kappa_pos p false)
  have hr₁ : 0 < r₁ := div_pos p.price.1 (price_kappa_pos p true)
  let chartSlack := min (slack * (Body.kappa p false / p.κ) ^ 2)
    (slack * (Body.kappa p true / p.κ) ^ 2)
  have hChartSlack : 0 < chartSlack :=
    lt_min (mul_pos hSlack (pow_pos (div_pos (price_kappa_pos p false) p.price.1) _))
      (mul_pos hSlack (pow_pos (div_pos (price_kappa_pos p true) p.price.1) _))
  obtain ⟨β, hβ, hβUpper, D, ξ, hξ, time, displacement, mass, tail, r, η, penalty, q, pull,
      bound, hBound, hShell⟩ :=
    oneDate_localized_kinetic_shell x p hb hLower hUpper hChartSlack hε hδ hExterior
      (γ := min (r₀⁻¹ / 2) (r₁⁻¹ / 2)) (Γ := max (2 * r₀⁻¹) (2 * r₁⁻¹))
      (d₀ := min (r₀ / 2) (r₁ / 2)) (d₁ := max (2 * r₀) (2 * r₁))
      (lt_min (half_pos (inv_pos.mpr hr₀)) (half_pos (inv_pos.mpr hr₁)))
      ((mul_pos two_pos (inv_pos.mpr hr₀)).trans_le (le_max_left _ _))
      (lt_min (half_pos hr₀) (half_pos hr₁)) ((mul_pos two_pos hr₀).trans_le (le_max_left _ _))
  refine ⟨chartSlack, hChartSlack, β, hβ, hβUpper, D, ξ, hξ, time, displacement, mass, tail, r, η,
    penalty, q, pull, bound, hBound, eventually_all.mpr fun hard => ?_⟩
  have hShellAtPrice := (chart_atTop p hard).eventually hShell
  filter_upwards [hShellAtPrice, eventually_priceChart_comparable p hard,
    eventually_priceChart_window p hard hWidth hδτ] with m hShellAt hCompare hWindow
  intro A σ
  obtain ⟨hm, hNear, hForward, hReverse⟩ := hCompare
  obtain ⟨hσ, hσPower⟩ := hWindow
  have hA : 0 < A := priceChart_pos p hard hm
  have hPhysical : nearestScale m ∈ Icc (min (r₀⁻¹ / 2) (r₁⁻¹ / 2) * A)
      (max (2 * r₀⁻¹) (2 * r₁⁻¹) * A) := by
    constructor
    · apply (le_div_iff₀ hA).mp
      cases hard
      · exact (min_le_left _ _).trans hReverse.1
      · exact (min_le_right _ _).trans hReverse.1
    · apply (div_le_iff₀ hA).mp
      cases hard
      · exact hReverse.2.trans (le_max_left _ _)
      · exact hReverse.2.trans (le_max_right _ _)
  have hRatio := priceTarget_ratio p hard hm hNear
  have hTarget : priceTarget p hard m / ((oneDatePrefilterScale p A) ^ 4 / A) ∈
      Icc (min (r₀ / 2) (r₁ / 2)) (max (2 * r₀) (2 * r₁)) := by
    rw [hRatio]
    cases hard
    · exact ⟨(min_le_left _ _).trans hForward.1, hForward.2.trans (le_max_left _ _)⟩
    · exact ⟨(min_le_right _ _).trans hForward.1, hForward.2.trans (le_max_right _ _)⟩
  obtain ⟨O, hAt⟩ := hShellAt
  obtain ⟨W⟩ := hAt (nearestScale m) hPhysical (priceTarget p hard m) hTarget σ hσPower
  have hContract := priceChart_contracted_le p hard hm hNear
    (hRatio.symm.trans_le W.attained.scale_mem.1)
  refine ⟨O, W, hσ, priceTarget_charge p hard hm hNear, hContract, ?_⟩
  have hSlackLe : chartSlack ≤ slack * (Body.kappa p hard / p.κ) ^ 2 := by
    cases hard
    · exact min_le_left _ _
    · exact min_le_right _ _
  rw [← priceChart_quadratic_slack p hard b slack m]
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hSlackLe _) (sq_nonneg A)).trans
    (attained_calibrated_rank O W.attained)

end QG.Scalar.Binding.PressureFillingPhysicalPrices
