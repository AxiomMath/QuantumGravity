import QG.Scalar.Laboratory.Controls.ScoreCarrier
import QG.Scalar.Laboratory.Controls.ScoreRestart

/-! The original carrier and restart inputs for the same measured aperture. -/

noncomputable section

open Filter
open scoped ENNReal

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Lab Canonical

/-- The price of the measured high score fits any fixed positive carrier
budget on the same growing mesh. The test reading is chosen after the
scale threshold. -/
theorem eventually_apertureCarrierInput {c : Constants} {x : Realized c} {w : Field x}
    {d n q steps : ℕ → ℕ} {ξ : ℕ → ℝ} (Z : ∀ j, Aperture w j (d j))
    (hm : ∀ᶠ j in atTop, pricedMesh (Z j) (n j) (q j) (steps j) (ξ j))
    (hq : Tendsto q atTop atTop) {A : ℝ} (hA : 0 < A) :
    ∀ᶠ j in atTop, ∀ z : Readings (d j), radiusSq z ≤ (Z j).R ^ 2 →
      ∃ u, liftScores (Z j) z false u ∧ CarrierInput (physicalS j) (physicalS j * carrier j) A u := by
  obtain ⟨C, hC, hpoly⟩ := apertureCarrier_prices_poly c 45
  have hscale := eventually_score_price_scales (45+6) (eventually_pricedMesh_size Z hm) hq hC.le hA
  filter_upwards [hscale, eventually_carrierSlope, eventually_ge_atTop (1 : ℕ)] with j h hQ hj z hz
  obtain ⟨U⟩ := exists_apertureScoreQuadratures (Z j) z false
  have hprice (a : Component) :
      aNorm 45 (U.data.q a) + aNorm 45 (U.data.p a) (physicalS j * carrier j) true +
        aNorm 45 (U.data.p a) 0 false true ≤ ENNReal.ofReal (A * weakScale (physicalS j)^2) ∧
      aNorm 45 (U.data.p a) + ∑ m, aNorm 45 (modulationD (physicalS j * carrier j) (U.data.q a) m) ≤
        ENNReal.ofReal (A * weakScale (physicalS j)) := by
    obtain ⟨hsmall, hlarge⟩ := hpoly U hj hz a
    exact ⟨hsmall.trans (ENNReal.ofReal_le_ofReal h.1),
      hlarge.trans (ENNReal.ofReal_le_ofReal h.2.1)⟩
  exact ⟨U.data, U.physical.1, scoreData_carrierInput _ _ _ hQ.1 hQ.2 hprice⟩

/-- The actual aperture readings satisfy the original combined two-scale
comparison. Both lift from the same measured mode library and every
bounded pair of readings is covered at the selected scales. -/
theorem eventually_aperture_readBounds {c : Constants} {x : Realized c} {w : Field x}
    {d n q steps : ℕ → ℕ} {ξ : ℕ → ℝ} (Z : ∀ j, Aperture w j (d j))
    (hm : ∀ᶠ j in atTop, pricedMesh (Z j) (n j) (q j) (steps j) (ξ j))
    (hq : Tendsto q atTop atTop) {A : ℝ} (hA : 0 < A) :
    ∀ᶠ j in atTop, readBounds (Z j) A := by
  filter_upwards [eventually_apertureCarrierInput Z hm hq hA, eventually_apertureRestartInput Z hm hq]
    with j hcarrier hrestart z hz
  obtain ⟨u, hu, hcu⟩ := hcarrier z hz
  refine ⟨⟨u, hu, hcu.1⟩, fun y hy => ?_⟩
  obtain ⟨v, hv, hrv⟩ := hrestart y z hy hz _ (Real.rpow_nonneg (Nat.cast_nonneg j) _)
  exact ⟨v, hv, hrv.1⟩

end QG.Scalar.Laboratory
