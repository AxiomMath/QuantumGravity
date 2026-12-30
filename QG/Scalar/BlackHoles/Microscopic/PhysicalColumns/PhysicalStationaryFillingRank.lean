import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalLocalizedFillingFamily
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.Calibration

/-! Fit the actual stationary level dimensions into the priced localized
Bose shell, retaining the strict interior collar at each fixed stage. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw

namespace QG.Scalar.Microscopic.PhysicalStationaryFillingRank

open PhysicalLocalizedFillingPrice (Family FillingShell apertureRate)
open QG.Scalar.Binding.PressureFillingPriceChart (price_kappa_pos)

variable {c : Constants} {b : Radius}

/-- The hard-price rate at the canonical aperture is the original
stationary area coefficient. -/
theorem apertureRate_dagger (p : Body.Calibration b) :
    apertureRate p (dagger b.b) = 4 * Real.pi := by
  unfold apertureRate
  rw [(QG.Scalar.Binding.calibrationTest p).1]
  field_simp [(price_kappa_pos p true).ne']

/-- For every fixed rate of the selected rounded mesh, choose the
same localized family before requesting any graph or decay order. -/
theorem exists_family (x : Realized c) (p : Body.Calibration b) {rate τ : ℝ}
    (hτ : 0 < τ) (hτ' : τ ≤ 1) (hRate : rate < 4 * Real.pi) :
    ∃ slack > 0, rate < apertureRate p (dagger b.b) - slack ∧
      Nonempty (Family x p τ (dagger b.b) slack) := by
  let slack := (4 * Real.pi - rate) / 2
  have hSlack : 0 < slack := half_pos (sub_pos.mpr hRate)
  have hAperture : 0 < dagger b.b := by linarith [p.volume.1.1, p.volume.2]
  refine ⟨slack, hSlack, ?_, PhysicalLocalizedFillingPrice.exists_family x p hτ hτ'
    hAperture hSlack⟩
  rw [apertureRate_dagger p]
  dsimp [slack]
  linarith

/-- The logarithmic rank of the actual attained shell pays the integer
dimension of every original stationary level in its mass band. -/
theorem fits {x : Realized c} {p : Body.Calibration b} {s : QG.ScalarModel.BH.IdleLaw.Setting} (d : QG.ScalarModel.BH.IdleLaw.Mesh s)
    {τ rate count exteriorRadius : ℝ} {bound : ℕ → ℝ} {m : ℕ}
    (W : FillingShell x p (mass s m) τ rate count exteriorRadius bound)
    (hm : 0 < mass s m) (hRate : d.rate ≤ rate) :
    dimension d m ≤ Module.finrank ℂ W.coefficients := by
  have hRank : rate * mass s m ^ 2 ≤ Real.log (Module.finrank ℂ W.coefficients : ℝ) := by
    simpa only [LinearMap.finrank_range_of_inj W.install.injective] using W.rank
  have hRatePos : 0 < rate := lt_of_lt_of_le d.allowed.2.2.2.2.1.1 hRate
  have hDim : 0 < Module.finrank ℂ W.coefficients := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, Real.log_zero] at hRank
    exact (not_le_of_gt (mul_pos hRatePos (sq_pos_of_pos hm))) hRank
  have hPrice : d.rate * mass s m ^ 2 ≤ Real.log (Module.finrank ℂ W.coefficients : ℝ) :=
    (mul_le_mul_of_nonneg_right hRate (sq_nonneg _)).trans hRank
  have he := (Real.exp_le_exp.mpr hPrice).trans_eq (Real.exp_log (Nat.cast_pos.mpr hDim))
  change ⌊Real.exp (d.rate * mass s m ^ 2)⌋₊ ≤ _
  exact_mod_cast (Nat.floor_le (Real.exp_nonneg (d.rate * mass s m ^ 2))).trans he

end QG.Scalar.Microscopic.PhysicalStationaryFillingRank
