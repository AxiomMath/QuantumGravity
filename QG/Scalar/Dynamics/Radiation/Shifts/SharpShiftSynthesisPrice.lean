import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftSynthesisRetained

/-! Shifted graph prices of capped and raised retained rows. -/

noncomputable section
open MeasureTheory Set QG.ScalarModel QG.Boson QG.Recognition QG.Spectral

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

set_option autoImplicit false

open private reached_wait_capped_power
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount

variable {H : Hilbert}

/-- An ordinary-energy cap at d becomes a cap at s + d for the exact shifted
resolution, with the corresponding bound at every nonnegative real order. -/
theorem response_shifted_capped_power {E : Spectrum H} (hE : E.nonnegative)
    {s d m : ℝ} (hs : 0 ≤ s) (hd : 0 ≤ d) (hm : 0 ≤ m) {v : H.E}
    (hv : E.P (Iic d) v = v) :
    (impulseShiftedEnergy E s).graphBound m v ((1 + (s + d))^m * ‖v‖) := by
  apply reached_wait_capped_power _ (impulseShiftedEnergy_nonnegative hE hs) (add_nonneg hs hd) hm
  change E.P ((fun e : ℝ => s + e) ⁻¹' Iic (s + d)) v = v
  have hSet : (fun e : ℝ => s + e) ⁻¹' Iic (s + d) = Iic d := by
    ext e
    simp only [mem_preimage, mem_Iic, add_le_add_iff_left]
  rwa [hSet]

/-- A row capped at C d with d ≤ C A^(5/3) costs a constant times
(A+s)^(5m/3) at shifted order m. A can be the original index or the
carrying index r, with the same constant. -/
theorem response_shifted_raised_row_price {E : Spectrum H} (hE : E.nonnegative)
    {s m C A d : ℝ} (hs : 0 ≤ s) (hm : 0 ≤ m) (hC : 0 ≤ C) (hA : 1 ≤ A)
    (hd : 0 ≤ d) (hRaised : d ≤ C * A^(5 / 3 : ℝ)) {v : H.E}
    (hv : E.P (Iic (C * d)) v = v) :
    (impulseShiftedEnergy E s).graphBound m v ((2 + C^2)^m * (A + s)^(5 * m / 3) * ‖v‖) := by
  obtain ⟨y, hy, hNorm⟩ := response_shifted_capped_power hE hs (mul_nonneg hC hd) hm hv
  refine ⟨y, hy, hNorm.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
  have hBase : 1 ≤ A + s := by linarith
  have hBelow : A + s ≤ (A + s)^(5 / 3 : ℝ) := by
    calc
      _ = (A + s)^(1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hBase (by norm_num)
  have hRatio : A^(5 / 3 : ℝ) ≤ (A + s)^(5 / 3 : ℝ) :=
    Real.rpow_le_rpow (by linarith) (le_add_of_nonneg_right hs) (by norm_num)
  have hD : C * d ≤ C^2 * (A + s)^(5 / 3 : ℝ) := by
    calc
      _ ≤ C * (C * (A + s)^(5 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left (hRaised.trans (mul_le_mul_of_nonneg_left hRatio hC)) hC
      _ = _ := by ring
  have hCap : 1 + (s + C * d) ≤ (2 + C^2) * (A + s)^(5 / 3 : ℝ) := by
    calc
      _ ≤ (A + s)^(5 / 3 : ℝ) + C^2 * (A + s)^(5 / 3 : ℝ) := by linarith only [hA, hBelow, hD]
      _ ≤ _ := by
        have h := Real.rpow_nonneg (show 0 ≤ A + s by linarith) (5 / 3 : ℝ)
        nlinarith only [h]
  calc
    _ ≤ ((2 + C^2) * (A + s)^(5 / 3 : ℝ))^m :=
      Real.rpow_le_rpow (by positivity) hCap hm
    _ = _ := by
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (by linarith : 0 ≤ A + s) _),
        ← Real.rpow_mul (by linarith : 0 ≤ A + s)]
      congr 2
      ring

variable {c : Constants} {x : Realized c}

/-- Apply the shifted cap price directly to any original retained row. -/
theorem responseRetained_shifted_row_ceiling (S : Sectors x.H) (C R₀ : ℝ)
    (patch : SpinShellObservable (ResponseRetainedRow → Prop)) (R : ℝ)
    (order : ResponseRetainedRow ≃ ℕ) (hF : x.F = S.fock c.hbar)
    {s m : ℝ} (hs : 0 ≤ s) (hm : 0 ≤ m) (v : x.H.E) (i : ResponseRetainedRow) :
    let u := responseRetainedVector S C R₀ patch R order v i
    (impulseShiftedEnergy x.F.energy s).graphBound m u
      ((1 + (s + responseRetainedRowCeiling c C i))^m * ‖u‖) :=
  response_shifted_capped_power (freeOrbit x.F c.quantum).positive hs (le_max_left _ _) hm
    (responseRetained_row_cap S C R₀ patch R order hF v i)

end QG.Scalar.Dynamics.Radiation
