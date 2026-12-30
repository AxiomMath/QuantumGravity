import QG.ScalarModel.Shares
import Mathlib.Tactic.Module

/-! Transfer true-cut estimates to the two parts of each pulse column. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open ScalarModel

set_option autoImplicit false

variable {H : Hilbert}

def stationPulsePlus (F : Unitary H H) (v : H.E) := (2:ℂ)⁻¹ • (v + F v)

def stationPulseMinus (F : Unitary H H) (v : H.E) := (2:ℂ)⁻¹ • (v - F v)

theorem stationPulseParts (F : Unitary H H) (E : Op H) (v x y z : H.E)
    (t : ℝ) {σ r : ℝ} (hσ : 0 ≤ σ)
    (hp : ‖E v - ((2*(t:ℂ)) • F x + (2*(t:ℂ)^2) • F y +
      (2*Complex.I*(t:ℂ)^2) • F z)‖ ≤ r)
    (hq : ‖E (F v) - ((-(2*(t:ℂ))) • x - (2*(t:ℂ)^2) • y +
      (2*Complex.I*(t:ℂ)^2) • z)‖ ≤ r)
    (hx : σ * ‖E x - (2*(t:ℂ)) • F z‖ ≤ r)
    (hx' : σ * ‖E (F x) - (-(2*(t:ℂ))) • z‖ ≤ r)
    (hy : σ^2 * ‖E y‖ ≤ r) (hy' : σ^2 * ‖E (F y)‖ ≤ r)
    (hz : σ^2 * ‖E z‖ ≤ r) (hz' : σ^2 * ‖E (F z)‖ ≤ r) :
    let p := stationPulsePlus F v
    let q := stationPulseMinus F v
    let xp := stationPulsePlus F x
    let xm := stationPulseMinus F x
    let yp := stationPulsePlus F y
    let ym := stationPulseMinus F y
    let zp := stationPulsePlus F z
    let zm := stationPulseMinus F z
    ‖E p - ((-(2*(t:ℂ))) • xm - (2*(t:ℂ)^2) • ym +
      (2*Complex.I*(t:ℂ)^2) • zp)‖ ≤ r ∧
    ‖E q - ((2*(t:ℂ)) • xp + (2*(t:ℂ)^2) • yp -
      (2*Complex.I*(t:ℂ)^2) • zm)‖ ≤ r ∧
    σ * ‖E xp - (-(2*(t:ℂ))) • zm‖ ≤ r ∧
    σ * ‖E xm - (2*(t:ℂ)) • zp‖ ≤ r ∧
    σ^2 * ‖E yp‖ ≤ r ∧ σ^2 * ‖E ym‖ ≤ r ∧
    σ^2 * ‖E zp‖ ≤ r ∧ σ^2 * ‖E zm‖ ≤ r := by
  have hAverage {u w : H.E} {c : ℝ} (hc : 0 ≤ c) (hu : c * ‖u‖ ≤ r) (hw : c * ‖w‖ ≤ r) :
      c * ‖(2 : ℂ)⁻¹ • (u + w)‖ ≤ r ∧ c * ‖(2 : ℂ)⁻¹ • (u - w)‖ ≤ r := by
    have hBound {a : H.E} (ha : ‖a‖ ≤ ‖u‖ + ‖w‖) : c * ‖(2 : ℂ)⁻¹ • a‖ ≤ r := by
      calc
        _ = (2 : ℝ)⁻¹ * (c * ‖a‖) := by rw [norm_smul, norm_inv, Complex.norm_ofNat, mul_left_comm]
        _ ≤ (2 : ℝ)⁻¹ * (c * ‖u‖ + c * ‖w‖) := by
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha hc) (by norm_num)
        _ ≤ r := by linarith only [hu, hw]
    exact ⟨hBound (norm_add_le _ _), hBound (norm_sub_le _ _)⟩
  let l := 2 * (t : ℂ)
  let m := 2 * (t : ℂ)^2
  let n := 2 * Complex.I * (t : ℂ)^2
  let vError := E v - (l • F x + m • F y + n • F z)
  let FvError := E (F v) - ((-l) • x - m • y + n • z)
  let xError := E x - l • F z
  let FxError := E (F x) - (-l) • z
  have hVPairs := hAverage (u := vError) (w := FvError) (c := 1) zero_le_one
    (by simpa only [one_mul] using hp) (by simpa only [one_mul] using hq)
  simp only [one_mul] at hVPairs
  have hXPairs := hAverage (u := xError) (w := FxError) hσ hx hx'
  have hVPlus :
      E (stationPulsePlus F v) - ((-l) • stationPulseMinus F x - m • stationPulseMinus F y +
        n • stationPulsePlus F z) = (2 : ℂ)⁻¹ • (vError + FvError) := by
    simp only [stationPulsePlus, stationPulseMinus, vError, FvError, map_smul, map_add]
    module
  have hVMinus :
      E (stationPulseMinus F v) - (l • stationPulsePlus F x + m • stationPulsePlus F y -
        n • stationPulseMinus F z) = (2 : ℂ)⁻¹ • (vError - FvError) := by
    simp only [stationPulsePlus, stationPulseMinus, vError, FvError, map_smul, map_sub]
    module
  have hXPlus :
      E (stationPulsePlus F x) - (-l) • stationPulseMinus F z = (2 : ℂ)⁻¹ • (xError + FxError) := by
    simp only [stationPulsePlus, stationPulseMinus, xError, FxError, map_smul, map_add]
    module
  have hXMinus :
      E (stationPulseMinus F x) - l • stationPulsePlus F z = (2 : ℂ)⁻¹ • (xError - FxError) := by
    simp only [stationPulsePlus, stationPulseMinus, xError, FxError, map_smul, map_sub]
    module
  have hSquared (u : H.E) (hu : σ^2 * ‖E u‖ ≤ r) (hw : σ^2 * ‖E (F u)‖ ≤ r) :
      σ^2 * ‖E (stationPulsePlus F u)‖ ≤ r ∧ σ^2 * ‖E (stationPulseMinus F u)‖ ≤ r := by
    simpa only [stationPulsePlus, stationPulseMinus, map_smul, map_add, map_sub] using
      hAverage (sq_nonneg σ) hu hw
  obtain ⟨hyPlus, hyMinus⟩ := hSquared y hy hy'
  obtain ⟨hzPlus, hzMinus⟩ := hSquared z hz hz'
  exact ⟨by rw [hVPlus]; exact hVPairs.1, by rw [hVMinus]; exact hVPairs.2,
    by rw [hXPlus]; exact hXPairs.1, by rw [hXMinus]; exact hXPairs.2,
    hyPlus, hyMinus, hzPlus, hzMinus⟩

end QG.Scalar.Measurements.Stations
