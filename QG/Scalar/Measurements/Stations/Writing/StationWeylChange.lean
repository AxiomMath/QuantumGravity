import QG.Scalar.Measurements.Stations.Writing.StationCountSlice
import QG.Scalar.Measurements.Stations.Writing.StationWeylPlane

/-! Changing a Weyl label on a reached vacuum column. -/

noncomputable section

open QG.ScalarModel QG.Boson QG.Witness

namespace QG.Scalar.Measurements.Stations

open private stationWeylPlane_mul from QG.Scalar.Measurements.Stations.Writing.StationWeylPlane
open private ordinary_phase_price from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPrecursorSwapComparison
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false

/-- The displacement of the label difference costs one power of time.
The Weyl phase contributes a separate term quadratic in time. -/
theorem StationWeylCost.change {H K Y : Hilbert} {S : Sectors H}
    {J : Split H K Y} {A : Op Y} {C : ℝ} (h : StationWeylCost S J A C)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) (z : K.E) (t : ℝ) :
    let v := A (J.pair S.vac z)
    ‖stationWeyl S J (t • f) v - stationWeyl S J (t • g) v‖ ≤
      ((C+‖A‖) * |t| + ‖A‖*normAmp g*t^2) * normAmp (f-g) * ‖z‖ := by
  intro v
  let W := stationWeyl S J
  let q := t • g
  let d := t • (f-g)
  let ω := ordinaryPhase q d
  have hd : Amplitude (f-g) := amplitude_sub hf hg
  have hq : Amplitude q := Fields.line_valid hg t
  have hDiff : Amplitude d := Fields.line_valid hd t
  have hSum : q + d = t • f := by
    dsimp only [q, d]
    rw [smul_sub]
    abel
  have hMul : W q (W d v) = ω • W (t • f) v := by
    rw [← hSum]
    exact stationWeylPlane_mul S J hq hDiff v
  have hPhase : ‖ω‖ = 1 := by
    simp [ω, ordinaryPhase, Complex.norm_exp, Complex.mul_re]
  have hPhaseBound : ‖ω - 1‖ ≤ normAmp g * normAmp (f-g) * t^2 := by
    calc
      _ ≤ normAmp (t • g) * normAmp (t • (f-g)) := ordinary_phase_price q d hq hDiff
      _ = _ := by
        rw [normAmp_real_smul t hg, normAmp_real_smul t hd, ← sq_abs t]
        ring
  have hContract (u : Y.E) : ‖W q u‖ ≤ ‖u‖ := by
    have hn : ‖W q‖ ≤ 1 := (pullNorm J.left.toOperation _).trans
      (S.displacement q).toLinearIsometry.norm_toContinuousLinearMap_le
    calc
      _ ≤ ‖W q‖ * ‖u‖ := (W q).le_opNorm u
      _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right hn (norm_nonneg u)
      _ = _ := one_mul _
  have hV : ‖v‖ ≤ ‖A‖ * ‖z‖ := by
    simpa only [v, pairNorm, S.vac_norm, one_mul] using A.le_opNorm (J.pair S.vac z)
  have hMove : ‖W d v - v‖ ≤ (C+‖A‖) * normAmp (f-g) * ‖z‖ * |t| := h.vacuum hd z t
  have hExpand : ω • (W (t • f) v - W q v) =
      W q (W d v - v) - (ω - 1) • W q v := by
    rw [smul_sub, ← hMul, map_sub, sub_smul, one_smul]
    abel
  calc
    _ = ‖ω • (W (t • f) v - W q v)‖ := by rw [norm_smul, hPhase, one_mul]
    _ ≤ ‖W q (W d v - v)‖ + ‖ω - 1‖ * ‖W q v‖ := by
      rw [hExpand]
      simpa only [norm_smul] using norm_sub_le (W q (W d v - v)) ((ω - 1) • W q v)
    _ ≤ (C+‖A‖) * normAmp (f-g) * ‖z‖ * |t| +
        (normAmp g * normAmp (f-g) * t^2) * (‖A‖ * ‖z‖) := by
      have hn : 0 ≤ normAmp g := Real.sqrt_nonneg _
      have hm : 0 ≤ normAmp (f-g) := Real.sqrt_nonneg _
      exact add_le_add ((hContract _).trans hMove)
        (mul_le_mul hPhaseBound ((hContract v).trans hV) (norm_nonneg _) (by positivity))
    _ = _ := by ring

end QG.Scalar.Measurements.Stations
