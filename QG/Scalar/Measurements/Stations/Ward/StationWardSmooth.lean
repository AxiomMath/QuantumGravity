import QG.Scalar.Measurements.Stations.Ward.StationWardSources
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeHighLabels
import QG.ScalarModel.Amplitudes
import QG.Scalar.Geometry.Normalization.Vacuum
import QG.Scalar.Geometry.Flow.CutCompact
import QG.Scalar.Measurements.Area.Traces.Approx

/-! Smooth incident amplitudes and the extension of fixed label prices. -/

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet (x_sub xNorm_sub_le_add pair_sub_left)

set_option autoImplicit false

open private energy_weight from QG.Scalar.Measurements.Area.Traces.Approx

theorem stationWardIncidentSmooth {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {b : ℝ} {z : Label} {D : Diamond e b z}
    (W : StationEnergyFamily D true) (i : StationCompactSource D) :
    SmoothEnergy (W.incident i) := by
  intro m
  let a := W.incident i
  let v := W.v i.slab
  let low (k : Space3) : ℝ := if ‖k‖ ≤ 1 then bracket k ^ m else 0
  let high (k : Space3) : ℝ := if ‖k‖ ≤ 1 then 0 else -(Real.sqrt (c.hbar * ‖k‖))⁻¹
  have hLow : Measurable low := by
    exact Measurable.ite (measurableSet_le continuous_norm.measurable measurable_const)
      (by unfold bracket; fun_prop) measurable_const
  have hHigh : Measurable high := by
    exact Measurable.ite (measurableSet_le continuous_norm.measurable measurable_const)
      measurable_const (by fun_prop)
  have hSplit : xWeight m a = weightedAmp a low + weightedAmp (xWeight m v) high := by
    funext k
    by_cases hk : ‖k‖ ≤ 1
    · simp only [xWeight, weightedAmp, Pi.add_apply, low, high, ite_eq_left hk, zero_smul, add_zero]
    · change bracket k ^ m • (-((Real.sqrt (c.hbar * ‖k‖))⁻¹ • v k)) =
        low k • a k + high k • (bracket k ^ m • v k)
      simp only [low, high, ite_eq_right hk, zero_smul, zero_add, smul_neg, smul_smul, neg_mul,
        neg_smul, mul_comm (bracket k ^ m) (Real.sqrt (c.hbar * ‖k‖))⁻¹]
  have hWeighted {y : Amp} (hy : Amplitude y) {g : Space3 → ℝ} (hg : Measurable g)
      {B : ℝ} (hB : ∀ k, |g k| ≤ B) : Amplitude (weightedAmp y g) := by
    have hy₀ : X 0 y := by
      have hZero : xWeight 0 y = y := by
        funext k
        change bracket k ^ 0 • y k = y k
        rw [pow_zero, one_smul]
      simpa only [X, hZero] using hy
    exact (weighted_amplitude_of_X hy₀ hg (B := B)
      (fun k => by simpa only [pow_zero, mul_one] using hB k)).1
  change Amplitude (xWeight m a)
  rw [hSplit]
  apply amplitude_add
  · apply hWeighted (W.incident_valid i) hLow (B := (Real.sqrt 2)^m)
    intro k
    by_cases hk : ‖k‖ ≤ 1
    · have hbr : bracket k ≤ Real.sqrt 2 := by
        apply Real.sqrt_le_sqrt
        linarith only [pow_le_pow_left₀ (norm_nonneg k) hk 2]
      have hbr₀ : 0 ≤ bracket k := Real.sqrt_nonneg _
      simp only [low, ite_eq_left hk, abs_of_nonneg (pow_nonneg hbr₀ m)]
      exact pow_le_pow_left₀ hbr₀ hbr m
    · simp only [low, ite_eq_right hk, abs_zero]
      positivity
  · apply hWeighted ((W.core i.slab).1 m) hHigh (B := (Real.sqrt c.hbar)⁻¹)
    intro k
    by_cases hk : ‖k‖ ≤ 1
    · simp only [high, ite_eq_left hk, abs_zero]
      positivity
    · simp only [high, ite_eq_right hk, abs_neg]
      rw [abs_of_nonneg (by positivity)]
      exact inv_anti₀ (Real.sqrt_pos.2 c.quantum) (Real.sqrt_le_sqrt
        (le_mul_of_one_le_right c.quantum.le (lt_of_not_ge hk).le))

theorem stationWardApproxCost {c : Constants} {j : ℕ} {y : Amp} (hy : Amplitude y)
    {K : ℝ} (hK : 0 ≤ K)
    (price : ∀ w : Label, |(pairAmp (amplitude c.hbar w) y).im| ≤
      K * xNorm j (energyData c w))
    (w : Label) {a : Amp} (ha : Amplitude a) (smooth : SmoothEnergy a) :
    |(pairAmp (amplitude c.hbar w) y).im - (pairAmp a y).im| ≤
      K * xNorm j (energyData c w - toEnergy c a) := by
  obtain ⟨u, _, hU, hEnergy⟩ := flight_frame_time_high_labels c ha smooth
  have hAmp : Tendsto (fun n => ampLp (amplitude c.hbar (u n))) atTop (𝓝 (ampLp a)) :=
    tendsto_subtype_rng.mp hU
  have hPair : Tendsto (fun n => pairAmp (amplitude c.hbar (u n)) y) atTop (𝓝 (pairAmp a y)) :=
    pair_tendsto (fun n => amplitude_valid c.quantum (u n)) (fun _ => hy) ha hy hAmp tendsto_const_nhds
  have hLeft : Tendsto (fun n => |(pairAmp (amplitude c.hbar w) y).im -
      (pairAmp (amplitude c.hbar (u n)) y).im|) atTop
      (𝓝 |(pairAmp (amplitude c.hbar w) y).im - (pairAmp a y).im|) :=
    (tendsto_const_nhds.sub (Complex.continuous_im.continuousAt.tendsto.comp hPair)).abs
  let target := energyData c w - toEnergy c a
  let err (n : ℕ) := energyData c (u n) - toEnergy c a
  have hA : X j (toEnergy c a) := (energy_weight c (smooth (j+1))).1
  have hTarget : X j target := x_sub (QG.Canonical.CarrierLabels.smoothLabels c w j) hA
  have hRight : Tendsto (fun n => K * (xNorm j target + xNorm j (err n))) atTop
      (𝓝 (K * xNorm j target)) := by
    simpa only [err, add_zero] using
      ((tendsto_const_nhds (x := xNorm j target)).add (hEnergy j)).const_mul K
  apply le_of_tendsto_of_tendsto' hLeft hRight
  intro n
  have hDiff : energyData c (w - u n) = target - err n := by
    calc
      _ = energyData c w - energyData c (u n) := by
        funext k
        simp only [energyData, amplitude_sub_label, toEnergy, weightedAmp, Pi.sub_apply, smul_sub]
      _ = _ := by dsimp only [target, err]; abel
  have hPrice := price (w - u n)
  rw [amplitude_sub_label, pair_sub_left (amplitude_valid c.quantum w)
    (amplitude_valid c.quantum (u n)) hy, Complex.sub_im, hDiff] at hPrice
  exact hPrice.trans (mul_le_mul_of_nonneg_left
    (xNorm_sub_le_add hTarget (x_sub (QG.Canonical.CarrierLabels.smoothLabels c (u n) j) hA)) hK)

end QG.Scalar.Measurements.Stations
