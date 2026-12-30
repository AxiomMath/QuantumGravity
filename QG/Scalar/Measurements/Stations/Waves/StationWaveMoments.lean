import QG.Scalar.Measurements.Stations.Waves.StationWaveFourierSum
import QG.Scalar.Measurements.Stations.Waves.StationWavePaths
import QG.Scalar.Measurements.Stations.Waves.StationWaveSwitch

/-! Time moments of the physical switch on the fixed time period. -/

noncomputable section
open MeasureTheory Set QG.ScalarModel.Null
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The radial Fourier coefficients, in the same time coordinate as the wave. -/
def stationWaveCoeff {a l : ℝ} (ha : a < l)
    (h : ModeIndex → ℝ → Lp ℝ 2 (volume : Measure ℝ)) (i : ModeIndex × ℤ) :
    Lp ℂ 2 (volume : Measure ℝ) :=
  Records.clockColumnCoeffOn ha (stationWaveComplex ∘ h i.1) i.2

/-- Squared source norm on a single harmonic and time frequency. -/
def stationWaveCost (x : ModeIndex × ℤ → Lp ℂ 2 (volume : Measure ℝ))
    (i : ModeIndex × ℤ) : ℝ :=
  ‖x i‖^2 / (1+(i.1.degree:ℝ))

/-- Both moments use the full period and require only the switch support to lie in the strip. -/
theorem stationWaveMoments_on {a l b t r : ℝ} (ha : a < l) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hs : tsupport g ⊆ Ioo a l) (ht : tsupport g ⊆ Ioo t (b-r))
    {u v : ℝ × ℝ → ℝ} {F : ℕ → Profile} {J : ModeIndex → ℝ × ℝ → ℝ}
    {U : ModeIndex → ℕ → ℝ → Lp ℝ 2 (volume : Measure ℝ)}
    (hU : ∀ m, StationWavePaths b t r 9 u v m (J m) (fun i => F i m) (U m))
    {N : ℕ} {C Q : ℝ}
    (hBound : ∀ j ≤ 9, let f := fun m : ModeIndex =>
      (∫ s : ℝ, ‖iteratedDeriv j (stationWaveSwitch g (U m)) s‖^2) / (1+(m.degree:ℝ))
      Summable f ∧ (∑' m, f m) ≤ C * (N:ℝ)^(2*j) * Q) :
    let h := fun m => stationWaveSwitch g (U m)
    let f := stationWaveCost (stationWaveCoeff ha h)
    let w := fun i : ModeIndex × ℤ => (Records.dialCenteredFreq (l-a) i.2)^18 * f i
    (∀ m, Continuous (h m)) ∧ (Summable f ∧ (∑' i, f i) ≤ C * Q) ∧
      (Summable w ∧ (∑' i, w i) ≤ C * (N:ℝ)^18 * Q) := by
  intro h f w
  obtain ⟨_,_,hSwitch⟩ := stationWaveSwitch_bounds (d := 9) hg hc
  have hReg (m : ModeIndex) := hSwitch isOpen_Ioo ht (U m)
    (hU m).continuous (hU m).derivative
  have hTime (m : ModeIndex) (j : ℕ) (hj : j ≤ 9) :
      tsupport (iteratedDeriv j (h m)) ⊆ Ioo a l :=
    ((hReg m).2 j hj).1.trans hs
  have hMoment (j : ℕ) (hj : j ≤ 9) :=
    stationWaveFourierSum ha h (fun m => 1+(m.degree:ℝ)) (fun _ => by positivity)
      (fun m => (hReg m).1) hTime j hj (hBound j hj)
  refine ⟨fun m => (hReg m).1.continuous,?_,?_⟩
  · unfold f stationWaveCost stationWaveCoeff
    simpa only [Nat.mul_zero, pow_zero, one_mul, mul_one] using hMoment 0 (by decide)
  · simpa only [show 2*9 = (18:ℕ) from rfl, w, f, stationWaveCost, stationWaveCoeff,
      ← mul_div_assoc] using hMoment 9 le_rfl

/-- The same bound covers the zeroth and eighteenth moments for any
period within the strip containing the support of the switch. -/
theorem stationWaveMoments {a l b t r : ℝ} (ha : a < l) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hs : tsupport g ⊆ Ioo a l) (ht : Ioo a l ⊆ Ioo t (b-r))
    {u v : ℝ × ℝ → ℝ} {F : ℕ → Profile} {J : ModeIndex → ℝ × ℝ → ℝ}
    {U : ModeIndex → ℕ → ℝ → Lp ℝ 2 (volume : Measure ℝ)}
    (hU : ∀ m, StationWavePaths b t r 9 u v m (J m) (fun i => F i m) (U m))
    {N : ℕ} {C Q : ℝ}
    (hBound : ∀ j ≤ 9, let f := fun m : ModeIndex =>
      (∫ s : ℝ, ‖iteratedDeriv j (stationWaveSwitch g (U m)) s‖^2) / (1+(m.degree:ℝ))
      Summable f ∧ (∑' m, f m) ≤ C * (N:ℝ)^(2*j) * Q) :
    let h := fun m => stationWaveSwitch g (U m)
    let f := stationWaveCost (stationWaveCoeff ha h)
    let w := fun i : ModeIndex × ℤ => (Records.dialCenteredFreq (l-a) i.2)^18 * f i
    (∀ m, Continuous (h m)) ∧ (Summable f ∧ (∑' i, f i) ≤ C * Q) ∧
      (Summable w ∧ (∑' i, w i) ≤ C * (N:ℝ)^18 * Q) := by
  exact stationWaveMoments_on ha hg hc hs (hs.trans ht) hU hBound

end QG.Scalar.Measurements.Stations
