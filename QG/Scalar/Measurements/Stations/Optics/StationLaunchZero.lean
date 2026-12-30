import QG.Scalar.Measurements.Stations.Optics.StationLaunchZeroMode
import QG.Scalar.Measurements.Stations.AngularModes.StationSphericalLabel
import QG.Scalar.Measurements.Stations.Optics.StationLaunchParseval
import QG.Scalar.Measurements.Stations.Optics.StationLaunchDipole
import QG.Scalar.Fields.Flight.Instruments.FlightLines

/-! The compact launch dual annihilates every spherical centre. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Scalar.Laboratory
open QG.Scalar.Barriers (modes)
open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem launchZero_monopole_curl (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    StationEquatorFamily D → StationSphericalWard D →
    ∀ {w : Label} {v : ℝ → ℂ}, amplitude c.hbar w = BH.mode modes scalarMonopoleMode v →
    ∀ {Y : Function3}, ContDiff ℝ ∞ Y → ∀ a ∈ D.patch,
      stationLaunchCurl D Y (faceWardVariation D w).1 a = 0 := by
  intro D E hWard w v hAmp Y hY a ha
  have hSmooth (n : Space3) (_ : ‖n‖ = 1) :
      ContDiffAt ℝ ∞ (faceWardVariation D w).1 (radialMap D.q a n) := by
    obtain ⟨J,R,A,hR,hA,hEq⟩ := E.probeGreen w
    rw [← hEq]
    have hDate : radialMap D.q a n ∈ Prod.fst ⁻¹' D.slab := P.date a ⟨ha.1,ha.2.1⟩
    have hOpen : IsOpen (Prod.fst ⁻¹' D.slab : Set Four) :=
      D.regular.1.preimage continuous_fst
    exact contDiffAt_infty.mpr fun m =>
      ((hA.1 m).1.sub (hR.1 m).1).contDiffAt (hOpen.mem_nhds hDate)
  have hDip := stationLaunchDipole P hχ hz E w a ha
  have hSeries := stationLaunchParseval D ha hSmooth hDip hY
  have hOdd := stationLaunchZero_odd P hχ hz E hWard hAmp a ha
  have hTerm (j : ModeIndex) :
      stationOddColumn modes Y j * stationProbeCurl D modes j (faceWardVariation D w).1 a = 0 := by
    by_cases hj : j.type = .odd
    · rw [hOdd j hj, mul_zero]
    · simp only [stationOddColumn, ite_eq_right hj, zero_mul]
  have hScaled : a.2^3 / Real.sqrt (c.gamma*c.hbar) *
      stationLaunchCurl D Y (faceWardVariation D w).1 a / D.k a = 0 := by
    have hZeroSeries : HasSum (fun _ : ModeIndex => (0 : ℝ)) 0 := hasSum_zero
    exact hSeries.unique (hZeroSeries.congr_fun hTerm)
  have hRadius := (D.chart.2.2.2 a ha).2.1
  have hk := (D.chart.2.2.2 a ha).1
  have hCoef : 0 < a.2^3 / Real.sqrt (c.gamma*c.hbar) :=
    div_pos (pow_pos hRadius _) (Real.sqrt_pos.2 (mul_pos (QG.Geometry.gamma_pos c) c.quantum))
  exact (mul_eq_zero.mp ((div_eq_zero_iff.mp hScaled).resolve_right hk.ne')).resolve_left hCoef.ne'

/-- A smooth compact launch dual has vanishing pairing against every spherical centre. -/
theorem stationLaunchZero {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}
    (P : QG.Scalar.Laboratory.SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    StationEquatorFamily D → StationSphericalWard D →
    ∀ {g : Amp}, Amplitude g →
    ∀ {f : QuotientPoint → ℝ}, tsupport f ⊆ D.patch →
    ∀ {Y : Function3}, ContDiff ℝ ∞ Y →
    (∀ w : Label, 2 * (pairAmp (amplitude c.hbar w) g).im =
      ∫ a, f a * stationLaunchCurl D Y (QG.Scalar.Laboratory.faceWardVariation D w).1 a) →
    Fields.FlightZeroMean g := by
  intro D E hWard g hg f hf Y hY hDual
  apply stationLaunchZero_screen hg
  apply stationSpherical_tests hg scalarMonopoleMode
  intro v hv hc hs
  obtain ⟨_,w,hw⟩ := stationSpherical_label c scalarMonopoleMode hv hc hs
  have hCurl := launchZero_monopole_curl P hχ hz E hWard hw hY
  have hIntegrand (a : QuotientPoint) : f a * stationLaunchCurl D Y (faceWardVariation D w).1 a = 0 := by
    by_cases ha : a ∈ D.patch
    · rw [hCurl a ha, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport (fun hs => ha (hf hs)), zero_mul]
  have hPair := hDual w
  rw [hw] at hPair
  simp only [hIntegrand, integral_zero] at hPair
  exact (mul_eq_zero.mp hPair).resolve_left (by norm_num)

end QG.Scalar.Measurements.Stations
