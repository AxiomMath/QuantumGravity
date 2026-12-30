import QG.Scalar.Fields.Flight.Optics.FlightIncidentTest
import QG.Scalar.Fields.Flight.Optics.FlightAnnularDensity
import QG.Scalar.Fields.Flight.Optics.FlightIncidentCut

/-! Transpose the smooth Ward estimate to the full weighted energy cut. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- The constant in the estimate is independent of the inner cutoff.
It pays for both the bare and the inverse-square-root multiplier. -/
theorem flight_incident_dual (c : Constants) (j : ℕ) :
    ∃ K > (0:ℝ), ∀ {f : Amp}, Amplitude f → ∀ {D : ℝ}, 0 ≤ D →
      (∀ w : Label, |(pairAmp (amplitude c.hbar w) f).im| ≤ D * xNorm j (energyData c w)) →
      ∀ R > (0:ℝ),
        let g := {k : Space3 | c.hbar * ‖k‖ ≤ R}.indicator
          (weightAmp (fun k => 1 + (Real.sqrt (c.hbar * ‖k‖))⁻¹) f)
        Amplitude g ∧ normAmp g ≤ D * K * (1+R)^(j+1) := by
  obtain ⟨K,hK,hTest⟩ := flight_incident_test c j
  refine ⟨K,hK,?_⟩
  intro f hf D hD hPair R hR
  apply flight_incident_cut (c := c) hf hR (by positivity)
  intro y hy hAnn
  obtain ⟨hF,_,_,hBound⟩ := hTest R hR y hy hAnn
  obtain ⟨a,ha,hSupp⟩ := hAnn
  let F := weightAmp (fun k => 1 + (Real.sqrt (c.hbar * ‖k‖))⁻¹) y
  change Amplitude F at hF
  have hAnnF : ∀ᵐ k ∂volume, F k ≠ 0 → a ≤ ‖k‖ ∧ c.hbar * ‖k‖ ≤ R := by
    filter_upwards [hSupp] with k hk hne
    exact hk (fun h => hne (by simp [F,weightAmp,h]))
  obtain ⟨w,hw,hE⟩ := flight_annular_density c j hF ha hAnnF
  have hLim := hw.inner (𝕜 := ℂ) (tendsto_const_nhds (x := ampLp f))
  have hIm : Tendsto (fun n => |(pairAmp (amplitude c.hbar (w n)) f).im|) atTop
      (𝓝 |(pairAmp F f).im|) := by
    simp_rw [← ampLp_inner hF hf, ← ampLp_inner (amplitude_valid c.quantum (w _)) hf]
    exact ((Complex.continuous_im.tendsto _).comp hLim).abs
  calc
    _ ≤ D * xNorm j (toEnergy c F) :=
      le_of_tendsto_of_tendsto' hIm (hE.const_mul D) (fun n => hPair (w n))
    _ ≤ D * (K * (1+R)^(j+1) * normAmp y) := mul_le_mul_of_nonneg_left hBound hD
    _ = _ := by ring

end QG.Scalar.Fields
