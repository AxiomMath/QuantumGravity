import QG.Scalar.Fields.Newton.Readings.HighFlightDerivative
import QG.Scalar.Geometry.Dirichlet.VariationForcing
import QG.Scalar.Dynamics.Einstein.Opening.OpeningIntervalMotion

/-! The signed variation of the energy restricted to a measurable frequency set. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Geometry.Dirichlet
open QG.Canonical.BH.RegularFlow (coordinates)
open private xWeight_zero_eq from QG.Scalar.Geometry.Flow.AmplitudeCurve
open private frameCoordinates from QG.Scalar.Geometry.Dirichlet.PhaseRiesz
open private flight_frame_coordinates from QG.Scalar.Fields.Newton.Readings.HighFlightDerivative
open private annulus_indicator_valid from QG.Scalar.Fields.Newton.Spin.NewtonAnnulusStability
open private openingIndicator openingIndicator_ampLp
  from QG.Scalar.Dynamics.Einstein.Opening.OpeningIntervalMotion

set_option autoImplicit false

theorem broad_thin_variation {r T t D : ℝ} {grad : Amp → Amp} {z : Amp} {y : ℝ → Amp}
    (h : solves r grad z y T) (ht : |t| ≤ T) {V : Set Space3} (hV : MeasurableSet V)
    (hp : ∀ s ∈ uIcc (0:ℝ) t,
      |2 * (pairAmp (grad (y s)) (vectorField (V.indicator (y s)))).re| ≤ D) :
    normAmp (V.indicator (y t))^2 ≤ normAmp (V.indicator z)^2 + D * |t| := by
  let : InnerProductSpace ℝ RealFrameAmbient := InnerProductSpace.complexToReal
  have hT : 0 ≤ T := (abs_nonneg t).trans ht
  have hZero : (0 : ℝ) ∈ Icc (-T) T := ⟨neg_nonpos.mpr hT, hT⟩
  have hSeg : uIcc (0 : ℝ) t ⊆ Icc (-T) T := uIcc_subset_Icc hZero (abs_le.mp ht)
  let p (s : ℝ) := ampLp (V.indicator (y s))
  let f (s : ℝ) := normAmp (V.indicator (y s)) ^ 2
  let v (s : ℝ) := vectorField (grad (y s))
  let δ (s : ℝ) := -(2 * (pairAmp (grad (y s)) (vectorField (V.indicator (y s)))).re)
  have hLocal (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) t) : Amplitude (V.indicator (y s)) :=
    annulus_indicator_valid hV (by simpa only [X, xWeight_zero_eq] using (h.2 s (hSeg hs)).2.1 0)
  have hDeriv (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) t) :
      HasDerivWithinAt f (δ s) (uIcc (0 : ℝ) t) s := by
    have hsJ := hSeg hs
    have hv : Amplitude (v s) := by
      simpa only [v, xWeight_zero_eq] using ((h.2 s hsJ).2.2 0).1
    have hNear : ∀ᶠ q in 𝓝 s, Amplitude (y q) :=
      (solves_eventually_X h 0 hsJ).mono fun _ hq => by
        simpa only [X, xWeight_zero_eq] using hq
    have hAmbient : HasDerivAt (fun q => ampLp (y q)) (ampLp (v s)) s := by
      have hLift := (frameCoordinates.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
        (solves_coordinates_hasDerivAt h 0 s hsJ)
      change HasDerivAt (fun q => frameCoordinates (coordinates 0 (y q)))
        (frameCoordinates (coordinates 0 (v s))) s at hLift
      rw [flight_frame_coordinates hv] at hLift
      exact hLift.congr_of_eventuallyEq (hNear.mono fun _ hq => (flight_frame_coordinates hq).symm)
    have hCut : HasDerivAt p (ampLp (V.indicator (v s))) s := by
      have hLift := ((openingIndicator hV).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hAmbient
      change HasDerivAt (fun q => openingIndicator hV (ampLp (y q)))
        (openingIndicator hV (ampLp (v s))) s at hLift
      rw [openingIndicator_ampLp hV hv] at hLift
      exact hLift.congr_of_eventuallyEq (hNear.mono fun _ hq => (openingIndicator_ampLp hV hq).symm)
    have hPair : pairAmp (V.indicator (y s)) (V.indicator (v s)) =
        pairAmp (V.indicator (y s)) (v s) := by
      apply integral_congr_ae
      exact ae_of_all _ fun k => by by_cases hk : k ∈ V <;> simp [hk]
    have hSlope : 2 * (pairAmp (V.indicator (y s)) (V.indicator (v s))).re = δ s := by
      rw [hPair]
      dsimp only [v, δ]
      rw [vectorField_pair_skew, mul_neg]
    have hSquare : HasDerivAt (fun q => ‖p q‖ ^ 2)
        (2 * (⟪p s, ampLp (V.indicator (v s))⟫_ℂ).re) s := hCut.norm_sq
    have hSq : HasDerivAt (fun q => ‖p q‖ ^ 2) (δ s) s := by
      simpa only [p, ampLp_inner (hLocal s hs) (annulus_indicator_valid hV hv), hSlope] using hSquare
    refine hSq.hasDerivWithinAt.congr_of_mem (fun q hq => ?_) hs
    simp only [f, p, ampLp_norm (hLocal q hq)]
  have hBound (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) t) : ‖δ s‖ ≤ D := by
    simpa only [δ, Real.norm_eq_abs, abs_neg] using hp s hs
  have hMove := (convex_uIcc (𝕜 := ℝ) 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
    hDeriv hBound left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, sub_zero, Real.norm_eq_abs] at hMove
  have hInitialAE : V.indicator (y 0) =ᵐ[volume] V.indicator z :=
    h.1.mono fun k hk => by by_cases hMem : k ∈ V <;> simp [hMem, hk]
  have hInitial : normAmp (V.indicator (y 0)) = normAmp (V.indicator z) := by
    unfold normAmp
    rw [realFrame_pair_congr hInitialAE hInitialAE]
  have hUpper := (le_abs_self _).trans hMove
  dsimp only [f] at hUpper
  rw [hInitial] at hUpper
  exact sub_le_iff_le_add'.mp hUpper

end QG.Scalar.Dynamics.Radiation
