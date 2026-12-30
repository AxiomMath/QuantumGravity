import QG.Scalar.Fields.Newton.Readings.HighFiniteArc
import QG.Scalar.Fields.Newton.Evolution.HighFiniteConservation
import QG.Scalar.Fields.Newton.Evolution.HighLiveCollar
import QG.Scalar.Fields.Newton.Angular.HighPriceShell

/-! An interior extension of a finite physical flight stays in the incident
energy collar of its fixed signed live interaction. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Scalar.Laboratory Geometry.Dirichlet
open Canonical.SmallBranch (coordinates_congr)
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open QG.Scalar.Geometry (xNorm_eq_of_ae)
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private strongFree_weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private weakHilbert weakNorm weakNorm_physical from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

/-- After a clock threshold uniform over incident data, the clamped flight
has the exact entrance value, both label continuities and the signed
Hamilton equation on the requested interval. Its radius and energy collar
hold at every date of the extension. -/
theorem high_finite_live {c : Constants} {A : CollisionData}
    (S : RadialRegistration.Selection c A) {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ}
    (trial : ChosenTrial S.fit completedSectors bits ℓ C₀) :
    ∀ᶠ L : ℝ in atTop,
      ∀ {B : Finset ℕ} {r τ : ℝ} {x : Amp} {y : ℝ → Amp} {grad : Amp → Amp}
        {V : ↥freeSpace → ℝ},
      let e₀ := xNorm 0 (toEnergy c x)^2
      let a (f : Amp) := ∑ i ∈ B, newtonSignedValue S.design trial.stages f L i
      let H (p : ↥freeSpace) := strongFree p + V p
      L^(99/100:ℝ) ≤ L*e₀ → HighLive (c.mass*S.blocks.a) (L*e₀) B →
      0 ≤ τ → r ≤ Real.sqrt (c.mass*S.blocks.a)/4 →
      Amplitude x → (∀ p, Amplitude (weightAmp (labelWeight p) x)) →
      X 2 (toEnergy c x) → y 0 = toEnergy c x →
      HighPhasePrice {p : ↥freeSpace | ‖p‖ ≤ r} H →
      (∀ b p, H (newtonTranslate b p) = H p) →
      (∀ {f : Amp}, Amplitude f → ∀ hf : X 2 (toEnergy c f), V (trialStrongPoint hf) = a f) →
      NewtonFinitePath H r τ (toEnergy c x) y grad →
      ∃ T ∈ Ioc τ (τ + 1), ∃ z : ℝ → Amp,
        z 0 = toEnergy c x ∧
        (∀ s, |s| ≤ τ → z s = y s) ∧
        (∀ s, ∃ q, |q| ≤ (τ + T) / 2 ∧ z s = y q) ∧
        (∀ s, SmoothEnergy (z s) ∧ Amplitude (toAmp c (z s))) ∧
        (∀ s p, Amplitude (weightAmp (labelWeight p) (toAmp c (z s)))) ∧
        Continuous (fun s => ampLp (toAmp c (z s))) ∧
        (∀ p, Continuous (fun s => ampLp (weightAmp (labelWeight p) (toAmp c (z s))))) ∧
        (∀ s, xNorm 2 (z s) < r) ∧
        (∀ s, L*xNorm 0 (z s)^2 ∈ Icc (31/32*(L*e₀)) (33/32*(L*e₀))) ∧
        (∀ s, flux (z s) = flux (toEnergy c x) ∧
          xNorm 0 (z s)^2 + a (toAmp c (z s)) = e₀ + a (toAmp c (toEnergy c x))) ∧
        ∀ s, |s| ≤ τ → HighArcAt c L z a s (newtonSignedLabel c (grad (z s) - z s)) := by
  filter_upwards [high_live_collar S trial] with L collar
  intro B r τ x y grad V e₀ a H hClock hLive hτ hr hx hxWeighted hxEnergy hInit
    hPrice hInv hV hPath
  obtain ⟨T₀, hτT₀, hSolve₀, hInside₀, K, hK, hGrad₀⟩ :=
    hPrice.shell c hτ hx (hxWeighted 0) hxEnergy hPath
  let T := min T₀ (τ + 1)
  have hτT : τ < T := lt_min hτT₀ (lt_add_one _)
  have hLe : T ≤ T₀ := min_le_left _ _
  have hSolve : solves (r+1) grad (toEnergy c x) y T :=
    ⟨hSolve₀.1,fun s hs => hSolve₀.2 s (abs_le.mp ((abs_le.mpr hs).trans hLe))⟩
  have hInside := fun s (hs : |s| ≤ T) => hInside₀ s (hs.trans hLe)
  have hGrad := fun s (hs : |s| ≤ T) => hGrad₀ s (hs.trans hLe)
  let U := (τ + T) / 2
  have hτU : τ < U := by dsimp only [U]; linarith
  have hUT : U < T := by dsimp only [U]; linarith
  have hU : 0 ≤ U := hτ.trans hτU.le
  have hPathU : NewtonFinitePath H r U (toEnergy c x) y grad :=
    ⟨⟨T, hUT, hSolve, hInside⟩, hPath.gradient⟩
  obtain ⟨_, _, motion⟩ := newton_first_motion c hK
  have hMotion := motion (hτ.trans hτT.le) hx (hxWeighted 1) le_rfl hxEnergy hSolve hGrad
  have hSmooth (s : ℝ) (hs : |s| ≤ U) : SmoothEnergy (y s) :=
    (hSolve.2 s (abs_le.mp (hs.trans hUT.le))).2.1
  have hVal {f : Amp} (hf : Amplitude f) (hf₂ : X 2 (toEnergy c f)) :
      H (trialStrongPoint hf₂) = normAmp (toEnergy c f)^2 + a f := by
    dsimp only [H]
    rw [strongFree_weakNorm, weakNorm_physical, hV hf hf₂]
  have hPhysical (s : ℝ) (hs : |s| ≤ U) :
      H (newtonPoint (y s)) = xNorm 0 (y s)^2 + a (toAmp c (y s)) := by
    have hy := hSmooth s hs 2
    have hRound := toEnergy_toAmp c (y s)
    have hf₂ := x_of_ae hy hRound.symm
    have hPoint : trialStrongPoint hf₂ = newtonPoint (y s) := by
      rw [newton_point_eq hy]
      exact Subtype.ext (coordinates_congr hf₂ hy hRound)
    rw [← hPoint, hVal (hMotion s (hs.trans_lt hUT)).1 hf₂, ← xNorm_zero_eq_normAmp,
      xNorm_eq_of_ae 0 hRound]
  have hZero : |(0 : ℝ)| ≤ τ := abs_zero.trans_le hτ
  have hConserve (s : ℝ) (hs : |s| ≤ U) :
      xNorm 0 (y s)^2 + a (toAmp c (y s)) = xNorm 0 (y 0)^2 + a (toAmp c (y 0)) := by
    rw [← hPhysical s hs, ← hPhysical 0 (hZero.trans hτU.le), hInit]
    exact (high_finite_conservation hPathU hPrice.1 hInv s hs).2
  have hCont : ContinuousOn (fun s => xNorm 0 (y s)) (Icc (-U) U) := by
    have hWeak : Continuous weakNorm := weakHilbert.continuous.norm
    have hPoint : ContinuousOn (fun s => newtonPoint (y s)) (Icc (-U) U) := by
      intro s hs
      have hsT := abs_le.mp ((abs_le.mpr hs).trans hUT.le)
      exact (newton_point_derivative
        (solves_coordinates_hasDerivAt hSolve 2 s hsT)).continuousAt.continuousWithinAt
    refine (hWeak.comp_continuousOn hPoint).congr ?_
    intro s hs
    change xNorm 0 (y s) = weakNorm (newtonPoint (y s))
    rw [newton_point_eq (hSmooth s (abs_le.mpr hs) 2),
      weakNorm_physical, xNorm_zero_eq_normAmp]
  have hCollar := collar hClock hLive hU y (by rw [hInit]) hCont
    (fun s hs => ⟨hSmooth s hs, (hMotion s (hs.trans_lt hUT)).1,
      (hMotion s (hs.trans_lt hUT)).2.1, (hInside s (hs.trans hUT.le)).le.trans hr⟩) hConserve
  obtain ⟨z, hEq, hClamp, hz, hzWeighted, hzCont, hzWeightedCont, hArc⟩ :=
    high_finite_arc c L hτ hτT hPrice.1 hVal hSolve hx (hxWeighted 1) hxEnergy hK hGrad
      (fun s _ => (hPath.gradient s).2)
  refine ⟨T, ⟨hτT,min_le_right _ _⟩, z, (hEq 0 hZero).trans hInit, hEq, hClamp, hz, hzWeighted,
    hzCont, hzWeightedCont, ?_, ?_, ?_, hArc⟩
  · intro s
    obtain ⟨q, hq, he⟩ := hClamp s
    rw [he]
    exact hInside q (hq.trans hUT.le)
  · intro s
    obtain ⟨q, hq, he⟩ := hClamp s
    rw [he]
    exact hCollar q hq
  · intro s
    obtain ⟨q,hq,he⟩ := hClamp s
    rw [he]
    refine ⟨(high_finite_conservation hPathU hPrice.1 hInv q hq).1,?_⟩
    simpa only [hInit,e₀] using hConserve q hq

end QG.Scalar.Fields
