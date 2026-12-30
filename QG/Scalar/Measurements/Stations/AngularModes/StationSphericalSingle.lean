import QG.Scalar.Measurements.Area.Traces.Modes
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureScreenCoordinates
import QG.Canonical.StationPlacement

/-! A single screen coordinate determines the Cartesian angular mode. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Scalar.Laboratory QG.Scalar.Records
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open Barriers (modes)
open private dialScreenPoint from QG.Scalar.Laboratory.Dials.DialOrderedSector
open private synth rep synth_chart_ae ae_cart_of_ae_polar from QG.Scalar.Measurements.Area.Traces.Modes
open private tipChart_factor tipFactor tipFactor_ne_zero from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureScreenPolar
open private tip_polar_radius from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureTipMomentum
open private polarPoint from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalAngularTranslation

set_option autoImplicit false

theorem stationSpherical_single {f : Amp} (hf : Amplitude f) (j : ModeIndex)
    (h : ∀ i : ModeIndex, i ≠ j → areaEnclosureScreenCoordinates 0 (dialScreenPoint f hf) i = 0) :
    ∃ r : ℝ → ℂ, f =ᵐ[volume] fun p i =>
      r ‖p‖ * (BH.angularFiber modes j (Canonical.StationPlacement.direction p) i : ℂ) := by
  let u := areaEnclosureScreenCoordinates 0 (dialScreenPoint f hf) j
  have hSynth : synth 0 j u = dialScreenPoint f hf := by
    apply (areaEnclosureScreenCoordinates 0).injective
    rw [synth,LinearIsometryEquiv.apply_symm_apply]
    refine lp.ext (funext fun i => ?_)
    by_cases hi : i = j
    · subst i
      exact lp.single_apply_self (E := fun _ : ModeIndex => AreaRadialLp) 2 j u
    · rw [lp.single_apply_ne _ _ _ hi,h i hi]
  have hRep : f =ᵐ[volume] rep (synth 0 j u) := by
    rw [hSynth]
    exact (frameRep_ampLp hf).symm
  let r (s : ℝ) : ℂ := if hs : 0 < s then (-Complex.I * (s : ℂ))⁻¹ * u ⟨s,hs⟩ else 0
  refine ⟨r,hRep.trans ?_⟩
  apply ae_cart_of_ae_polar
  filter_upwards [synth_chart_ae 0 j u] with q hq
  have hRadius := tip_polar_radius q
  have hDirection : Canonical.StationPlacement.direction (polarPoint q) = q.1.val := by
    rw [Canonical.StationPlacement.direction,hRadius]
    change q.2.val⁻¹ • (q.2.val • q.1.val) = _
    rw [smul_smul,inv_mul_cancel₀ q.2.property.ne',one_smul]
  have hRadial : r q.2.val = (tipFactor 0 q)⁻¹ * u q.2 := by
    have hPositive : 0 < q.2.val := q.2.property
    dsimp only [r]
    rw [dite_eq_left hPositive]
    simp only [tipFactor,zero_mul,Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one]
  have hPolar := congrArg (fun v : RealFrameFibre => (tipFactor 0 q)⁻¹ • v) hq
  rw [tipChart_factor,smul_smul,inv_mul_cancel₀ (tipFactor_ne_zero 0 q),one_smul,
    smul_smul,← hRadial] at hPolar
  funext i
  rw [hRadius,hDirection]
  exact congrArg (fun v : RealFrameFibre => v i) hPolar

end QG.Scalar.Measurements.Stations
