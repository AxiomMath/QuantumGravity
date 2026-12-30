import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationDual
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationScreen
import QG.Scalar.Fields.Returns.Closing.RareReturnWickSplit

/-! The Fourier amplitude of a continuous real functional on the screen
and its weighted bounds from tests in the multiplier domain. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open private riesz riesz_apply from QG.Scalar.Fields.Returns.Closing.RareReturnWickSplit

set_option autoImplicit false

local notation "E" => (screenSpace : Type)

/-- The amplitude representative of the real Riesz vector. -/
def orbitRiesz (F : E →L[ℝ] ℝ) : Amp :=
  frameRep (riesz F : E)

theorem orbit_riesz_valid (F : E →L[ℝ] ℝ) : Amplitude (orbitRiesz F) :=
  screen_valid (riesz F)

theorem orbit_riesz_apply (F : E →L[ℝ] ℝ) {z : Amp} (hz : Amplitude z) :
    F (orbitPoint hz) = (pairAmp (orbitRiesz F) z).re := by
  let v : E := riesz F
  calc
    _ = ⟪v, orbitPoint hz⟫_ℝ := (riesz_apply F (orbitPoint hz)).symm
    _ = (⟪(v : RealFrameAmbient), ampLp z⟫_ℂ).re := rfl
    _ = (⟪ampLp (frameRep v), ampLp z⟫_ℂ).re :=
      congrArg (fun u : RealFrameAmbient => (⟪u, ampLp z⟫_ℂ).re) (screen_rep v).symm
    _ = _ := congrArg Complex.re (ampLp_inner (screen_valid v) hz)

private theorem riesz_sub {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (F G : H →L[ℝ] ℝ) : riesz (F - G) = riesz F - riesz G :=
  map_sub (InnerProductSpace.toDual ℝ H).symm F G

theorem orbit_riesz_sub (F G : E →L[ℝ] ℝ) :
    orbitRiesz (F - G) =ᵐ[volume] orbitRiesz F - orbitRiesz G := by
  let u : E := riesz F
  let v : E := riesz G
  have hSub : (riesz (F - G) : E) = u - v := riesz_sub F G
  calc
    orbitRiesz (F - G) =ᵐ[volume] frameRep (↑(u - v) : RealFrameAmbient) :=
      EventuallyEq.of_eq (congrArg (fun w : E => frameRep w) hSub)
    _ =ᵐ[volume] orbitRiesz F - orbitRiesz G := by
      change frameRep ((u : RealFrameAmbient) - (v : RealFrameAmbient)) =ᵐ[volume]
        frameRep u - frameRep v
      filter_upwards [Lp.coeFn_sub (u : RealFrameAmbient) (v : RealFrameAmbient)] with k hk
      exact congrArg WithLp.ofLp hk

theorem orbit_riesz_weighted_bound (F : E →L[ℝ] ℝ) {m : Space3 → ℝ} (hm : Measurable m)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ z, Amplitude z → ∀ hz : Amplitude (weightAmp m z),
      |F (orbitPoint hz)| ≤ C * normAmp z) :
    Amplitude (weightAmp m (orbitRiesz F)) ∧ normAmp (weightAmp m (orbitRiesz F)) ≤ C := by
  refine orbit_weighted_dual hm (orbit_riesz_valid F) hC fun z hz hw => ?_
  rw [← orbit_riesz_apply F hw]
  exact h z hz hw

end QG.Scalar.Dynamics.Einstein
