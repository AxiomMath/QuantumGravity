import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationDual
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationScreen

/-! Weighted screen bounds given by closed tests in the unweighted
Hilbert topology. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open private weighted_amp_pair from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude

set_option autoImplicit false

local notation "E" => (screenSpace : Type)

/-- Test the weighted norm on amplitudes in the multiplier domain. -/
def OrbitControl (W : Space3 → ℝ) (x : E) (R : ℝ) : Prop :=
  ∀ z : Amp, Amplitude z → ∀ h : Amplitude (weightAmp W z),
    |⟪x, orbitPoint h⟫_ℝ| ≤ R * normAmp z

private theorem orbit_control_inner (x : E) {v : Amp} (hv : Amplitude v) :
    ⟪x, orbitPoint hv⟫_ℝ = (pairAmp (frameRep x) v).re := by
  calc
    _ = (⟪(x : RealFrameAmbient), ampLp v⟫_ℂ).re := rfl
    _ = (⟪ampLp (frameRep x), ampLp v⟫_ℂ).re :=
      congrArg (fun u : RealFrameAmbient => (⟪u, ampLp v⟫_ℂ).re) (screen_rep x).symm
    _ = _ := congrArg Complex.re (ampLp_inner (screen_valid x) hv)

theorem orbit_control_iff {W : Space3 → ℝ} (hW : Measurable W) (x : E)
    {R : ℝ} (hR : 0 ≤ R) :
    OrbitControl W x R ↔
      Amplitude (weightAmp W (frameRep x)) ∧ normAmp (weightAmp W (frameRep x)) ≤ R := by
  constructor
  · intro h
    refine orbit_weighted_dual hW (screen_valid x) hR fun z hz hw => ?_
    rw [← orbit_control_inner x hw]
    exact h z hz hw
  · rintro ⟨hValid, hNorm⟩ z hz hw
    rw [orbit_control_inner x hw]
    have hPair : pairAmp (frameRep x) (weightAmp W z) =
        pairAmp (weightAmp W (frameRep x)) z :=
      (weighted_amp_pair W (frameRep x) z).symm
    rw [hPair]
    exact (Complex.abs_re_le_norm _).trans
      ((pair_bound hValid hz).trans (mul_le_mul_of_nonneg_right hNorm (Real.sqrt_nonneg _)))

/-- Each fixed tested inequality defines a closed subset of screenSpace. -/
theorem orbit_control_closed (W : Space3 → ℝ) (R : ℝ) :
    IsClosed {x : E | OrbitControl W x R} := by
  have hEq : {x : E | OrbitControl W x R} =
      ⋂ (z : Amp) (_ : Amplitude z) (h : Amplitude (weightAmp W z)),
        {x : E | |⟪x, orbitPoint h⟫_ℝ| ≤ R * normAmp z} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, OrbitControl]
  rw [hEq]
  refine isClosed_iInter fun z => isClosed_iInter fun _ => isClosed_iInter fun h => ?_
  exact isClosed_le ((continuous_id.inner (𝕜 := ℝ) continuous_const).abs :
      Continuous (fun x : E => |⟪x, orbitPoint h⟫_ℝ|)) continuous_const

end QG.Scalar.Dynamics.Einstein
