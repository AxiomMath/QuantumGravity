import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseRotationBound
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseDriftFlight

/-! The two shear terms and the two rotation terms together have
one modulus of continuity, uniform in the physical scale. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering QG.Scalar.Dynamics.Radiation
open Canonical.BH.RegularFlow (coordinates)
open QG.Scalar.Geometry (x_add coordinates_add)
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open private toEnergy_add from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListReturn
open private freeFlight_add_amp from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListAlgebra

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {N j₀ : ℕ} {W : Canonical.RadialDelay.Windows}
    {w : SplittingWindows N c}

theorem response_primitive_bound (C : WickVertexCubeFamily N) (hw : Scheduled W j₀ w)
    (A : Shear c) (T : ℝ) :
    ∃ K ≥ (0:ℝ), ∀ {l : ℝ}, 1 ≤ l → ∀ {f g : Amp}, Amplitude f → Amplitude g →
      (∀ m, Amplitude (weightAmp (labelWeight m) f)) →
      (∀ m, Amplitude (weightAmp (labelWeight m) g)) →
      let B := broadFreePrimitive C w A l
      let F (u : Amp) := toEnergy c (freeFlight T (B u) - B (freeFlight T u))
      let M (u : Amp) := normAmp (weightAmp (labelWeight 4) u)
      X 0 (F f) ∧ ‖coordinates 0 (F f) - coordinates 0 (F g)‖ ≤ K * (M f + M g) * M (f-g) := by
  obtain ⟨P,hP,hD⟩ := response_drift_flight_bound A T
  obtain ⟨Q,hQ,hR⟩ := response_rotation_bound C hw T
  refine ⟨P+Q,add_nonneg hP hQ,?_⟩
  intro l hl f g hf hg hfw hgw B F M
  let D (u : Amp) := toEnergy c (freeFlight T (broadFreeDrift A l u) -
    broadFreeDrift A l (freeFlight T u))
  let R (u : Amp) := toEnergy c (freeFlight T (broadFreeRotation C w l u) -
    broadFreeRotation C w l (freeFlight T u))
  have hSum (u : Amp) : F u = D u + R u := by
    dsimp only [F,D,R,B,broadFreePrimitive]
    rw [freeFlight_add_amp,← toEnergy_add]
    congr 1
    abel
  obtain ⟨hDf,hDfg⟩ := hD hl hf hg hfw hgw
  obtain ⟨hRf,hRfg⟩ := hR hl hf hg (hfw 4) (hgw 4)
  have hDg := (hD hl hg hf hgw hfw).1
  have hRg := (hR hl hg hf (hgw 4) (hfw 4)).1
  rw [hSum,hSum,coordinates_add hDf hRf,coordinates_add hDg hRg,add_sub_add_comm]
  refine ⟨x_add hDf hRf,(norm_add_le _ _).trans ?_⟩
  rw [add_mul,add_mul]
  exact add_le_add hDfg hRfg

end QG.Scalar.Fields
