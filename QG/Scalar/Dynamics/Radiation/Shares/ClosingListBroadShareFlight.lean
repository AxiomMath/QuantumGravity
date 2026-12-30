import QG.Scalar.Dynamics.Radiation.Shares.BroadSharePrimitive
import QG.Scalar.Dynamics.Einstein.Rotations.MiddleSpeedPrice

/-! The signed primitive at zero and its flight identity with the complementary increment. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein
open private middle_speed_zero from QG.Scalar.Dynamics.Einstein.Rotations.MiddleSpeedPrice
open private toEnergy_add toEnergy_flight from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListReturn
open private freeFlight_add_amp from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListAlgebra
open private freeFlight_real_smul from QG.Scalar.Dynamics.Radiation.Counting.ClosingListNorm
open private closingJet_flight_sub from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListJetCoefficient

set_option autoImplicit false

variable {c : Constants} {N : ℕ}

theorem broad_share_primitive_zero (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (B : Shear c) (k : ℝ) {l : ℝ} (hl : 1 ≤ l) :
    broadSharePrimitive C w B k l 0 =ᵐ[volume] 0 := by
  obtain ⟨I, _, hI⟩ := broad_jet_partition C w hl zero_amplitude
  have hRotation : broadFreeRotation C w l 0 =ᵐ[volume] 0 := by
    rw [broadFreeRotation, hI]
    simpa only [smul_zero] using (middle_speed_zero C w I hl).const_smul (l⁻¹ : ℝ)
  filter_upwards [broad_free_primitive_zero C w B hl, hRotation] with p hp hr
  have hDrift : broadFreeDrift B l 0 p = 0 := by
    simpa only [broadFreePrimitive, Pi.add_apply, hr, Pi.zero_apply, add_zero] using hp
  simp only [broadSharePrimitive, Pi.add_apply, Pi.smul_apply, hDrift, hr, Pi.zero_apply,
    smul_zero, add_zero]

theorem broad_share_flight (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (B : Shear c) (T : ℝ) {u : Amp} (hu : Annular u) :
    ∀ᶠ l : ℝ in atTop, ∀ (k : ℝ) (v h q : Amp), let P := broadSharePrimitive C w B k l
      toEnergy c (freeFlight T (v + P u - h) + q - P (freeFlight T u)) =ᵐ[volume]
        freeFlight T (toEnergy c (v - h)) +
          pulseCoefficient w completedSectors (newtonCubicContact C w) B T u l +
          toEnergy c (q - broadShareComplement C w k l T u) := by
  filter_upwards [broad_free_primitive_flight C w B T hu] with l hFlight
  intro k v h q P
  let F := broadFreePrimitive C w B l
  let d := freeFlight T (F u) - F (freeFlight T u)
  have hSplit : freeFlight T (v + P u - h) + q - P (freeFlight T u) =
      freeFlight T (v - h) + d + (q - broadShareComplement C w k l T u) := by
    dsimp only [P, F, d, broadSharePrimitive, broadFreePrimitive, broadShareComplement]
    simp only [closingJet_flight_sub, freeFlight_add_amp, freeFlight_real_smul, sub_smul,
      one_smul, smul_sub]
    abel
  rw [hSplit, toEnergy_add, toEnergy_add, toEnergy_flight]
  exact (EventuallyEq.rfl.add hFlight).add EventuallyEq.rfl

end QG.Scalar.Dynamics.Radiation
