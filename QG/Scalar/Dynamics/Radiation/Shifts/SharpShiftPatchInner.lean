import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftPatch
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellRegularLimits

/-! Exterior events through both signs of the installed inner factor. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology
open QG.ScalarModel QG.ScalarModel.BH QG.Boson
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting
open QG.Canonical.RadialDelay (Windows)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

open private housingSectors from QG.Scalar.BlackHoles.Records.Outgoing.HousingFrequencySplit
open private impulse_housing_eq from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseLocalSpin
open private colour_hard_annulus from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftColourHard

/-- The installed two-colour factor and its inverse preserve every exterior
event at the same frequency as the original inner annulus. -/
theorem sharp_patch_inner {c : Constants} {N j₀ : ℕ} {ε : ℝ} {W : Windows}
    {cube : WickVertexCubeFamily N} (Z : Choice c cube 25 ε j₀ W) :
    let H := c.length*(6/(2 : ℝ)^Z.window.d)
    ShiftPreserves c H Z.inner.map ∧ ShiftPreserves c H Z.inner.map.symm := by
  intro H
  obtain ⟨U, Y, V, hU, hY, hV, hRotation⟩ := Z.rotation
  have hHousing : housingSectors (base c) = completedSectors :=
    impulse_housing_eq (base c) completedSectors rfl
  have hComm (P : SpinShellObservable Prop) (hP : ShiftExterior c H P) :
      Function.Commute ((P.spectral completedSectors).P ({True} : Set Prop)ᶜ) Z.inner.map := by
    let G : Set Space3 := {k | frequency c k ≤ H}
    have hG : MeasurableSet G :=
      measurableSet_le (measurable_const.mul continuous_norm.measurable) measurable_const
    have hJoin (n : ℕ) (a : Removal.Modes 1) (x : Removal.Modes n) (ha : a.1 0 ∈ G) :
        P.value (Removal.join a x).1 (Removal.join a x).2 = P.value x.1 x.2 := by
      change frequency c (a.1 0) ≤ H at ha
      exact hP.2.2 a x (fun i => by rw [Subsingleton.elim i (0 : Fin 1)]; exact ha)
    have hStep (i : Fin 2) (v : completedHilbert.E) :
        (P.spectral completedSectors).P ({True} : Set Prop)ᶜ (V i 1 v) =
          V i 1 ((P.spectral completedSectors).P ({True} : Set Prop)ᶜ v) := by
      have h := @sharp_inner_colour_exterior_event_of_limits Prop _ c (base c) N
        cube (ramp c) (profile c) Z.window U Y V G hG
        (colour_hard_annulus Z.window (le_refl H)) P (hP.2.1 Subset.rfl) hP.1 hJoin
        _ (measurableSet_singleton True).compl
        (by
          intro i j n u v
          rw [hHousing]
          exact hU i j n u v)
        (by
          intro i M t v
          dsimp only
          rw [hHousing]
          exact hY i M t v)
        hV i 1 v
      rwa [hHousing] at h
    intro v
    rw [hRotation]
    change (P.spectral completedSectors).P ({True} : Set Prop)ᶜ (V 1 1 (V 0 1 v)) =
      V 1 1 (V 0 1 ((P.spectral completedSectors).P ({True} : Set Prop)ᶜ v))
    rw [hStep 1, hStep 0]
  exact ⟨ShiftPreserves.of_commutes hComm, ShiftPreserves.symm_of_commutes hComm⟩

end QG.Scalar.Dynamics.Radiation
