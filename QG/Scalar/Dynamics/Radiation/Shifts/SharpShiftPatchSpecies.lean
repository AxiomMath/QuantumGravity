import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftPatch
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftPosition
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellHardImpulse
import QG.Scalar.Integration.LocalTests.RegisteredNearbyOuter
import QG.Scalar.Integration.LocalTests.RegisteredTensorTransfer

/-! Exterior patch events through the installed species factor and the signed impulses. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexOrder
open QG.ScalarModel QG.ScalarModel.BH QG.Boson
open QG.Canonical.RadialDelay (Bump)
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Microscopic.BandFockProduct
open QG.Scalar.Integration QG.Scalar.Integration.RegisteredNearby
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredSpeciesBlocks QG.Scalar.Integration.RegisteredSpeciesCompression

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 950000

open private speciesBand_ceiling from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftPosition
open private shell_hard_impulse_frequency from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellHardImpulse

/-- Both signs of the installed species word preserve the patch above the
common upper bound on the conversion and position frequencies. -/
theorem sharp_patch_species (c : Constants) (g : Bump) (distance : ℕ → ℝ)
    {first : ℕ} {stage : ℕ → ℕ} {s : Schedule} {a : ℝ} (ha : 0 < a)
    {B : ℝ} {V : Unitary completedHilbert completedHilbert} (hB : 0 < B)
    (h : Installed (RegisteredTensor.transfer ha) c s stage ha (speciesTest c g distance) B first V) :
    let H := max (c.length*(6*a)) ((r first)^(-(1/2) : ℝ))
    ShiftPreserves c H V ∧ ShiftPreserves c H V.symm := by
  intro H
  let K (j : ℕ) := nearbyBand c (speciesBand c j) g (distance j)
  have hK (j : ℕ) : IsSelfAdjoint (K j) :=
    IsSelfAdjoint.of_nonneg (nearbyBand_nonneg g (distance j) c (speciesBand c j))
  have hTest (j : ℕ) : IsSelfAdjoint (speciesTest c g distance j) := speciesLift_self K hK j
  have hConv : c.length*(6*a) ≤ H := le_max_left _ _
  have hPos : (r first)^(-(1/2) : ℝ) ≤ H := le_max_right _ _
  have hComm (P : SpinShellObservable Prop) (hP : ShiftExterior c H P) :
      Function.Commute ((P.spectral completedSectors).P ({True} : Set Prop)ᶜ) V := by
    have hMeas : MeasurableSet ({True} : Set Prop)ᶜ := (measurableSet_singleton True).compl
    exact (sharp_conversion_installed_spin_commutes h hB hTest P hMeas
      (fun j hj => sharp_position_band_event (speciesBand_measurable c j) (K j) P
        (hP.2.1 (speciesBand_ceiling hj hPos)) hMeas)
      (fun j _ => sharp_conversion_stage_commutes (RegisteredTensor.transfer ha) ha hConv
        (r j) P hP.2.2 hMeas)).1
  exact ⟨ShiftPreserves.of_commutes hComm, ShiftPreserves.symm_of_commutes hComm⟩

/-- For a fixed annular label the active frequency ceiling is independent
of the norm of the signed kick and of its dilation. -/
theorem sharp_patch_impulse {c : Constants} (A : Shear c) {f : Amp} (hf : Annular f) :
    ∃ H : ℝ, ∀ (B : WhiteBasis) {L : ℝ}, 1 ≤ L → ∀ t : ℝ,
      let U := A.W completedSectors B (dilate L ((L*t) • f))
      ShiftPreserves c H U ∧ ShiftPreserves c H U.symm := by
  obtain ⟨δ, R, hδ, hδR, hBand⟩ := hf.2.2
  let H := c.length*(2*(1+R)*(3+2/δ))
  refine ⟨H, ?_⟩
  intro B L hL t U
  let G : Set Space3 := {k | frequency c k ≤ H}
  have hG : MeasurableSet G :=
    measurableSet_le (measurable_const.mul continuous_norm.measurable) measurable_const
  have hSub : impulseAnnulus δ R L ⊆ G :=
    fun k hk => shell_hard_impulse_frequency hδ hL k hk (hδ.trans hδR).le
  have hComm (P : SpinShellObservable Prop) (hP : ShiftExterior c H P) :
      Function.Commute ((P.spectral completedSectors).P ({True} : Set Prop)ᶜ) U := by
    intro v
    exact (shifted_impulse_spin_event (x := base c) A completedSectors rfl B hδ (hδ.trans hδR).le
      (zero_lt_one.trans_le hL) hf.1 hBand t hG hSub P (hP.2.1 Subset.rfl)
      (measurableSet_singleton True).compl v).1
  exact ⟨ShiftPreserves.of_commutes hComm, ShiftPreserves.symm_of_commutes hComm⟩

end QG.Scalar.Dynamics.Radiation
