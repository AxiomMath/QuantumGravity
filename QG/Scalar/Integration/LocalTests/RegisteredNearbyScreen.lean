import QG.Scalar.Integration.LocalTests.RegisteredBandMotion
import QG.Scalar.Fields.Returns.Sharp.SharpReturnBandCount
import QG.Scalar.Scattering.Reserves.LargeReserveFittedCellFields

/-! The all-legs-in-band projection for the registered nearby tests. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Integration.RegisteredNearby

open ScalarModel ScalarModel.BH Boson Fields Scattering
open Canonical.CellRegion (shellSetProjection shellSetProjection_wave)
open Scattering.RadialRegistration (base)
open private housingSectors from QG.Scalar.BlackHoles.Records.Outgoing.HousingFrequencySplit
open private sharpBandCount_eq_zero from QG.Scalar.Fields.Returns.Sharp.SharpReturnBandCount
open private shellMask_spatiallyEquivariant from QG.Scalar.Scattering.Reserves.PhysicalFibreFreeSymmetry
open private shellSetProjection_commutes_number from QG.Scalar.Scattering.Reserves.LargeReserveFittedCellFields

set_option autoImplicit false

/-- Orthogonal projection onto the states with no legs outside the band. -/
def bandScreen (c : Constants) (V : Set Space3) : Op completedHilbert :=
  (sharpOffBand (housingSectors (base c)) Vᶜ).starProjection

/-- The band projection keeps precisely the shell configurations with every leg in the band. -/
theorem bandScreen_wave (c : Constants) {V : Set Space3}
    (hV : MeasurableSet V) (n : ℕ) (v : (base c).H.E) :
    (base c).F.wave n (bandScreen c V v) =ᵐ[volume]
      fun k => if ∀ j, k j ∈ V then (base c).F.wave n v k else 0 := by
  let S := housingSectors (base c)
  let A := sharpBandCount Vᶜ hV.compl
  have hWave := A.spectral_event S {0} (measurableSet_singleton 0) n v
  rw [sharpBandCount_zero_projection S hV.compl v] at hWave
  filter_upwards [hWave] with k hk
  have hZero : A.value n k ∈ ({0} : Set ℝ) ↔ ∀ j, k j ∈ V := by
    simpa only [A, Set.mem_singleton_iff, Set.notMem_compl_iff] using
      (sharpBandCount_eq_zero hV.compl (k := k))
  exact hk.trans (if_congr hZero rfl rfl)

private def bandShell (V : Set Space3) (n : ℕ) : Set (Shell n) :=
  {k | ∀ j, k j ∈ V}

private theorem bandShell_measurable {V : Set Space3} (hV : MeasurableSet V) (n : ℕ) :
    MeasurableSet (bandShell V n) := by
  have hEq : bandShell V n = ⋂ j : Fin n, (fun k : Shell n => k j) ⁻¹' V := by
    ext k
    simp [bandShell]
  rw [hEq]
  exact MeasurableSet.iInter fun j => hV.preimage (measurable_pi_apply j)

private theorem bandShell_perm (V : Set Space3) (n : ℕ) (π : Equiv.Perm (Fin n))
    (k : Shell n) : k ∘ π ∈ bandShell V n ↔ k ∈ bandShell V n := by
  change (∀ j, k (π j) ∈ V) ↔ ∀ j, k j ∈ V
  exact (π.surjective.forall (p := fun j => k j ∈ V)).symm

private theorem bandScreen_eq_shellSetProjection (c : Constants) {V : Set Space3}
    (hV : MeasurableSet V) :
    bandScreen c V =
      shellSetProjection (base c) (bandShell V) (bandShell_measurable hV) (bandShell_perm V) := by
  apply ContinuousLinearMap.ext
  intro v
  apply wave_extensionality (base c).F
  intro n
  filter_upwards [bandScreen_wave c hV n v,
    shellSetProjection_wave (base c) (bandShell V) (bandShell_measurable hV)
      (bandShell_perm V) n v] with k hScreen hShell
  have hMem : (∀ j, k j ∈ V) ↔ k ∈ bandShell V n := Iff.rfl
  exact hScreen.trans ((if_congr hMem rfl rfl).trans hShell.symm)

theorem bandScreen_motion {c : Constants} {U : Set ℝ}
    (hV : MeasurableSet {p : Space3 | frequency c p ∈ U}) (M : RadialMotion) :
    Function.Commute (bandScreen c {p | frequency c p ∈ U}) (M.act (base c)) := by
  rw [bandScreen_eq_shellSetProjection c hV]
  apply M.op_commute (shellMask_spatiallyEquivariant (base c) _ _ _ ?_)
  intro R n k
  change (∀ j, frequency c (R (k j)) ∈ U) ↔ ∀ j, frequency c (k j) ∈ U
  simp only [frequency, R.norm_map]

theorem bandScreen_count (c : Constants) {V : Set Space3}
    (hV : MeasurableSet V) (n : ℕ) :
    Commute (bandScreen c V) ((base c).F.number.P (Iic (n : ℝ))) := by
  rw [bandScreen_eq_shellSetProjection c hV]
  exact shellSetProjection_commutes_number (base c) _ _ _ measurableSet_Iic

end QG.Scalar.Integration.RegisteredNearby
