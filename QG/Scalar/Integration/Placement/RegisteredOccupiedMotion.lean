import QG.Scalar.Integration.Placement.RegisteredOccupiedRegion
import QG.Scalar.Integration.Splitting.RegisteredGroupGuards
import QG.Scalar.Integration.Splitting.RegisteredColourGuards

/-! Field, group and radial motion laws for shell multiplication projections. -/

noncomputable section

open MeasureTheory
open scoped Classical

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel ScalarModel.BH Boson Fields Scattering
open Canonical.CellRegion (shellSetProjection shellSetProjection_wave shellSetProjection_charge)
open Canonical.RadialDelay (Windows)
open Scattering.RadialRegistration (base)
open private fittedEnergy_rotate fittedLegEnergy_rotate from QG.Scalar.Scattering.AnnularFrames.FittedTargetSymmetry
open private shellMask_spatiallyEquivariant from QG.Scalar.Scattering.Reserves.PhysicalFibreFreeSymmetry
open private groupAction_of_free_commute from QG.Scalar.Integration.Splitting.RegisteredGroupGuards

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- A common spatial isometry preserves every energy test of the occupied carrier. -/
theorem carrier_isometry (c : Constants) (W : Windows) (Ec : ℝ)
    (R : Space3 ≃ₗᵢ[ℝ] Space3) {n : ℕ} (k : Shell n) :
    Canonical.CellRegion.carrier c W Ec (R ∘ k) ↔ Canonical.CellRegion.carrier c W Ec k := by
  simp only [Canonical.CellRegion.carrier, Function.comp_apply, fittedEnergy_rotate, fittedLegEnergy_rotate]

section ShellProjection

variable (c : Constants) (A : ∀ n : ℕ, Set (Shell n))
  (hMeas : ∀ n, MeasurableSet (A n))
  (hPerm : ∀ n (σ : Equiv.Perm (Fin n)) (k : Shell n), k ∘ σ ∈ A n ↔ k ∈ A n)

/-- A symmetric shell projection preserves the field families in both time directions. -/
theorem shellSetProjection_field (out : Bool) :
    FieldAction out (fieldFamilies (base c)) (fieldFamilies (base c))
      (shellSetProjection (base c) A hMeas hPerm) := by
  apply fieldFamilies_diagonal
  intro n
  refine ⟨fun k => if k ∈ A n then 1 else 0, fun v => ?_⟩
  filter_upwards [shellSetProjection_wave (base c) A hMeas hPerm n v] with k hk
  rw [hk]
  split_ifs <;> simp only [one_smul, zero_smul]

/-- The shell projection commutes with free time evolution. -/
theorem shellSetProjection_free (v : (base c).H.E) (t : ℝ) :
    shellSetProjection (base c) A hMeas hPerm ((base c).F.free t v) =
      (base c).F.free t (shellSetProjection (base c) A hMeas hPerm v) := by
  have h : Commute (shellSetProjection (base c) A hMeas hPerm) ((base c).F.free t) := by
    apply bounded_commutes_of_events (base c).F.energy _ _ (Recognition.forwardBB c.hbar t)
    intro B hB
    rw [(base c).F.totalEnergy B hB]
    exact shellSetProjection_charge (base c) A hMeas hPerm (measurable_fst hB)
  exact DFunLike.congr_fun h.eq v

/-- The shell projection preserves the grouped field and free families. -/
theorem shellSetProjection_group (out : Bool) :
    FieldAction out (groupFamilies (base c)) (groupFamilies (base c))
      (shellSetProjection (base c) A hMeas hPerm) :=
  groupAction_of_free_commute (base c) (shellSetProjection_field c A hMeas hPerm out)
    (shellSetProjection_free c A hMeas hPerm)

/-- A spatially invariant shell projection commutes with every radial motion. -/
theorem shellSetProjection_motion
    (hInv : ∀ (R : Space3 ≃ₗᵢ[ℝ] Space3) (n : ℕ) (k : Shell n), R ∘ k ∈ A n ↔ k ∈ A n)
    (M : RadialMotion) :
    Function.Commute (shellSetProjection (base c) A hMeas hPerm) (M.act (base c)) :=
  M.op_commute (shellMask_spatiallyEquivariant (base c) A hMeas hPerm hInv)

end ShellProjection

theorem occupiedProjection_field (c : Constants) (W : Windows) (Ec : ℝ) (out : Bool) :
    FieldAction out (fieldFamilies (base c)) (fieldFamilies (base c)) (occupiedProjection c W Ec) := by
  unfold occupiedProjection
  exact shellSetProjection_field c _ _ _ out

theorem occupiedProjection_free (c : Constants) (W : Windows) (Ec : ℝ)
    (v : (base c).H.E) (t : ℝ) :
    occupiedProjection c W Ec ((base c).F.free t v) =
      (base c).F.free t (occupiedProjection c W Ec v) := by
  unfold occupiedProjection
  exact shellSetProjection_free c _ _ _ v t

theorem occupiedProjection_group (c : Constants) (W : Windows) (Ec : ℝ) (out : Bool) :
    FieldAction out (groupFamilies (base c)) (groupFamilies (base c)) (occupiedProjection c W Ec) := by
  unfold occupiedProjection
  exact shellSetProjection_group c _ _ _ out

theorem occupiedProjection_motion (c : Constants) (W : Windows) (Ec : ℝ) (M : RadialMotion) :
    Function.Commute (occupiedProjection c W Ec) (M.act (base c)) := by
  unfold occupiedProjection
  exact shellSetProjection_motion c _ _ _ (fun R _ k => carrier_isometry c W Ec R k) M

end QG.Scalar.Integration.RegisteredSplitting
