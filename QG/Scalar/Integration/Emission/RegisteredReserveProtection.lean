import QG.Scalar.Integration.Emission.RegisteredReserveSeparation
import QG.Scalar.Integration.Placement.RegisteredOccupiedProtection

/-! The marked binding and occupied maps preserve the physical banks
before the fitted maps are chosen. -/

noncomputable section

open ContinuousLinearMap Set
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredEmission.Reserve

open ScalarModel ScalarModel.BH Canonical.BindingRanges
open Canonical.MovingProduct (Cell)
open QG.Scalar.Binding (radiusCalibration)
open QG.Scalar.Binding.BindingChainAssembly (unitary)
open QG.Scalar.Binding.MovingCompatibility (NoScalarVacancyWaves)
open QG.Scalar.Binding.MovingVacancyGeometry (defectReference)
open QG.Scalar.Binding.OccupiedColumn.Reserve (column shifts occupy)
open QG.Scalar.Binding.VacancyPatchBanks (inner_eq_zero_of_apart)
open QG.Scalar.Microscopic.RadialEmissionBank (PhysicalSources FactorInputs physicalLevels physicalLevel_reads)
open QG.Scalar.Microscopic.OpeningOccupiedRestrictions (AdmittedEnclosure)
open RegisteredEmission (admitted_inner admitted_level_zero binding_outside)
open private admitted_annihilates_vacancy from QG.Scalar.BlackHoles.Microscopic.Clocks.OpeningOccupiedRestrictions
open private apply_eq_zero_of_inner from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCompatibility
open private project_fixed from QG.Scalar.BlackHoles.Binding.PrivateRegisters.FixedCompression

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {n : ℕ} {τ : ℝ}
    {S : PhysicalSources x} {E : FactorInputs S}

section Binding

variable {schedule : QG.Scalar.Binding.PrivateSchedule.Schedule x radiusCalibration τ}
    (T : QG.Scalar.Binding.PrivateBinding.Table schedule n)

local notation "D" => QG.Scalar.Binding.OccupiedReserve.marked T

theorem binding_supported {v : x.H.E} (h0 : T.fixed.fixed v = 0)
    (hs : NoScalarVacancyWaves x v) :
    unitary T.chains v = v := by
  apply binding_outside T.chains h0
  · exact fun _ _ _ hu => QG.Scalar.Binding.MovingCompatibility.inner_eq_zero_of_noScalarVacancy _ hu hs
  · exact fun _ _ _ _ hu => QG.Scalar.Binding.MovingCompatibility.inner_eq_zero_of_noScalarVacancy _ hu hs

theorem binding_radial (S : PhysicalSources x) (out : Bool) (d i : ℕ) (v : x.H.E) :
    unitary T.chains ((physicalLevels S out).level d i v) =
      (physicalLevels S out).level d i v := by
  have hr := QG.Scalar.Microscopic.EmissionBanks.patch_reads_of_depth x (out, i) d (physicalLevel_reads S out d i v)
  apply binding_outside T.chains
  · exact QG.Scalar.Binding.MovingFixedSeparation.reserve_fixed_vacancy_zero (D) _ hr
  · exact fun m k _ hu => inner_eq_zero_of_apart x _ _ (QG.Scalar.Microscopic.EmissionBanks.firstApart x m k (out, i)) hu hr
  · exact fun e m k _ hu => inner_eq_zero_of_apart x _ _
      (QG.Scalar.Microscopic.EmissionBanks.assignedApart x e m k (out, i)) hu hr

theorem binding_admitted (Y : AdmittedEnclosure E) (d i : ℕ) (v : x.H.E) :
    unitary T.chains (E.source.level d (i, true) v) =
      E.source.level d (i, true) v := by
  apply binding_outside T.chains
  · apply apply_eq_zero_of_inner (project_fixed T.fixed).1
    exact fun u => admitted_inner E d i (admitted_fixed Y (D) d i u) v
  · exact fun _ _ _ hu => admitted_inner E d i (admitted_annihilates_vacancy Y _ hu d i) v
  · exact fun _ _ _ _ hu => admitted_inner E d i (admitted_annihilates_vacancy Y _ hu d i) v

end Binding

variable {C : ℝ} (Y : AdmittedEnclosure E)
    (D : QG.Scalar.Binding.OccupiedReserve x radiusCalibration n C τ)
    (A : ∀ a : Cell, Between x.H (QG.Scalar.Binding.OccupiedSynthesis.E c n a))
    (hA : ∀ j : ℕ, ∀ (v : x.H.E) (s : Finset Cell),
      ∑ a ∈ s, ‖if a.dyad = j then A a v else 0‖ ^ 2 ≤ ‖v‖ ^ 2)
    {Q : ℕ → Op x.H} (H : QG.Scalar.Binding.MovingPhysicalLevels.Heads x Q)
    (hCov : QG.Scalar.Binding.OccupiedActions.AnalysisCovariance (x := x) (n := n) A)
    (hQ : ∀ j, Canonical.EmissionCovariance.Data (x := x) (Q j))
    (hLate : QG.Scalar.Binding.MovingPhysicalLevels.HeadVacancyOrthogonal (x := x) radiusCalibration
      .late (defectReference radiusCalibration) Q)

local notation "V" => column D A hA H
local notation "X" => occupy D A hA H hCov hQ hLate
local notation "T" => shifts D A hA H hCov hQ hLate
local notation "price" => defectReference radiusCalibration

/-- For every depth, the inverse of the late head is the sum of an
old row and a scalar defect. All positive depths lie in scalar vacancies. -/
theorem occupied_admitted (d i : ℕ)
    (h : ∀ j u, u ∈ Y.generators d i → Q j u = 0) (v : x.H.E) :
    (X) (E.source.level d (i, true) v) = E.source.level d (i, true) v := by
  apply QG.Scalar.Binding.MovingCompletion.fixes_outside (T).completion
  · intro k j
    apply apply_eq_zero_of_inner ((T).old.projection k j).1
    intro w
    apply admitted_inner E d i _ v
    cases k with
    | zero =>
      rw [QG.Scalar.Binding.MovingPhysicalLevels.head_eq radiusCalibration .old price (T).oldHeads (T).oldApart]
      have hz := original_source D A hA H hCov hQ hLate Y j d (i, true) ((V j).second.adjoint w)
      rw [QG.Scalar.Binding.OccupiedColumn.Reserve.inverse] at hz
      exact hz
    | succ k =>
      exact admitted_annihilates_vacancy Y _ (QG.Scalar.Binding.MovingPhysicalLevels.reads radiusCalibration .old
        price (T).oldHeads (T).oldApart j k w) d i
  · intro k j
    cases k with
    | zero =>
      have he := QG.Scalar.Binding.MovingPhysicalLevels.head_eq radiusCalibration .late price (T).lateHeads (T).lateApart j
      exact (DFunLike.congr_fun he _).trans (admitted_level_zero Y d i (h j) v)
    | succ k =>
      apply apply_eq_zero_of_inner ((T).late.projection (k+1) j).1
      exact fun w => admitted_inner E d i (admitted_annihilates_vacancy Y _
        (QG.Scalar.Binding.MovingPhysicalLevels.reads radiusCalibration .late price (T).lateHeads
          (T).lateApart j k w) d i) v

end QG.Scalar.Integration.RegisteredEmission.Reserve
