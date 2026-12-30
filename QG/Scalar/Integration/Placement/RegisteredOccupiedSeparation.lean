import QG.Scalar.Integration.Emission.RegisteredEmissionSeparation

/-! Test the preselected occupied columns directly against the original
emission levels. This must precede the choice of the clock unitary. -/

noncomputable section

open ContinuousLinearMap Set
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredEmission

open ScalarModel ScalarModel.BH Canonical.BindingRanges
open Canonical.MovingProduct (Cell)
open QG.Scalar.Binding (radiusCalibration)
open QG.Scalar.Binding.MovingVacancyGeometry (oldStrip lateStrip defectReference)
open QG.Scalar.Binding.OccupiedColumn (column shifts occupy)
open QG.Scalar.Binding.MovingCompatibility (NoScalarVacancyWaves moving_emission_apart)
open QG.Scalar.Binding.VacancyPatchBanks (inner_eq_zero_of_apart)
open QG.Scalar.Microscopic.RadialEmissionBank (PhysicalSources FactorInputs physicalLevels physicalLevel_reads)
open QG.Scalar.Microscopic.OpeningOccupiedRestrictions (AdmittedEnclosure)
open private admitted_annihilates_vacancy from QG.Scalar.BlackHoles.Microscopic.Clocks.OpeningOccupiedRestrictions
open private good_vacancy from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedColumn
open private apply_eq_zero_of_inner from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCompatibility

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {n : ℕ} {C τ : ℝ}
    (D : QG.Scalar.Binding.BindingReserveInputs.Data x radiusCalibration n C τ)
    (A : ∀ a : Cell, Between x.H (QG.Scalar.Binding.OccupiedSynthesis.E c n a))
    (hA : ∀ j : ℕ, ∀ (v : x.H.E) (s : Finset Cell),
      ∑ a ∈ s, ‖if a.dyad = j then A a v else 0‖ ^ 2 ≤ ‖v‖ ^ 2)
    {Q : ℕ → Op x.H} (H : QG.Scalar.Binding.MovingPhysicalLevels.Heads x Q)
    (hCov : QG.Scalar.Binding.OccupiedActions.AnalysisCovariance (x := x) (n := n) A)
    (hQ : ∀ j, Canonical.EmissionCovariance.Data (x := x) (Q j))
    (hLate : QG.Scalar.Binding.MovingPhysicalLevels.HeadVacancyOrthogonal (x := x) radiusCalibration
      .late (defectReference radiusCalibration) Q)
    {S : PhysicalSources x} {E : FactorInputs S}

local notation "V" => column D A hA H
local notation "X" => occupy D A hA H hCov hQ hLate
local notation "T" => shifts D A hA H hCov hQ hLate
local notation "old" => oldStrip radiusCalibration
local notation "price" => defectReference radiusCalibration

/-- Both terms of the exact old column are perpendicular to each
physical radial bank, at every depth. -/
private theorem column_radial (S : PhysicalSources x) (out : Bool)
    (d i j : ℕ) (u v : x.H.E) :
    ⟪(V j).second u, (physicalLevels S out).level d i v⟫_ℂ = 0 := by
  have hr := QG.Scalar.Microscopic.EmissionBanks.patch_reads_of_depth x (out, i) d (physicalLevel_reads S out d i v)
  rw [QG.Scalar.Binding.OccupiedColumn.split, inner_add_left, good_vacancy D A hA _ hr, zero_add]
  exact inner_eq_zero_of_apart x _ _ (moving_emission_apart x old lateStrip price
    (.defect j) (out, i)) (QG.Scalar.Binding.OccupiedBank.reads radiusCalibration H j _) hr

theorem original_radial (S : PhysicalSources x) (out : Bool)
    (d i j : ℕ) (v : x.H.E) :
    (physicalLevels S out).level d i ((X).symm (Q j v)) = 0 := by
  rw [QG.Scalar.Binding.OccupiedColumn.inverse]
  apply apply_eq_zero_of_inner ((physicalLevels S out).projection d i).1
  exact fun u => inner_eq_zero_symm.mp (column_radial D A hA H S out d i j v u)

theorem original_source (Y : AdmittedEnclosure E) (j d : ℕ) (i : ℕ × Bool) (v : x.H.E) :
    E.source.level d i ((X).symm (Q j v)) = 0 := by
  rcases i with ⟨i, side⟩
  cases side
  · rw [E.defectLevel]
    exact original_radial D A hA H hCov hQ hLate S false d i j v
  · rw [QG.Scalar.Binding.OccupiedColumn.inverse, QG.Scalar.Binding.OccupiedColumn.split, map_add,
      admitted_moving Y D d i (QG.Scalar.Binding.OccupiedSynthesis.good_moving D A hA j (Q j v)),
      admitted_annihilates_vacancy Y _ (QG.Scalar.Binding.OccupiedBank.reads radiusCalibration H j _), add_zero]

/-- The occupied completion fixes all the radial levels. No information
about the eventual release, final placement or either fit is used. -/
theorem occupied_radial
    (hNo : ∀ j v, NoScalarVacancyWaves x (Q j v))
    (S : PhysicalSources x) (out : Bool) (d i : ℕ) (v : x.H.E) :
    (X) ((physicalLevels S out).level d i v) = (physicalLevels S out).level d i v := by
  have hr := QG.Scalar.Microscopic.EmissionBanks.patch_reads_of_depth x (out, i) d (physicalLevel_reads S out d i v)
  apply QG.Scalar.Binding.MovingCompletion.fixes_outside (T).completion
  · intro k j
    apply apply_eq_zero_of_inner ((T).old.projection k j).1
    intro w
    cases k with
    | zero =>
      rw [QG.Scalar.Binding.MovingPhysicalLevels.head_eq radiusCalibration .old price (T).oldHeads (T).oldApart]
      exact column_radial D A hA H S out d i j ((V j).second.adjoint w) v
    | succ k =>
      exact inner_eq_zero_of_apart x _ _ (moving_emission_apart x old lateStrip price
        _ (out, i)) (QG.Scalar.Binding.MovingPhysicalLevels.reads radiusCalibration .old price
          (T).oldHeads (T).oldApart j k w) hr
  · intro k j
    apply apply_eq_zero_of_inner ((T).late.projection k j).1
    intro w
    cases k with
    | zero =>
      rw [QG.Scalar.Binding.MovingPhysicalLevels.head_eq radiusCalibration .late price (T).lateHeads (T).lateApart]
      exact inner_eq_zero_symm.mp
        (QG.Scalar.Binding.MovingCompatibility.inner_eq_zero_of_noScalarVacancy _ hr (hNo j w))
    | succ k =>
      exact inner_eq_zero_of_apart x _ _ (moving_emission_apart x old lateStrip price
        _ (out, i)) (QG.Scalar.Binding.MovingPhysicalLevels.reads radiusCalibration .late price
          (T).lateHeads (T).lateApart j k w) hr

end QG.Scalar.Integration.RegisteredEmission
