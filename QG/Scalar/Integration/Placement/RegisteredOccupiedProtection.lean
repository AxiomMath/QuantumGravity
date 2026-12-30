import QG.Scalar.Integration.Placement.RegisteredBindingProtection
import QG.Scalar.Integration.Placement.RegisteredOpeningColumns

/-! The only possible intersection of the occupied banks with an
admitted level is its late head. Test that head on generators alone. -/

noncomputable section

open ContinuousLinearMap Set
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredEmission

open ScalarModel ScalarModel.BH
open Canonical.MovingProduct (Cell)
open QG.Scalar.Binding (radiusCalibration)
open QG.Scalar.Binding.MovingVacancyGeometry (defectReference)
open QG.Scalar.Binding.OccupiedColumn (column shifts occupy)
open QG.Scalar.Microscopic.RadialEmissionBank (PhysicalSources FactorInputs physicalLevels physicalLevel_reads)
open QG.Scalar.Microscopic.OpeningOccupiedRestrictions (AdmittedEnclosure)
open private admitted_annihilates_vacancy from QG.Scalar.BlackHoles.Microscopic.Clocks.OpeningOccupiedRestrictions
open private apply_eq_zero_of_inner from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCompatibility

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {n : ℕ} {C τ : ℝ}
    {S : PhysicalSources x} {E : FactorInputs S} (Y : AdmittedEnclosure E)

include Y in
theorem across (k j l m : ℕ) :
    E.source.level k (j, true) * (physicalLevels S true).level l m = 0 :=
  ContinuousLinearMap.ext fun v =>
    admitted_annihilates_vacancy Y _ (physicalLevel_reads S true l m v) k j

theorem admitted_level_zero {T : Op x.H} (d i : ℕ)
    (h : ∀ u ∈ Y.generators d i, T u = 0) (v : x.H.E) :
    T (E.source.level d (i, true) v) = 0 := by
  have hV : Submodule.span ℂ (Y.generators d i) ≤ T.toLinearMap.ker :=
    Submodule.span_le.mpr h
  have hv := DFunLike.congr_fun (E.source.projection d (i, true)).2 v
  exact (closure_minimal hV T.isClosed_ker) ((Y.enclosure d i _).mp hv)

theorem admitted_level_fixed {U : Unitary x.H x.H} (d i : ℕ)
    (h : ∀ u ∈ Y.generators d i, U u = u) (v : x.H.E) :
    U (E.source.level d (i, true) v) = E.source.level d (i, true) v :=
  sub_eq_zero.mp (admitted_level_zero Y (T := unitaryOp U - 1) d i
    (fun u hu => sub_eq_zero.mpr (h u hu)) v)

variable (D : QG.Scalar.Binding.BindingReserveInputs.Data x radiusCalibration n C τ)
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
      rw [QG.Scalar.Binding.OccupiedColumn.inverse] at hz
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

end QG.Scalar.Integration.RegisteredEmission
