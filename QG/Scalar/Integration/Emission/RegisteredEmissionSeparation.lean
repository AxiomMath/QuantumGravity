import QG.Scalar.BlackHoles.Microscopic.Clocks.OpeningOccupiedRestrictions
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedUnitary

/-! Separation before registration. The admitted copies are closed
spans of vectors with at least sixteen particles and a hard nonscalar
leg. The radial copies have only the two scalar vacancy sectors. -/

noncomputable section

open ContinuousLinearMap MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Integration
open ScalarModel ScalarModel.BH Canonical.BindingRanges
open QG.Scalar.Binding (radiusCalibration)
open QG.Scalar.Binding.BindingChainAssembly (lowNumber)
open QG.Scalar.Microscopic.RadialEmissionBank (PhysicalSources FactorInputs physicalLevels physicalLevel_reads
  factorUnitary factorUnitary_fixes_complement)
open QG.Scalar.Microscopic.OpeningOccupiedRestrictions (AdmittedEnclosure)
open private lowNumber_eq_zero_of_waves from QG.Scalar.BlackHoles.Binding.Vacancies.BindingChainAssembly
open private closure_span_pairing_left supported_pairing_zero section_column_nonscalar_cut
  from QG.Scalar.BlackHoles.Microscopic.Clocks.ProtectedLoanAdmitted
open private apply_eq_zero_of_inner from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCompatibility
open private project_fixed from QG.Scalar.BlackHoles.Binding.PrivateRegisters.FixedCompression

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {n : ℕ} {C τ : ℝ}
    {S : PhysicalSources x} {E : FactorInputs S} (Y : AdmittedEnclosure E)

include Y in
theorem registeredAdmittedLow (d j : ℕ) (v : x.H.E) :
    lowNumber x (E.source.level d (j, true) v) = 0 := by
  let V := Submodule.span ℂ (Y.generators d j)
  have hV : V ≤ (lowNumber x).toLinearMap.ker := by
    apply Submodule.span_le.mpr
    intro u hu
    apply lowNumber_eq_zero_of_waves
    intro m hm
    filter_upwards [Y.support d j u hu m] with k hk
    funext σ
    exact not_ne_iff.mp (fun h => (show ¬16 ≤ m by omega) (hk σ h).1)
  have h := DFunLike.congr_fun (E.source.projection d (j, true)).2 v
  exact (closure_minimal hV (lowNumber x).isClosed_ker) ((Y.enclosure d j _).mp h)

namespace RegisteredEmission

variable (D : QG.Scalar.Binding.BindingReserveInputs.Data x radiusCalibration n C τ)
local notation "G" => D.fixed
local notation "R" => QG.Scalar.Binding.RowProjections.aggregate x radiusCalibration (QG.Scalar.Binding.GlobalTableSpectrum.floor n)

include Y in
theorem admitted_rows (d j : ℕ) (copy : Bool) (v : x.H.E) :
    E.source.level d (j, true) (R copy v) = 0 := by
  have hrow : R copy v ∈ Body.spanAt radiusCalibration x (QG.Scalar.Binding.GlobalTableSpectrum.floor n)
      copy univ := by
    rw [← QG.Scalar.Binding.RowProjections.aggregateRange]
    exact ⟨v, rfl⟩
  apply apply_eq_zero_of_inner (E.source.projection d (j, true)).1
  intro w
  apply closure_span_pairing_left ((Y.enclosure d j _).mp
    (DFunLike.congr_fun (E.source.projection d (j, true)).2 w))
  intro u hu
  apply inner_eq_zero_symm.mp
  apply closure_span_pairing_left hrow
  rintro z ⟨m, hm, k, g, hard, hz, hw⟩
  have hm' : 1 ≤ m := (by decide : 1 ≤ 1024).trans ((le_max_left 1024 n).trans hm)
  have hs : (1:ℝ) ≤ (m : ℝ)^4 := one_le_pow₀ (by exact_mod_cast hm')
  apply supported_pairing_zero (section_column_nonscalar_cut hs hz hw) (Y.support d j u hu)
  rintro _ _ _ hcut ⟨_, i, hi, hf⟩
  exact hf.not_ge (hcut i hi)

include Y in
theorem admitted_moving (d j : ℕ) {u : x.H.E} (hu : (G).moving u = u) :
    E.source.level d (j, true) u = 0 := by
  have h : R true u = u := by
    calc
      R true u = R true ((G).moving u) := congrArg _ hu.symm
      _ = (G).moving u := DFunLike.congr_fun (G).below u
      _ = u := hu
  exact (congrArg (E.source.level d (j, true)) h.symm).trans (admitted_rows Y d j true u)

include Y in
theorem admitted_fixed (d j : ℕ) (v : x.H.E) :
    E.source.level d (j, true) ((G).fixed v) = 0 := by
  change E.source.level d (j, true) (R false v + (R true v - (G).moving v)) = 0
  rw [map_add, map_sub, admitted_rows Y, admitted_rows Y,
    admitted_moving Y D d j (u := (G).moving v) (DFunLike.congr_fun (G).project.2 v), sub_zero, add_zero]

theorem radial_fixed (S : PhysicalSources x) (out : Bool) (d j : ℕ) (v : x.H.E) :
    (physicalLevels S out).level d j ((G).fixed v) = 0 := by
  apply apply_eq_zero_of_inner ((physicalLevels S out).projection d j).1
  intro w
  rw [← (G).fixed.adjoint_inner_left, (project_fixed G).1.adjoint_eq,
    QG.Scalar.Binding.MovingFixedSeparation.fixed_vacancy_zero D _ (physicalLevel_reads S out d j w),
    inner_zero_left]

include Y in
/-- Both directions of the entire physical emission completion fix the
original fixed space, independently of any installed assignment. -/
theorem emission_fixed (v : x.H.E) :
    factorUnitary E ((G).fixed v) = (G).fixed v ∧
      (factorUnitary E).symm ((G).fixed v) = (G).fixed v := by
  apply factorUnitary_fixes_complement E
  · rintro d ⟨j, side⟩
    cases side
    · rw [E.defectLevel]
      exact radial_fixed D S false d j v
    · exact admitted_fixed Y D d j v
  · exact fun d j => radial_fixed D S true d j v

variable {f : Factors x} (L : QG.Scalar.Microscopic.PhysicalClockFactor.Inputs E f)

/-- The incoming support and the actual 16r target head exclude the
fixed table from the full clock blocks, for either rotation sign. -/
theorem clock_fixed (hQ : ∀ j v, (G).fixed ((L.defect j).source v) = 0) (v : x.H.E) :
    QG.Scalar.Microscopic.PhysicalClockFactor.unitary L ((G).fixed v) = (G).fixed v ∧
      (QG.Scalar.Microscopic.PhysicalClockFactor.unitary L).symm ((G).fixed v) = (G).fixed v := by
  apply QG.Scalar.Microscopic.PhysicalClockFactor.fixes_complement L
  intro j
  constructor
  · apply apply_eq_zero_of_inner (L.defect j).sourceProjection.isSelfAdjoint
    intro w
    rw [← (G).fixed.adjoint_inner_left, (project_fixed G).1.adjoint_eq, hQ, inner_zero_left]
  · apply ext_inner_left ℂ
    intro w
    rw [adjoint_inner_right, inner_zero_right, QG.Scalar.Microscopic.PhysicalClockFactor.image_apply,
      ← L.targetHead j w, ← adjoint_inner_right,
      ((physicalLevels S true).projection 0 j).1.adjoint_eq, radial_fixed D S, inner_zero_right]

end RegisteredEmission
end QG.Scalar.Integration
