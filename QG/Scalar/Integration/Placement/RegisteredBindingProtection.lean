import QG.Scalar.Integration.Emission.RegisteredEmissionSeparation
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingReserveGraph

/-! Evaluate the binding completion on the whole admitted and radial
banks, including every positive depth, before installing the cuts. -/

noncomputable section
open ContinuousLinearMap Set
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredEmission
open ScalarModel ScalarModel.BH Canonical.BindingRanges
open QG.Scalar.Binding (radiusCalibration)
open QG.Scalar.Binding.BindingChainAssembly (first_head_sum unitary)
open QG.Scalar.Binding.BindingVacancyBanks (firstVacancy assignedVacancy)
open QG.Scalar.Binding.VacancyPatchBanks (inner_eq_zero_of_apart)
open QG.Scalar.Microscopic.RadialEmissionBank (PhysicalSources FactorInputs physicalLevels physicalLevel_reads)
open QG.Scalar.Microscopic.OpeningOccupiedRestrictions (AdmittedEnclosure)
open private admitted_annihilates_vacancy from QG.Scalar.BlackHoles.Microscopic.Clocks.OpeningOccupiedRestrictions
open private first_read assigned_read from QG.Scalar.BlackHoles.Binding.Vacancies.BindingReserveGraph
open private below from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCompletion
open private apply_eq_zero_of_inner from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCompatibility
open private project_fixed from QG.Scalar.BlackHoles.Binding.PrivateRegisters.FixedCompression

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {n : ℕ} {C τ : ℝ}
    {G : QG.Scalar.Binding.FixedCompression.Inputs radiusCalibration x n}
    (D : QG.Scalar.Binding.BindingReserveInputs.Data x radiusCalibration n C τ)
    {S : PhysicalSources x} {E : FactorInputs S}

/-- The active reads are precisely the fixed head, the positive first
copies and every assigned copy. -/
theorem binding_outside (A : QG.Scalar.Binding.BindingChainAssembly.Inputs G) {v : x.H.E}
    (h0 : G.fixed v = 0)
    (h1 : ∀ m d u, (firstVacancy x m d).reads u → ⟪u, v⟫_ℂ = 0)
    (h2 : ∀ e m d u, (assignedVacancy x e m d).reads u → ⟪u, v⟫_ℂ = 0) :
    unitary A v = v := by
  have hf (d m : ℕ) : A.first.level d m v = 0 := by
    cases d with
    | zero =>
      have h := DFunLike.congr_fun (below A.first G.fixed (first_head_sum A) m) v
      change A.first.level 0 m (G.fixed v) = A.first.level 0 m v at h
      simpa only [h0, map_zero] using h.symm
    | succ d =>
      apply apply_eq_zero_of_inner (A.first.projection (d+1) m).1
      exact fun u => h1 m d _ (first_read A m d u)
  have ha : ∀ d i, A.assigned.level d i v = 0 := by
    rintro d ⟨m, e⟩
    apply apply_eq_zero_of_inner (A.assigned.projection d (m, e)).1
    exact fun u => h2 e m d _ (assigned_read A m e d u)
  have hz : A.head v = 0 := norm_eq_zero.mp (by rw [A.headNorm, h0, norm_zero])
  change A.head v + A.assigned.shift (A.first.shift.toContinuousLinearMap.adjoint v) = v
  rw [hz, A.first.adjoint_identityOutside v hf, A.assigned.shift_identityOutside v ha, zero_add]

theorem binding_supported {v : x.H.E} (h0 : D.fixed.fixed v = 0)
    (hs : QG.Scalar.Binding.MovingCompatibility.NoScalarVacancyWaves x v) :
    D.binding D.physicalSymmetries v = v := by
  apply binding_outside (QG.Scalar.Binding.BindingPhysicalChains.inputs D.fixed D.physicalSymmetries D.headApart) h0
  · exact fun _ _ _ hu => QG.Scalar.Binding.MovingCompatibility.inner_eq_zero_of_noScalarVacancy _ hu hs
  · exact fun _ _ _ _ hu => QG.Scalar.Binding.MovingCompatibility.inner_eq_zero_of_noScalarVacancy _ hu hs

theorem binding_radial (S : PhysicalSources x) (out : Bool) (d i : ℕ) (v : x.H.E) :
    D.binding D.physicalSymmetries ((physicalLevels S out).level d i v) =
      (physicalLevels S out).level d i v := by
  have hr := QG.Scalar.Microscopic.EmissionBanks.patch_reads_of_depth x (out, i) d (physicalLevel_reads S out d i v)
  apply binding_outside (QG.Scalar.Binding.BindingPhysicalChains.inputs D.fixed D.physicalSymmetries D.headApart)
  · exact QG.Scalar.Binding.MovingFixedSeparation.fixed_vacancy_zero D _ hr
  · exact fun m k _ hu => inner_eq_zero_of_apart x _ _ (QG.Scalar.Microscopic.EmissionBanks.firstApart x m k (out, i)) hu hr
  · exact fun e m k _ hu => inner_eq_zero_of_apart x _ _
      (QG.Scalar.Microscopic.EmissionBanks.assignedApart x e m k (out, i)) hu hr

theorem admitted_inner (E : FactorInputs S) (d i : ℕ) {u : x.H.E}
    (hu : E.source.level d (i, true) u = 0) (v : x.H.E) :
    ⟪u, E.source.level d (i, true) v⟫_ℂ = 0 := by
  rw [← adjoint_inner_left, (E.source.projection d (i, true)).1.adjoint_eq, hu, inner_zero_left]

theorem binding_admitted (Y : AdmittedEnclosure E) (d i : ℕ) (v : x.H.E) :
    D.binding D.physicalSymmetries (E.source.level d (i, true) v) =
      E.source.level d (i, true) v := by
  apply binding_outside (QG.Scalar.Binding.BindingPhysicalChains.inputs D.fixed D.physicalSymmetries D.headApart)
  · apply apply_eq_zero_of_inner (project_fixed D.fixed).1
    exact fun u => admitted_inner E d i (admitted_fixed Y D d i u) v
  · exact fun _ _ _ hu => admitted_inner E d i (admitted_annihilates_vacancy Y _ hu d i) v
  · exact fun _ _ _ _ hu => admitted_inner E d i (admitted_annihilates_vacancy Y _ hu d i) v

end QG.Scalar.Integration.RegisteredEmission
