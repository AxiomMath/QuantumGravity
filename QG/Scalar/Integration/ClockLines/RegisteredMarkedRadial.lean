import QG.Scalar.Integration.Placement.RegisteredBlockExchange

/-! The earlier placement fixes every radial emission depth on both banks. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Witness Boson QG.Approximation Fields Scattering
open Scattering.RadialRegistration (base)
open RegisteredPrincipalVacancies QG.Scalar.Measurements.Laboratory
open private prior_vacancy_zero from QG.Scalar.Integration.Placement.RegisteredPriorGuards
open private closure_span_pairing_left from QG.Scalar.BlackHoles.Microscopic.Clocks.ProtectedLoanAdmitted
open private apply_eq_zero_of_inner from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCompatibility

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 4096

/-- The radial patch lies in the zero space of the guard and is
orthogonal to the auxiliary span. The laboratory also fixes it. -/
theorem OriginalPlacement.radial
    {c : Constants} {J₀ M C t b : ℝ} {width : ℕ → ℝ} {start : ℕ}
    {Z : RegisteredClockBlocks} {V₀ : FactorMap (elementaryBoundary c)}
    {g : Guard.Cut (base c) Z.s J₀} {aux : Set completedHilbert.E}
    (old : Z.OriginalPlacement V₀ g aux M C t b width start)
    (floor : 4 ≤ Z.s.floor)
    (spare : ∀ u ∈ aux, QG.Scalar.Binding.MovingCompatibility.NoScalarVacancyWaves (base c) u ∨
      ∃ (I : Set ℝ) (a : ℕ × ℕ), (QG.Scalar.Binding.vacancyFramePatch (base c) I (spareLabel a)).reads u)
    {P₁ P₂ : ℕ → JointPrice} (lab : ElementaryPlan c P₁ P₂)
    {mesh : Canonical.RadialDelay.UpperMesh} (G : ∀ j, lab.start ≤ j → Bins mesh j) :
    ∀ out i d v, (QG.Scalar.Microscopic.EmissionBanks.depthPatch (base c) (out,i) d).reads v →
      (V₀.trans (lab.factor G)).map v = v := by
  intro out i d v hv
  let K := (Submodule.span ℂ aux).topologicalClosure
  have hProject : IsSelfAdjoint (auxiliaryProjection (H := completedHilbert) aux) :=
    isSelfAdjoint_starProjection K
  have hAux : auxiliaryProjection (H := completedHilbert) aux v = 0 := by
    apply apply_eq_zero_of_inner (x := base c) hProject
    intro w
    apply closure_span_pairing_left (x := base c) (K.starProjection_apply_mem w)
    intro u hu
    exact inner_eq_zero_symm.mp (emission_depth_spare_inner (out,i) d (spare u hu) hv)
  have hOld := old.rest v (prior_vacancy_zero g floor _ hv) hAux
  change lab.motion G (V₀.map v) = v
  rw [hOld]
  exact lab.motion_emission G (out,i) d v hv

end QG.Scalar.Integration.RegisteredClockBlocks
