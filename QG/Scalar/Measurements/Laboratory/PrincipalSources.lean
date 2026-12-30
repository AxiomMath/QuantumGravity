import QG.Scalar.Measurements.Laboratory.LabelSharp
import QG.Scalar.BlackHoles.Microscopic.Clocks.ProtectedLoanAdmitted
import QG.Scalar.Scattering.Transport.FieldPrincipalPlacement

/-! The guard and auxiliary generator support suffice for fixation by the
original principal placement. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab ScalarModel.BH Canonical
open QG.Scalar.Binding.OccupiedHard (HardFraction)
open QG.Scalar.Integration.RegisteredEmission (legProjection legProjection_apart)
open Scattering (FieldPrincipalEnclosure)
open private closure_span_pairing_left supported_pairing_zero
  from QG.Scalar.BlackHoles.Microscopic.Clocks.ProtectedLoanAdmitted
open private apply_eq_zero_of_inner from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCompatibility

set_option autoImplicit false

/-- Each of these support tests excludes overlap with the laboratory
columns selected by the forty-label multiplier. -/
def OutsideLabels {c : Constants} (x : Realized c) (u : x.H.E) : Prop :=
  HardFraction x (1/20) u ∨ legProjection x (1/40) u = 0 ∨
    BodyPlacement.Supported x u (fun n _ _ => n < 40) ∨
    BodyPlacement.Supported x u (fun _ k a => ∃ i, 1 ≤ frequency c (k i) ∧ a i ≠ sc)

private theorem outsideLabels_inner_zero {c : Constants} {x : Realized c} {j : ℕ}
    {D : Labels x j} {P : Op x.H} (hj : 2 ≤ j) (h : projection D P)
    {u : x.H.E} (hu : OutsideLabels x u) (v : x.H.E) : ⟪u, P v⟫_ℂ = 0 := by
  rcases hu with hHard | hSoft | hCount | hSpin
  · exact projection_apart_of_hard hj h hHard v
  · exact inner_eq_zero_symm.mp (legProjection_apart hSoft (projection_hard hj h v))
  · apply supported_pairing_zero hCount (projection_supported h v)
    intro _ _ _ hLt hMult
    exact (not_lt_of_ge (multiplier_count_ge_forty hMult)) hLt
  · apply supported_pairing_zero hSpin (projection_supported h v)
    rintro _ _ _ ⟨i, hi, hNotScalar⟩ hMult
    exact hNotScalar (multiplier_scalar_of_frequency_ge_one hMult i hi)

/-- A principal placement fixes all labelled columns when every auxiliary
generator satisfies one of the four support tests. -/
theorem principal_fixes_projection {c : Constants} {x : Realized c}
    {s : Schedule} {J : ℝ} {j : ℕ} {D : Labels x j} {P : Op x.H}
    (G : Guard.Cut x s J) (R : Op x.H) (hR : IsSelfAdjoint R)
    (S : Set x.H.E) {V : Unitary x.H x.H}
    (rest : ∀ v, G.Pg v = 0 → R v = 0 → V v = v)
    (span : ∀ v, R v ∈ closure (Submodule.span ℂ S : Set x.H.E))
    (separate : ∀ u ∈ S, OutsideLabels x u) (hj : 2 ≤ j) (h : projection D P) :
    ∀ v, V (P v) = P v := by
  intro v
  apply rest (P v) (projection_sharp_zero G hj h v)
  apply apply_eq_zero_of_inner (x := x) hR
  exact fun w => closure_span_pairing_left (span w) fun u hu =>
    outsideLabels_inner_zero hj h (separate u hu) v

/-- The specialization to the original field principal enclosure uses its
actual guard, residual projection, generators and placement. -/
theorem fieldPrincipalEnclosure_fixes_projection {c : Constants} {x : Realized c}
    {f : Factors x} {J : ℝ} {d : Canonical.BH.HighClock x f J}
    (E : FieldPrincipalEnclosure d) (separate : ∀ u ∈ E.generators, OutsideLabels x u)
    {j : ℕ} {D : Labels x j} {P : Op x.H} (hj : 2 ≤ j) (h : projection D P) :
    ∀ v, f.placement (P v) = P v :=
  principal_fixes_projection d.data.guard E.R E.project.1 E.generators E.rest E.span separate hj h

end QG.Scalar.Measurements.Laboratory
