import QG.Scalar.Scattering.Transport.FieldGuardGate
import QG.Scalar.Scattering.Transport.FieldPrincipalProfiles
import QG.Scalar.Scattering.Transport.FieldPrincipalRest
import QG.Scalar.Scattering.Transport.FieldPhysicalPlacement

/-! The canonical selector and the actual enclosing copies suffice
for both the low occupations and the marked escape. -/

noncomputable section

open Filter MeasureTheory Set
namespace QG.Scalar.Scattering
open ScalarModel ScalarModel.BH Canonical.BH.IdleLaw
open private fieldProjection_low from QG.Scalar.Scattering.Transport.FieldPrincipalRest

variable {c : Constants} {x : Realized c} {f : Factors x} {J : ℝ}

structure FieldPrincipalEnclosure (d : Canonical.BH.HighClock x f J) where
  R : Op x.H
  project : Body.project R
  apart : d.data.guard.Pg * R = 0
  rest : ∀ v, d.data.guard.Pg v = 0 → R v = 0 → f.placement v = v
  clock : ∀ j ≥ d.s.floor, ∀ v, R (d.put j v) = d.put j v
  generators : Set x.H.E
  span : ∀ v, R v ∈ closure (Submodule.span ℂ generators : Set x.H.E)
  profiles : ∀ k (l : Spins k), FieldCutProfiles x generators l

namespace FieldPrincipalEnclosure
variable {d : Canonical.BH.HighClock x f J} (E : FieldPrincipalEnclosure d)

include E in
theorem low : ∀ v, finiteCount x 2 v → f.placement v = v := by
  apply fieldPrincipalLow d E.R E.rest
  refine fieldProjection_low E.project.1 ?_
  intro w n hn
  refine (ae_all_iff.mpr fun l : Spins n => ?_).mono fun _ h => funext h
  obtain ⟨ι, _, D, B, _, _, hB, _, hS, _⟩ := E.profiles n l
  filter_upwards [fieldCut_span_support l (fun q => ∃ i, q ∈ D i) hS (E.span w)] with k hk
  by_contra h
  obtain ⟨i,_⟩ := hk h
  have hc : 3 ≤ n := by
    simpa only [Fintype.card_fin] using (hB i).trans (Finset.card_le_univ (B i))
  omega

include E in
theorem principal :
    FieldCutAction x (unitaryOp f.placement - 1) ∧
      FieldCutAction x (fieldClockRange d).starProjection :=
  fieldPrincipalRest d E.R E.project E.apart E.rest (FieldCutAction.guard d.data.guard)
    (FieldCutAction.of_profiles E.R E.generators E.span E.profiles) E.clock

variable {w : Field x} {F : Barrier} {B : Canonical.BH.System w f J F}
    {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}
    {T : Table B} {D : Placement M T} {L : Chart D}

/-- The remaining bindings can use the pre-registration constructions
on the elementary boundary. All five factors use the same clock. -/
theorem escape (E : FieldPrincipalEnclosure B.clock) (N : Link D L)
    (hT : FieldPolygonRegular T) (hfinite : ∀ l : ℕ, Finite {s : Live B // s.val.1 < l})
    (hbind : FieldCutAction x (unitaryOp f.binding - 1))
    (hocc : FieldCutAction x (fieldCutLevelSum D.Q) →
      FieldCutAction x (unitaryOp f.occupied - 1)) :
    FieldCutEscape x (fieldPlacement f) :=
  FieldCutEscape.of_clock N hT hfinite E.principal.2 E.principal.1 hbind hocc

end FieldPrincipalEnclosure

end QG.Scalar.Scattering
