import QG.Scalar.Laboratory.Communication.Controllers.FibreLimit
import QG.Scalar.Measurements.Laboratory.LabelSeparation
import QG.Scalar.Measurements.Laboratory.FittedExperiment

/-! One family of disjoint lab projections. Its realization requires only
a graph on the whole image and fixation by each late factor. -/

noncomputable section
open Filter

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab
open Canonical.CellFrame (spatiallyEquivariant)

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {ha : Assigned x f}

theorem eventually_projection_disjoint (c : Constants) :
    ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N, j ≠ k →
      ∀ (x : Realized c) {D : Labels x j} {E : Labels x k} {P Q : Op x.H},
      projection D P → projection E Q → P * Q = 0 := by
  obtain ⟨N, h⟩ := eventually_selector_disjoint c
  refine ⟨N, fun j hj k hk hjk x D E P Q hP hQ => ?_⟩
  have hRight : P * D.U = P := by
    simpa only [star_mul, (selector_projection D).2.star_eq, hP.1.star_eq]
      using congrArg star hP.2.2.1
  rw [← hRight, ← hQ.2.2.1, mul_assoc, ← mul_assoc D.U, h j hj k hk hjk x D E, zero_mul, mul_zero]

namespace Announcement

variable (Y : Announcement w ha)

/-- On an inactive prefix no images have to be reserved. -/
def sourceCut (j : ℕ) : Op x.H :=
  if hj : Y.start ≤ j then (Y.stage j hj).announced_equivariant.cut else 0

theorem sourceCut_tests {j : ℕ} (hj : Y.start ≤ j) :
    let R := (Y.stage j hj).announced
    let P := Y.sourceCut j
    projection (ordinaryLabels x j) P ∧ R.Covers P ∧
      spatiallyEquivariant x P ∧ spatiallyEquivariant x R.kernel := by
  have h := (Y.stage j hj).announced_equivariant
  rw [sourceCut, dite_eq_left hj]
  exact ⟨h.support, h.covers, h.cut_spatial, h.spatial⟩

theorem sourceCut_disjoint :
    ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N, j ≠ k → Y.sourceCut j * Y.sourceCut k = 0 := by
  obtain ⟨N,hN⟩ := eventually_projection_disjoint c
  refine ⟨max Y.start N, fun j hj k hk h => ?_⟩
  obtain ⟨hj',hjN⟩ := max_le_iff.mp hj
  obtain ⟨hk',hkN⟩ := max_le_iff.mp hk
  exact hN j hjN k hkN h x (Y.sourceCut_tests hj').1 (Y.sourceCut_tests hk').1

/-- The fit is on the entire projected space. The flags, orientations,
programmes and aperture tests require no further placement data. -/
def RealizedCut : Prop :=
  ∀ᶠ j in atTop, ∀ hj : Y.start ≤ j,
    let P := Y.sourceCut j
    (Y.stage j hj).announced.PriorFit c x.F.energy (QG.Scalar.Integration.registeredPrincipalProduct f) P ∧
    (∀ v, f.emission (P v) = P v) ∧ (∀ v, f.occupied (P v) = P v) ∧
    (∀ v, f.clockRotation (P v) = P v) ∧ ∀ v, f.binding (P v) = P v

theorem RealizedCut.fitted {Y : Announcement w ha} (h : Y.RealizedCut) : Y.Fitted Y.sourceCut := by
  filter_upwards [h] with j hFit hj
  obtain ⟨hP,hCover,_⟩ := Y.sourceCut_tests hj
  obtain ⟨hGraph,hE,hO,hR,hB⟩ := hFit hj
  exact ⟨hP,hCover,hGraph,hE,hO,hR,hB⟩

end Announcement

end QG.Scalar.Measurements.Laboratory
