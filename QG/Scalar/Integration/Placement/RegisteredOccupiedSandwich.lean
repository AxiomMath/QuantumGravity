import QG.Scalar.Integration.Splitting.RegisteredAnchorInstallation
import QG.Scalar.Integration.SlowRows.RegisteredSlowInstallation

/-! Occupied-carrier displacement identities for the installed anchor and
slow maps in both directions. -/

noncomputable section

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson
open Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

variable {c : Constants} {W : Windows} {Ec B : ℝ}
  {H K F : ℕ → Op completedHilbert} {U : Unitary completedHilbert completedHilbert}

private theorem occupied_sandwich_inverse
    (h : let P := occupiedProjection c W Ec; ∀ u, U u - u = P (U (P u) - P u)) :
    let P := occupiedProjection c W Ec
    ∀ u, U.symm u - u = P (U.symm (P u) - P u) := by
  intro P u
  have hOp : unitaryOp U - 1 = P * (unitaryOp U - 1) * P :=
    ContinuousLinearMap.ext h
  have hP : star P = P := (occupiedProjection_project c W Ec).1.star_eq
  have hU : star (unitaryOp U) = unitaryOp U.symm := U.adjoint_eq_symm
  have hInverse : unitaryOp U.symm - 1 = P * (unitaryOp U.symm - 1) * P := by
    simpa only [star_mul, star_sub, star_one, hP, hU, mul_assoc] using congrArg star hOp
  exact DFunLike.congr_fun hInverse u

/-- The anchor displacement is sandwiched by the common occupied projection. -/
theorem Anchor.sandwich (h : Anchor c W Ec H U) :
    let P := occupiedProjection c W Ec
    ∀ u, U u - u = P (U (P u) - P u) := by
  obtain ⟨X, hX, rfl⟩ := h
  exact occupiedProjection_sandwich_trans
    (occupiedProjection_sandwich_trans (hX 0 (by decide)).sandwich (hX 1 (by decide)).sandwich)
    (hX 2 (by decide)).sandwich

/-- The inverse anchor displacement has the same sandwich. -/
theorem Anchor.sandwich_inverse (h : Anchor c W Ec H U) :
    let P := occupiedProjection c W Ec
    ∀ u, U.symm u - u = P (U.symm (P u) - P u) :=
  occupied_sandwich_inverse h.sandwich

/-- The full boundary, diagonal correction, and slab give the same occupied sandwich. -/
theorem Slow.sandwich (h : Slow c W Ec B K F U) :
    let P := occupiedProjection c W Ec
    ∀ u, U u - u = P (U (P u) - P u) := by
  obtain ⟨S, C, D, hS, hC, hD, rfl⟩ := h
  exact occupiedProjection_sandwich_trans
    (occupiedProjection_sandwich_trans hC.sandwich hD.sandwich) hS.sandwich

/-- The inverse slow displacement has the same sandwich. -/
theorem Slow.sandwich_inverse (h : Slow c W Ec B K F U) :
    let P := occupiedProjection c W Ec
    ∀ u, U.symm u - u = P (U.symm (P u) - P u) :=
  occupied_sandwich_inverse h.sandwich


end QG.Scalar.Integration.RegisteredSplitting
