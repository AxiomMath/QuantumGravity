import QG.Scalar.Integration.SlowRows.RegisteredSlowMixedProjection
import QG.Scalar.Scattering.RadialRegistration

/-! Tower and motion identities on the registered free carrier. -/

noncomputable section

open MeasureTheory Set ContinuousLinearMap

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Fields.OccupiedSandwich Recognition
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

/-- Compression of any larger mixed raising row is the original smaller row. -/
theorem slow_mixed_raise_tower (c : Constants) (cut : ShearCut) (k : ℕ) {i n : ℕ}
    (hi : i ≤ n) :
    let R (s : ℕ) : Op completedHilbert := cubicMixedRaise (base c).F c cut k s
    let P (s : ℕ) : Op completedHilbert := (base c).F.number.P (Iic (s : ℝ))
    P i * R n * P i = R i := by
  intro R P
  have hLeft : P i * R n = R i := slow_mixed_raise_projection_left (base c).F c cut k hi
  have hRight : R i * P i = R i := by
    simpa only [P, R, min_eq_right (Nat.le_succ i)] using
      slow_mixed_raise_projection_right (H := completedHilbert) (base c).F c cut k i i
  rw [hLeft, hRight]

/-- Above the first admissible output ceiling, the mixed raising row is
constant on inputs with at most `d` particles. -/
theorem slow_mixed_raise_stable (c : Constants) (cut : ShearCut) (k : ℕ) {d n : ℕ}
    (hd : d + 1 ≤ n) :
    let R (s : ℕ) : Op completedHilbert := cubicMixedRaise (base c).F c cut k s
    let P (s : ℕ) : Op completedHilbert := (base c).F.number.P (Iic (s : ℝ))
    R n * P d = R (d + 1) * P d := by
  intro R P
  have h₁ : R n * P d = R (d + 1) := by
    simpa only [R, P, min_eq_left hd] using slow_mixed_raise_projection_right (H := completedHilbert) (base c).F c cut k d n
  have h₂ : R (d + 1) * P d = R (d + 1) := by
    simpa only [R, P, min_self] using slow_mixed_raise_projection_right (H := completedHilbert) (base c).F c cut k d (d + 1)
  exact h₁.trans h₂.symm

/-- The whole adjoint stabilizes on the same total-number cutoff. -/
theorem slow_mixed_raise_adjoint_stable (c : Constants) (cut : ShearCut) (k : ℕ) {d n : ℕ}
    (hd : d + 1 ≤ n) :
    let R (s : ℕ) : Op completedHilbert := cubicMixedRaise (base c).F c cut k s
    let P (s : ℕ) : Op completedHilbert := (base c).F.number.P (Iic (s : ℝ))
    (R n).adjoint * P d = (R (d + 1)).adjoint * P d := by
  intro R P
  have h₁ : P d * R n = R d :=
    slow_mixed_raise_projection_left (base c).F c cut k ((Nat.le_succ d).trans hd)
  have h₂ : P d * R (d + 1) = R d :=
    slow_mixed_raise_projection_left (base c).F c cut k (Nat.le_succ d)
  have he : (P d).comp (R n) = (P d).comp (R (d + 1)) := h₁.trans h₂.symm
  have hP : (P d).adjoint = P d := ((base c).F.number.symm _ measurableSet_Iic).adjoint_eq
  have hAdj := congrArg adjoint he
  rw [adjoint_comp, adjoint_comp, hP] at hAdj
  exact hAdj

end QG.Scalar.Integration.RegisteredSplitting
