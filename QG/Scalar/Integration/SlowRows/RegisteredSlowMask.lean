import QG.Scalar.Integration.SlowRows.RegisteredSlowMotion
import QG.Scalar.Integration.LocalTests.RegisteredNearbyGroup
import QG.Scalar.Integration.Splitting.RegisteredSpeciesDecay

/-! The full-list sixteen-leg test on both sides of the slow shell sum,
with both sharp maximum projections retained on each test. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel ScalarModel.BH Boson Scattering RegisteredNearby
open Canonical.RadialDelay (Windows Bump)
open Canonical.CellFrame (decaysOnFree)
open Scattering.RadialRegistration (base)
open private times_le_cocompact from QG.Scalar.Scattering.Delay.DelayGeneratorSandwich
open private decay_mul_left decay_mul_right from QG.Scalar.Integration.Splitting.RegisteredSpeciesDecay

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

variable (c : Constants) (W : Windows) (Ec : ℝ) (g : Bump) (D : ℝ) (j : ℕ)

def slowMask : Op completedHilbert :=
  let P := slowProjection c W Ec j
  let B : Op completedHilbert := nearbyFull (base c) g D
  P * B * P

theorem slowMask_self : IsSelfAdjoint (slowMask c W Ec g D j) := by
  let B : Op completedHilbert := nearbyFull (base c) g D
  have hB : IsSelfAdjoint B := nearbyFull_self (base c) g D
  change IsSelfAdjoint (slowProjection c W Ec j * B * slowProjection c W Ec j)
  simp only [IsSelfAdjoint, star_mul, (slowProjection_project c W Ec j).1.star_eq,
    hB.star_eq, mul_assoc]

theorem slowMask_fixed :
    slowProjection c W Ec j * slowMask c W Ec g D j = slowMask c W Ec g D j := by
  let B : Op completedHilbert := nearbyFull (base c) g D
  let P := slowProjection c W Ec j
  have he : P * P = P := (slowProjection_project c W Ec j).2
  change P * (P * B * P) = P * B * P
  rw [← mul_assoc, ← mul_assoc, he]

theorem slowMask_motion (M : RadialMotion) :
    Function.Commute (slowMask c W Ec g D j) (M.act (base c)) :=
  let h := slowProjection_motion c W Ec j M
  (h.comp_left (nearbyFull_motion (base c) g D M)).comp_left h

theorem slowMask_field (out : Bool) :
    FieldAction out (fieldFamilies (base c)) (fieldFamilies (base c)) (slowMask c W Ec g D j) :=
  let h := slowProjection_field c W Ec j out
  (h.mul (nearbyFull_field (base c) g D out)).mul h

theorem slowMask_from_group (hD : D ≠ 0) (out : Bool) :
    FieldAction out (groupFamilies (base c)) (fieldFamilies (base c)) (slowMask c W Ec g D j) :=
  ((slowProjection_field c W Ec j out).comp (nearbyFull_from_group (base c) g hD out)).comp
    (slowProjection_group c W Ec j out)

theorem slowMask_free (hD : D ≠ 0) : decaysOnFree (base c) (slowMask c W Ec g D j) :=
  by
    let P : Op (base c).H := slowProjection c W Ec j
    have hf : decaysOnFree (base c) (nearbyFull (base c) g D) := fun out v =>
      (nearbyFull_free (base c) g hD v).mono_left (times_le_cocompact out)
    have hp (t : ℝ) : Commute P ((base c).F.free t) :=
      ContinuousLinearMap.ext fun v => slowProjection_free c W Ec j v t
    exact decay_mul_right (x := base c) (decay_mul_left P hf) hp

end QG.Scalar.Integration.RegisteredSplitting
