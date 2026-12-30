import QG.Scalar.Integration.SlowRows.RegisteredSlowTail
import QG.Scalar.Integration.SlowRows.RegisteredSlowSeries

/-! The actual double sandwich at a single dyadic maximum. All tests
act on the whole list, including the legs outside the annulus. -/

noncomputable section

open Set MeasureTheory

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel ScalarModel.BH Boson Scattering RegisteredNearby
open Canonical.RadialDelay (Bump Windows)
open Canonical.CellFrame (decaysOnFree)
open Scattering.RadialRegistration (base)
open private decay_mul_left from QG.Scalar.Integration.Splitting.RegisteredSpeciesDecay

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable (c : Constants) (W : Windows) (Ec : ℝ) (g : Bump) (D : ℝ)
    (K : ℕ → Op completedHilbert) (j : ℕ)

/-- P is inserted for convergence on the right of the sum. The right
mask X = P B P absorbs it exactly. -/
def slowGenerator : Op completedHilbert :=
  let X := slowMask c W Ec g D j
  X * (∑' k, slowShell K j k * slowProjection c W Ec j) * X

theorem slowGenerator_support {Q : Op completedHilbert} (hQ : IsSelfAdjoint Q)
    (hP : Q * slowProjection c W Ec j = slowProjection c W Ec j) :
    Q * slowGenerator c W Ec g D K j * Q = slowGenerator c W Ec g D K j := by
  let X := slowMask c W Ec g D j
  have he := slowMask_fixed c W Ec g D j
  have hl : Q * X = X := by
    change Q * slowMask c W Ec g D j = _
    rw [← he, ← mul_assoc, hP, he]
  have hr : X * Q = X := by
    have hs := congrArg star hl
    have hx : IsSelfAdjoint X := slowMask_self c W Ec g D j
    rwa [star_mul, hx.star_eq, hQ.star_eq] at hs
  let T := ∑' k, slowShell K j k * slowProjection c W Ec j
  change Q * (X * T * X) * Q = X * T * X
  rw [← mul_assoc, ← mul_assoc, hl, mul_assoc (X * T), hr]

theorem slowGenerator_free (hD : D ≠ 0) :
    decaysOnFree (base c) (slowGenerator c W Ec g D K j) :=
  decay_mul_left (x := base c) (slowMask c W Ec g D j *
    (∑' k, slowShell K j k * slowProjection c W Ec j)) (slowMask_free c W Ec g D j hD)

variable {c K j} {lo hi C : ℝ} {p : ℕ}

/-- The literal series in `sp:I:qu:remaining`, with its original threshold and without a
total-count cutoff inside its terms. -/
theorem slowGenerator_hasSum (hC : 0 ≤ C)
    (hk : ∀ k ≥ j, SlowKernel c lo hi C p k (K k)) :
    let X := slowMask c W Ec g D j
    HasSum (fun k => X * slowShell K j k * X) (slowGenerator c W Ec g D K j) := by
  intro X
  have h := (slowShell_summable W Ec hC hk).hasSum
  refine ((h.mul_left X).mul_right X).congr_fun ?_
  intro k
  have he : slowProjection c W Ec j * X = X := slowMask_fixed c W Ec g D j
  simp only [mul_assoc, he]

theorem slowGenerator_field (hC : 0 ≤ C)
    (hk : ∀ k ≥ j, SlowKernel c lo hi C p k (K k)) (hD : D ≠ 0) (out : Bool) :
    FieldAction out (fieldFamilies (base c)) (fieldFamilies (base c))
      (slowGenerator c W Ec g D K j) := by
  have h := (slowShell_summable W Ec hC hk).hasSum
  have ht := field_group_hasSum (base c) out h (fun k => slowShell_split W Ec hk k out)
  exact ((slowMask_from_group c W Ec g D j hD out).comp ht).comp
    (slowMask_field c W Ec g D j out)

theorem slowGenerator_block (hC : 0 ≤ C) (hk : ∀ k ≥ j, SlowKernel c lo hi C p k (K k))
    (hEdge : r j ^ (31/32 : ℝ) ≤ r j * Real.exp (-(Real.log (r j) ^ (5/8 : ℝ)))) :
    OccupiedBlock c W Ec (Ici (c.mass * r j ^ (31/32 : ℝ))) (slowGenerator c W Ec g D K j) := by
  have h := slowGenerator_hasSum W Ec g D hC hk
  refine ⟨slow_sum_self h ?_, slowGenerator_support c W Ec g D K j
      ((base c).F.energy.symm _ measurableSet_Ici) (slowProjection_energy c W Ec j hEdge),
    slowGenerator_support c W Ec g D K j (occupiedProjection_project c W Ec).1
      (slowProjection_occupied c W Ec j), ?_⟩
  · intro k
    simp only [IsSelfAdjoint, star_mul, (slowMask_self c W Ec g D j).star_eq,
      (slowShell_self hk k).star_eq, mul_assoc]
  · intro M
    exact slow_sum_motion c M h fun k =>
      slow_compression_motion c M (slowMask_motion c W Ec g D j M) (slowShell_motion hk k M)

end QG.Scalar.Integration.RegisteredSplitting
