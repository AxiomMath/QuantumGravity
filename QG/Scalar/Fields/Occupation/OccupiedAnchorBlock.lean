import QG.Scalar.Fields.Occupation.OccupiedAnchorMotion
import QG.Scalar.Fields.Occupation.OccupiedFockMotion
import QG.Scalar.Fields.Occupation.OccupiedMixedMotion
import QG.Scalar.Fields.Occupation.OccupiedShiftKernel

/-! The signed action and occupied block of the original nearby anchor. -/

noncomputable section

open Set

namespace QG.Scalar.Fields.OccupiedSandwich

open ScalarModel ScalarModel.BH Boson Scattering Canonical.RadialDelay
open QG.Scalar.Integration.RegisteredSplitting
open Scattering.RadialRegistration (base)
open private commute_finset_sum from QG.Scalar.Integration.Splitting.RegisteredSpeciesMotion

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

theorem occupiedAnchorCubic_motion (c : Constants) (cut : ShearCut) (j : ℕ)
    (M : RadialMotion) :
    Function.Commute (Complex.I • occupiedAnchorCubic c cut j : Op completedHilbert)
      (M.act (base c)) := by
  let x := base c
  let T (k : ℕ) : Op x.H := occupiedAnchorShell x cut (anchorClass j) (j/3) k
  change Function.Commute
    (Complex.I • (∑ k ∈ anchorShellIndices (r j), T k) : Op x.H) (M.act x)
  rw [Finset.smul_sum]
  refine commute_finset_sum (x := x) M _ _ fun k _ => ?_
  let N := ⌈((22/10 : ℝ) * anchorDyad (anchorClass j) (j/3)) ^ 3⌉₊
  exact CubicShellInput.row_motion (base c) N k (annularCanonicalCubicShellInput c cut k)
    occupiedCubicDefectBump _ M (canonicalCubicMixedRow_motion (base c) M cut k N)
    (occupiedAnchor_transfer c cut k)

/-- The window and carrier sandwich include both sides of the full
position test, the odd continuous clip and the free energy average. -/
theorem occupiedAnchorBlock (c : Constants) (W : Windows) (Ec : ℝ) (g : Bump)
    (D : ℕ → ℝ) (cut : ShearCut) (j : ℕ) :
    OccupiedBlock c W Ec (Ioo (9/20 * (c.mass * r j)) (11/5 * (c.mass * r j)))
      (occupiedAnchorRow c W Ec g D cut j) :=
  occupiedAnchorRow_block c W Ec g D cut j (occupiedAnchorCubic_motion c cut j)

end QG.Scalar.Fields.OccupiedSandwich
