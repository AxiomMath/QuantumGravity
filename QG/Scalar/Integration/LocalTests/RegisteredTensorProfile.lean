import QG.Boson.TensorTests.Screen
import QG.Scalar.Fields.Occupation.ScalarConversion

/-! The physical tensor profile of `sp:I:geo:encoding`. The coordinates are the total
momentum p and the first momentum k. Both daughter arguments are projected onto their
tensor screens. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Integration.RegisteredTensor

open ScalarModel Boson.TensorTests
open Fields.ScalarConversion (bump)

set_option autoImplicit false

def contraction (v : Fibre) (k : Space3) : ℂ :=
  ∑ i, ∑ j, (k i : ℂ) * (k j : ℂ) * v (tt i j)

def overlap (k l : Space3) (s : Spins 2) : ℂ :=
  ∑ i, ∑ j, screenCoordinate (tt i j) k (s 0) * screenCoordinate (tt i j) l (s 1)

def raw (a : ℝ) (j : ℕ) (p k : Space3) (v : Fibre) (s : Spins 2) : ℂ :=
  ((bump a j k * bump a j (p - k) : ℝ) : ℂ) *
    (contraction v k + contraction v (p - k)) * overlap k (p - k) s

def power (a : ℝ) (j : ℕ) (p : Space3) (v : Fibre) : ℝ :=
  ∫ k : Space3, ∑ s, ‖raw a j p k v s‖ ^ 2

/-- Plus and cross components at momentum parallel to the first axis. -/
def axialTensor (x y : ℂ) : Fibre :=
  Sum.elim (fun ij => (!![0, 0, 0; 0, x, y; 0, y, -x] : Matrix Axis Axis ℂ) ij.1 ij.2) (fun _ => 0)

/-- The squared norm of the plus column per unit incident norm.
Its input tensor has squared norm two. -/
def mass (a : ℝ) (j : ℕ) (p : Space3) : ℝ :=
  power a j (‖p‖ • axis 0) (axialTensor 1 0) / 2

def profile (a : ℝ) (j : ℕ) (p k : Space3) (v : Fibre) (s : Spins 2) : ℂ :=
  raw a j p k v s / Real.sqrt (mass a j p)

end QG.Scalar.Integration.RegisteredTensor
