import QG.Scalar.Scattering.LateTime.Groups.LateGroupBuffer
import QG.Scalar.Scattering.LateTime.Angles.LateLabSupport

/-! The Cartesian expression at a translated log mass. The parameter a
is the ratio of the two invariant masses. The spectator is unchanged. -/

noncomputable section
open Set
namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

variable {m n : ℕ}

def lateGroupFour (a : ℝ) (P : Four) : Four :=
  (Real.sqrt (‖P.2‖^2 + (a * invariantMass P)^2),P.2)

def lateGroupMove (c : Constants) (a : ℝ) (p : Shell m) : Shell m :=
  let q := c.hbar • p
  let P := total q
  c.hbar⁻¹ • shellAt (restShape q) (a * invariantMass P) (lateGroupFour a P)

def lateGroupDensity (c : Constants) (p : Shell m) : ℝ :=
  let q := c.hbar • p
  let P := total q
  halfDensity m (invariantMass P) P.1 * jac c q

def lateGroupRatio (c : Constants) (a : ℝ) (p : Shell m) : ℝ :=
  lateGroupDensity c (lateGroupMove c a p) / lateGroupDensity c p

def lateGroupRegion (c : Constants) (m n : ℕ) (ε : ℝ) :
    Set (ℝ × Shell n × Shell m) :=
  {z | z.1 ∈ Icc (Real.exp (-1)) (Real.exp 1) ∧ ‖z.2.1‖ ≤ 1 ∧
    LateLabRegion ε 1 (c.hbar • z.2.2) ∧
    LateLabRegion ε 1 (c.hbar • lateGroupMove c z.1 z.2.2)}

end QG.Scalar.Scattering
