import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterDipole
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterMonopole
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterVacuumScalar

/-! The master fields in the units and component order of the marked read. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null
open scoped Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private monopoleG from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}
  {P : SeedDiamondRawInputs e z τ b} {hχ : Completion χ} {hz : Seed c χ θ z}
  {h : Source}

/-- Each angular index reads the same signed displacement on every leaf.
In the high even pair, component zero is the tensor and one is the scalar. -/
def SeedMasterMove.wave (V : SeedMasterMove P hχ hz h) (positive : Bool)
    (H : Harmonics) (j : ModeIndex) : QuotientPoint → ℝ :=
  let D := P.realize hχ hz
  let v := movePoints D.g D.field h V.ξ
  let ψ := seedMasterReadScalar D H j v.2
  let ℓ := seedMasterReadLapse D H j v.1
  let w := seedMasterReadClock D H j v.1
  if j.type = .odd then seedMasterOddField D H j v.1
  else if positive = false ∧ j.degree < 2 then fun p => p.2 * ψ p / Real.sqrt c.hbar
  else if j.degree = 0 then
    let g := monopoleG P
    let n := seedMasterMonopoleMomentum P ψ ℓ w
    fun p => (p.2 * ψ p - g p * (n p / (g p)^2)) / Real.sqrt c.hbar
  else
    let a := angular j
    let s := seedMasterReadShear D H j v.1
    let U := seedMasterReadShift D H j v.1
    let X := seedMasterReducedH c a s ψ
    let n := seedMasterReducedMomentum P a s ψ U ℓ w
    let T := seedMasterTransform P a X n
    fun p => T p (if j.type = .polar then 0 else 1) / Real.sqrt c.hbar

end QG.Scalar.Laboratory
