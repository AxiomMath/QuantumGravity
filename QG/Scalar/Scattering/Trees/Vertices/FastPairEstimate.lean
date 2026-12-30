import QG.Scalar.Scattering.Trees.Vertices.FastFiveInputs
import QG.Scalar.Scattering.Trees.Vertices.TreePairEuler

/-! Bounds needed before the single signed division at a pair slot.
Only the tensor-tensor Ricci term can require a gauge change. -/

noncomputable section
namespace QG.Scalar.Scattering
open ScalarModel

def FastPairEstimate {ι : Type} [DecidableEq ι] (c : Constants) (L : ℝ)
    (k : ι → Four) (u : ι → Mode) : Prop :=
  ∀ a b : ι, a ≠ b →
    let p := derivativeMultiplier k {a}
    let q := derivativeMultiplier k {b}
    let H := (c.vertex : ℂ) • (u a).1
    let K := (c.vertex : ℂ) • (u b).1
    let t := L * |squareMass k {a,b}|
    ‖∑ i, ∑ j, flatRaise H i j * q i * q j‖ ≤ t ∧
      ∃ w, ∀ i j, ‖(quadraticRicci p q H K + flatGauge (derivativeMultiplier k {a,b}) w) i j‖ ≤ t

end QG.Scalar.Scattering
