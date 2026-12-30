import QG.Scalar.Laboratory.Communication.WorkingSpace.LevelProductPrice
import QG.Scalar.Laboratory.Communication.WorkingSpace.LevelUnit

/-! Uniform polynomial prices of the exact level matrix units. -/

noncomputable section
open scoped BigOperators

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Oscillator Fields

/-- A polynomial price of degree d for each Weyl row gives the exact
occupation weights in the matrix-unit price, for any axis list. -/
theorem levelMatrixUnit_rowPrice (d : ℕ) :
    ∃ G : ℝ, 1 ≤ G ∧ ∀ {H : Hilbert} {ι : Type} [Fintype ι]
      (E : Spectrum H), E.nonnegative → ∀ (m : ℕ) (C : ℝ), 1 ≤ C →
      ∀ (A : ι → PlaneAction H (1 + 0)) (B : Resolution 1 0),
        (∀ i z, RowPrice E m m (C * (1 + ‖z‖) ^ d) (unitaryOp ((A i).W z))) →
        ∀ (axes : List ι) (a b : ι → ℕ),
          RowPrice E m m
            ((G * C) ^ (3 * axes.length) *
              (1 + ∑ i, (a i : ℝ)) ^ ((d + 1) * axes.length) *
              (1 + ∑ i, (b i : ℝ)) ^ ((d + 1) * axes.length))
            (levelMatrixUnit A B axes a b) := by
  obtain ⟨G, hG, hPlane⟩ := levelPlane_uniformPrice d
  refine ⟨G, hG, ?_⟩
  intro H ι _ E hE m C hC A B hW axes a b
  have hAxis (i : ι) := hPlane E m C hC (A i) B (hW i)
  have hM : 0 ≤ G * C := mul_nonneg (zero_le_one.trans hG) (zero_le_one.trans hC)
  have hRise k := levelRiseProduct_rowPrice hE hM A B d (fun i => (hAxis i).1) axes k
  have hVac := levelVacuumProduct_rowPrice hE A (fun i => (hAxis i).2) axes
  rw [levelMatrixUnit]
  convert ((hRise a).1.mul hVac).mul (hRise b).2 using 1
  rw [show 3 * axes.length = axes.length + axes.length + axes.length by omega, pow_add, pow_add]
  ring

end QG.Scalar.Measurements.Laboratory
