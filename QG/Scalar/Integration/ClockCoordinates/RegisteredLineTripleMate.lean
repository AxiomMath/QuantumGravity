import QG.Scalar.Integration.ClockCoordinates.RegisteredLineTripleRotation
import QG.Boson.Mate

/-! The conjugate reflection exchanges the two signed frame contributions. -/

noncomputable section

open MeasureTheory
open scoped Classical ComplexConjugate

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Boson

set_option autoImplicit false

private theorem guardAverage_conj {n : ℕ} (c : Constants) (j : ℕ) (Q : Mat3)
    (v : Sector n) (a : Fin 3 ↪ Fin n) (k : Shell n) (l : Spins n) :
    Guard.average c j Q (fun p z => conj (v p z)) a k l = conj (Guard.average c j Q v a k l) := by
  simp only [Guard.average]
  split
  · rw [map_div₀, Complex.conj_ofReal, integral_conj]
  · simp only [map_zero]

/-- The mate reflects the shell and exchanges each frame with its negative. -/
theorem lineGuardAverage_mate {n : ℕ} (c : Constants) (j : ℕ) (Q : Mat3)
    (v : Sector n) (a : Fin 3 ↪ Fin n) (k : Shell n) (l : Spins n) :
    Guard.average c j Q (mateSector v) a k l = conj (Guard.average c j (-Q) v a (-k) l) := by
  let R := LinearIsometryEquiv.neg ℝ (E := Space3)
  have hR (p : Space3) : (-(1 : Mat3)).mulVec p = fun i => R p i := by
    simp only [Matrix.neg_mulVec, Matrix.one_mulVec]
    rfl
  change Guard.average c j Q (fun p z => conj (v (R ∘ p) z)) a k l = _
  rw [guardAverage_conj]
  congr 1
  have h := lineGuardAverage_pullback c j (-Q) (-1) R hR v a k l
  rwa [neg_mul_neg, mul_one] at h

/-- The mate pulls through the full symmetrized triple selector on raw shells.
The signed-frame exchange is pointwise for an arbitrary frame measure. -/
theorem lineGuardTriples_mate {n : ℕ} (c : Constants) (μ : Measure Mat3) (j : ℕ)
    (v : Sector n) (k : Shell n) (l : Spins n) :
    Guard.triples c μ j (mateSector v) k l = conj (Guard.triples c μ j v (-k) l) := by
  simp only [Guard.triples, map_div₀, map_pow, Complex.conj_ofReal]
  congr 1
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← integral_conj]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun Q => ?_
  simp only [lineGuardAverage_mate, neg_neg, map_div₀, map_add, map_ofNat, add_comm]

end QG.Scalar.Integration.RegisteredClockBlocks
