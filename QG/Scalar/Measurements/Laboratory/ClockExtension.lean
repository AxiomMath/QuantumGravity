import QG.Scalar.Integration.ClockLines.RegisteredCarrierShell
import QG.Scalar.Integration.Placement.RegisteredClockBlocks

/-! Extending placement by a factor that fixes the active clock blocks. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Witness Boson
open QG.Scalar.Integration (RegisteredClockBlocks)

set_option autoImplicit false

/-- A factor fixing the whole active clock range leaves the inverse-placed
clock, its projection, and its carrier test unchanged. -/
theorem clock_extension {c : Constants} (Z : RegisteredClockBlocks)
    (V₀ U : FactorMap (elementaryBoundary c))
    (h : ∀ j ≥ Z.s.floor, ∀ v, U.map (Z.put j v) = Z.put j v) :
    (∀ j ≥ Z.s.floor, Z.entry (V₀.trans U).map j = Z.entry V₀.map j) ∧
    (∀ j ≥ Z.s.floor, ∀ v, Z.inversePlaced (V₀.trans U).map j v = Z.inversePlaced V₀.map j v) ∧
    Z.Q (V₀.trans U).map = Z.Q V₀.map ∧ (Z.OnCarrier (V₀.trans U) ↔ Z.OnCarrier V₀) := by
  have hEntry (j : ℕ) (hj : Z.s.floor ≤ j) :
      Z.entry (V₀.trans U).map j = Z.entry V₀.map j := by
    apply LinearIsometry.ext
    intro v
    change V₀.map.symm (U.map.symm (Z.put j v)) = V₀.map.symm (Z.put j v)
    rw [U.map.symm_apply_eq.mpr (h j hj v).symm]
  have hInverse (j : ℕ) (hj : Z.s.floor ≤ j) (v : (Z.H j).E) :
      Z.inversePlaced (V₀.trans U).map j v = Z.inversePlaced V₀.map j v := by
    unfold RegisteredClockBlocks.inversePlaced
    rw [hEntry j hj]
  refine ⟨hEntry, hInverse, ?_, ?_⟩
  · funext j
    by_cases hj : Z.s.floor ≤ j
    · simp only [RegisteredClockBlocks.Q, ite_eq_left hj, hEntry j hj]
    · simp only [RegisteredClockBlocks.Q, ite_eq_right hj]
  · constructor
    · intro hCarrier j hj v
      simpa only [hInverse j hj v] using hCarrier j hj v
    · intro hCarrier j hj v
      rw [hInverse j hj v]
      exact hCarrier j hj v

end QG.Scalar.Measurements.Laboratory
