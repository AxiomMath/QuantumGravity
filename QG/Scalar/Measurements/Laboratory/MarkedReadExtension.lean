import QG.Scalar.Integration.ClockLines.RegisteredMarkedLine
import QG.Scalar.Measurements.Laboratory.ClockExtension

/-! The marked read is invariant on active clock blocks under an extension
of placement that fixes their embeddings. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Witness Boson QG.Approximation
open Canonical.MovingProduct (Cell)
open QG.Scalar.Binding (radiusCalibration)
open QG.Scalar.Integration (RegisteredClockBlocks)
open QG.Scalar.Binding.OccupiedSynthesis (E)

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

/-- A placement extension fixing the active clock embeddings preserves the
marked read on each active cell for arbitrary cell coefficient maps. -/
theorem markedRead_extension {c : Constants} {n : ℕ} {τ : ℝ}
    {S : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness radiusCalibration τ}
    (Z : RegisteredClockBlocks) (V₀ U : FactorMap (elementaryBoundary c))
    (T : QG.Scalar.Binding.PrivateBinding.Table S n)
    (G : ∀ a : Cell, Between (Z.H a.dyad) (E c n a))
    (h : ∀ j ≥ Z.s.floor, ∀ v, U.map (Z.put j v) = Z.put j v)
    (a : Cell) (ha : Z.s.floor ≤ a.dyad) :
    Z.markedRead (V₀.trans U) T G a = Z.markedRead V₀ T G a := by
  have read_eq (V : FactorMap (elementaryBoundary c)) :
      Z.markedRead V T G a =
        (G a).comp ((Z.entry V.map a.dyad).toContinuousLinearMap.adjoint.comp
          (unitaryOp (QG.Scalar.Binding.PrivateBinding.bind T).map)) := by
    let W : Unitary completedHilbert completedHilbert := V.map
    have hAdjoint : (Z.entry W a.dyad).toContinuousLinearMap.adjoint =
        (Z.put a.dyad).toContinuousLinearMap.adjoint.comp (unitaryOp W) := by
      change ((unitaryOp W.symm).comp (Z.put a.dyad).toContinuousLinearMap).adjoint = _
      rw [ContinuousLinearMap.adjoint_comp,
        show (unitaryOp W.symm).adjoint = unitaryOp W from W.symm.adjoint_eq_symm]
    rw [RegisteredClockBlocks.markedRead, hAdjoint]
    rfl
  simp only [read_eq, (clock_extension Z V₀ U h).1 a.dyad ha]

end QG.Scalar.Measurements.Laboratory
