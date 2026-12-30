import QG.Scalar.Laboratory.Paths.PathPhysicalRotation

/-! The characteristic law of each reached reset marginal. -/

noncomputable section
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Paths QG.Canonical Recognition Witness
open private pathMix pathMateMix from QG.Scalar.Laboratory.Paths.PathPhysicalRotation
open private pathGround_read from QG.Scalar.Laboratory.Resets.PathResetPreparation

variable {c : Constants} {x : Realized c} {l : Layout} {r L : ℝ}
  (w : Field x) (R : Reset l r c) {S Y : Hilbert}
  (F : Split pathMemory S x.H) (J : Split x.H pathMemory Y)
  (D : Split pathMemory pathMemory (Approximation.oscillatorSpace (4+4)))
  (he : ∀ a b, F.left.pull (unitaryOp (pathMemoryWeyl a b)) = unitaryOp (displacement w R L a b))
  (hD : ∀ q p u v : Coord 4,
    D.left.pull (unitaryOp (Oscillator.weylCoord 1 q p)) *
      D.right.pull (unitaryOp (Oscillator.weylCoord 1 u v)) =
    unitaryOp (Oscillator.weylCoord 1 (joinCoord q u) (joinCoord p v)))

private theorem splitLeft_mul {A B K : Hilbert} (V : Split A B K) (T C : Op A) :
    V.left.pull (T * C) = V.left.pull T * V.left.pull C := by
  apply onTotal (pairTotal V)
  rintro ⟨a,b⟩
  rw [mul_apply_eq_comp, V.first, V.first, V.first, mul_apply_eq_comp]

private theorem pullOp_mul_split {K : Hilbert} (U : Unitary K K) (A B : Op K) :
    pullOp U (A * B) = pullOp U A * pullOp U B := by
  apply ContinuousLinearMap.ext
  intro x
  change U.symm (A (B (U x))) = U.symm (A (U (U.symm (B (U x)))))
  rw [U.apply_symm_apply]

include he hD in
/-- At each simultaneous reset angle the actual field marginal has the
rotated characteristic law, including any bounded operator commuting
with the physical reset plane. -/
theorem pathResetMarginal_characteristic (θ : Paths.Slot → ℝ) (hθ : θ ∈ Gate.resetAngles)
    (ρ : State x.H)
    (hρ : Reduced (pullOp (pathPhysicalRotation F J D θ) ∘ J.left.pull) (pathResetStart R J) ρ)
    (C : Op x.H) (hc : ∀ a b, Commute C (unitaryOp (displacement w R L a b)))
    (a b : Paths.Slot → ℝ) :
    ρ.read (unitaryOp (displacement w R L a b) * C) =
      ev x.o (unitaryOp (displacement w R L (pathMix θ a 0) (pathMix θ b 0)) * C) *
      resetValue R (pathMateMix θ a 0) (pathMateMix θ b 0) := by
  let U := pathPhysicalRotation F J D θ
  have hzero : unitaryOp (pathMemoryWeyl 0 0) = 1 := by rw [pathMemoryWeyl_zero]; rfl
  have hw := pathPhysicalRotation_weyl w R F J D he hD θ hθ a b 0 0
  change pullOp U (J.left.pull _ * J.right.pull (unitaryOp (pathMemoryWeyl 0 0))) =
    J.left.pull (unitaryOp (displacement w R L (pathMix θ a 0) (pathMix θ b 0))) *
      J.right.pull (unitaryOp (pathMemoryWeyl (pathMateMix θ a 0) (pathMateMix θ b 0))) at hw
  rw [hzero, J.right.total, mul_one] at hw
  have hfix := pathPhysicalRotation_fixes w R F J D he θ hθ C hc
  change pullOp U (J.left.pull C) = J.left.pull C at hfix
  rw [hρ]
  change (pathResetStart R J).read (pullOp U (J.left.pull (_ * C))) = _
  rw [splitLeft_mul, pullOp_mul_split, hw, hfix, mul_assoc, ← (Records.split_commute J C _).eq,
    ← mul_assoc, ← splitLeft_mul, pathResetStart_reduced]
  rw [(pathResetStart_fresh R J).2, readScale, pathPacketState_read, pathGround_read, mul_comm]

end QG.Scalar.Laboratory
