import QG.Scalar.Scattering.Collision.Generators.FullSmallGraph
import QG.Scalar.Scattering.Collision.Generators.OrdinaryDegreeTail
import QG.Scalar.Scattering.Collision.Generators.CollisionDegreeCount
import QG.Scalar.Scattering.Collision.Generators.FullBandCompression

/-! Truncate the ordinary part on the common collision core and compress it on the
same energy and occupation projection used for the full signed evolution. -/

noncomputable section
open MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

open private OrdinaryBandReserve.countBound from QG.Scalar.Scattering.Collision.Generators.OrdinaryDegreeTail
open private higherOrdinaryBlock_liftIntegrable_of_univ from QG.Scalar.Scattering.Collision.Generators.OrdinaryDegreeTail
open private countCut countCut_norm ordinaryBandOperator_cut cut_ordinaryBandOperator
  from QG.Scalar.Scattering.Collision.Generators.FullBandCompression

namespace FullCollisionCoreBounds

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
  (h : FullCollisionCoreBounds p A) (hreserve : OrdinaryBandReserve p A)

/-- The adjusted pair and both marks are retained. Higher ordinary degrees are cut. -/
def truncatedBlock (A : CollisionData) (c : Constants) (d : ℕ) : BlockLaw :=
  adjustedPairAndMarksBlock A c + higherOrdinaryBlock A c (Iic (d+2))

theorem symmetric_truncatedBlock (d : ℕ) : SymmetricBlocks (truncatedBlock A c d) :=
  symmetricBlocks_add (symmetric_adjustedPairAndMarksBlock A c)
    (symmetric_higherOrdinaryBlock A c _)

include h in
theorem truncatedBlock_integrable (d : ℕ) : CollisionLiftIntegrable p (truncatedBlock A c d) :=
  collisionLiftIntegrable_add (adjustedPairAndMarks_liftIntegrable p A h.ratio_eq h.mark_radius)
    (higherOrdinaryBlock_liftIntegrable_of_univ h.integrable_ordinary _)

include h hreserve in
theorem truncatedBlock_countBound (d : ℕ) : CollisionLiftCountBound p (truncatedBlock A c d) :=
  collisionLiftCountBound_add (adjustedPairAndMarks_liftIntegrable p A h.ratio_eq h.mark_radius)
    (higherOrdinaryBlock_liftIntegrable_of_univ h.integrable_ordinary _)
    (adjustedPairAndMarks_count_bound p A h.ratio_eq h.mark_radius)
    (OrdinaryBandReserve.countBound hreserve _)

def truncatedCoreOperator (d : ℕ) : PartialOp x.H :=
  collisionLiftCoreOperator (symmetric_truncatedBlock (A := A) (c := c) d)
    (h.truncatedBlock_integrable d) (h.truncatedBlock_countBound hreserve d)

theorem truncatedCoreOperator_energy (d : ℕ) (D : ℝ) (u : collisionCoreSubmodule x)
    (hu : boundedEnergy x D u) : boundedEnergy x D (h.truncatedCoreOperator hreserve d u) :=
  collisionLiftCoreOperator_energy _ _ _ D u hu

theorem truncatedCoreOperator_count (d N : ℕ) (u : collisionCoreSubmodule x)
    (hu : finiteCount x N u) : finiteCount x (N+(d+2)) (h.truncatedCoreOperator hreserve d u) := by
  suffices hs : ∀ r s, r+(d+2) < s → truncatedBlock A c d r s = 0 from
    collisionLiftCoreOperator_count_of_upper_jump _ (d+2) hs _ _ u hu
  intro r s hrs
  have h₁ : r + 1 < s := by omega
  have h₂ : ¬ (r+s ≤ d+2) := by omega
  simp [truncatedBlock, adjustedPairAndMarksBlock_upper_count A c r s h₁,
    higherOrdinaryBlock, h₂]

theorem truncatedCoreOperator_eq_band_add (d : ℕ) (D : ℝ) (u : collisionCoreSubmodule x)
    (hu : boundedEnergy x D u) :
    h.truncatedCoreOperator hreserve d u =
      h.baseCoreOperator u + h.selectedOrdinaryBandOperator hreserve (Iic (d+2)) D u := by
  apply (dense_collisionCore x).denseRange_val.eq_of_inner_right ℂ
  intro v
  change ⟪(v : x.H.E), h.truncatedCoreOperator hreserve d u⟫_ℂ =
    ⟪(v : x.H.E), h.baseCoreOperator u +
      h.selectedOrdinaryBandOperator hreserve (Iic (d+2)) D u⟫_ℂ
  have hcut : energyCutCore D u = u := Subtype.ext ((energyCutCore_coe D u).trans hu)
  have hbase :
      ⟪(v : x.H.E), h.baseCoreOperator u⟫_ℂ =
        collisionCoreElement p (adjustedPairAndMarksBlock A c) u v :=
    collisionLiftCoreOperator_inner _ _ _ u v
  have hord := h.selectedOrdinaryBandOperator_core_inner hreserve (Iic (d+2)) D u v
  rw [hcut] at hord
  rw [inner_add_right, hbase, hord]
  exact (collisionLiftCoreOperator_inner _ _ _ u v).trans
    (collisionCoreElement_add_blocks
      (adjustedPairAndMarks_liftIntegrable p A h.ratio_eq h.mark_radius)
      (higherOrdinaryBlock_liftIntegrable_of_univ h.integrable_ordinary _) u v)

/-- The finite-occupation compression of the degree-truncated generator. -/
def truncatedBandCompression (d : ℕ) (D : ℝ) (N : ℕ) : Op x.H :=
  h.baseOneStepLift.compression D N +
    collisionCompressionCut x D N * h.selectedOrdinaryBandOperator hreserve (Iic (d+2)) D *
      collisionCompressionCut x D N

theorem truncatedBandCompression_selfAdjoint (d : ℕ) (D : ℝ) (N : ℕ) :
    IsSelfAdjoint (h.truncatedBandCompression hreserve d D N) := by
  refine (h.baseOneStepLift.compression_selfAdjoint D N).add ?_
  change star (_ * _ * _) = _
  simp only [star_mul, (collisionCompressionCut_selfAdjoint x D N).star_eq,
    (h.selectedOrdinaryBandOperator_selfAdjoint hreserve _ D).star_eq, mul_assoc]

theorem truncatedBandCompression_apply (d : ℕ) (D : ℝ) (N : ℕ) (v : x.H.E) :
    h.truncatedBandCompression hreserve d D N v =
      collisionCompressionCut x D N (h.truncatedCoreOperator hreserve d (compressionInput x D N v)) := by
  rw [h.truncatedCoreOperator_eq_band_add hreserve _ _ _ (compressionInput_energy D N v)]
  rw [map_add]
  rfl

theorem truncatedBandCompression_apply_eq_core (d : ℕ) (D : ℝ) (N n : ℕ)
    (u : collisionCoreSubmodule x) (hu : boundedEnergy x D u) (hn : finiteCount x n u)
    (hN : n+(d+2) ≤ N) :
    h.truncatedBandCompression hreserve d D N u = h.truncatedCoreOperator hreserve d u := by
  rw [h.truncatedBandCompression_apply hreserve]
  have hu' : finiteCount x N u := (finiteCount_iff _ _).mpr fun k hk =>
    (finiteCount_iff _ _).mp hn k (((Nat.le_add_right n (d+2)).trans hN).trans_lt hk)
  have he : compressionInput x D N u = u := Subtype.ext (collisionCompressionCut_fixed hu hu')
  rw [he]
  exact collisionCompressionCut_fixed (h.truncatedCoreOperator_energy hreserve d D u hu)
    ((finiteCount_iff _ _).mpr fun k hk =>
      (finiteCount_iff _ _).mp (h.truncatedCoreOperator_count hreserve d n u hn) k (hN.trans_lt hk))

private theorem fullBandCompression_eq_joint_cut (D : ℝ) (N : ℕ) :
    h.fullBandCompression D N = h.baseOneStepLift.compression D N +
      collisionCompressionCut x D N * h.ordinaryBandOperator D * collisionCompressionCut x D N := by
  let C := collisionCompressionCut x D N
  let Q := countCut x N
  let P := x.F.energy.P (Iic D)
  let B := h.ordinaryBandOperator D
  have hPi : P * B = B := cut_ordinaryBandOperator h D
  have hiP : B * P = B := ordinaryBandOperator_cut h D
  have hQ : Q * P = P * Q := (number_energy_commute x N D).eq
  unfold fullBandCompression
  congr 1
  change Q * B * Q = P * Q * B * (P * Q)
  symm
  calc
    _ = (Q * P) * B * (P * Q) := congrArg (fun X => X * B * (P * Q)) hQ.symm
    _ = Q * (P * B) * P * Q := by simp only [mul_assoc]
    _ = _ := by rw [hPi, mul_assoc Q B P, hiP]

/-- The discarded degree tail controls the actual compression difference uniformly
in the occupation cutoff. -/
theorem truncatedBandCompression_error (d : ℕ) {D : ℝ} (hD : 0 ≤ D)
    (hU : c.vertex * D ≤ 1) (N : ℕ) :
    ‖h.fullBandCompression D N - h.truncatedBandCompression hreserve d D N‖ ≤
      (c.vertex * D)^((d : ℝ)+3/4) * ∑' j, ordinaryDegreeBudget 1 0 (Ioi (d+2)) j := by
  let C := collisionCompressionCut x D N
  let B := h.ordinaryBandOperator D
  let B' := h.selectedOrdinaryBandOperator hreserve (Iic (d+2)) D
  have he : h.fullBandCompression D N - h.truncatedBandCompression hreserve d D N =
      C * (B - B') * C := by
    rw [h.fullBandCompression_eq_joint_cut, truncatedBandCompression,
      add_sub_add_left_eq_sub, ← sub_mul, ← mul_sub]
  have hC : ‖C‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun v => by simpa only [one_mul] using collisionCompressionCut_contract (x := x) D N v)
  rw [he]
  calc
    _ ≤ ‖C * (B-B')‖ * ‖C‖ := norm_mul_le _ _
    _ ≤ (‖C‖ * ‖B-B'‖) * ‖C‖ := by gcongr; exact norm_mul_le _ _
    _ ≤ (1 * ‖B-B'‖) * 1 := by gcongr
    _ ≤ _ := by simpa only [one_mul, mul_one] using h.ordinaryBandOperator_truncation_error hreserve d hD hU


end FullCollisionCoreBounds
end QG.Scalar.Scattering
