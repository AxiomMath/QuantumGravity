import QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalMixedColumn
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationWeights

/-! Exact occupation weights on the ordinary and added marked physical exits. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private RestHilbert ExitColumn from QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalMixedColumn

/-- The weight is applied after the exact spin transport and screened inclusion,
so the spin and phase normalizations of the physical exit stay inside it. -/
def fixedTotalWeightedPhysicalMixedColumn (A : CollisionData) (c : Constants)
    (α : ℝ) (P : futureCone) : ExitColumn :=
  (∑' n : ℕ, (Real.exp (α*n) : ℂ) • fixedTotalPhysicalOrdinaryColumnTerm A c P n) +
    (Real.exp α : ℂ) • fixedTotalPhysicalAddedColumnTerm A c P

set_option maxHeartbeats 800000 in
private theorem decode_scaled_restColumnInclusion (α : ℝ) (hα : 0 ≤ α) (n : ℕ)
    (v : Lp ℂ 2 (ordinaryRestPhase n)) :
    fixedTotalWeightDecode α hα ((Real.exp (α*n) : ℂ) • fixedTotalRestColumnInclusion n v) =
      fixedTotalRestColumnInclusion n v := by
  let E (k : ℕ) := (fixedTotalOccupationHilbert k (1,0) unitOccupationTotal_future).E
  let f : E n →L[ℂ] Lp ℂ 2 (ordinaryRestPhase n) :=
    (fixedTotalRestShapeIsometry n).toContinuousLinearMap
  let u : lp E 2 := lp.single 2 n (f.adjoint v)
  change fixedTotalWeightDecode α hα ((Real.exp (α*n) : ℂ) • u) = u
  ext j
  rw [fixedTotalWeightDecode_apply]
  change (Real.exp (-α*j) : ℂ) • ((Real.exp (α*n) : ℂ) • u j) = u j
  by_cases h : j = n
  · subst j
    rw [smul_smul, ← Complex.ofReal_mul, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero,
      Complex.ofReal_one, one_smul]
  · rw [show u j = 0 from lp.single_apply_ne 2 n (f.adjoint v) h, smul_zero, smul_zero]

private theorem decode_scaled_restExit_term (α : ℝ) (hα : 0 ≤ α)
    (n : ℕ) (P : futureCone) (v : Lp (Lp ℂ 2 (ordinaryRestPhase n)) 2 angularPhase) :
    (fixedTotalWeightDecode α hα).compLp ((Real.exp (α*n) : ℂ) •
      ((fixedTotalRestColumnInclusion n).comp (mixedRestSpinAction n P)).compLp v) =
      ((fixedTotalRestColumnInclusion n).comp (mixedRestSpinAction n P)).compLp v := by
  let T := (fixedTotalRestColumnInclusion n).comp (mixedRestSpinAction n P)
  let D := fixedTotalWeightDecode (P := (1,0)) (hP := unitOccupationTotal_future) α hα
  let f := T.compLp v
  let w := (Real.exp (α*n) : ℂ)
  change D.compLp (w • f) = f
  apply Lp.ext
  filter_upwards [D.coeFn_compLp (w • f), Lp.coeFn_smul w f, T.coeFn_compLp v]
    with u h₁ h₂ h₃
  rw [h₁, h₂, Pi.smul_apply, h₃]
  exact decode_scaled_restColumnInclusion α hα n (mixedRestSpinAction n P (v u))

/-- The complete encoded exit decodes to the physical outgoing column.
The ordinary sum uses every occupation, and the added-mark part has the
weight of its three-particle occupation. -/
theorem fixedTotalWeightedPhysicalMixedColumn_decode
    (A : CollisionData) (c : Constants) (P : futureCone) {α : ℝ} (hα : 0 ≤ α)
    (hs : Summable (fun n : ℕ => (Real.exp (α*n) : ℂ) • fixedTotalPhysicalOrdinaryColumnTerm A c P n)) :
    (fixedTotalWeightDecode α hα).compLp (fixedTotalWeightedPhysicalMixedColumn A c α P) =
      fixedTotalPhysicalMixedColumnLp A c P := by
  let D := (fixedTotalWeightDecode (P := (1,0)) (hP := unitOccupationTotal_future) α hα).compLpL 2 angularPhase
  change D (_ + _) = _ + _
  rw [map_add, D.map_tsum hs]
  congr 1
  · congr 1
    funext n
    exact decode_scaled_restExit_term α hα n P (ordinaryMixedRestColumnLp A c n P)
  · change (fixedTotalWeightDecode α hα).compLp
      ((Real.exp α : ℂ) •
        ((fixedTotalRestColumnInclusion 1).comp (mixedRestSpinAction 1 P)).compLp
          (markedPhysicalRestColumnLp A c P)) =
      ((fixedTotalRestColumnInclusion 1).comp (mixedRestSpinAction 1 P)).compLp
        (markedPhysicalRestColumnLp A c P)
    have h := decode_scaled_restExit_term α hα 1 P (markedPhysicalRestColumnLp A c P)
    rwa [Nat.cast_one, mul_one] at h

end QG.Scalar.Scattering
