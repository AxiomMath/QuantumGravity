import QG.Scalar.Laboratory.Resets.ResetNumber
import QG.Spectral.Powers

/-! Exact conservation of every integer number graph under the ordinary
orthogonal coordinate rotation. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Scalar.Laboratory

open ScalarModel Oscillator Approximation Spectral Recognition
open private coordL2 coordinateId numberAction numberAction_graph numberAction_rotate
  rotateSchwartz coordL2_rotateSchwartz from QG.Scalar.Laboratory.Resets.ResetNumber

private def shiftedNumberSchwartz {n : ℕ} (f : SchwartzMap (Coord n) ℂ) :
    SchwartzMap (Coord n) ℂ := numberAction f + f

private theorem shiftedNumberSchwartz_graph {n : ℕ} (k : ℕ) (f : SchwartzMap (Coord n) ℂ) :
    Graph (numberOp one_pos (coordinateId n) k) (coordL2 f)
      (coordL2 (shiftedNumberSchwartz^[k] f)) := by
  induction k generalizing f with
  | zero => exact (numberOp_zero one_pos (coordinateId n) _ _).mpr rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    apply (numberOp_add one_pos (coordinateId n) k 1 _ _).mpr
    refine ⟨coordL2 (shiftedNumberSchwartz f), ?_, ih _⟩
    rw [numberOp, Nat.cast_one]
    rw [show coordL2 (shiftedNumberSchwartz f) = coordL2 (numberAction f) + coordL2 f by
      exact (SchwartzMap.toLpCLM ℂ ℂ 2 volume).map_add _ _]
    exact (powerOne _ _ _).mpr (numberAction_graph f)

private theorem shiftedNumberSchwartz_rotate {n : ℕ} (e : Coord n ≃ₗᵢ[ℝ] Coord n)
    (k : ℕ) (f : SchwartzMap (Coord n) ℂ) :
    shiftedNumberSchwartz^[k] (rotateSchwartz e f) =
      rotateSchwartz e (shiftedNumberSchwartz^[k] f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih, shiftedNumberSchwartz, numberAction_rotate]
    exact ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.toContinuousLinearEquiv).map_add _ _).symm

private theorem numberRotate_schwartz {n : ℕ} (e : Coord n ≃ₗᵢ[ℝ] Coord n) (k : ℕ)
    (f : SchwartzMap (Coord n) ℂ) :
    Graph (numberOp one_pos (coordinateId n) k) (coordinateUnitary e (coordL2 f))
      (coordinateUnitary e (coordL2 (shiftedNumberSchwartz^[k] f))) := by
  rw [← coordL2_rotateSchwartz, ← coordL2_rotateSchwartz, ← shiftedNumberSchwartz_rotate]
  exact shiftedNumberSchwartz_graph k (rotateSchwartz e f)

/-- The same orthogonal rotation preserves the graph of each power of
`1 + N`, on its maximal domain. Its graph norm is therefore unchanged
for all input vectors and all choices of rotation angles. -/
theorem coordinateNumber_rotation {n : ℕ} (e : Coord n ≃ₗᵢ[ℝ] Coord n)
    (k : ℕ) {u v : (oscillatorSpace n).E}
    (h : Graph (numberOp (H := oscillatorSpace n) one_pos (LinearIsometryEquiv.refl ℂ (Osc n)) k) u v) :
    Graph (numberOp (H := oscillatorSpace n) one_pos (LinearIsometryEquiv.refl ℂ (Osc n)) k)
      (coordinateUnitary e u) (coordinateUnitary e v) := by
  let I := coordinateId n
  let U := coordinateUnitary e
  obtain ⟨a,ha,ht⟩ := mem_closure_iff_seq_limit.mp ((numberOp_core one_pos I k u v).mp h)
  choose p hp using fun j => Set.mem_range.mp (ha j)
  have ht' := ht.congr fun j => (hp j).symm
  have hu := (U.continuous.tendsto u).comp ((continuous_fst.tendsto _).comp ht')
  have hv := (U.continuous.tendsto v).comp ((continuous_snd.tendsto _).comp ht')
  apply graphMem.mpr
  apply IsClosed.mem_of_tendsto (numberOp_closed one_pos I k) (hu.prodMk_nhds hv)
  apply Eventually.of_forall
  intro j
  let f := schwartzRealize one_pos (p j)
  have hf : coordL2 f = core one_pos I (p j) := rfl
  have hpoly := numberOp_poly one_pos I k (p j)
  rw [← hf] at hpoly
  have hy := graphUnique (shiftedNumberSchwartz_graph k f) hpoly
  have hrot := numberRotate_schwartz e k f
  rw [hf, hy] at hrot
  exact graphMem.mp hrot

end QG.Scalar.Laboratory
