import QG.Geometry.Constraints.GaugeSimilarity
import QG.Geometry.Constraints.SimilarityMomentum
import QG.Geometry.Constraints.SimilarityScalar
import QG.Geometry.Constraints.SimilaritySpace
import QG.Geometry.Constraints.WeightedFlux

/-! The symmetry identities for the constraints and the affine gauge
equations apply on the full weighted completions. -/

noncomputable section
open Matrix
namespace QG.Geometry.SpatialSimilarity
open ScalarModel

variable (T : SpatialSimilarity) {s : ℕ} {c : Constants} {Z : FreeData s} {p w : Unknown s}

private theorem det_pos {z : Fields} {u : Potentials} (h : z.Constraints c u) (x : Space3) :
    0 < (z.metric c u x).det := by
  have hI : ((2 : ℝ)⁻¹ • (1 : Mat3)).PosDef := Matrix.PosDef.one.smul (by norm_num)
  simpa only [sub_add_cancel] using ((h x).1.1.add hI).det_pos

private theorem scalar_diff (Z : FreeData s) : Differentiable ℝ (readData Z).phi :=
  (sobValue_smooth _ _ Z.1.2).differentiable (by simp)

private theorem vector_diff_read (p : Unknown s) (i : Axis) :
    Differentiable ℝ ((readPotential p).Y i) :=
  ((readPotential_smooth p).2 i).differentiable (by decide)

theorem constraints (h : (readData Z).Constraints c (readPotential p)) :
    (readData (T.rotateData s Z)).Constraints c (readPotential (T.rotatePotential s p)) := by
  rw [T.read_rotateData, T.read_rotatePotential]
  obtain ⟨hm, hπ⟩ := weighted_spatial_smooth Z p c
  have hh := hm.of_le (by omega : 2 ≤ s+2)
  have hP := hπ.of_le (by omega : 1 ≤ s+1)
  intro x
  refine ⟨?_, ?_, ?_⟩
  · rw [T.data_metric]
    exact T.mat_bounds (h (T.point x)).1
  · change scalarResidual c (T.data (readData Z)) (T.potentials (readPotential p)) x = 0
    have he : scalarResidual c (readData Z) (readPotential p) (T.point x) = 0 :=
      (h (T.point x)).2.1
    rw [T.scalar_residual _ _ _ hh (det_pos h) (scalar_diff Z) (vector_diff_read p), he, mul_zero]
  · have he : momentumResidual c (readData Z) (readPotential p) (T.point x) = 0 :=
      funext (h (T.point x)).2.2
    have hf := T.momentum_residual _ _ _ (hh.of_le (by decide)) hP (scalar_diff Z)
      (vector_diff_read p) x
    rw [he, vec, Matrix.mulVec_zero, smul_zero] at hf
    exact fun i => congrFun hf i

theorem preserves_weighted (h : (readData Z).Constraints c (readPotential p))
    (hw : PreservesGauge c (readData Z) (readPotential p) (readPotential w)) :
    PreservesGauge c (readData (T.rotateData s Z)) (readPotential (T.rotatePotential s p))
      (readPotential (T.rotatePotential s w)) := by
  rw [T.read_rotateData, T.read_rotatePotential, T.read_rotatePotential]
  obtain ⟨hm, hπ⟩ := weighted_spatial_smooth Z p c
  exact T.preserves (hm.of_le (by omega)) (det_pos h) (hπ.of_le (by omega))
    (vector_diff_read p) (scalar_diff Z) (readPotential_smooth w).1 (readPotential_smooth w).2 hw

end QG.Geometry.SpatialSimilarity
