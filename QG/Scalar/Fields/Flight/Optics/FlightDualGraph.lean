import QG.Boson.AmpSpace
import QG.Scalar.Measurements.NullFaces.Flux.FaceEnergyCoordinates

/-! Passage of both annular dual estimates to the graph limit. -/

noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem flight_dual_graph {B C : ℝ} (hC : 0 ≤ C)
    {F : ℕ → FaceAffineL2 B} {G : FaceAffineL2 B}
    {u : ℕ → RealFrameAmbient} {v : RealFrameAmbient}
    (hF : Tendsto F atTop (𝓝 G)) (hu : Tendsto u atTop (𝓝 v))
    (T : Amp → FaceAffineL2 B)
    (hUpper : ∀ n, ∀ z, Annular z → |⟪F n,T z⟫_ℝ| ≤ C * ‖u n‖ * normAmp z)
    (hDiff : ∀ m n, ∀ z, Annular z →
      |⟪F m - F n,T z⟫_ℝ| ≤ C * dist (u m) (u n) * normAmp z)
    (hLower : ∀ n, ∀ M ≥ (0:ℝ),
      (∀ z, Annular z → |⟪F n,T z⟫_ℝ| ≤ M * normAmp z) → ‖u n‖ ≤ C * M) :
    (∀ z, Annular z → |⟪G,T z⟫_ℝ| ≤ C * ‖v‖ * normAmp z) ∧
    ∀ M ≥ (0:ℝ), (∀ z, Annular z → |⟪G,T z⟫_ℝ| ≤ M * normAmp z) →
      ‖v‖ ≤ C * M := by
  constructor
  · intro z hz
    exact le_of_tendsto_of_tendsto'
      (hF.inner (𝕜 := ℝ) (tendsto_const_nhds (x := T z))).abs
      ((hu.norm.const_mul C).mul_const (normAmp z)) (fun n => hUpper n z hz)
  · intro M hM hG
    have hDiffLimit (m : ℕ) (z : Amp) (hz : Annular z) :
        |⟪F m - G,T z⟫_ℝ| ≤ C * dist (u m) v * normAmp z := by
      have hLeft := ((tendsto_const_nhds (x := F m)).sub hF).inner (𝕜 := ℝ)
        (tendsto_const_nhds (x := T z))
      have hRight := ((tendsto_const_nhds (x := u m)).dist hu).const_mul C
      exact le_of_tendsto_of_tendsto' hLeft.abs (hRight.mul_const (normAmp z))
        (fun n => hDiff m n z hz)
    have hBound (m : ℕ) : ‖u m‖ ≤ C * (M + C * dist (u m) v) := by
      apply hLower m _ (add_nonneg hM (mul_nonneg hC dist_nonneg))
      intro z hz
      have hTriangle := abs_add_le ⟪G,T z⟫_ℝ ⟪F m - G,T z⟫_ℝ
      rw [← inner_add_left, add_sub_cancel] at hTriangle
      rw [add_mul]
      exact hTriangle.trans (add_le_add (hG z hz) (hDiffLimit m z hz))
    refine le_of_tendsto_of_tendsto' hu.norm ?_ hBound
    have hDist := ((hu.dist (tendsto_const_nhds (x := v))).const_mul C).const_add M
    simpa only [dist_self, mul_zero, add_zero] using hDist.const_mul C

end QG.Scalar.Fields
