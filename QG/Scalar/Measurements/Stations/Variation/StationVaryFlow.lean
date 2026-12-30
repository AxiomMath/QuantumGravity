import QG.Scalar.Geometry.Flow.JointFlowRegularity
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingSecantExtension
import QG.Scalar.Measurements.Stations.Variation.StationVaryPotential

/-! Uniform parameter variation of the order-two flow coordinates of the ambient seed. -/

noncomputable section

open scoped ContDiff

open Set QG.ScalarModel QG.ScalarModel.Null

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationVary_flow {c : Constants} (F : Geometry.EinsteinFlow c) {r : ℝ}
    (hr : 0 < r) :
    ∃ d > 0, d ≤ F.size ∧ ∀ (χ : Test) (K : Set Param),
      IsCompact K → Convex ℝ K → (∀ θ ∈ K, 0 < θ.1) →
      (∀ θ ∈ K, xNorm 6 (energyData c (QG.Scalar.Laboratory.PilotGrazingAmbient.seedLabel c χ θ)) ≤ d) →
      ∃ C > 0, ∀ θ ∈ K, ∀ φ ∈ K, ∀ t, |t| ≤ r →
        ‖Canonical.BH.RegularFlow.coordinates 2
          (F.flow (energyData c (QG.Scalar.Laboratory.PilotGrazingAmbient.seedLabel c χ θ)) t) -
          Canonical.BH.RegularFlow.coordinates 2
          (F.flow (energyData c (QG.Scalar.Laboratory.PilotGrazingAmbient.seedLabel c χ φ)) t)‖ ≤ C * ‖θ-φ‖ := by
  obtain ⟨D, hD, hDSize, τ, hτ, _, hFamily⟩ := F.family_smooth
  let d := min D (τ / r)
  have hd : 0 < d := lt_min hD (div_pos hτ hr)
  have hdD : d ≤ D := min_le_left _ _
  have hTime : r ≤ τ / d := by
    have hMul := (le_div_iff₀ hr).mp (min_le_right D (τ / r))
    exact (le_div_iff₀ hd).mpr (by simpa only [mul_comm r d] using hMul)
  refine ⟨d, hd, hdD.trans hDSize, ?_⟩
  intro χ K hK hConv hPos hSize
  let O : Set Param := {θ | 0 < θ.1}
  let seed (θ : Param) := energyData c (QG.Scalar.Laboratory.PilotGrazingAmbient.seedLabel c χ θ)
  have hO : IsOpen O := isOpen_lt continuous_const continuous_fst
  have hSeed : Canonical.TangentBuffer.SmoothFamily seed O :=
    QG.Scalar.Laboratory.PilotGrazingSecantExtension.seed_smooth_on c χ O (fun _ hθ => hθ)
  have hDiff (q : Param × ℝ) (hq : q ∈ K ×ˢ Icc (-r) r) :
      ContDiffAt ℝ 1
        (fun p : Param × ℝ => Canonical.BH.RegularFlow.coordinates 2 (F.flow (seed p.1) p.2))
        q := by
    obtain ⟨ρ, hρ, _, T, hT, _, _, _, hSmooth, _⟩ :=
      hFamily (x := seed) (δ := d) hO (hPos q.1 hq.1) hSeed (hSize q.1 hq.1) ⟨hd, hdD⟩
    have hqTime : |q.2| < T := ((abs_le.mpr hq.2).trans hTime).trans_lt hT
    have hqLocal : q ∈ Metric.ball q.1 ρ ×ˢ Ioo (-T) T :=
      ⟨Metric.mem_ball_self hρ, abs_lt.mp hqTime⟩
    exact ((hSmooth 2).contDiffAt ((Metric.isOpen_ball.prod isOpen_Ioo).mem_nhds hqLocal)).of_le
      (by simp)
  obtain ⟨C, hC, hLip⟩ := stationVary_lipschitz hK hConv isCompact_Icc hDiff
  exact ⟨C, hC, fun θ hθ φ hφ t ht => hLip θ hθ φ hφ t (abs_le.mp ht)⟩

end QG.Scalar.Measurements.Stations
