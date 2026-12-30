import QG.Spectral.SparseDisplacement
import Mathlib.Analysis.Calculus.MeanValue

/-! A uniform Stone graph bound passes to a strong limit of the inputs. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel Recognition Spectral

/-- A convergent bound on the Stone generator passes to the strong limit
of the inputs. -/
theorem poleGraphLimit_of_tendsto {H : Hilbert} {G : Spectrum H} {U : ℝ → Unitary H H}
    (h : Stone G U) {K : ℕ → ℝ} {k : ℝ} (hK : Tendsto K atTop (𝓝 k))
    {v : H.E} {u : ℕ → H.E} (hu : Tendsto u atTop (𝓝 v))
    (hg : ∀ n, ∃ w, Graph G.operator (u n) w ∧ ‖w‖ ≤ K n) :
    ∃ w, Graph G.operator v w ∧ ‖w‖ ≤ k := by
  have hzero (a : H.E) : U 0 a = a := by
    rw [h.1]
    change G.bounded (wave 0) a = a
    rw [waveZero, boundedOne]
  have horbit (t : ℝ) : ‖U t v - v‖ ≤ ‖t‖ * k := by
    apply le_of_tendsto_of_tendsto ((((U t).continuous.tendsto v).comp hu).sub hu).norm
      (hK.const_mul ‖t‖)
    refine Eventually.of_forall fun n => ?_
    obtain ⟨w, hw, hn⟩ := hg n
    have hspeed (s : ℝ) : ‖Complex.I • U s w‖ ≤ K n := by
      simpa only [norm_smul, Complex.norm_I, one_mul, LinearIsometryEquiv.norm_map] using hn
    have hb := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ)
      (fun s _ => (stoneAlong h hw s).2.hasDerivWithinAt) (fun s _ => hspeed s)
      convex_univ (mem_univ (0 : ℝ)) (mem_univ t)
    change ‖U t (u n) - u n‖ ≤ ‖t‖ * K n
    simpa only [hzero, sub_zero, mul_comm (K n)] using hb
  have hquot : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ‖t⁻¹ • (U t v - v)‖ ≤ k := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr ht)]
    exact horbit t
  have hv : v ∈ G.operator.domain :=
    (derivativeDomain G h.1 v).mpr ⟨k^2,
      (hquot.mono fun _ ht => pow_le_pow_left₀ (norm_nonneg _) ht 2).frequently⟩
  obtain ⟨w, hw⟩ := graphExists.mp hv
  have hlim : Tendsto (fun t => t⁻¹ • (U t v - v)) (𝓝[≠] (0 : ℝ)) (𝓝 (Complex.I • w)) := by
    simpa only [zero_add, hzero] using ((h.2 v w).mpr hw).tendsto_slope_zero
  refine ⟨w, hw, ?_⟩
  simpa only [norm_smul, Complex.norm_I, one_mul] using le_of_tendsto hlim.norm hquot

/-- A uniform bound on the Stone generator passes to the strong limit
of the inputs. -/
theorem poleGraphLimit {H : Hilbert} {G : Spectrum H} {U : ℝ → Unitary H H}
    (h : Stone G U) {K : ℝ} {v : H.E} {u : ℕ → H.E} (hu : Tendsto u atTop (𝓝 v))
    (hg : ∀ n, ∃ w, Graph G.operator (u n) w ∧ ‖w‖ ≤ K) :
    ∃ w, Graph G.operator v w ∧ ‖w‖ ≤ K :=
  poleGraphLimit_of_tendsto h tendsto_const_nhds hu hg

end QG.Scalar.Scattering
