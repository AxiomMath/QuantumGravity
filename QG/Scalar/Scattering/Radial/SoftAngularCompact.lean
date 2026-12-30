import QG.Scalar.Scattering.Clustering.FastPacketNet
import QG.Scalar.Scattering.Radial.SoftAngularNorm

/-! Compactness of smooth soft angular inputs. -/

noncomputable section
open Filter Set BoundedContinuousFunction
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel

open private smoothPackets_uniform_net from QG.Scalar.Scattering.Clustering.FastPacketNet
open private fastFive_mem_of_smooth_ne_zero from QG.Scalar.Scattering.Trees.Vertices.FastFiveSupport
open private softAngular_symmetrize_measurable from QG.Scalar.Scattering.Radial.SoftAngularMoment

/-- A sequence of smooth packets on a common compact support has a symmetrized
subsequence that converges at all convergent momenta and all spins, with a
common support and uniform pointwise bound for the subsequence and its limit. -/
theorem softAngular_subseq {c : Constants} {U : Set (Shell 2)} {F : Set (Sector 2)}
    (hU : IsCompact U) (hF : SmoothPackets c F U) {u : ℕ → Sector 2}
    (hu : ∀ n, u n ∈ F) :
    ∃ (s : ℕ → ℕ) (v : Sector 2) (M : ℝ), StrictMono s ∧ 0 ≤ M ∧
      (∀ n, SoftAngularInput (permutedShellSet U) M (symmetrize (u (s n)))) ∧
      SoftAngularInput (permutedShellSet U) M v ∧
      ∀ {p : ℕ → Shell 2} {x : Shell 2}, Tendsto p atTop (𝓝 x) → ∀ i : Spins 2,
        Tendsto (fun n => symmetrize (u (s n)) (p n) i - v x i) atTop (𝓝 0) := by
  classical
  obtain ⟨B, hB⟩ := hF.2 0
  let profile (f : F) : Shell 2 →ᵇ (Spins 2 → ℂ) :=
    ofNormedAddCommGroup f.val
      (continuous_pi fun i => ((hF.1 f.val f.property).2.2 i 0).continuous)
      (max B 0) fun k => (pi_norm_le_iff_of_nonneg (le_max_right B 0)).mpr fun i =>
        (by simpa only [norm_iteratedFDeriv_zero] using hB f.val f.property i k
          : ‖f.val k i‖ ≤ B).trans (le_max_left B 0)
  have hZero {f : Sector 2} (hf : f ∈ F) {k : Shell 2} (hk : k ∉ U)
      (i : Spins 2) : f k i = 0 := by
    by_contra hne
    exact hk (fastFive_mem_of_smooth_ne_zero hU.isClosed hF hf hne)
  have hTotal : TotallyBounded (range profile) := by
    refine Metric.totallyBounded_iff.mpr fun ε hε => ?_
    obtain ⟨G, hG, hGF, hNet⟩ := smoothPackets_uniform_net hU hF (ε / 2) (half_pos hε)
    let := hG.fintype
    let center (g : G) := profile ⟨g.val, hGF g.property⟩
    refine ⟨range center, finite_range center, ?_⟩
    rintro _ ⟨f, rfl⟩
    obtain ⟨g, hg, hfg⟩ := hNet f.val f.property
    refine mem_iUnion₂.mpr ⟨center ⟨g, hg⟩, mem_range_self _, Metric.mem_ball.mpr ?_⟩
    have hDist : dist (profile f) (center ⟨g, hg⟩) ≤ ε / 2 := by
      refine (BoundedContinuousFunction.dist_le (half_pos hε).le).mpr fun k =>
        (dist_pi_le_iff (half_pos hε).le).mpr fun i => ?_
      change dist (f.val k i) (g k i) ≤ ε / 2
      by_cases hk : k ∈ U
      · simpa only [dist_eq_norm] using hfg k hk i
      · rw [hZero f.property hk i, hZero (hGF hg) hk i, dist_self]
        exact (half_pos hε).le
    exact hDist.trans_lt (half_lt_self hε)
  have hCompact : IsCompact (closure (range profile)) :=
    (totallyBounded_closure.mpr hTotal).isCompact_of_isClosed isClosed_closure
  let z (n : ℕ) := profile ⟨u n, hu n⟩
  have hz (n : ℕ) : z n ∈ closure (range profile) :=
    subset_closure (mem_range_self (⟨u n, hu n⟩ : F))
  obtain ⟨w, _, s, hs, hw⟩ := hCompact.tendsto_subseq hz
  let v : Sector 2 := symmetrize (fun k => w k)
  have hAt (x : Shell 2) (i : Spins 2) :
      Tendsto (fun n => u (s n) x i) atTop (𝓝 (w x i)) := by
    have heval : Continuous (fun q : Shell 2 →ᵇ (Spins 2 → ℂ) => q x i) :=
      (continuous_apply i).comp (lipschitz_eval_const x).continuous
    exact (heval.tendsto w).comp hw
  have hPoint (x : Shell 2) (i : Spins 2) :
      Tendsto (fun n => symmetrize (u (s n)) x i) atTop (𝓝 (v x i)) := by
    have hSum := tendsto_finsetSum (Finset.univ : Finset (Equiv.Perm (Fin 2))) (fun σ _ =>
      hAt (x ∘ σ) (i ∘ σ))
    simpa only [symmetrize, v] using hSum.div_const ((2 : ℕ).factorial : ℂ)
  obtain ⟨M, hM, hInputs⟩ := softAngularInput_smooth hU hF
  have hSub (n : ℕ) : SoftAngularInput (permutedShellSet U) M (symmetrize (u (s n))) :=
    hInputs _ (hu (s n))
  refine ⟨s, v, M, hs, hM, hSub, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact softAngular_symmetrize_measurable
      (fun i => ((continuous_apply i).comp w.continuous).measurable)
  · intro x i
    exact le_of_tendsto (hPoint x i).norm (Eventually.of_forall fun n => (hSub n).2.1 x i)
  · intro x hx i
    exact tendsto_nhds_unique (hPoint x i)
      (tendsto_const_nhds.congr fun n => ((hSub n).2.2 x hx i).symm)
  · intro p x hp i
    have hFixed := (hPoint x i).sub (tendsto_const_nhds (x := v x i))
    rw [sub_self] at hFixed
    simpa only [sub_add_sub_cancel, add_zero] using
      (softAngularInput_close hF (fun n => hu (s n)) hp i).add hFixed

end QG.Scalar.Scattering
