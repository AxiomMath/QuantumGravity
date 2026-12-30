import QG.Scalar.Scattering.Clustering.FastPacketNet
import QG.Scalar.Scattering.Trees.Vertices.FastFiveSupport

/-! Globally uniform subsequence limits of smooth packets in laboratory coordinates. -/

noncomputable section
open Filter Set BoundedContinuousFunction
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private smoothPackets_uniform_net from QG.Scalar.Scattering.Clustering.FastPacketNet
open private fastFive_mem_of_smooth_ne_zero from QG.Scalar.Scattering.Trees.Vertices.FastFiveSupport

/-- A sequence in a smooth packet family with common compact support has a
subsequence converging uniformly on the entire shell in all spin coordinates. -/
theorem fastCubic_compact {c : Constants} {n : ℕ} {P : Set (Shell n)} {F : Set (Sector n)}
    (hP : IsCompact P) (hF : SmoothPackets c F P) (u : ℕ → Sector n) (hu : ∀ j, u j ∈ F) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∃ g : Sector n,
      (∀ i, Continuous (fun k => g k i)) ∧ (∀ k ∉ P, ∀ i, g k i = 0) ∧
      (∀ ε > (0 : ℝ), ∀ᶠ j in atTop, ∀ k i, ‖u (r j) k i - g k i‖ < ε) := by
  classical
  have hzero (w : Sector n) (hw : w ∈ F) (k : Shell n) (hk : k ∉ P) (i : Spins n) :
      w k i = 0 := by
    by_contra hne
    exact hk (fastFive_mem_of_smooth_ne_zero hP.isClosed hF hw hne)
  obtain ⟨B, hB⟩ := hF.2 0
  let profile (w : F) : Shell n →ᵇ (Spins n → ℂ) :=
    ofNormedAddCommGroup w.val
      (continuous_pi fun i => ((hF.1 w.val w.property).2.2 i 0).continuous)
      (max B 0) fun k => (pi_norm_le_iff_of_nonneg (le_max_right B 0)).mpr fun i =>
        (by simpa only [norm_iteratedFDeriv_zero] using hB w.val w.property i k
          : ‖w.val k i‖ ≤ B).trans (le_max_left _ _)
  let A := range profile
  have htotal : TotallyBounded A := by
    refine Metric.totallyBounded_iff.mpr fun ε hε => ?_
    have hhalf : 0 < ε/2 := half_pos hε
    obtain ⟨G,hG,hGF,hnet⟩ := smoothPackets_uniform_net hP hF (ε/2) hhalf
    let := hG.fintype
    let center (w : G) := profile ⟨w.val, hGF w.property⟩
    refine ⟨range center, finite_range _, ?_⟩
    rintro _ ⟨w,rfl⟩
    obtain ⟨z,hz,hclose⟩ := hnet w.val w.property
    let q : G := ⟨z,hz⟩
    refine mem_iUnion₂.mpr ⟨center q, mem_range_self q, Metric.mem_ball.mpr ?_⟩
    refine ((BoundedContinuousFunction.dist_le hhalf.le).mpr fun k => ?_).trans_lt
      (half_lt_self hε)
    change dist (w.val k) (z k) ≤ ε/2
    refine (dist_pi_le_iff hhalf.le).mpr fun i => ?_
    rw [dist_eq_norm]
    by_cases hk : k ∈ P
    · exact hclose k hk i
    · rw [hzero _ w.property k hk i, hzero _ (hGF hz) k hk i, sub_self, norm_zero]
      exact hhalf.le
  have hcompact : IsCompact (closure A) :=
    (totallyBounded_closure.mpr htotal).isCompact_of_isClosed isClosed_closure
  let sequence (j : ℕ) := profile ⟨u j, hu j⟩
  obtain ⟨g,_,r,hr,hlim⟩ := hcompact.tendsto_subseq
    (x := sequence) (fun j => subset_closure (mem_range_self (⟨u j, hu j⟩ : F)))
  refine ⟨r,hr,g,fun i => (continuous_apply i).comp g.continuous,?_,?_⟩
  · intro k hk i
    have heval : Continuous (fun w : Shell n →ᵇ (Spins n → ℂ) => w k i) :=
      (continuous_apply i).comp (lipschitz_eval_const k).continuous
    have hpoint : Tendsto (fun j => u (r j) k i) atTop (𝓝 (g k i)) :=
      (heval.tendsto g).comp hlim
    exact tendsto_nhds_unique hpoint
      (tendsto_const_nhds.congr fun j => (hzero _ (hu (r j)) k hk i).symm)
  · intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hlim ε hε] with j hj k i
    rw [← dist_eq_norm]
    exact (dist_le_pi_dist (sequence (r j) k) (g k) i).trans_lt
      ((dist_coe_le_dist k).trans_lt hj)

/-- Uniform convergence to a continuous packet gives coordinate convergence
along any converging sequence of shell points. -/
theorem fastCubic_compact_moving {n : ℕ} {u : ℕ → Sector n} {r : ℕ → ℕ} {g : Sector n}
    (hg : ∀ i, Continuous (fun k => g k i))
    (hlim : ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, ∀ k i, ‖u (r j) k i - g k i‖ < ε)
    {k : ℕ → Shell n} {l : Shell n} (hk : Tendsto k atTop (𝓝 l)) (i : Spins n) :
    Tendsto (fun j => u (r j) (k j) i) atTop (𝓝 (g l i)) := by
  have herror : Tendsto (fun j => u (r j) (k j) i - g (k j) i) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hlim ε hε] with j hj
    simpa only [dist_zero_right] using hj (k j) i
  have hvalue : Tendsto (fun j => g (k j) i) atTop (𝓝 (g l i)) :=
    ((hg i).tendsto l).comp hk
  simpa only [sub_add_cancel, zero_add] using herror.add hvalue

end QG.Scalar.Scattering
