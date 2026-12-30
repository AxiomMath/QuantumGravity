import QG.Scalar.Fields.Reconstruction.WaveCutLimit
import QG.Scalar.Fields.Reconstruction.WaveCutResidual
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.UniformSpace.Dini

/-! Passing the projected equation to its ordinary spatial L² limit.
The spatial first derivatives are identified in the distribution sense. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology LineDeriv SchwartzMap

namespace QG.Scalar.Fields

open ScalarModel

private abbrev F := Lp.fourierTransformₗᵢ Space3 ℂ

theorem spatialWaveCutoff_tail_antitone (v : WaveFourierL2) :
    Antitone (fun n => ‖v - spatialWaveCutoff n v‖) := by
  intro n m hnm
  change ‖v - spatialWaveCutoff m v‖ ≤ ‖v - spatialWaveCutoff n v‖
  rw [← F.norm_map (v - spatialWaveCutoff m v), ← F.norm_map (v - spatialWaveCutoff n v)]
  calc
    _ ≤ 1 * ‖F (v - spatialWaveCutoff n v)‖ := Lp.norm_le_mul_norm_of_ae_le_mul ?_
    _ = _ := one_mul _

  filter_upwards [spatialWaveCutoff_sub_fourier_ae n v,
    spatialWaveCutoff_sub_fourier_ae m v] with k hn hm
  change F (v - spatialWaveCutoff n v) k = _ at hn
  change F (v - spatialWaveCutoff m v) k = _ at hm
  rw [hn, hm, one_mul]
  by_cases h : k ∈ Metric.ball (0 : Space3) (m : ℝ)
  · simp [h]
  · have h' : k ∉ Metric.ball (0 : Space3) (n : ℝ) :=
      fun hk => h (Metric.ball_subset_ball (by exact_mod_cast hnm) hk)
    simp [h, h']

theorem waveProject_tendsto {ι : Type*} [Fintype ι] (v : ι → WaveFourierL2) :
    Tendsto (fun n => waveProject n v) atTop (𝓝 v) :=
  tendsto_pi_nhds.mpr fun i => spatialWaveCutoff_tendsto (v i)

/-- Strong convergence of the Fourier projections is uniform on the
compact image of a continuous L² path. -/
theorem waveProject_tendstoUniformlyOn {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    {K : Set X} (hK : IsCompact K) (v : X → ι → WaveFourierL2) (hv : ContinuousOn v K) :
    TendstoUniformlyOn (fun n t => waveProject n (v t)) v atTop K := by
  let g (n : ℕ) (t : X) := ‖v t - waveProject n (v t)‖
  have hg (t : X) : Antitone (fun n => g n t) := by
    intro n m hnm
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg (v t - waveProject n (v t)))).mpr fun i => ?_
    exact (spatialWaveCutoff_tail_antitone (v t i) hnm).trans
      (norm_le_pi_norm (v t - waveProject n (v t)) i)
  have hc (n : ℕ) : ContinuousOn (g n) K :=
    (hv.sub ((waveProject n).continuous.comp_continuousOn hv)).norm
  have ht (t : X) : Tendsto (fun n => g n t) atTop (𝓝 0) := by
    simpa [g] using ((tendsto_const_nhds (x := v t)).sub (waveProject_tendsto (v t))).norm
  have h := Antitone.tendstoUniformlyOn_of_forall_tendsto hK hc (fun t _ => hg t)
    (continuousOn_const (c := (0 : ℝ))) (fun t _ => ht t)
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  filter_upwards [h ε hε] with n hn t ht
  simpa [g, Real.dist_eq, dist_eq_norm, abs_of_nonneg, norm_nonneg] using hn t ht

/-- If the cut states and cut derivatives have strong limits, the second
limit is the spatial derivative of the first as a tempered distribution. -/
theorem waveCut_distribution_limit (j : Axis) (u : ℕ → WaveFourierL2) {v d : WaveFourierL2}
    (hu : ∀ n, spatialWaveCutoff n (u n) = u n)
    (hv : Tendsto u atTop (𝓝 v))
    (hd : Tendsto (fun n => spatialWaveCutDerivative n j (u n)) atTop (𝓝 d)) :
    (d : 𝓢'(Space3, ℂ)) = ∂_{axis j} (v : 𝓢'(Space3, ℂ)) := by
  let emb := Lp.toTemperedDistributionCLM ℂ (volume : Measure Space3) 2
  have h (n : ℕ) : emb (spatialWaveCutDerivative n j (u n)) = ∂_{axis j} (emb (u n)) := by
    apply waveL2_distribution_derivative _ _ j (waveCutRepresentative n (u n))
      ((waveCutRepresentative_smooth n (u n)).differentiable (by simp)) _ (waveCut_L2_derivative_ae n j _)
    have h' := waveCutRepresentative_ae n (u n)
    rw [hu n] at h'
    exact h'.symm
  exact tendsto_nhds_unique ((emb.continuous.tendsto d).comp hd)
    (((LineDeriv.lineDerivOpCLM ℂ (𝓢'(Space3, ℂ)) (axis j)).continuous.tendsto (emb v)).comp
      ((emb.continuous.tendsto v).comp hv) |>.congr (fun n => (h n).symm))

/-- Strong convergence of the state and its first derivatives implies
strong convergence of the cut right-hand sides on the whole slab. -/
theorem waveCut_rhs_tendstoUniformlyOn {ι : Type*} [Fintype ι] {a b : ℝ}
    (AC : ℝ → Axis → ι → ι → WaveCoefficient) (BC : ℝ → ι → ι → WaveCoefficient)
    (U : ℕ → ℝ → ι → WaveFourierL2) (V : ℝ → ι → WaveFourierL2)
    (D : ℝ → Axis → ι → WaveFourierL2) (f : ℝ → ι → WaveFourierL2) {M N : ℝ}
    (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hA : ∀ t ∈ Icc a b, ∀ k i l, ‖AC t k i l‖ ≤ M)
    (hB : ∀ t ∈ Icc a b, ∀ i l, ‖BC t i l‖ ≤ N)
    (hP : ∀ n t, t ∈ Icc a b → waveProject n (U n t) = U n t)
    (hU : TendstoUniformlyOn U V atTop (Icc a b))
    (hD : ∀ j, TendstoUniformlyOn (fun n t => waveProjectDerivative n j (U n t))
      (fun t => D t j) atTop (Icc a b))
    (hc : ContinuousOn (fun t => waveSpatialCore (AC t) (BC t) (V t) (D t) + f t) (Icc a b)) :
    TendstoUniformlyOn (fun n t => waveProject n (waveCutCore n (AC t) (BC t) (U n t) + f t))
      (fun t => waveSpatialCore (AC t) (BC t) (V t) (D t) + f t) atTop (Icc a b) := by
  let g (t : ℝ) := waveSpatialCore (AC t) (BC t) (V t) (D t) + f t
  let K : ℝ := Fintype.card ι * (3 * M + N)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  rw [Metric.tendstoUniformlyOn_iff] at hU ⊢
  have hp := Metric.tendstoUniformlyOn_iff.mp (waveProject_tendstoUniformlyOn isCompact_Icc g hc)
  intro ε hε
  let δ : ℝ := ε / (2 * (K + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hd j := Metric.tendstoUniformlyOn_iff.mp (hD j) δ hδ
  filter_upwards [hU δ hδ, (eventually_all.2 hd), hp (ε / 2) (half_pos hε)] with n hn hd hp t ht
  let G := waveCutCore n (AC t) (BC t) (U n t) + f t
  have he : G - g t = waveSpatialCore (AC t) (BC t) (U n t - V t)
      (fun k => waveProjectDerivative n k (U n t) - D t k) := by
    dsimp only [G]
    rw [waveCutCore_eq_spatial, hP n t ht]
    funext i
    simp only [g, waveSpatialCore, Pi.sub_apply, Pi.add_apply, map_sub, Finset.sum_sub_distrib]
    abel
  have hnorm : ‖G - g t‖ ≤ K * δ := by
    rw [he]
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hK hδ.le)).mpr fun i => ?_
    have hv (l : ι) : ‖(U n t - V t) l‖ ≤ δ :=
      (norm_le_pi_norm _ l).trans (by simpa only [← dist_eq_norm, dist_comm] using (hn t ht).le)
    have hw (k : Axis) (l : ι) : ‖(waveProjectDerivative n k (U n t) - D t k) l‖ ≤ δ :=
      (norm_le_pi_norm _ l).trans (by simpa only [← dist_eq_norm, dist_comm] using (hd k t ht).le)
    refine (waveSpatialCore_norm _ _ _ _ i hM hN (fun k l => hA t ht k i l)
      (hB t ht i) hv hw).trans ?_
    dsimp [K]
    ring_nf
    exact le_rfl
  have hsmall : K * δ ≤ ε / 2 := by
    have hmul : (K + 1) * δ = ε / 2 := by
      dsimp [δ]
      field_simp
    nlinarith only [hmul, hδ]
  have hq : dist (waveProject n (g t)) (waveProject n G) ≤ K * δ := by
    rw [dist_comm, dist_eq_norm, ← map_sub]
    exact (waveProject_apply_norm n _).trans hnorm
  exact (dist_triangle (g t) (waveProject n (g t)) (waveProject n G)).trans_lt
    (add_lt_add_of_lt_of_le (hp t ht) (hq.trans hsmall) |>.trans_eq (by ring))

/-- The unprojected equation for any common uniform strong limit of the
cut trajectories and their first derivative jets. -/
theorem waveUncutEquation_of_limits {ι : Type*} [Fintype ι] {a b : ℝ}
    (AC : ℝ → Axis → ι → ι → WaveCoefficient) (BC : ℝ → ι → ι → WaveCoefficient)
    (U : ℕ → ℝ → ι → WaveFourierL2) (V : ℝ → ι → WaveFourierL2)
    (D : ℝ → Axis → ι → WaveFourierL2) (f : ℝ → ι → WaveFourierL2)
    (hU : TendstoUniformlyOn U V atTop (Icc a b))
    (hD : ∀ j, TendstoUniformlyOn (fun n t => waveProjectDerivative n j (U n t))
      (fun t => D t j) atTop (Icc a b))
    (hP : ∀ n t, t ∈ Icc a b → waveProject n (U n t) = U n t)
    (hDeriv : ∀ n t, t ∈ Icc a b →
      HasDerivAt (U n) (waveProject n (waveCutCore n (AC t) (BC t) (U n t) + f t)) t)
    (hR : TendstoUniformlyOn (fun n t => waveProject n (waveCutCore n (AC t) (BC t) (U n t) + f t))
      (fun t => waveSpatialCore (AC t) (BC t) (V t) (D t) + f t) atTop (Icc a b)) :
    (∀ t ∈ Ioo a b, HasDerivAt V (waveSpatialCore (AC t) (BC t) (V t) (D t) + f t) t) ∧
    ∀ t ∈ Icc a b, ∀ j i, (D t j i : 𝓢'(Space3, ℂ)) = ∂_{axis j} (V t i : 𝓢'(Space3, ℂ)) := by
  constructor
  · exact fun t ht => hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo (hR.mono Ioo_subset_Icc_self)
      (Eventually.of_forall fun n s hs => hDeriv n s (Ioo_subset_Icc_self hs))
      (fun s hs => hU.tendsto_at (Ioo_subset_Icc_self hs)) ht
  · intro t ht j i
    exact waveCut_distribution_limit j (fun n => U n t i) (fun n => congrFun (hP n t ht) i)
      ((continuous_apply i).tendsto _ |>.comp (hU.tendsto_at ht))
      ((continuous_apply i).tendsto _ |>.comp ((hD j).tendsto_at ht))

end QG.Scalar.Fields
