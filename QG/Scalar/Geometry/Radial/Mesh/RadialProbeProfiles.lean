import QG.Canonical.BlackHoles.FractionSymbol
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-! Fourier decay and a uniform scalar L² estimate for the native
translated radial probe. -/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped Topology FourierTransform InnerProductSpace ComplexConjugate

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.ScalarModel.BH QG.Canonical.BH.FractionSymbol

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 450000

private theorem scalar_probe_pair_integral (f z : Amp) (y : Space3) :
    pairAmp f (scalar (DS.translate y z)) =
      ∫ k, cis (-⟪k,y⟫_ℝ) * (conj (f k sc) * z k sc) := by
  apply integral_congr_ae
  exact .of_forall fun k => by
    change (∑ a : Component, conj (f k a) * scalar (DS.translate y z) k a) = _
    rw [Fintype.sum_sum_type]
    simp [scalar, sc, DS.translate, mul_left_comm]

private theorem scalar_probe_pair_fourier (f z : Amp) (y : Space3) :
    pairAmp f (scalar (DS.translate y z)) =
      𝓕 (fun k => conj (f k sc) * z k sc) ((2 * Real.pi)⁻¹ • y) := by
  rw [scalar_probe_pair_integral, Real.fourier_eq']
  apply integral_congr_ae
  exact .of_forall fun k => by
    dsimp only
    have he : -2 * Real.pi * ⟪k, (2 * Real.pi)⁻¹ • y⟫_ℝ = -⟪k,y⟫_ℝ := by
      rw [real_inner_smul_right, ← mul_assoc]
      field_simp [Real.pi_ne_zero]
    rw [he]
    simp [cis, smul_eq_mul, mul_comm Complex.I]

private theorem scalar_probe_pair_continuous {f z : Amp} (hf : Amplitude f) (hz : Amplitude z) :
    Continuous (fun y => pairAmp f (scalar (DS.translate y z))) := by
  have hF := VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ ((hf.1 sc).star.integrable_mul (hz.1 sc))
  simp only [scalar_probe_pair_fourier]
  exact hF.comp (continuous_id.const_smul ((2 * Real.pi)⁻¹))

private theorem scalar_probe_pair_tendsto (f z : Amp) :
    Tendsto (fun y => pairAmp f (scalar (DS.translate y z))) (cocompact Space3) (𝓝 0) := by
  simp only [scalar_probe_pair_fourier]
  let e := Homeomorph.smulOfNeZero (α := Space3) ((2 * Real.pi)⁻¹)
    (inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero))
  exact (tendsto_integral_exp_inner_smul_cocompact
    (fun k => conj (f k sc) * z k sc)).comp e.isClosedEmbedding.tendsto_cocompact

/-- The actual translated probe power is continuous on physical space
and vanishes at infinity. This uses only the amplitude's scalar component
in spatial-frequency L² and the same condition on the probes. -/
theorem stage_probePower_continuous_tendsto {s : Schedule} {j : ℕ} (S : Stage s j)
    {z : Amp} (hz : Amplitude z) :
    Continuous (fun y => probePower S.probe (DS.translate y z)) ∧
      Tendsto (fun y => probePower S.probe (DS.translate y z)) (cocompact Space3) (𝓝 0) := by
  constructor
  · exact continuous_finsetSum _ fun i _ =>
      (scalar_probe_pair_continuous (S.probes i).1.1 hz).norm.pow 2
  · have ht (i : Fin S.count) :=
      (scalar_probe_pair_tendsto (S.probe i) z).norm.pow 2
    simpa only [probePower, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun i _ => ht i)

private theorem stage_cutoff_nonnegative {s : Schedule} {j : ℕ} (S : Stage s j) (x : ℝ) :
    0 ≤ S.cutoff x := by
  have hz := S.cutoffStep.2.2.2.1 (min S.edge x) (min_le_left _ _)
  have hm := S.cutoffStep.2.2.1 (min_le_right S.edge x)
  rwa [hz] at hm

/-- A reference amplitude with an active native cutoff has a whole
neighbourhood in the uniform translated probe-power topology with
common support, integrability and normalization margins. -/
theorem stage_probe_margins_of_uniform_power {s : Schedule} {j : ℕ} (S : Stage s j)
    {z₀ : Amp} (hz₀ : Amplitude z₀) (y₀ : Space3) (hHit : 0 < weight S.probe S.cutoff z₀ y₀) :
    ∃ ε > (0 : ℝ), ∃ lower > (0 : ℝ), ∃ H > (0 : ℝ), ∀ z : Amp, Amplitude z →
      (∀ y : Space3, |probePower S.probe (DS.translate y z) -
        probePower S.probe (DS.translate y z₀)| < ε) →
      (Function.support (weight S.probe S.cutoff z) ⊆ closedBall (0 : Space3) H) ∧
      Integrable (weight S.probe S.cutoff z) ∧
      Integrable (fun y => weight S.probe S.cutoff z y • y) ∧
      lower ≤ normalization S.probe S.cutoff z := by
  let P (y : Space3) := probePower S.probe (DS.translate y z₀)
  let b := S.cutoff (P y₀) / 2
  have hb : 0 < b := half_pos hHit
  have hb' : b < S.cutoff (P y₀) := half_lt_self hHit
  have hψ : Continuous S.cutoff := (S.cutoffStep.2.1 0).continuous
  have hcut' : ∀ᶠ x in 𝓝 (P y₀), b < S.cutoff x :=
    hψ.continuousAt.tendsto.eventually (Ioi_mem_nhds hb')
  obtain ⟨e, he, hcut⟩ := Metric.eventually_nhds_iff_ball.mp hcut'
  have hP : Continuous P ∧ Tendsto P (cocompact Space3) (𝓝 0) :=
    stage_probePower_continuous_tendsto S hz₀
  have hBall : ∀ᶠ y in 𝓝 y₀, P y ∈ ball (P y₀) (e / 2) :=
    hP.1.continuousAt.tendsto.eventually (ball_mem_nhds _ (half_pos he))
  obtain ⟨r, hr, hnear⟩ := Metric.eventually_nhds_iff_ball.mp hBall
  have hTail : ∀ᶠ y in cocompact Space3, P y < S.edge / 2 :=
    hP.2.eventually (Iio_mem_nhds (half_pos S.edgePositive))
  obtain ⟨R, hR⟩ := Metric.closedBall_compl_subset_of_mem_cocompact hTail (0 : Space3)
  let ε := min (S.edge / 2) (e / 2)
  let H := max R 1
  let lower := (volume (ball y₀ r)).toReal * b
  have hvol : 0 < (volume (ball y₀ r)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume _ hr).ne' measure_ball_lt_top.ne
  refine ⟨ε, lt_min (half_pos S.edgePositive) (half_pos he), lower, mul_pos hvol hb,
    H, zero_lt_one.trans_le (le_max_right _ _), fun z hz hz' => ?_⟩
  let W := weight S.probe S.cutoff z
  let Q (y : Space3) := probePower S.probe (DS.translate y z)
  have hSupp : Function.support W ⊆ closedBall (0 : Space3) H := by
    intro y hy
    by_contra hout
    have h₁ : P y < S.edge / 2 :=
      hR (fun h => hout ((closedBall_subset_closedBall (le_max_left _ _)) h))
    have h₂ : |Q y - P y| < S.edge / 2 := (hz' y).trans_le (min_le_left _ _)
    have hle : Q y ≤ S.edge := by linarith [(abs_lt.mp h₂).2]
    exact hy (S.cutoffStep.2.2.2.1 _ hle)
  have hc : Continuous W := hψ.comp (stage_probePower_continuous_tendsto S hz).1
  have hcompact : HasCompactSupport W :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
      (closure_minimal hSupp isClosed_closedBall)
  have hi : Integrable W := hc.integrable_of_hasCompactSupport hcompact
  have hv : Integrable (fun y => W y • y) :=
    (hc.smul continuous_id).integrable_of_hasCompactSupport (hcompact.smul_right)
  have hp (y : Space3) : 0 ≤ W y := stage_cutoff_nonnegative S (Q y)
  have hpoint (y : Space3) (hy : y ∈ ball y₀ r) : b ≤ W y := by
    have h₁ := hnear y hy
    have h₂ : |Q y - P y| < e / 2 := (hz' y).trans_le (min_le_right _ _)
    have h₃ : Q y ∈ ball (P y₀) e := by
      rw [mem_ball]
      exact (dist_triangle (Q y) (P y) (P y₀)).trans_lt (by
        have h₁' := mem_ball.mp h₁
        rw [Real.dist_eq]
        linarith)
    exact (hcut (Q y) h₃).le
  refine ⟨hSupp, hi, hv, ?_⟩
  calc
    lower = ∫ y in ball y₀ r, b := by simp [lower, Measure.real]
    _ ≤ ∫ y in ball y₀ r, W y := setIntegral_mono_on
      (integrableOn_const measure_ball_lt_top.ne) hi.integrableOn measurableSet_ball hpoint
    _ ≤ normalization S.probe S.cutoff z := setIntegral_le_integral hi (.of_forall hp)

private theorem scalar_probe_pair_bound {f z : Amp}
    (hf : MemLp (fun k => f k sc) 2 volume) (hz : MemLp (fun k => z k sc) 2 volume)
    (y : Space3) :
    ‖pairAmp f (scalar (DS.translate y z))‖ ≤
      lpNorm (fun k => f k sc) 2 volume * lpNorm (fun k => z k sc) 2 volume := by
  have hp : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hf' : MemLp (fun k => f k sc) (ENNReal.ofReal 2) volume := hp.symm ▸ hf
  have hz' : MemLp (fun k => z k sc) (ENNReal.ofReal 2) volume := hp.symm ▸ hz
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hf' hz'
  rw [scalar_probe_pair_integral]
  refine (norm_integral_le_integral_norm _).trans ?_
  have cis_norm (t : ℝ) : ‖cis t‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  simp only [norm_mul, cis_norm, one_mul, Complex.norm_conj]
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hz.aestronglyMeasurable,
    ENNReal.toReal_ofNat]
  simpa only [one_div] using h

private theorem scalar_probe_pair_sub {f z z₀ : Amp}
    (hf : MemLp (fun k => f k sc) 2 volume) (hz : MemLp (fun k => z k sc) 2 volume)
    (hz₀ : MemLp (fun k => z₀ k sc) 2 volume) (y : Space3) :
    pairAmp f (scalar (DS.translate y z)) - pairAmp f (scalar (DS.translate y z₀)) =
      pairAmp f (scalar (DS.translate y (z-z₀))) := by
  simp only [scalar_probe_pair_integral]
  have hi (u : Amp) (hu : MemLp (fun k => u k sc) 2 volume) :
      Integrable (fun k => cis (-⟪k,y⟫_ℝ) * (conj (f k sc) * u k sc)) := by
    have h := hf.star.integrable_mul hu
    refine h.bdd_mul (c := 1) ?_ ?_
    · have hc : Continuous (fun k : Space3 => cis (-⟪k,y⟫_ℝ)) := by
        unfold cis
        fun_prop
      exact hc.aestronglyMeasurable
    · exact .of_forall fun k => (Complex.norm_exp_I_mul_ofReal _ : ‖cis (-⟪k,y⟫_ℝ)‖ = 1).le
  rw [← integral_sub (hi z hz) (hi z₀ hz₀)]
  exact integral_congr_ae (.of_forall fun k => by simp [mul_sub])

/-- Native translated probe power is locally Lipschitz in the scalar
amplitude's Lebesgue L² norm, uniformly over physical translations. -/
theorem stage_probePower_sub_bound {s : Schedule} {j : ℕ} (S : Stage s j)
    {z z₀ : Amp} (hz : Amplitude z) (hz₀ : Amplitude z₀) (y : Space3) :
    let D := lpNorm (fun k => z k sc - z₀ k sc) 2 volume
    let B := lpNorm (fun k => z₀ k sc) 2 volume
    let C := ∑ i, (lpNorm (fun k => S.probe i k sc) 2 volume)^2
    |probePower S.probe (DS.translate y z) - probePower S.probe (DS.translate y z₀)| ≤
      D * (2*B + D) * C := by
  intro D B C
  unfold probePower
  rw [← Finset.sum_sub_distrib, mul_comm _ C, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  let L := lpNorm (fun k => S.probe i k sc) 2 volume
  let q := pairAmp (S.probe i) (scalar (DS.translate y z))
  let q₀ := pairAmp (S.probe i) (scalar (DS.translate y z₀))
  have hL : 0 ≤ L := lpNorm_nonneg
  have hf := (S.probes i).1.1.1 sc
  have hq₀ : ‖q₀‖ ≤ L * B := scalar_probe_pair_bound hf (hz₀.1 sc) y
  have hdiff : ‖q - q₀‖ ≤ L * D := by
    dsimp only [q, q₀]
    rw [scalar_probe_pair_sub hf (hz.1 sc) (hz₀.1 sc)]
    exact scalar_probe_pair_bound hf ((hz.1 sc).sub (hz₀.1 sc)) y
  have hq : ‖q‖ ≤ L * (B + D) := by
    calc
      _ ≤ ‖q - q₀‖ + ‖q₀‖ := norm_le_norm_sub_add _ _
      _ ≤ L * D + L * B := add_le_add hdiff hq₀
      _ = _ := by ring
  calc
    |‖q‖ ^ 2 - ‖q₀‖ ^ 2| = |‖q‖ - ‖q₀‖| * (‖q‖ + ‖q₀‖) := by
      rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), mul_comm]
    _ ≤ (L * D) * (L * (B + D) + L * B) :=
      mul_le_mul ((abs_norm_sub_norm_le _ _).trans hdiff) (add_le_add hq hq₀)
        (by positivity) (mul_nonneg hL lpNorm_nonneg)
    _ = L^2 * (D * (2 * B + D)) := by ring

/-- Scalar amplitude proximity to a reference with one active cutoff
point supplies all four probe clauses in the native stage validity law. -/
theorem stage_probe_margins_of_scalar_L2 {s : Schedule} {j : ℕ} (S : Stage s j)
    {z₀ : Amp} (hz₀ : Amplitude z₀) (y₀ : Space3) (hHit : 0 < weight S.probe S.cutoff z₀ y₀) :
    ∃ d > (0 : ℝ), ∃ lower > (0 : ℝ), ∃ H > (0 : ℝ), ∀ z : Amp, Amplitude z →
      lpNorm (fun k => z k sc - z₀ k sc) 2 volume < d →
      (Function.support (weight S.probe S.cutoff z) ⊆ closedBall (0 : Space3) H) ∧
      Integrable (weight S.probe S.cutoff z) ∧
      Integrable (fun y => weight S.probe S.cutoff z y • y) ∧
      lower ≤ normalization S.probe S.cutoff z := by
  obtain ⟨ε, hε, lower, hl, H, hH, h⟩ := stage_probe_margins_of_uniform_power S hz₀ y₀ hHit
  let B := lpNorm (fun k => z₀ k sc) 2 volume
  let C := ∑ i, (lpNorm (fun k => S.probe i k sc) 2 volume)^2
  let g (D : ℝ) := D * (2*B + D) * C
  have hg : Continuous g := (continuous_id.mul (continuous_const.add continuous_id)).mul continuous_const
  have hzero : g 0 < ε := by simpa [g] using hε
  have hsmall : ∀ᶠ D in 𝓝 0, g D < ε := hg.continuousAt.tendsto.eventually (Iio_mem_nhds hzero)
  obtain ⟨d, hd, hgsmall⟩ := Metric.eventually_nhds_iff_ball.mp hsmall
  refine ⟨d, hd, lower, hl, H, hH, fun z hz hdist => h z hz (fun y => ?_)⟩
  exact (stage_probePower_sub_bound S hz hz₀ y).trans_lt (hgsmall _ (by
    rwa [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg lpNorm_nonneg]))

/-- A compact scalar reference family with an active cutoff at every
reference supplies one placed radius and common probe margins at a
fixed native stage. The witness location may depend on the reference. -/
theorem stage_probe_margins_of_compact_scalar_family {s : Schedule} {j : ℕ} (S : Stage s j)
    {ι : Type*} [TopologicalSpace ι] [CompactSpace ι] (f : ι → Amp)
    (hf : ∀ t, Amplitude (f t))
    (hc : Continuous (fun t => ((hf t).1 sc).toLp (fun k => f t k sc)))
    (hHit : ∀ t, ∃ y : Space3, 0 < weight S.probe S.cutoff (f t) y) :
    ∃ d > (0 : ℝ), ∃ lower > (0 : ℝ), ∃ H > (0 : ℝ), ∀ z : Amp, Amplitude z →
      (∃ t, lpNorm (fun k => z k sc - f t k sc) 2 volume < d) →
      (Function.support (weight S.probe S.cutoff z) ⊆ closedBall (0 : Space3) H) ∧
      Integrable (weight S.probe S.cutoff z) ∧
      Integrable (fun y => weight S.probe S.cutoff z y • y) ∧
      lower ≤ normalization S.probe S.cutoff z := by
  classical
  by_cases hn : Nonempty ι
  · have hlocal (t : ι) := stage_probe_margins_of_scalar_L2 S (hf t)
      (hHit t).choose (hHit t).choose_spec
    choose D hD M hM R hR hmargin using hlocal
    let L (t : ι) := ((hf t).1 sc).toLp (fun k => f t k sc)
    let U (t : ι) := ball (L t) (D t / 2)
    have hK : IsCompact (range L) := isCompact_range hc
    obtain ⟨F, hF⟩ := hK.elim_finite_subcover U (fun _ => isOpen_ball) (by
      rintro _ ⟨t, rfl⟩
      exact mem_iUnion.mpr ⟨t, mem_ball_self (half_pos (hD t))⟩)
    have hFn : F.Nonempty := by
      obtain ⟨t⟩ := hn
      obtain ⟨u, hu, _⟩ := mem_iUnion₂.mp (hF (mem_range_self t))
      exact ⟨u, hu⟩
    let d := F.inf' hFn (fun t => D t / 2)
    let lower := F.inf' hFn M
    let H := F.sup' hFn R
    have hH : 0 < H := by
      obtain ⟨t, ht⟩ := hFn
      exact (hR t).trans_le (Finset.le_sup' R ht)
    refine ⟨d, (Finset.lt_inf'_iff _).2 (fun t _ => half_pos (hD t)),
      lower, (Finset.lt_inf'_iff _).2 (fun t _ => hM t), H, hH,
      fun z hz ⟨t, ht⟩ => ?_⟩
    obtain ⟨u, hu, htu⟩ := mem_iUnion₂.mp (hF (mem_range_self t))
    let Z := (hz.1 sc).toLp (fun k => z k sc)
    have hnorm (v : ι) : dist Z (L v) = lpNorm (fun k => z k sc - f v k sc) 2 volume := by
      dsimp only [Z, L]
      rw [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp]
      exact toReal_eLpNorm
    have htu' : dist (L t) (L u) < D u / 2 := htu
    have hZu : lpNorm (fun k => z k sc - f u k sc) 2 volume < D u := by
      rw [← hnorm]
      apply (dist_triangle Z (L t) (L u)).trans_lt
      have hZt := ht.trans_le (Finset.inf'_le (fun v => D v / 2) hu)
      rw [← hnorm] at hZt
      linarith
    obtain ⟨hS, hI, hV, hN⟩ := hmargin u z hz hZu
    exact ⟨hS.trans (closedBall_subset_closedBall (Finset.le_sup' R hu)),
      hI, hV, (Finset.inf'_le M hu).trans hN⟩
  · exact ⟨1, one_pos, 1, one_pos, 1, one_pos, fun _ _ ⟨t, _⟩ => (hn ⟨t⟩).elim⟩


end QG.Scalar.Geometry
