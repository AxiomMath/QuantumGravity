import QG.Scalar.Scattering.Collision.Angular.SubleadingReplacement
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space

/-! Representation of limiting angular pairings by a bounded measurable scalar kernel. -/

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Scattering

open ScalarModel

private def convexTail {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (x : ℕ → H) (n : ℕ) : Set H := closedConvexHull ℝ (x '' Ici n)

private theorem convexTail_image {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (x : ℕ → H) {n j : ℕ} (h : n ≤ j) : x j ∈ convexTail x n :=
  subset_closedConvexHull ⟨j, h, rfl⟩

private theorem convexTail_nonempty_intersection {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (x : ℕ → H) (R : ℝ) (hR : ∀ n, ‖x n‖ ≤ R) :
    ∃ y, ∀ n, y ∈ convexTail x n := by
  have hNest : Antitone (convexTail x) := fun _ _ h =>
    (closedConvexHull ℝ).monotone (Set.image_mono (Ici_subset_Ici.mpr h))
  have hClosed (n : ℕ) : IsClosed (convexTail x n) := isClosed_closedConvexHull
  have hConvex (n : ℕ) : Convex ℝ (convexTail x n) := convex_closedConvexHull
  have hBound (n : ℕ) : convexTail x n ⊆ closedBall 0 R := by
    refine closedConvexHull_min ?_ (convex_closedBall 0 R) isClosed_closedBall
    rintro _ ⟨j, _, rfl⟩
    simpa only [mem_closedBall, dist_zero_right] using hR j
  have hMin (n : ℕ) : ∃ y ∈ convexTail x n, ∀ z ∈ convexTail x n, ‖y‖ ≤ ‖z‖ := by
    obtain ⟨y, hy, h⟩ := exists_norm_eq_iInf_of_complete_convex
      ⟨x n, convexTail_image x le_rfl⟩ (hClosed n).isComplete (hConvex n) (0 : H)
    refine ⟨y, hy, fun z hz => ?_⟩
    have hInf := ciInf_le (f := fun w : convexTail x n => ‖(0 : H) - w.val‖)
      ⟨0, fun _ ⟨w, hw⟩ => hw ▸ norm_nonneg _⟩ ⟨z, hz⟩
    rw [← h] at hInf
    simpa only [zero_sub, norm_neg] using hInf
  choose y hy hMin using hMin
  let U (n : ℕ) := ‖y n‖^2
  have hU : Monotone U := fun m n hmn =>
    pow_le_pow_left₀ (norm_nonneg _) (hMin m (y n) (hNest hmn (hy n))) 2
  have hUR : BddAbove (range U) := by
    refine ⟨R^2, ?_⟩
    rintro _ ⟨j, rfl⟩
    have hj : ‖y j‖ ≤ R := by
      simpa only [mem_closedBall, dist_zero_right] using hBound j (hy j)
    exact pow_le_pow_left₀ (norm_nonneg _) hj 2
  have hDist (m n : ℕ) (hmn : m ≤ n) :
      dist (y m) (y n)^2 ≤ 2*(U n-U m) := by
    have hMid : (1/2 : ℝ) • y m + (1/2 : ℝ) • y n ∈ convexTail x m :=
      hConvex m (hy m) (hNest hmn (hy n)) (by norm_num) (by norm_num) (by norm_num)
    have hm := hMin m _ hMid
    rw [← smul_add, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)] at hm
    have hs := pow_le_pow_left₀ (norm_nonneg _) hm 2
    rw [dist_eq_norm]
    dsimp only [U]
    nlinarith only [hs, parallelogram_law_with_norm ℝ (y m) (y n)]
  have hCauchy : CauchySeq y := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    have hLimit := tendsto_atTop_ciSup hU hUR
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hLimit (ε^2/4) (by positivity))
    refine ⟨N, fun m hm n hn => ?_⟩
    have hDiff (i j : ℕ) (hi : N ≤ i) (hj : N ≤ j) : 2*(U j-U i) < ε^2 := by
      have hi' := abs_lt.mp (by simpa only [Real.dist_eq] using hN i hi)
      have hj' := abs_lt.mp (by simpa only [Real.dist_eq] using hN j hj)
      linarith only [hi'.1, hj'.2]
    apply (sq_lt_sq₀ dist_nonneg hε.le).mp
    rcases le_total m n with h | h
    · exact (hDist m n h).trans_lt (hDiff m n hm hn)
    · rw [dist_comm]
      exact (hDist n m h).trans_lt (hDiff n m hn hm)
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hCauchy
  refine ⟨z, fun n => (hClosed n).mem_of_tendsto hz ?_⟩
  filter_upwards [eventually_ge_atTop n] with j hj using hNest hj (hy j)

private theorem convexTail_limit_test {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedSpace ℂ H] [IsScalarTower ℝ ℂ H]
    (x : ℕ → H) {y : H} (hy : ∀ n, y ∈ convexTail x n)
    (φ : H →L[ℂ] ℂ) {z : ℂ} (hz : Tendsto (fun n => φ (x n)) atTop (𝓝 z)) : φ y = z := by
  by_contra hNe
  let δ := dist (φ y) z / 2
  have hδ : 0 < δ := half_pos (dist_pos.mpr hNe)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hz δ hδ)
  have h : convexTail x N ⊆ φ ⁻¹' closedBall z δ := by
    refine closedConvexHull_min ?_ ((convex_closedBall z δ).linear_preimage
      (φ.restrictScalars ℝ).toLinearMap) (isClosed_closedBall.preimage φ.continuous)
    rintro _ ⟨j, hj, rfl⟩
    exact (hN j hj).le
  have hy' : dist (φ y) z ≤ δ := h (hy N)
  dsimp only [δ] at hy' hδ
  linarith only [hy', hδ]

private def aeBounded (μ : Measure ℝ) (C : ℝ) : Set (Lp ℂ 2 μ) :=
  {f | ∀ᵐ r ∂μ, ‖f r‖ ≤ C}

private theorem aeBounded_convex (μ : Measure ℝ) (C : ℝ) : Convex ℝ (aeBounded μ C) := by
  intro f hf g hg s t hs ht hst
  change ∀ᵐ r ∂μ, ‖(s • f + t • g : Lp ℂ 2 μ) r‖ ≤ C
  filter_upwards [hf, hg, Lp.coeFn_add (s • f) (t • g), Lp.coeFn_smul s f, Lp.coeFn_smul t g]
    with r hf hg hadd hsf htg
  rw [hadd, Pi.add_apply, hsf, htg, Pi.smul_apply, Pi.smul_apply]
  calc
    _ ≤ ‖s • f r‖ + ‖t • g r‖ := norm_add_le _ _
    _ = s*‖f r‖ + t*‖g r‖ := by rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]
    _ ≤ s*C + t*C := add_le_add (mul_le_mul_of_nonneg_left hf hs) (mul_le_mul_of_nonneg_left hg ht)
    _ = C := by rw [← add_mul, hst, one_mul]

private theorem aeBounded_closed (μ : Measure ℝ) (C : ℝ) : IsClosed (aeBounded μ C) := by
  apply isSeqClosed_iff_isClosed.mp
  intro f g hf hlim
  obtain ⟨ns, _, hAE⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have hf' : ∀ᵐ r ∂μ, ∀ n, ‖f n r‖ ≤ C := ae_all_iff.2 hf
  filter_upwards [hf', hAE] with r hr hrLim
  exact le_of_tendsto' hrLim.norm fun n => hr (ns n)

private local instance : CompactSpace Angle :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)

private local instance : IsFiniteMeasure phaseTwo :=
  ⟨by rw [phaseTwo_univ_eq]; exact ENNReal.ofReal_lt_top⟩

private abbrev anglePairMeasure : Measure (Angle × Angle) := phaseTwo.prod phaseTwo

private def angleParameter (z : Angle × Angle) : ℝ := subleadingAngle z.1 z.2

private theorem angleParameter_measurable : Measurable angleParameter := by
  unfold angleParameter subleadingAngle
  fun_prop

private def angleParameterMeasure : Measure ℝ := anglePairMeasure.map angleParameter

private local instance : IsFiniteMeasure angleParameterMeasure :=
  anglePairMeasure.isFiniteMeasure_map angleParameter

private theorem angleParameter_preserving :
    MeasurePreserving angleParameter anglePairMeasure angleParameterMeasure :=
  ⟨angleParameter_measurable, rfl⟩

private def weakKernelProbe (u v : Angle → ℂ) (z : Angle × Angle) : ℂ :=
  v z.1 * conj (u z.2)

private theorem weakKernelProbe_memLp (u v : Angle → ℂ) (hu : Continuous u) (hv : Continuous v) :
    MemLp (weakKernelProbe u v) 2 anglePairMeasure := by
  have h : Continuous (weakKernelProbe u v) :=
    (hv.comp continuous_fst).mul (Complex.continuous_conj.comp (hu.comp continuous_snd))
  exact h.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private def weakKernelTest (u v : Angle → ℂ) (hu : Continuous u) (hv : Continuous v) :
    Lp ℂ 2 angleParameterMeasure →L[ℂ] ℂ :=
  (innerSL ℂ ((weakKernelProbe_memLp u v hu hv).toLp (weakKernelProbe u v))).comp
    (Lp.compMeasurePreservingₗᵢ ℂ angleParameter angleParameter_preserving).toContinuousLinearMap

private theorem weakKernelTest_apply (u v : Angle → ℂ) (hu : Continuous u) (hv : Continuous v)
    (g : Lp ℂ 2 angleParameterMeasure) {G : ℝ → ℂ} (hg : (g : ℝ → ℂ) =ᵐ[angleParameterMeasure] G) :
    weakKernelTest u v hu hv g =
      ∫ b, ∫ a, conj (v b) * G (subleadingAngle b a) * u a ∂phaseTwo ∂phaseTwo := by
  let p := (weakKernelProbe_memLp u v hu hv).toLp (weakKernelProbe u v)
  let q := Lp.compMeasurePreserving angleParameter angleParameter_preserving g
  have hp := (weakKernelProbe_memLp u v hu hv).coeFn_toLp
  have hq : (q : Angle × Angle → ℂ) =ᵐ[anglePairMeasure] G ∘ angleParameter :=
    (Lp.coeFn_compMeasurePreserving g angleParameter_preserving).trans
      (angleParameter_preserving.quasiMeasurePreserving.ae_eq_comp hg)
  let F (z : Angle × Angle) := conj (v z.1) * G (angleParameter z) * u z.2
  have hEq : (fun z : Angle × Angle => ⟪p z,q z⟫_ℂ) =ᵐ[anglePairMeasure] F := by
    filter_upwards [hp, hq] with z hp hq
    rw [RCLike.inner_apply', hp, hq]
    simp only [weakKernelProbe, F, Function.comp_apply, map_mul, Complex.conj_conj]
    ring
  change ⟪p,q⟫_ℂ = _
  rw [L2.inner_def, integral_congr_ae hEq]
  exact integral_prod F ((L2.integrable_inner p q).congr hEq)

/-- A bounded measurable angular sequence has a bounded measurable
representative for every pairing that converges along the sequence. -/
theorem subleading_weak_kernel {C : ℝ} (hC : 0 ≤ C) (f : ℕ → ℝ → ℂ)
    (hm : ∀ n, Measurable (f n)) (hb : ∀ n r, ‖f n r‖ ≤ C) :
    ∃ F : ℝ → ℂ, Measurable F ∧ (∀ r, ‖F r‖ ≤ C) ∧
      ∀ u v : Angle → ℂ, Continuous u → Continuous v → ∀ z : ℂ,
        Tendsto (fun n => ∫ b, ∫ a, conj (v b) * f n (subleadingAngle b a) * u a
          ∂phaseTwo ∂phaseTwo) atTop (𝓝 z) →
        (∫ b, ∫ a, conj (v b) * F (subleadingAngle b a) * u a ∂phaseTwo ∂phaseTwo) = z := by
  have hLp (n : ℕ) : MemLp (f n) 2 angleParameterMeasure :=
    (memLp_const C).mono' (hm n).aestronglyMeasurable (Eventually.of_forall (hb n))
  let x (n : ℕ) := (hLp n).toLp (f n)
  have hBound (n : ℕ) : ‖x n‖ ≤ lpNorm (fun _ : ℝ => C) 2 angleParameterMeasure := by
    change ‖(hLp n).toLp (f n)‖ ≤ _
    rw [Lp.norm_toLp, toReal_eLpNorm]
    exact lpNorm_mono_real (memLp_const C) (hb n)
  let : InnerProductSpace ℝ (Lp ℂ 2 angleParameterMeasure) :=
    InnerProductSpace.rclikeToReal ℂ (Lp ℂ 2 angleParameterMeasure)
  obtain ⟨y, hy⟩ := convexTail_nonempty_intersection x _ hBound
  have hyB : y ∈ aeBounded angleParameterMeasure C := by
    refine closedConvexHull_min ?_ (aeBounded_convex angleParameterMeasure C)
      (aeBounded_closed angleParameterMeasure C) (hy 0)
    rintro _ ⟨n, _, rfl⟩
    change ∀ᵐ r ∂angleParameterMeasure, ‖x n r‖ ≤ C
    filter_upwards [(hLp n).coeFn_toLp] with r hr
    simpa only [x, hr] using hb n r
  let hmY := Lp.aestronglyMeasurable y
  let g := hmY.mk y
  have hgm : Measurable g := hmY.stronglyMeasurable_mk.measurable
  let F (r : ℝ) := if ‖g r‖ ≤ C then g r else 0
  have hFm : Measurable F := Measurable.ite (measurableSet_le hgm.norm measurable_const)
    hgm measurable_const
  have hFB (r : ℝ) : ‖F r‖ ≤ C := by
    by_cases h : ‖g r‖ ≤ C
    · simpa only [F, ite_eq_left h] using h
    · simpa only [F, ite_eq_right h, norm_zero] using hC
  have hFy : (y : ℝ → ℂ) =ᵐ[angleParameterMeasure] F := by
    filter_upwards [hyB, hmY.ae_eq_mk] with r hr he
    change y r = ite (‖g r‖ ≤ C) (g r) 0
    change y r = g r at he
    rw [ite_eq_left (he ▸ hr), he]
  refine ⟨F, hFm, hFB, fun u v hu hv z hz => ?_⟩
  let φ := weakKernelTest u v hu hv
  have hTest (n : ℕ) : φ (x n) =
      ∫ b, ∫ a, conj (v b) * f n (subleadingAngle b a) * u a ∂phaseTwo ∂phaseTwo :=
    weakKernelTest_apply u v hu hv (x n) (hLp n).coeFn_toLp
  have hz' : Tendsto (fun n => φ (x n)) atTop (𝓝 z) := by
    simpa only [hTest] using hz
  exact (weakKernelTest_apply u v hu hv y hFy).symm.trans (convexTail_limit_test x hy φ hz')

end QG.Scalar.Scattering
