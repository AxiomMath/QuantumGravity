import QG.Recognition.JointDomains
import QG.Recognition.Resolvent
import QG.Recognition.Uniform

/-! Strong convergence of the bounded continuous calculus from one resolvent. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace Topology OnePoint

namespace QG.Spectral
open ScalarModel Recognition

variable {H : Hilbert} {ι : Type*} {l : Filter ι} {A : ι → Spectrum H} {B : Spectrum H}

private theorem boundedAdd {X : Type} [MeasurableSpace X] (S : Spectral H X) {f g : X → ℂ}
    (hf : IsBoundedBorel f) (hg : IsBoundedBorel g) (v : H.E) :
    S.bounded (f + g) v = S.bounded f v + S.bounded g v := by
  let := (fromSpectral S).finite v
  rw [boundedEval S (bbAdd hf hg), boundedEval S hf, boundedEval S hg]
  exact ((fromSpectral S).repr v).add (bbLp _ hf) (bbLp _ hg)

private theorem boundedSmul {X : Type} [MeasurableSpace X] (S : Spectral H X) (c : ℂ) {f : X → ℂ}
    (hf : IsBoundedBorel f) (v : H.E) :
    S.bounded (c • f) v = c • S.bounded f v := by
  let := (fromSpectral S).finite v
  rw [boundedEval S (bbSmul c hf), boundedEval S hf]
  exact ((fromSpectral S).repr v).smul c (bbLp _ hf)

private theorem bbSub {X : Type} [MeasurableSpace X] {f g : X → ℂ}
    (hf : IsBoundedBorel f) (hg : IsBoundedBorel g) : IsBoundedBorel (f - g) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using bbAdd hf (bbSmul (-1) hg)

private theorem boundedSub {X : Type} [MeasurableSpace X] (S : Spectral H X) {f g : X → ℂ}
    (hf : IsBoundedBorel f) (hg : IsBoundedBorel g) (v : H.E) :
    S.bounded (f - g) v = S.bounded f v - S.bounded g v := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ g, boundedAdd S hf (bbSmul (-1) hg),
    boundedSmul S (-1) hg, neg_one_smul, sub_eq_add_neg]

private theorem boundedNormSq (S : Spectrum H) {f : ℝ → ℂ} (hf : IsBoundedBorel f) (v : H.E) :
    ‖S.bounded f v‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂S.law v := by
  apply graphNorm S hf.1
  rw [S.agrees f hf]
  exact ⟨Submodule.mem_top, rfl⟩

private theorem strongStar {f : ℝ → ℂ} (hf : IsBoundedBorel f)
    (h : ∀ v, Tendsto (fun i => (A i).bounded f v) l (𝓝 (B.bounded f v))) (v : H.E) :
    Tendsto (fun i => (A i).bounded (star f) v) l (𝓝 (B.bounded (star f) v)) := by
  let x := B.bounded (star f) v
  have he (S : Spectrum H) : ‖S.bounded (star f) v‖ ^ 2 = ‖S.bounded f v‖ ^ 2 := by
    rw [boundedNormSq S (bbStar hf), boundedNormSq S hf]
    simp only [Pi.star_apply, norm_star]
  have hn : Tendsto (fun i => ‖(A i).bounded (star f) v‖ ^ 2) l (𝓝 (‖x‖ ^ 2)) := by
    simpa only [x, he] using (h v).norm.pow 2
  have hi : Tendsto (fun i => ⟪x, (A i).bounded (star f) v⟫_ℂ) l (𝓝 ⟪x, x⟫_ℂ) := by
    simpa only [x, ← boundedAdj _ hf, ContinuousLinearMap.adjoint_inner_right] using
      (h x).inner (𝕜 := ℂ) (tendsto_const_nhds (x := v))
  have hd (y : H.E) : dist y x = Real.sqrt
      (‖x‖ ^ 2 - 2 * (⟪x, y⟫_ℂ).re + ‖y‖ ^ 2) := by
    rw [dist_comm, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (_ - _)),
      norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex]
  change Tendsto (fun i => (A i).bounded (star f) v) l (𝓝 x)
  rw [tendsto_iff_dist_tendsto_zero, ← dist_self x]
  simp only [hd]
  exact ((tendsto_const_nhds (x := ‖x‖ ^ 2) |>.sub ((Complex.continuous_re.tendsto _).comp hi |>.const_mul 2)).add hn).sqrt

private abbrev resolvent := inverseShift id

private theorem resolventInjective : Function.Injective resolvent := by
  intro x y h
  change ((x : ℂ) - Complex.I)⁻¹ = ((y : ℂ) - Complex.I)⁻¹ at h
  exact Complex.ofReal_injective (sub_left_inj.mp (inv_injective h))

private theorem resolventAtInfinity : Tendsto resolvent (coclosedCompact ℝ) (𝓝 0) := by
  rw [coclosedCompact_eq_cocompact, tendsto_zero_iff_norm_tendsto_zero]
  simp only [inverseShift, id_eq, norm_inv]
  apply tendsto_inv_atTop_zero.comp
  apply tendsto_atTop_mono _ (tendsto_norm_cocompact_atTop (E := ℝ))
  intro x
  simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm ((x : ℂ) - Complex.I)

private def compactResolvent : C(OnePoint ℝ, ℂ) :=
  OnePoint.continuousMapMk ⟨resolvent, inverseContinuous continuous_id⟩ 0 resolventAtInfinity

private theorem compactResolventInjective : Function.Injective compactResolvent := by
  intro x y h
  induction x using OnePoint.rec with
  | infty =>
    induction y using OnePoint.rec with
    | infty => rfl
    | coe y => exact False.elim (inv_ne_zero (shiftNe y) h.symm)
  | coe x =>
    induction y using OnePoint.rec with
    | infty => exact False.elim (inv_ne_zero (shiftNe x) h)
    | coe y => exact congrArg OnePoint.some (resolventInjective h)

private abbrev onReal (g : C(OnePoint ℝ, ℂ)) : ℝ → ℂ := g ∘ OnePoint.some

private theorem onRealBB (g : C(OnePoint ℝ, ℂ)) : IsBoundedBorel (onReal g) :=
  ⟨(g.continuous.comp OnePoint.continuous_coe).measurable, ‖g‖,
    fun x => ContinuousMap.norm_coe_le_norm g x⟩

private theorem onRealEstimate (S : Spectrum H) (f g : C(OnePoint ℝ, ℂ)) (v : H.E) :
    dist (S.bounded (onReal f) v) (S.bounded (onReal g) v) ≤ dist f g * ‖v‖ := by
  rw [dist_eq_norm, ← boundedSub S (onRealBB f) (onRealBB g), dist_eq_norm]
  exact ((S.bounded (onReal (f - g))).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right
      (boundedNorm S (onRealBB (f - g)) (norm_nonneg _) (fun x => ContinuousMap.norm_coe_le_norm (f - g) (OnePoint.some x)))
      (norm_nonneg _))

private def convergentCalculus (A : ι → Spectrum H) (B : Spectrum H) (l : Filter ι) :
    StarSubalgebra ℂ C(OnePoint ℝ, ℂ) where
  carrier := {g | ∀ v, Tendsto (fun i => (A i).bounded (onReal g) v) l (𝓝 (B.bounded (onReal g) v))}
  add_mem' {f g} hf hg v := by
    change Tendsto (fun i => (A i).bounded (onReal f + onReal g) v) l
      (𝓝 (B.bounded (onReal f + onReal g) v))
    simpa only [boundedAdd _ (onRealBB f) (onRealBB g)] using (hf v).add (hg v)
  mul_mem' {f g} hf hg v := by
    change Tendsto (fun i => (A i).bounded (onReal f * onReal g) v) l
      (𝓝 (B.bounded (onReal f * onReal g) v))
    simp only [← boundedMul _ (onRealBB f) (onRealBB g)]
    exact movingInput
      (fun i => boundedNorm (A i) (onRealBB f) (norm_nonneg f)
        (fun x => ContinuousMap.norm_coe_le_norm f x)) hf (hg v)
  algebraMap_mem' c := by
    intro v
    have hc : onReal (algebraMap ℂ C(OnePoint ℝ, ℂ) c) = c • (1 : ℝ → ℂ) := by
      ext x
      simp [onReal, Algebra.algebraMap_eq_smul_one]
    change Tendsto (fun i => (A i).bounded (onReal (algebraMap ℂ C(OnePoint ℝ, ℂ) c)) v) l
      (𝓝 (B.bounded (onReal (algebraMap ℂ C(OnePoint ℝ, ℂ) c)) v))
    simp only [hc, boundedSmul _ c bbOne, boundedOne]
    exact tendsto_const_nhds
  star_mem' {f} hf v := strongStar (onRealBB f) hf v

private theorem closedConvergentCalculus (A : ι → Spectrum H) (B : Spectrum H) (l : Filter ι) :
    IsClosed (convergentCalculus A B l : Set C(OnePoint ℝ, ℂ)) := by
  change IsClosed {f : C(OnePoint ℝ, ℂ) | ∀ v,
    Tendsto (fun i => (A i).bounded (onReal f) v) l (𝓝 (B.bounded (onReal f) v))}
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro v
  apply Equicontinuous.isClosed_setOfPred_tendsto
  · exact (LipschitzWith.uniformEquicontinuous _ ‖v‖₊ fun i =>
      LipschitzWith.of_dist_le_mul fun f g => by
        simpa only [coe_nnnorm, mul_comm] using onRealEstimate (A i) f g v).equicontinuous
  · exact (LipschitzWith.of_dist_le_mul (K := ‖v‖₊) fun f g => by
      simpa only [coe_nnnorm, mul_comm] using onRealEstimate B f g v).continuous

/-- A limit property on compactified tests extends from the resolvent if its tests
form a closed star subalgebra. -/
theorem compactCalculus_mem_of_resolvent
    (S : StarSubalgebra ℂ C(OnePoint ℝ, ℂ)) (hc : IsClosed (S : Set C(OnePoint ℝ, ℂ)))
    (hr : ∀ g : C(OnePoint ℝ, ℂ), (g ∘ OnePoint.some) = inverseShift id → g ∈ S)
    (g : C(OnePoint ℝ, ℂ)) : g ∈ S := by
  have hd := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints S
    (fun x y hxy => ⟨compactResolvent, ⟨compactResolvent, hr compactResolvent rfl, rfl⟩,
      fun hxy' => hxy (compactResolventInjective hxy')⟩)
  apply closure_minimal (Set.Subset.refl _) hc
  change g ∈ S.topologicalClosure
  rw [hd]
  trivial

private theorem compactCalculusLimits
    (h : ∀ v, Tendsto (fun i => (A i).bounded resolvent v) l (𝓝 (B.bounded resolvent v)))
    (g : C(OnePoint ℝ, ℂ)) (v : H.E) :
    Tendsto (fun i => (A i).bounded (onReal g) v) l (𝓝 (B.bounded (onReal g) v)) := by
  have hg : g ∈ convergentCalculus A B l := by
    apply compactCalculus_mem_of_resolvent _ (closedConvergentCalculus A B l) _ g
    intro r hr
    change ∀ v, Tendsto (fun i => (A i).bounded (r ∘ OnePoint.some) v) l
      (𝓝 (B.bounded (r ∘ OnePoint.some) v))
    rw [hr]
    exact h
  exact hg v


private def cutoffReal (n : ℕ) (x : ℝ) : ℝ := max 0 (min 1 ((n : ℝ) + 1 - |x|))

private def cutoff (n : ℕ) (x : ℝ) : ℂ := cutoffReal n x

private theorem cutoffNonneg (n : ℕ) (x : ℝ) : 0 ≤ cutoffReal n x := le_max_left _ _

private theorem cutoffLeOne (n : ℕ) (x : ℝ) : cutoffReal n x ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

private theorem cutoff_eq_one {n : ℕ} {x : ℝ} (hx : |x| ≤ (n : ℝ)) : cutoff n x = 1 := by
  simp [cutoff, cutoffReal, min_eq_left (show 1 ≤ (n : ℝ) + 1 - |x| by linarith)]

private theorem cutoff_eq_zero {n : ℕ} {x : ℝ} (hx : (n : ℝ) + 1 ≤ |x|) : cutoff n x = 0 := by
  rw [cutoff, cutoffReal, max_eq_left]
  · simp
  · exact (min_le_right _ _).trans (by linarith)

private theorem cutoffContinuous (n : ℕ) : Continuous (cutoff n) := by
  unfold cutoff cutoffReal
  fun_prop

private theorem cutoffBound (n : ℕ) (x : ℝ) : ‖cutoff n x‖ ≤ 1 := by
  rw [cutoff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (cutoffNonneg n x)]
  exact cutoffLeOne n x

private theorem cutoffBB (n : ℕ) : IsBoundedBorel (cutoff n) :=
  ⟨(cutoffContinuous n).measurable, 1, cutoffBound n⟩

private def cutTest (n : ℕ) {f : ℝ → ℂ} (hf : Continuous f) : C(OnePoint ℝ, ℂ) :=
  OnePoint.continuousMapMk ⟨cutoff n * f, (cutoffContinuous n).mul hf⟩ 0 (by
    rw [coclosedCompact_eq_cocompact]
    apply tendsto_const_nhds.congr'
    filter_upwards [(isCompact_Icc (a := -((n : ℝ) + 1)) (b := (n : ℝ) + 1)).compl_mem_cocompact]
      with x hx
    have h : (n : ℝ) + 1 ≤ |x| := by
      by_contra! hh
      exact hx ⟨(abs_lt.mp hh).1.le, (abs_lt.mp hh).2.le⟩
    simp [cutoff_eq_zero h])

private theorem cutoffTailTendsto (S : Spectrum H) (v : H.E) :
    Tendsto (fun n => S.bounded (1 - cutoff n) v) atTop (𝓝 0) := by
  let := S.finite v
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := tendsto_integral_of_dominated_convergence (μ := S.law v)
    (F := fun n x => ‖(1 : ℂ) - cutoff n x‖ ^ 2) (f := fun _ => (0 : ℝ)) (fun _ => 1)
    (fun n => ((continuous_const.sub (cutoffContinuous n)).norm.pow 2).aestronglyMeasurable)
    (integrable_const 1) ?_ ?_
  · simp only [integral_zero] at h
    have he (n : ℕ) :
        ‖S.bounded (1 - cutoff n) v‖ = Real.sqrt (∫ x, ‖(1 : ℂ) - cutoff n x‖ ^ 2 ∂S.law v) := by
      exact (Real.sqrt_sq (norm_nonneg _)).symm.trans
        (congrArg Real.sqrt (boundedNormSq S (bbSub bbOne (cutoffBB n)) v))
    simpa only [Real.sqrt_zero, he] using h.sqrt
  · intro n
    exact ae_of_all _ fun x => by
      change ‖‖(1 : ℂ) - cutoff n x‖ ^ 2‖ ≤ 1
      rw [Real.norm_of_nonneg (sq_nonneg _), cutoff, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (cutoffLeOne n x))]
      nlinarith [cutoffNonneg n x, cutoffLeOne n x]
  · exact ae_of_all _ fun x => by
      obtain ⟨m, hm⟩ := exists_nat_ge |x|
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop m] with n hn
      simp [cutoff_eq_one (hm.trans (by exact_mod_cast hn))]

private theorem cutoffTailEventually
    (h : ∀ v, Tendsto (fun i => (A i).bounded resolvent v) l (𝓝 (B.bounded resolvent v)))
    (v : H.E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n, ‖B.bounded (1 - cutoff n) v‖ < δ ∧ ∀ᶠ i in l, ‖(A i).bounded (1 - cutoff n) v‖ < δ := by
  have hlim : Tendsto (fun n => ‖B.bounded (1 - cutoff n) v‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using (cutoffTailTendsto B v).norm
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hδ)).exists
  have hc : onReal (cutTest n (f := 1) continuous_const) = cutoff n := by
    ext x
    change cutoff n x * 1 = cutoff n x
    exact mul_one _
  have hconv := compactCalculusLimits h (1 - cutTest n (f := 1) continuous_const) v
  change Tendsto (fun i => (A i).bounded (1 - onReal (cutTest n (f := 1) continuous_const)) v) l
    (𝓝 (B.bounded (1 - onReal (cutTest n (f := 1) continuous_const)) v)) at hconv
  rw [hc] at hconv
  exact ⟨n, hn, hconv.norm.eventually (gt_mem_nhds hn)⟩

private theorem cutoffEstimate (S : Spectrum H) {f : ℝ → ℂ} {c : ℝ}
    (hf : Continuous f) (hc : 0 ≤ c) (hb : ∀ x, ‖f x‖ ≤ c) (n : ℕ) (v : H.E) :
    dist (S.bounded f v) (S.bounded (onReal (cutTest n hf)) v) ≤
      c * ‖S.bounded (1 - cutoff n) v‖ := by
  have hf' : IsBoundedBorel f := ⟨hf.measurable, c, hb⟩
  change dist (S.bounded f v) (S.bounded (cutoff n * f) v) ≤ c * ‖S.bounded (1 - cutoff n) v‖
  rw [dist_eq_norm, ← boundedSub S hf' (bbMul (cutoffBB n) hf')]
  have he : f - cutoff n * f = f * (1 - cutoff n) := by ring
  rw [he, ← boundedMul S hf' (bbSub bbOne (cutoffBB n))]
  exact ((S.bounded f).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (boundedNorm S hf' hc hb) (norm_nonneg _))

/-- Strong convergence of one resolvent implies strong convergence of every bounded
continuous function of the spectra, along the same filter. -/
theorem boundedContinuousLimits
    (h : ∀ v, Tendsto (fun i => (A i).bounded (inverseShift id) v) l
      (𝓝 (B.bounded (inverseShift id) v)))
    {f : ℝ → ℂ} (hf : Continuous f) (hb : IsBoundedBorel f) (v : H.E) :
    Tendsto (fun i => (A i).bounded f v) l (𝓝 (B.bounded f v)) := by
  obtain ⟨c, hc, hbound⟩ := bbBound hb
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hB, hA⟩ := cutoffTailEventually h v
    (show 0 < ε / (3 * (c + 1)) by positivity)
  have hcut := Metric.tendsto_nhds.mp (compactCalculusLimits h (cutTest n hf) v) (ε / 3) (by positivity)
  filter_upwards [hcut, hA] with i hi hAi
  have hs {t : ℝ} (ht : t < ε / (3 * (c + 1))) : c * t < ε / 3 := by
    calc
      c * t ≤ c * (ε / (3 * (c + 1))) := mul_le_mul_of_nonneg_left ht.le hc
      _ < ε / 3 := by
        rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
        linarith
  calc
    dist ((A i).bounded f v) (B.bounded f v) ≤
        dist ((A i).bounded f v) ((A i).bounded (onReal (cutTest n hf)) v) +
        dist ((A i).bounded (onReal (cutTest n hf)) v) (B.bounded (onReal (cutTest n hf)) v) +
        dist (B.bounded f v) (B.bounded (onReal (cutTest n hf)) v) := by
      rw [dist_comm (B.bounded f v)]
      exact (dist_triangle _ _ _).trans (add_le_add_left (dist_triangle _ _ _) _)
    _ < ε := by
      have h₁ := (cutoffEstimate (A i) hf hc hbound n v).trans_lt (hs hAi)
      have h₂ := (cutoffEstimate B hf hc hbound n v).trans_lt (hs hB)
      linarith


private theorem finiteRestrictedTests {σ : Type*} {f : σ → ℝ → ℂ} (hf : ∀ s, Continuous (f s))
    {c : ℝ} (hb : ∀ s x, ‖f s x‖ ≤ c)
    {a b : ℝ} (he : EquicontinuousOn f (Set.Icc a b)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ J : Set σ, J.Finite ∧ ∀ s, ∃ t ∈ J, ∀ x ∈ Set.Icc a b, dist (f s x) (f t x) < δ := by
  let I := Set.Icc a b
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let g (s : σ) : BoundedContinuousFunction I ℂ :=
    BoundedContinuousFunction.mkOfCompact ⟨fun x : I => f s x, (hf s).comp continuous_subtype_val⟩
  have hg : Equicontinuous (fun s => fun x : I => g s x) := (equicontinuous_restrict_iff f).mpr he
  have hcompact := BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : ℂ) c)
    (isCompact_closedBall _ _) (Set.range g) (by
      rintro _ x ⟨s, rfl⟩
      simpa only [Metric.mem_closedBall, dist_zero_right, g,
        BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk] using hb s x) (by
      intro x u hu
      filter_upwards [hg x u hu] with y hy z
      obtain ⟨s, hs⟩ := z.property
      rw [← hs]
      exact hy s)
  have ht := hcompact.totallyBounded.subset subset_closure
  obtain ⟨N, hN, hNfinite, hcover⟩ := Metric.finite_approx_of_totallyBounded ht δ hδ
  let : Finite N := hNfinite
  choose j hj using fun x : N => hN x.property
  refine ⟨Set.range j, Set.finite_range j, fun s => ?_⟩
  obtain ⟨q, hq, hs⟩ := Set.mem_iUnion₂.mp (hcover (Set.mem_range_self s))
  have hdist : dist (g s) (g (j ⟨q, hq⟩)) < δ := by
    rw [hj ⟨q, hq⟩]
    exact hs
  refine ⟨j ⟨q, hq⟩, Set.mem_range_self _, fun x hx => ?_⟩
  exact (BoundedContinuousFunction.dist_coe_le_dist ⟨x, hx⟩).trans_lt hdist

private theorem cutTestEstimate {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (n : ℕ)
    {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ x ∈ Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1), dist (f x) (g x) ≤ d) :
    dist (cutTest n hf) (cutTest n hg) ≤ d := by
  apply (ContinuousMap.dist_le hd).mpr
  intro x
  induction x using OnePoint.rec with
  | infty => simpa only [cutTest, OnePoint.continuousMapMk, ContinuousMap.coe_mk, OnePoint.elim_infty,
      dist_self] using hd
  | coe x =>
    change dist (cutoff n x * f x) (cutoff n x * g x) ≤ d
    rw [dist_eq_norm, ← mul_sub, norm_mul, ← dist_eq_norm]
    by_cases hx : x ∈ Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)
    · calc
        ‖cutoff n x‖ * dist (f x) (g x) ≤ 1 * dist (f x) (g x) :=
          mul_le_mul_of_nonneg_right (cutoffBound n x) dist_nonneg
        _ ≤ d := by rw [one_mul]; exact h x hx
    · have habs : (n : ℝ) + 1 ≤ |x| := by
        by_contra! hh
        exact hx ⟨(abs_lt.mp hh).1.le, (abs_lt.mp hh).2.le⟩
      simpa [cutoff_eq_zero habs] using hd

private theorem mul_div_succ_lt {c ε : ℝ} (hc : 0 ≤ c) (hε : 0 < ε) :
    c * (ε / (c + 1)) < ε := by
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
  linarith

private theorem uniformBoundedContinuousFixed
    (h : ∀ v, Tendsto (fun i => (A i).bounded (inverseShift id) v) l
      (𝓝 (B.bounded (inverseShift id) v)))
    {σ : Type*} {f : σ → ℝ → ℂ} (hf : ∀ s, Continuous (f s))
    {c : ℝ} (hc : 0 ≤ c) (hb : ∀ s x, ‖f s x‖ ≤ c)
    (he : ∀ a b, EquicontinuousOn f (Set.Icc a b)) (v : H.E) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ s, dist ((A i).bounded (f s) v) (B.bounded (f s) v) < ε := by
  let e := ε / 5
  have he' : 0 < e := by dsimp [e]; positivity
  let δ := e / (‖v‖ + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨n, hB, hA⟩ := cutoffTailEventually h v (show 0 < e / (c + 1) by positivity)
  obtain ⟨J, hJ, happrox⟩ := finiteRestrictedTests hf hb (he (-((n : ℝ) + 1)) ((n : ℝ) + 1)) hδ
  have hJconv := (eventually_all_finite hJ).mpr (fun s _ =>
    Metric.tendsto_nhds.mp (compactCalculusLimits h (cutTest n (hf s)) v) e he')
  filter_upwards [hA, hJconv] with i hAi hJi s
  obtain ⟨t, ht, hst⟩ := happrox s
  have hcutdist := cutTestEstimate (hf s) (hf t) n hδ.le (fun x hx => (hst x hx).le)
  let x (S : Spectrum H) (p : σ) := S.bounded (onReal (cutTest n (hf p))) v
  have happ (S : Spectrum H) : dist (x S s) (x S t) < e := by
    calc
      dist (x S s) (x S t) ≤ dist (cutTest n (hf s)) (cutTest n (hf t)) * ‖v‖ :=
        onRealEstimate S _ _ v
      _ ≤ δ * ‖v‖ := mul_le_mul_of_nonneg_right hcutdist (norm_nonneg _)
      _ < e := by simpa only [δ, mul_comm] using mul_div_succ_lt (norm_nonneg v) he'
  have htail (S : Spectrum H) (hs : ‖S.bounded (1 - cutoff n) v‖ < e / (c + 1)) :
      dist (S.bounded (f s) v) (x S s) < e :=
    (cutoffEstimate S (hf s) hc (hb s) n v).trans_lt
      ((mul_le_mul_of_nonneg_left hs.le hc).trans_lt (mul_div_succ_lt hc he'))
  have hmain := dist_triangle4_right (x (A i) s) (x B s) (x (A i) t) (x B t)
  have hall := dist_triangle4_right ((A i).bounded (f s) v) (B.bounded (f s) v) (x (A i) s) (x B s)
  have hs' : dist (x (A i) t) (x B t) < e := hJi t ht
  linarith [htail (A i) hAi, htail B hB, happ (A i), happ B, show 5 * e = ε by ring]


private theorem boundedInputEstimate (S : Spectrum H) {f : ℝ → ℂ} (hf : Continuous f)
    {c : ℝ} (hc : 0 ≤ c) (hb : ∀ x, ‖f x‖ ≤ c) (v w : H.E) :
    dist (S.bounded f v) (S.bounded f w) ≤ c * dist v w := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact ((S.bounded f).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (boundedNorm S ⟨hf.measurable, c, hb⟩ hc hb) (norm_nonneg _))

/-- Strong convergence is uniform over an equibounded family equicontinuous on compact
intervals and over any compact set of input vectors. -/
theorem boundedContinuousUniform
    (h : ∀ v, Tendsto (fun i => (A i).bounded (inverseShift id) v) l
      (𝓝 (B.bounded (inverseShift id) v)))
    {σ : Type*} {f : σ → ℝ → ℂ} (hf : ∀ s, Continuous (f s))
    {c : ℝ} (hc : 0 ≤ c) (hb : ∀ s x, ‖f s x‖ ≤ c)
    (he : ∀ a b, EquicontinuousOn f (Set.Icc a b))
    {K : Set H.E} (hK : IsCompact K) :
    TendstoUniformlyOn (fun i (p : σ × H.E) => (A i).bounded (f p.1) p.2)
      (fun p => B.bounded (f p.1) p.2) l (Set.univ ×ˢ K) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let e := ε / 3
  have he' : 0 < e := by dsimp [e]; positivity
  obtain ⟨J, _, hJ, hcover⟩ :=
    Metric.finite_approx_of_totallyBounded hK.totallyBounded (e / (c + 1)) (by positivity)
  have hJconv := (eventually_all_finite hJ).mpr fun v _ =>
    uniformBoundedContinuousFixed h hf hc hb he v he'
  filter_upwards [hJconv] with i hi p hp
  obtain ⟨w, hw, hdist⟩ := Set.mem_iUnion₂.mp (hcover hp.2)
  have happ (S : Spectrum H) : dist (S.bounded (f p.1) p.2) (S.bounded (f p.1) w) < e :=
    (boundedInputEstimate S (hf p.1) hc (hb p.1) p.2 w).trans_lt
      ((mul_le_mul_of_nonneg_left (Metric.mem_ball.mp hdist).le hc).trans_lt (mul_div_succ_lt hc he'))
  have ht := dist_triangle4_right ((A i).bounded (f p.1) p.2) (B.bounded (f p.1) p.2)
    ((A i).bounded (f p.1) w) (B.bounded (f p.1) w)
  rw [dist_comm]
  linarith [happ (A i), happ B, hi w hw p.1, show 3 * e = ε by ring]


private theorem compactParameterEquicontinuous {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {f : T → ℝ → ℂ} (hf : Continuous (Function.uncurry f)) : Equicontinuous f := by
  let g (x : ℝ) : C(T, ℂ) :=
    ⟨fun t => f t x, hf.comp (continuous_id.prodMk continuous_const)⟩
  have hg : Continuous g := ContinuousMap.continuous_of_continuous_uncurry g (hf.comp continuous_swap)
  intro x
  apply Metric.equicontinuousAt_iff_right.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp (hg.continuousAt (x := x)) ε hε] with y hy t
  rw [dist_comm]
  exact ((ContinuousMap.dist_le dist_nonneg).mp (le_refl (dist (g y) (g x))) t).trans_lt hy

/-- For a jointly continuous equibounded family, convergence is uniform on a compact
parameter set and a compact set of input vectors. -/
theorem boundedContinuousUniformOn
    (h : ∀ v, Tendsto (fun i => (A i).bounded (inverseShift id) v) l
      (𝓝 (B.bounded (inverseShift id) v)))
    {T : Type*} [TopologicalSpace T] {K : Set T} (hK : IsCompact K)
    {f : T → ℝ → ℂ} (hf : Continuous (Function.uncurry f))
    {c : ℝ} (hc : 0 ≤ c) (hb : ∀ t ∈ K, ∀ x, ‖f t x‖ ≤ c)
    {V : Set H.E} (hV : IsCompact V) :
    TendstoUniformlyOn (fun i (p : T × H.E) => (A i).bounded (f p.1) p.2)
      (fun p => B.bounded (f p.1) p.2) l (K ×ˢ V) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let g (t : K) := f t
  have hg : Continuous (Function.uncurry g) :=
    hf.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hu := boundedContinuousUniform h (fun t => hg.uncurry_left t) hc
    (fun t => hb t t.property) (fun a b => (compactParameterEquicontinuous hg).equicontinuousOn _) hV
  rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
  intro ε hε
  filter_upwards [hu ε hε] with i hi p hp
  exact hi (⟨p.1, hp.1⟩, p.2) ⟨Set.mem_univ _, hp.2⟩

theorem continuousBoundedOrbit (S : Spectrum H) (v : H.E)
    {T : Type*} [TopologicalSpace T] {f : T → ℝ → ℂ} (hf : Continuous (Function.uncurry f))
    {c : ℝ} (hc : 0 ≤ c) (hb : ∀ t x, ‖f t x‖ ≤ c) :
    Continuous fun t => S.bounded (f t) v := by
  apply continuous_iff_continuousAt.mpr
  intro t
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let e := ε / 3
  have he : 0 < e := by dsimp [e]; positivity
  have ht : Tendsto (fun n => ‖S.bounded (1 - cutoff n) v‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using (cutoffTailTendsto S v).norm
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds (show 0 < e / (c + 1) by positivity))).exists
  let I := Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let g (s : T) : C(I, ℂ) :=
    ⟨fun x : I => f s x, (hf.uncurry_left s).comp continuous_subtype_val⟩
  have hg : Continuous g := ContinuousMap.continuous_of_continuous_uncurry g
    (hf.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  let δ := e / (‖v‖ + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [Metric.tendsto_nhds.mp (hg.continuousAt (x := t)) δ hδ] with s hs
  let x (r : T) := S.bounded (onReal (cutTest n (hf.uncurry_left r))) v
  have hed (y : ℝ) (hy : y ∈ I) : dist (f s y) (f t y) ≤ δ :=
    ((ContinuousMap.dist_le hδ.le).mp hs.le ⟨y, hy⟩)
  have hcut : dist (x s) (x t) < e := by
    calc
      dist (x s) (x t) ≤
          dist (cutTest n (hf.uncurry_left s)) (cutTest n (hf.uncurry_left t)) * ‖v‖ :=
        onRealEstimate S _ _ v
      _ ≤ δ * ‖v‖ := mul_le_mul_of_nonneg_right
        (cutTestEstimate (hf.uncurry_left s) (hf.uncurry_left t) n hδ.le hed) (norm_nonneg _)
      _ < e := by simpa only [δ, mul_comm] using mul_div_succ_lt (norm_nonneg v) he
  have htail (r : T) : dist (S.bounded (f r) v) (x r) < e :=
    (cutoffEstimate S (hf.uncurry_left r) hc (hb r) n v).trans_lt
      ((mul_le_mul_of_nonneg_left hn.le hc).trans_lt (mul_div_succ_lt hc he))
  have hmain := dist_triangle4_right (S.bounded (f s) v) (S.bounded (f t) v) (x s) (x t)
  linarith [htail s, htail t, show 3 * e = ε by ring]

/-- Strong convergence along a convergent parameter in a compact set and a convergent
vector, with the same uniform bound on the functions. -/
theorem boundedContinuousMoving
    (h : ∀ v, Tendsto (fun i => (A i).bounded (inverseShift id) v) l
      (𝓝 (B.bounded (inverseShift id) v)))
    {T : Type*} [TopologicalSpace T] {K : Set T} (hK : IsCompact K)
    {f : T → ℝ → ℂ} (hf : Continuous (Function.uncurry f))
    {c : ℝ} (hc : 0 ≤ c) (hb : ∀ t ∈ K, ∀ x, ‖f t x‖ ≤ c)
    {p : ι → K} {t : K} (hp : Tendsto p l (𝓝 t))
    {u : ι → H.E} {v : H.E} (hu : Tendsto u l (𝓝 v)) :
    Tendsto (fun i => (A i).bounded (f (p i)) (u i)) l (𝓝 (B.bounded (f t) v)) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let g (t : K) := f t
  have hg : Continuous (Function.uncurry g) :=
    hf.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let e := ε / 3
  have he : 0 < e := by dsimp [e]; positivity
  have h₁ := uniformBoundedContinuousFixed h (fun q => hg.uncurry_left q) hc
    (fun q => hb q q.property) (fun a b => (compactParameterEquicontinuous hg).equicontinuousOn _) v he
  have h₂ := Metric.tendsto_nhds.mp
    (((continuousBoundedOrbit B v hg hc (fun q => hb q q.property)).tendsto t).comp hp) e he
  have h₃ := Metric.tendsto_nhds.mp hu (e / (c + 1)) (by positivity)
  filter_upwards [h₁, h₂, h₃] with i hi hBi hvi
  have hin : dist ((A i).bounded (f (p i)) (u i)) ((A i).bounded (f (p i)) v) < e :=
    (boundedInputEstimate (A i) (hf.uncurry_left (p i : T)) hc
      (hb _ (p i).property) (u i) v).trans_lt
      ((mul_le_mul_of_nonneg_left hvi.le hc).trans_lt (mul_div_succ_lt hc he))
  have hmain := dist_triangle4 ((A i).bounded (f (p i)) (u i)) ((A i).bounded (f (p i)) v)
    (B.bounded (f (p i)) v) (B.bounded (f t) v)
  have hBi' : dist (B.bounded (f (p i)) v) (B.bounded (f t) v) < e := hBi
  have hi' : dist ((A i).bounded (f (p i)) v) (B.bounded (f (p i)) v) < e := hi (p i)
  linarith [show 3 * e = ε by ring]


/-- The bounded calculus for continuous functions on the one-point compactification. -/
def compactCalculusMap (S : Spectrum H) : C(OnePoint ℝ, ℂ) →⋆ₐ[ℂ] Op H where
  toFun g := S.bounded (onReal g)
  map_one' := by ext v; exact boundedOne S v
  map_zero' := by
    ext v
    change S.bounded (0 : ℝ → ℂ) v = 0
    simpa only [zero_smul] using boundedSmul S 0 bbOne v
  map_mul' f g := by
    ext v
    exact (boundedMul S (onRealBB f) (onRealBB g) v).symm
  map_add' f g := by
    ext v
    exact boundedAdd S (onRealBB f) (onRealBB g) v
  commutes' c := by
    have he : onReal (algebraMap ℂ C(OnePoint ℝ, ℂ) c) = c • (1 : ℝ → ℂ) := by
      ext x
      simp [onReal, Algebra.algebraMap_eq_smul_one]
    ext v
    change S.bounded (onReal (algebraMap ℂ C(OnePoint ℝ, ℂ) c)) v = c • v
    rw [he, boundedSmul S c bbOne, boundedOne]
  map_star' f := (boundedAdj S (onRealBB f)).symm

theorem compactCalculusMap_apply (S : Spectrum H) (f : C(OnePoint ℝ, ℂ)) :
    compactCalculusMap S f = S.bounded (f ∘ OnePoint.some) := rfl

theorem compactCalculusMap_lipschitz (S : Spectrum H) : LipschitzWith 1 (compactCalculusMap S) := by
  apply LipschitzWith.of_dist_le_mul
  intro f g
  rw [NNReal.coe_one, one_mul, dist_eq_norm, ← map_sub, dist_eq_norm]
  exact boundedNorm S (onRealBB (f - g)) (norm_nonneg _) (fun x =>
    ContinuousMap.norm_coe_le_norm (f - g) (OnePoint.some x))


end QG.Spectral
