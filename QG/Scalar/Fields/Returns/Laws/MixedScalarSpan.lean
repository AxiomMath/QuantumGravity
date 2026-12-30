import QG.Geometry.Hamiltonian.CubicVariation
import QG.Geometry.Constraints.LabelRotation
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.TemperedDistribution
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.MeasureTheory.Measure.Prod

/-! Separating scalar momenta by actual transverse-traceless configuration tests. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace Topology ContDiff SchwartzMap Polynomial FourierTransform
open FourierTransform

namespace QG.Scalar.Fields
open ScalarModel QG.Geometry

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1600000

private def testSimilarity (t : ℝ) (ht : 0 < t) (b : Space3) : SpatialSimilarity :=
  ⟨LinearIsometryEquiv.refl ℝ Space3, t, ht, b⟩

private def dilatedTT (q : TT) (b : Space3) (t : ℝ) (ht : 0 < t) : TT :=
  ((testSimilarity t ht b).act ((q,0),0)).1.1

private theorem dilatedTT_apply (q : TT) (b : Space3) (t : ℝ) (ht : 0 < t)
    (i j : Axis) (x : Space3) :
    (dilatedTT q b t ht).val i j x = q.val i j (t⁻¹ • x + b) := by
  let T := testSimilarity t ht b
  have hc : T.R = 1 := by
    ext a d
    simp [T, testSimilarity, SpatialSimilarity.R, axis, Matrix.one_apply]
  have h := congrArg (fun u : Fields => u.q i j x) (T.fields_act (((q,0),0) : Label))
  change (dilatedTT q b t ht).val i j x = _ at h
  rw [h]
  simp only [SpatialSimilarity.data, SpatialSimilarity.mat, hc, Matrix.one_mul,
    Matrix.transpose_one, Matrix.mul_one, Matrix.of_apply, fields]
  rfl

private theorem scalarDiv_eq_hess (q : TT) (f : Test) :
    scalarDivergence q f = ∑ i, ∑ j, multiplyTest (q.val i j) (testD i (testD j f)) := by
  ext x
  have hprod (i j : Axis) :
      partialD (fun y => q.val i j y * partialD f j y) i x =
        partialD (q.val i j) i x * partialD f j x +
          q.val i j x * partialD (testD j f) i x := by
    change fderiv ℝ ((q.val i j : Space3 → ℝ) * (testD j f : Space3 → ℝ)) x (axis i) = _
    rw [((q.val i j).differentiable x).hasFDerivAt.mul ((testD j f).differentiable x).hasFDerivAt |>.fderiv]
    simp [partialD, testD_apply, mul_comm, add_comm]
  rw [scalarDivergence_apply]
  have he (i : Axis) :
      partialD (fun y => ∑ j, q.val i j y * partialD f j y) i x =
        ∑ j, partialD (fun y => q.val i j y * partialD f j y) i x := by
    change fderiv ℝ (∑ j, (q.val i j : Space3 → ℝ) * (testD j f : Space3 → ℝ)) x (axis i) = _
    rw [fderiv_sum (fun j _ =>
      ((q.val i j).differentiable x).mul ((testD j f).differentiable x)), sum_apply]
    rfl
  simp only [he, hprod, Finset.sum_add_distrib, sum_apply, multiplyTest_apply, testD_apply]
  rw [Finset.sum_comm (f := fun i j => partialD (q.val i j) i x * partialD f j x)]
  simp_rw [← Finset.sum_mul, (tt_spec q).2.2, zero_mul, Finset.sum_const_zero, zero_add]

private theorem tensorTest_nonzero (m : Modes) :
    ∃ (q : TT) (b : Space3) (i j : Axis), q.val i j b ≠ 0 := by
  by_contra! h
  have hq : m.tensor 0 = 0 := by
    apply Subtype.ext
    funext i j
    ext b
    exact h (m.tensor 0) b i j
  exact (m.independentG.ne_zero 0) hq

private def constantHess (D : Mat3) (f : Test) : Test :=
  ∑ i, ∑ j, D i j • testD i (testD j f)

private theorem scalarL2_pair_rep (g : QG.Approximation.RealL2) (f : Test) :
    ⟪g, scalarL2 f⟫_ℝ = ∫ x, g x * f x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(f.memLp 2 volume).coeFn_toLp] with x hx
  change ⟪g x, (f.memLp 2 volume).toLp f x⟫_ℝ = _
  rw [hx, real_inner_comm]
  rfl

/-- Real scalar vectors annihilating all cubic scalar momentum forces
annihilate the constant Hessian contraction of one nonzero symmetric matrix. -/
theorem scalarCubic_orthogonal_constantHess (c : Constants) (m : Modes) (g : QG.Approximation.RealL2)
    (hg : ∀ (q : TT) (f : Test), ⟪g, scalarL2 (cubicPi c ((q,f),0))⟫_ℝ = 0) :
    ∃ D : Mat3, D ≠ 0 ∧ (∀ i j, D i j = D j i) ∧
      ∀ f : Test, ⟪g, scalarL2 (constantHess D f)⟫_ℝ = 0 := by
  obtain ⟨q,b,i,j,hij⟩ := tensorTest_nonzero m
  let D : Mat3 := fun i j => q.val i j b
  refine ⟨D, fun h => hij (congrFun (congrFun h i) j), ?_, fun f => ?_⟩
  · intro i j
    exact congrFun (congrArg DFunLike.coe ((tt_spec q).1 i j)) b
  let t (n : ℕ) : ℝ := n + 1
  have ht (n : ℕ) : 0 < t n := by dsimp [t]; positivity
  let F (n : ℕ) := scalarDivergence (dilatedTT q b (t n) (ht n)) f
  have hFn (n : ℕ) : ∫ x, g x * F n x = 0 := by
    rw [← scalarL2_pair_rep]
    have h := hg (dilatedTT q b (t n) (ht n)) f
    change ⟪g, scalarL2 (-c.kappa • F n)⟫_ℝ = 0 at h
    rw [map_smul, real_inner_smul_right, mul_eq_zero] at h
    exact h.resolve_left (neg_ne_zero.mpr (kappa_pos c).ne')
  let M (i j : Axis) := SchwartzMap.seminorm ℝ 0 0 (q.val i j)
  have hM (i j : Axis) (x : Space3) : ‖q.val i j x‖ ≤ M i j :=
    SchwartzMap.norm_le_seminorm ℝ _ _
  let H (i j : Axis) := testD i (testD j f)
  let bound (x : Space3) : ℝ := ∑ i, ∑ j, M i j * ‖g x * H i j x‖
  have hbound : Integrable bound := by
    refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
    exact (((Lp.memLp g).integrable_mul ((H i j).memLp 2 volume)).norm.const_mul (M i j))
  have hFnval (n : ℕ) (x : Space3) :
      F n x = ∑ i, ∑ j, q.val i j ((t n)⁻¹ • x + b) * H i j x := by
    simp only [F, scalarDiv_eq_hess, sum_apply, multiplyTest_apply, dilatedTT_apply, H]
  have hlim : Tendsto (fun n => ∫ x, g x * F n x) atTop
      (𝓝 (∫ x, g x * constantHess D f x)) := by
    refine tendsto_integral_of_dominated_convergence bound
      (fun n => (Lp.memLp g).aestronglyMeasurable.mul (F n).continuous.aestronglyMeasurable)
      hbound (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · rw [hFnval, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [show g x * (q.val i j ((t n)⁻¹ • x + b) * H i j x) =
          q.val i j ((t n)⁻¹ • x + b) * (g x * H i j x) by ring, norm_mul]
      exact mul_le_mul_of_nonneg_right (hM i j _) (norm_nonneg _)
    · have htinf : Tendsto t atTop atTop := by
        simpa only [Function.comp_def, t, Nat.cast_add, Nat.cast_one] using
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1) :
            Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ)) atTop atTop)
      have hx : Tendsto (fun n => (t n)⁻¹ • x + b) atTop (𝓝 b) := by
        simpa only [Function.comp_def, zero_smul, zero_add] using
          ((tendsto_inv_atTop_zero.comp htinf).smul_const x).add_const b
      simp only [hFnval, constantHess, sum_apply, smul_apply, smul_eq_mul]
      refine tendsto_const_nhds.mul (tendsto_finsetSum _ fun i _ =>
        tendsto_finsetSum _ fun j _ => ?_)
      exact ((q.val i j).continuous.continuousAt.tendsto.comp hx).mul_const (H i j x)
  rw [scalarL2_pair_rep]
  exact tendsto_nhds_unique hlim (by simpa only [hFn] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))

private def hessBilinear (D : Mat3) (x y : Space3) : ℝ :=
  ∑ i, ∑ j, D i j * x i * y j

private theorem hessBilinear_axis (D : Mat3) (i j : Axis) :
    hessBilinear D (axis i) (axis j) = D i j := by
  simp [hessBilinear, axis, Finset.sum_ite_eq, eq_comm, mul_ite]

private theorem hessSymbol_nonzero_direction {D : Mat3} (hn : D ≠ 0)
    (hs : ∀ i j, D i j = D j i) : ∃ t : Space3, hessBilinear D t t ≠ 0 := by
  by_contra! h
  apply hn
  funext i j
  have hi := h (axis i)
  have hj := h (axis j)
  have hij : hessBilinear D (axis i + axis j) (axis i + axis j) =
      D i i + D i j + D j i + D j j := by
    simp only [hessBilinear, PiLp.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
    change hessBilinear D (axis i) (axis i) + hessBilinear D (axis j) (axis i) +
      (hessBilinear D (axis i) (axis j) + hessBilinear D (axis j) (axis j)) = _
    simp only [hessBilinear_axis]
    ring
  rw [hessBilinear_axis] at hi hj
  have hz := (h (axis i + axis j))
  rw [hij, hs j i] at hz
  change D i j = 0
  linarith

private theorem hessSymbol_ae_ne_zero {D : Mat3} (hn : D ≠ 0)
    (hs : ∀ i j, D i j = D j i) : ∀ᵐ x : Space3 ∂volume, hessBilinear D x x ≠ 0 := by
  obtain ⟨v, hv⟩ := hessSymbol_nonzero_direction hn hs
  let P (x : Space3) : ℝ[X] := Polynomial.C (hessBilinear D v v) * Polynomial.X ^ 2 +
    Polynomial.C (hessBilinear D v x + hessBilinear D x v) * Polynomial.X +
    Polynomial.C (hessBilinear D x x)
  have hP (x : Space3) : P x ≠ 0 := by
    intro h
    have hc := congrArg (fun p : ℝ[X] => p.coeff 2) h
    have he : (P x).coeff 2 = hessBilinear D v v := by
      simp [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [he, Polynomial.coeff_zero] at hc
    exact hv hc
  have hEval (x : Space3) (t : ℝ) : (P x).eval t = hessBilinear D (x + t • v) (x + t • v) := by
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, hessBilinear, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, Fin.sum_univ_three]
    ring
  let μ : Measure Space3 := volume
  let ν : Measure ℝ := volume
  have hm : MeasurableSet {p : Space3 × ℝ |
      hessBilinear D (p.1 + p.2 • v) (p.1 + p.2 • v) ≠ 0} := by
    have h : Continuous (fun p : Space3 × ℝ =>
        hessBilinear D (p.1 + p.2 • v) (p.1 + p.2 • v)) := by
      unfold hessBilinear
      fun_prop
    exact (isOpen_ne_fun h continuous_const).measurableSet
  have ha : ∀ᵐ p ∂μ.prod ν, hessBilinear D (p.1 + p.2 • v) (p.1 + p.2 • v) ≠ 0 :=
    (Measure.ae_prod_iff_ae_ae hm).2 (Eventually.of_forall fun x => by
      have hz : {t : ℝ | hessBilinear D (x + t • v) (x + t • v) = 0}.Finite := by
        refine (P x).roots.toFinset.finite_toSet.subset fun t ht => ?_
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (hP x), Polynomial.IsRoot, hEval]
        exact ht
      exact ae_iff.mpr (by simpa only [Prod.fst, Prod.snd, not_not] using hz.measure_zero ν))
  have hr : ∀ᵐ p ∂ν.prod μ, hessBilinear D (p.2 + p.1 • v) (p.2 + p.1 • v) ≠ 0 :=
    (Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae ha
  obtain ⟨t, ht⟩ := (Measure.ae_ae_of_ae_prod hr).exists
  have he := (measurePreserving_add_right μ (-(t • v))).quasiMeasurePreserving.ae ht
  simpa only [Function.comp_def, Prod.fst, Prod.snd, neg_add_cancel_right] using he

private abbrev CTest := 𝓢(Space3, ℂ)

private def complexHess (D : Mat3) (f : CTest) : CTest :=
  ∑ i, ∑ j, D i j • LineDeriv.lineDerivOp (axis i) (LineDeriv.lineDerivOp (axis j) f)

private def hessFrequency (D : Mat3) (k : Space3) : ℝ :=
  -(2 * Real.pi)^2 * hessBilinear D k k

private theorem complexHess_fourier (D : Mat3) (f : CTest) (k : Space3) :
    𝓕 (complexHess D f) k = (hessFrequency D k : ℂ) * 𝓕 f k := by
  have hd (i : Axis) (u : CTest) :
      𝓕 (LineDeriv.lineDerivOp (axis i) u) k =
        ((2 * Real.pi : ℝ) : ℂ) * Complex.I * (k i : ℂ) * 𝓕 u k := by
    rw [SchwartzMap.fourier_lineDerivOp_eq]
    have hg : (fun x : Space3 => ⟪x,axis i⟫_ℝ).HasTemperateGrowth :=
      ((innerSL ℝ).flip (axis i)).hasTemperateGrowth
    rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply hg,
      real_inner_comm, axis, EuclideanSpace.inner_single_left]
    simp [Complex.real_smul, mul_assoc, mul_comm]
  unfold complexHess
  change FourierTransform.fourierCLM ℝ CTest
    (∑ i, ∑ j, D i j • LineDeriv.lineDerivOp (axis i) (LineDeriv.lineDerivOp (axis j) f)) k = _
  simp only [map_sum, map_smul]
  simp only [sum_apply, smul_apply, FourierTransform.fourierCLM_apply, hd, Complex.real_smul]
  unfold hessFrequency hessBilinear
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  linear_combination ((D i j : ℂ) * (2 * Real.pi : ℂ)^2 * (k i : ℂ) * (k j : ℂ) * 𝓕 f k) * Complex.I_sq

private def testRealPart : CTest →L[ℝ] Test := SchwartzMap.postcompCLM Complex.reCLM

private theorem testRealPart_deriv (v : Space3) (f : CTest) :
    testRealPart (LineDeriv.lineDerivOp v f) = LineDeriv.lineDerivOp v (testRealPart f) := by
  ext x
  simp only [testRealPart, SchwartzMap.postcompCLM_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  change Complex.reCLM (fderiv ℝ (⇑f) x v) = fderiv ℝ (Complex.reCLM ∘ f) x v
  rw [fderiv_comp x Complex.reCLM.differentiableAt (f.differentiable x), ContinuousLinearMap.fderiv]
  rfl

private theorem testRealPart_hess (D : Mat3) (u : CTest) :
    testRealPart (complexHess D u) = constantHess D (testRealPart u) := by
  simp only [complexHess, constantHess, map_sum, map_smul, testRealPart_deriv]
  rfl

private def ballBump (n : ℕ) : ContDiffBump (0 : Space3) where
  rIn := n + 1
  rOut := n + 2
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

/-- For every nonzero symmetric constant coefficient, its Hessian
contraction on real Schwartz functions has dense range in scalar Lebesgue L². -/
theorem constantHess_dense (D : Mat3) (hD : D ≠ 0) (hS : ∀ i j, D i j = D j i) :
    DenseRange (fun f : Test => scalarL2 (constantHess D f)) := by
  let J : CTest → Lp ℂ 2 (volume : Measure Space3) := fun u => u.toLp 2 volume
  have hcompare (u : CTest) : ‖scalarL2 (testRealPart u)‖ ≤ ‖J u‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [((testRealPart u).memLp 2 volume).coeFn_toLp,
      (u.memLp 2 volume).coeFn_toLp] with x hu hv
    change ‖((testRealPart u).memLp 2 volume).toLp (testRealPart u) x‖ ≤ ‖(u.memLp 2 volume).toLp u x‖
    rw [hu, hv]
    exact Complex.abs_re_le_norm (u x)
  have hdense : DenseRange scalarL2 := SchwartzMap.denseRange_toLpCLM (by norm_num)
  intro g
  refine DenseRange.induction_on hdense g
    (isClosed_closure (s := range (fun f : Test => scalarL2 (constantHess D f)))) fun f => ?_
  let u := SchwartzMap.postcompCLM Complex.ofRealCLM f
  let δ (n : ℕ) : ℝ := (n + 1)⁻¹
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  let a (k : Space3) := hessFrequency D k
  let inv (n : ℕ) (k : Space3) := a k / (a k ^ 2 + δ n)
  have ha : ContDiff ℝ ∞ a := by
    unfold a hessFrequency hessBilinear
    fun_prop
  let V (n : ℕ) (k : Space3) : ℂ := ((ballBump n k * inv n k : ℝ) : ℂ) * (𝓕 u : CTest) k
  have hVs (n : ℕ) : ContDiff ℝ ∞ (V n) := by
    apply ContDiff.mul _ ((𝓕 u : CTest).smooth _)
    apply Complex.ofRealCLM.contDiff.comp
    exact (ballBump n).contDiff.mul (ha.div ((ha.pow 2).add contDiff_const)
      (fun k => (add_pos_of_nonneg_of_pos (sq_nonneg _) (hδ n)).ne'))
  have hVc (n : ℕ) : HasCompactSupport (V n) := by
    have hb : HasCompactSupport (fun k : Space3 => (ballBump n k : ℂ)) :=
      (ballBump n).hasCompactSupport.comp_left Complex.ofReal_zero
    have he : V n = (fun k => (ballBump n k : ℂ)) *
        (fun k => (inv n k : ℂ) * (𝓕 u : CTest) k) := by
      funext k
      simp only [V, Pi.mul_apply, Complex.ofReal_mul, mul_assoc]
    rw [he]
    exact hb.mul_right
  let w (n : ℕ) : CTest := 𝓕⁻ ((hVc n).toSchwartzMap (hVs n))
  let r (n : ℕ) (k : Space3) := ballBump n k * (a k ^ 2 / (a k ^ 2 + δ n))
  have hr (n : ℕ) (k : Space3) : r n k ∈ Icc (0 : ℝ) 1 := by
    have hn : 0 ≤ a k ^ 2 / (a k ^ 2 + δ n) := by
      positivity
    have hle : a k ^ 2 / (a k ^ 2 + δ n) ≤ 1 := by
      rw [div_le_one (add_pos_of_nonneg_of_pos (sq_nonneg _) (hδ n))]
      exact le_add_of_nonneg_right (hδ n).le
    exact ⟨mul_nonneg (ContDiffBump.nonneg _) hn,
      (mul_le_of_le_one_left hn (ContDiffBump.le_one _)).trans hle⟩
  have hFourier (n : ℕ) (k : Space3) :
      𝓕 (complexHess D (w n)) k = (r n k : ℂ) * (𝓕 u : CTest) k := by
    rw [complexHess_fourier]
    rw [show 𝓕 (w n) = (hVc n).toSchwartzMap (hVs n) from fourier_fourierInv_eq _]
    change (a k : ℂ) * V n k = _
    simp only [V, r, inv, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow]
    ring
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    apply tendsto_inv_atTop_zero.comp
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1) :
        Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ)) atTop atTop)
  have hrlim : ∀ᵐ k : Space3 ∂volume, Tendsto (fun n => r n k) atTop (𝓝 1) := by
    filter_upwards [hessSymbol_ae_ne_zero hD hS] with k hk
    have hka : a k ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (by positivity))) hk
    have hχ : ∀ᶠ n : ℕ in atTop, ballBump n k = 1 := by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖k‖] with n hn
      exact (ballBump n).one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hn.trans (by dsimp [ballBump]; linarith))
    refine (show Tendsto (fun n => a k ^ 2 / (a k ^ 2 + δ n)) atTop (𝓝 1) from ?_).congr' ?_
    · have h := (tendsto_const_nhds (x := a k ^ 2)).div
        (tendsto_const_nhds.add hδlim) (by simpa only [add_zero] using pow_ne_zero 2 hka)
      change Tendsto (fun n => a k ^ 2 / (a k ^ 2 + δ n)) atTop
        (𝓝 (a k ^ 2 / (a k ^ 2 + 0))) at h
      simpa only [add_zero, div_self (pow_ne_zero 2 hka)] using h
    · filter_upwards [hχ] with n hn
      simp [r, hn]
  let ub : CTest := 𝓕 u
  let v (n : ℕ) : CTest := 𝓕 (complexHess D (w n)) - ub
  have hv (n : ℕ) (k : Space3) : v n k = ((r n k - 1 : ℝ) : ℂ) * ub k := by
    simp only [v, ub, _root_.sub_apply, hFourier, Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul]
  have hlim : Tendsto (fun n => ‖J (v n)‖) atTop (𝓝 0) := by
    have hi : Integrable (fun k => ‖ub k‖ ^ 2) := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
        (ub.memLp 2 volume).integrable_norm_rpow (by norm_num) (by norm_num)
    have hI : Tendsto (fun n => ∫ k, ‖v n k‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
      rw [← integral_zero]
      refine tendsto_integral_of_dominated_convergence (fun k => ‖ub k‖ ^ 2)
        (fun n => (v n).continuous.aestronglyMeasurable.norm.pow _) hi
        (fun n => Eventually.of_forall fun k => ?_) ?_
      · rw [Real.norm_of_nonneg (sq_nonneg _), hv, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (hr n k).2)]
        exact pow_le_pow_left₀
          (mul_nonneg (neg_nonneg.mpr (sub_nonpos.mpr (hr n k).2)) (norm_nonneg _))
          (mul_le_of_le_one_left (norm_nonneg _) (by linarith [(hr n k).1])) _
      · filter_upwards [hrlim] with k hk
        have ht := (((Complex.continuous_ofReal.continuousAt.tendsto).comp
          (hk.sub_const 1)).mul_const (ub k)).norm.pow 2
        simpa only [Function.comp_def, sub_self, Complex.ofReal_zero, zero_mul, norm_zero,
          zero_pow (by decide : 2 ≠ 0), hv] using ht
    have ht := (Real.continuousAt_rpow_const 0 (2 : ℝ)⁻¹ (Or.inr (by norm_num))).tendsto.comp hI
    refine (show Tendsto (fun n => (∫ k, ‖v n k‖ ^ 2) ^ (2 : ℝ)⁻¹) atTop (𝓝 0) from ?_).congr fun n => ?_
    · simpa only [Function.comp_def, Real.zero_rpow (by norm_num : (2 : ℝ)⁻¹ ≠ 0)] using ht
    · rw [show ‖J (v n)‖ = lpNorm (v n) 2 volume from Lp.norm_toLp _ ((v n).memLp 2 volume)]
      rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
        (v n).continuous.aestronglyMeasurable]
      simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
  have hpr : testRealPart u = f := by
    ext x
    exact Complex.ofReal_re _
  let seq (n : ℕ) := scalarL2 (constantHess D (testRealPart (w n)))
  have hseq : ∀ᶠ n in atTop, seq n ∈ range (fun f : Test => scalarL2 (constantHess D f)) :=
    Eventually.of_forall fun n => ⟨testRealPart (w n), rfl⟩
  refine mem_closure_of_tendsto (f := seq) ?_ hseq
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => dist_nonneg) (Eventually.of_forall fun n => ?_)
  dsimp only [seq]
  rw [dist_eq_norm, ← hpr, ← testRealPart_hess, ← map_sub, ← map_sub]
  refine (hcompare (complexHess D (w n) - u)).trans_eq ?_
  simp only [v, ub]
  have he := map_sub (fourierEquiv ℂ CTest) (complexHess D (w n)) u
  change 𝓕 (complexHess D (w n) - u) = 𝓕 (complexHess D (w n)) - 𝓕 u at he
  rw [← he]
  exact (SchwartzMap.norm_fourier_toL2_eq _).symm

/-- The actual scalar cubic momenta have trivial annihilator in real Lebesgue L². -/
theorem scalarCubic_orthogonal_eq_zero (c : Constants) (m : Modes) (g : QG.Approximation.RealL2)
    (hg : ∀ (q : TT) (f : Test), ⟪g, scalarL2 (cubicPi c ((q,f),0))⟫_ℝ = 0) : g = 0 := by
  obtain ⟨D, hD, hS, h⟩ := scalarCubic_orthogonal_constantHess c m g hg
  have hz (u : QG.Approximation.RealL2) : ⟪g,u⟫_ℝ = 0 :=
    (constantHess_dense D hD hS).induction_on u (isClosed_eq (by fun_prop) continuous_const) h
  exact inner_self_eq_zero.mp (hz g)

end QG.Scalar.Fields
