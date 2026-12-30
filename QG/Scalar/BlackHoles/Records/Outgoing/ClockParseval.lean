import QG.Scalar.BlackHoles.Records.Outgoing.ClockSpill
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Hilbert-valued Fourier Parseval on any period interval. -/

noncomputable section

open Function Set Filter MeasureTheory TopologicalSpace
open scoped Classical ENNReal InnerProductSpace Topology

namespace QG.Scalar.Records

open QG.ScalarModel.BH.Driven

private theorem fourierInterval_smul_intervalIntegrable {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] {a b : ℝ} (hab : a < b) {f : ℝ → H}
    (hf : IntervalIntegrable f volume a b) (n : ℤ) :
    IntervalIntegrable (fun x => fourier n (x : AddCircle (b - a)) • f x) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le] at hf ⊢
  apply hf.bdd_smul 1
  · exact ((map_continuous (fourier n)).comp (AddCircle.continuous_mk' _)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun _ => by rw [fourier_apply, Circle.norm_coe])

private theorem fourierCoeffOn_map {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {a b : ℝ} (hab : a < b) (L : E →L[ℂ] H) {f : ℝ → E}
    (hf : IntervalIntegrable f volume a b) (n : ℤ) :
    fourierCoeffOn hab (L ∘ f) n = L (fourierCoeffOn hab f n) := by
  simp only [fourierCoeffOn_eq_integral, Function.comp_apply, ← L.map_smul]
  rw [L.intervalIntegral_comp_comm (fourierInterval_smul_intervalIntegrable hab hf (-n))]
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), L.map_smul]

private theorem countable_clockHilbertBasis {I H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [SeparableSpace H] (B : HilbertBasis I ℂ H) : Countable I := by
  let s (i : I) := Metric.ball (B i) (1 / 2)
  apply Pairwise.countable_of_isOpen_disjoint (s := s) _ (fun _ => Metric.isOpen_ball)
    (fun _ => ⟨_, Metric.mem_ball_self (by norm_num)⟩)
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hxi hxj
  have hi : dist x (B i) < 1 / 2 := hxi
  have hj : dist x (B j) < 1 / 2 := hxj
  have hlt : dist (B i) (B j) < 1 :=
    (dist_triangle_left _ _ x).trans_lt (by linarith)
  have hsq : dist (B i) (B j) ^ 2 = 2 := by
    rw [dist_eq_norm, norm_sub_sq (𝕜 := ℂ), B.orthonormal.norm_eq_one,
      B.orthonormal.norm_eq_one, B.orthonormal.inner_eq_zero hij]
    norm_num
  nlinarith [dist_nonneg (x := B i) (y := B j)]

private theorem clockHilbertBasis_hasSum {I H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (B : HilbertBasis I ℂ H) (x : H) :
    HasSum (fun i => ‖innerSL ℂ (B i) x‖ ^ 2) (‖x‖ ^ 2) := by
  have h := lp.hasSum_norm (p := (2 : ℝ≥0∞)) (by norm_num) (B.repr x)
  simpa only [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two, B.repr_apply_apply,
    B.repr.norm_map, innerSL_apply_apply] using h

private theorem hasSum_sq_fourierCoeffOn_separable {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
    {a b : ℝ} (hab : a < b) {f : ℝ → H} (hf : MemLp f 2 (volume.restrict (Ioc a b))) :
    HasSum (fun n => ‖fourierCoeffOn hab f n‖ ^ 2)
      ((b - a)⁻¹ * ∫ x in a..b, ‖f x‖ ^ 2) := by
  obtain ⟨I, B, _⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := H)
  let : Countable I := countable_clockHilbertBasis B
  let μ := volume.restrict (Ioc a b)
  let g (i : I) (x : ℝ) := innerSL ℂ (B i) (f x)
  let c (i : I) (n : ℤ) := ‖fourierCoeffOn hab (g i) n‖ ^ 2
  have hgm (i : I) : MemLp (g i) 2 μ := hf.continuousLinearMap_comp (innerSL ℂ (B i))
  have hfi : IntervalIntegrable f volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
    exact hf.integrable (by norm_num)
  have hmap (i : I) (n : ℤ) : fourierCoeffOn hab (g i) n = innerSL ℂ (B i) (fourierCoeffOn hab f n) :=
    fourierCoeffOn_map hab (innerSL ℂ (B i)) hfi n
  have hscalar (i : I) : HasSum (c i) ((b - a)⁻¹ * ∫ x, ‖g i x‖ ^ 2 ∂μ) := by
    have h := hasSum_sq_fourierCoeffOn hab (hgm i)
    rwa [smul_eq_mul, intervalIntegral.integral_of_le hab.le] at h
  have hrow (i : I) : (∑' n, c i n) = (b - a)⁻¹ * ∫ x, ‖g i x‖ ^ 2 ∂μ := (hscalar i).tsum_eq
  have hsum (x : ℝ) : HasSum (fun i => ‖g i x‖ ^ 2) (‖f x‖ ^ 2) :=
    clockHilbertBasis_hasSum B (f x)
  have hfi₂ : Integrable (fun x => ‖f x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have hnorm (i : I) : AEStronglyMeasurable (fun x => ‖g i x‖ ^ 2) μ :=
    ((hgm i).aestronglyMeasurable.norm).pow 2
  have hint : HasSum (fun i => ∫ x, ‖g i x‖ ^ 2 ∂μ) (∫ x, ‖f x‖ ^ 2 ∂μ) := by
    refine hasSum_integral_of_dominated_convergence (fun i x => ‖g i x‖ ^ 2) hnorm ?_
      (ae_of_all _ fun x => (hsum x).summable) ?_ (ae_of_all _ hsum)
    · intro i
      exact ae_of_all _ (fun _ => Real.norm_of_nonneg (sq_nonneg _) |>.le)
    · exact hfi₂.congr (ae_of_all _ fun x => (hsum x).tsum_eq.symm)
  have hprod : Summable (Function.uncurry c) := by
    apply (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
    refine ⟨fun i => (hscalar i).summable, ?_⟩
    change Summable (fun i => ∑' n, c i n)
    simp_rw [hrow]
    exact hint.summable.mul_left _
  have hcollapse (n : ℤ) : HasSum (fun i => c i n) (‖fourierCoeffOn hab f n‖ ^ 2) := by
    simp only [c, hmap]
    exact clockHilbertBasis_hasSum B (fourierCoeffOn hab f n)
  have hcol (n : ℤ) : (∑' i, c i n) = ‖fourierCoeffOn hab f n‖ ^ 2 := (hcollapse n).tsum_eq
  have hsummed : Summable (fun n => ∑' i, c i n) := hprod.prod_symm.prod
  simp_rw [hcol] at hsummed
  have hlim : ∑' n, ‖fourierCoeffOn hab f n‖ ^ 2 = (b - a)⁻¹ * ∫ x, ‖f x‖ ^ 2 ∂μ := by
    calc
      _ = ∑' n, ∑' i, c i n := tsum_congr (fun n => (hcollapse n).tsum_eq.symm)
      _ = ∑' i, ∑' n, c i n := hprod.tsum_comm' (fun i => (hscalar i).summable)
        (fun n => (hcollapse n).summable)
      _ = _ := by simp_rw [hrow]; rw [tsum_mul_left, hint.tsum_eq]
  rw [intervalIntegral.integral_of_le hab.le, ← hlim]
  exact hsummed.hasSum

private theorem hasSum_sq_fourierCoeffOn_of_subspace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {a b : ℝ} (hab : a < b) {f : ℝ → H}
    (hf : MemLp f 2 (volume.restrict (Ioc a b))) (V : Submodule ℂ H)
    [CompleteSpace V] [SeparableSpace V] (hV : ∀ᵐ x ∂volume.restrict (Ioc a b), f x ∈ V) :
    HasSum (fun n => ‖fourierCoeffOn hab f n‖ ^ 2)
      ((b - a)⁻¹ * ∫ x in a..b, ‖f x‖ ^ 2) := by
  let μ := volume.restrict (Ioc a b)
  let P := V.orthogonalProjectionOnto
  let f' := P ∘ f
  have hfp : MemLp f' 2 μ := hf.continuousLinearMap_comp P
  have hfi : IntervalIntegrable f' volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
    exact hfp.integrable (by norm_num)
  have he : V.subtypeL ∘ f' =ᵐ[μ] f := by
    filter_upwards [hV] with x hx
    change (P (f x) : H) = f x
    exact congrArg (fun y : V => (y : H)) (V.orthogonalProjectionOnto_mem_subspace_eq_self ⟨f x, hx⟩)
  have hmap (n : ℤ) : fourierCoeffOn hab f n = V.subtypeL (fourierCoeffOn hab f' n) :=
    (congrFun (fourierCoeffOn_congr_ae hab he) n).symm.trans (fourierCoeffOn_map hab V.subtypeL hfi n)
  have hcoeff : (fun n => ‖fourierCoeffOn hab f n‖ ^ 2) =
      fun n => ‖fourierCoeffOn hab f' n‖ ^ 2 := by
    funext n
    rw [hmap]
    rfl
  have hint : (∫ x in a..b, ‖f x‖ ^ 2) = ∫ x in a..b, ‖f' x‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le]
    apply integral_congr_ae
    filter_upwards [he] with x hx
    change (P (f x) : H) = f x at hx
    exact congrArg (fun y : H => ‖y‖ ^ 2) hx.symm
  rw [hcoeff, hint]
  exact hasSum_sq_fourierCoeffOn_separable hab hfp

/-- Hilbert-valued Parseval for the Haar-normalized coefficients of a column
on an arbitrary full period interval. The formula assumes only square
integrability with respect to Lebesgue measure on that interval. -/
theorem hasSum_sq_fourierCoeffOn_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {a b : ℝ} (hab : a < b) {f : ℝ → H}
    (hf : MemLp f 2 (volume.restrict (Ioc a b))) :
    HasSum (fun n => ‖fourierCoeffOn hab f n‖ ^ 2)
      ((b - a)⁻¹ * ∫ x in a..b, ‖f x‖ ^ 2) := by
  let g := hf.aestronglyMeasurable.mk f
  let V := (Submodule.span ℂ (range g)).topologicalClosure
  let : CompleteSpace V := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hspan : TopologicalSpace.IsSeparable (Submodule.span ℂ (range g) : Set H) :=
    TopologicalSpace.IsSeparable.span hf.aestronglyMeasurable.stronglyMeasurable_mk.isSeparable_range
  have hsep : TopologicalSpace.IsSeparable (V : Set H) := hspan.closure
  let : SeparableSpace V := hsep.separableSpace
  apply hasSum_sq_fourierCoeffOn_of_subspace hab hf V
  filter_upwards [hf.aestronglyMeasurable.ae_eq_mk] with x hx
  rw [hx]
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self x))

/-- Fourier coefficients in the Lebesgue-normalized exponential basis on
the period ([a,b]), with the characters in the absolute interval coordinate. -/
def clockColumnCoeffOn {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [CompleteSpace H] {a b : ℝ} (hab : a < b) (f : ℝ → H) (n : ℤ) : H :=
  Real.sqrt (b - a) • fourierCoeffOn hab f n

/-- Parseval for the Lebesgue-normalized coefficients on any translated
period interval, including nonseparable Hilbert target spaces. -/
theorem hasSum_sq_clockColumnCoeffOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {a b : ℝ} (hab : a < b) {f : ℝ → H}
    (hf : MemLp f 2 (volume.restrict (Ioc a b))) :
    HasSum (fun n => ‖clockColumnCoeffOn hab f n‖ ^ 2) (∫ x in a..b, ‖f x‖ ^ 2) := by
  have ht : 0 < b - a := sub_pos.mpr hab
  have h := (hasSum_sq_fourierCoeffOn_hilbert hab hf).mul_left (b - a)
  have hpoint (n : ℤ) : ‖clockColumnCoeffOn hab f n‖ ^ 2 = (b - a) * ‖fourierCoeffOn hab f n‖ ^ 2 := by
    rw [clockColumnCoeffOn, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt ht.le]
  simpa only [hpoint, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul] using h

/-- Hilbert-valued Fourier integration by parts for a continuously
differentiable column with vanishing endpoint values. -/
theorem clockColumnCoeffOn_deriv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {a b : ℝ} (hab : a < b) {f f' : ℝ → H}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : Continuous f')
    (ha : f a = 0) (hb : f b = 0) (n : ℤ) :
    clockColumnCoeffOn hab f' n =
      (Complex.ofReal (dialCenteredFreq (b - a) n) * Complex.I) • clockColumnCoeffOn hab f n := by
  let T := b - a
  let χ (x : ℝ) := fourier (-n) (x : AddCircle T)
  let freq := 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) / T
  have hχd (x : ℝ) : HasDerivAt χ ((-freq) * χ x) x := by
    have h := hasDerivAt_fourier_neg T n x
    convert h using 1
    dsimp [χ, freq]
    ring
  have hprod (x : ℝ) : HasDerivAt (fun y => χ y • f y)
      (χ x • f' x - freq • (χ x • f x)) x := by
    convert (hχd x).smul (hf x) using 1
    rw [mul_smul, neg_smul, sub_eq_add_neg]
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hχf : IntervalIntegrable (fun x => χ x • f x) volume a b :=
    fourierInterval_smul_intervalIntegrable hab (hcont.intervalIntegrable _ _) (-n)
  have hχf' : IntervalIntegrable (fun x => χ x • f' x) volume a b :=
    fourierInterval_smul_intervalIntegrable hab (hf'.intervalIntegrable _ _) (-n)
  have hχfreq : IntervalIntegrable (fun x => freq • χ x • f x) volume a b := hχf.smul freq
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hprod x)
    (hχf'.sub hχfreq)
  rw [intervalIntegral.integral_sub hχf' hχfreq, intervalIntegral.integral_smul,
    ha, hb, smul_zero, smul_zero, sub_zero] at hint
  have hint' := sub_eq_zero.mp hint
  have hfreq : freq = Complex.ofReal (dialCenteredFreq T n) * Complex.I := by
    dsimp [freq, dialCenteredFreq]
    push_cast
    ring
  unfold clockColumnCoeffOn
  rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral]
  change Real.sqrt T • ((1 / T : ℝ) • ∫ x in a..b, χ x • f' x) =
    (Complex.ofReal (dialCenteredFreq T n) * Complex.I) •
      (Real.sqrt T • ((1 / T : ℝ) • ∫ x in a..b, χ x • f x))
  rw [hint', ← hfreq, smul_comm (1 / T : ℝ) freq, smul_comm (Real.sqrt T) freq]

private theorem compactClockColumn_derivative_support {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (f : ℝ → H) (k : ℕ) :
    tsupport (iteratedDeriv k f) ⊆ tsupport f := by
  induction k with
  | zero => simp
  | succ k ih => rw [iteratedDeriv_succ]; exact tsupport_deriv_subset.trans ih

/-- All centered spectral moments of a smooth column supported strictly
inside a translated period are the squared Lebesgue norms of its successive
clock derivatives. -/
theorem hasSum_clockColumnCoeffOn_derivative_moment {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {a b : ℝ} (hab : a < b) {f : ℝ → H}
    (hf : ∀ j : ℕ, ContDiff ℝ j f) (hs : tsupport f ⊆ Ioo a b) (k : ℕ) :
    HasSum (fun n => (dialCenteredFreq (b - a) n ^ 2) ^ k * ‖clockColumnCoeffOn hab f n‖ ^ 2)
      (∫ x in a..b, ‖iteratedDeriv k f x‖ ^ 2) := by
  have hsupport (j : ℕ) : tsupport (iteratedDeriv j f) ⊆ Ioo a b :=
    (compactClockColumn_derivative_support f j).trans hs
  have hzero (j : ℕ) (x : ℝ) (hx : x ∉ Ioo a b) : iteratedDeriv j f x = 0 :=
    notMem_support.mp (fun h => hx (hsupport j (subset_tsupport _ h)))
  have hc (j : ℕ) : Continuous (iteratedDeriv j f) := (hf j).continuous_iteratedDeriv' j
  have hmem : MemLp (iteratedDeriv k f) 2 (volume.restrict (Ioc a b)) :=
    ((hc k).memLp_of_hasCompactSupport (μ := volume)
      (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) ((hsupport k).trans Ioo_subset_Icc_self))).restrict _
  have hd (j : ℕ) (x : ℝ) : HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f x) x := by
    rw [iteratedDeriv_succ]
    exact ((hf (j + 1)).differentiable_iteratedDeriv' j x).hasDerivAt
  have hmoment (j : ℕ) (n : ℤ) : ‖clockColumnCoeffOn hab (iteratedDeriv j f) n‖ ^ 2 =
      (dialCenteredFreq (b - a) n ^ 2) ^ j * ‖clockColumnCoeffOn hab f n‖ ^ 2 := by
    induction j with
    | zero => simp
    | succ j hj =>
      rw [clockColumnCoeffOn_deriv hab (hd j) (hc (j + 1))
        (hzero j a (fun h => (lt_irrefl a) h.1)) (hzero j b (fun h => (lt_irrefl b) h.2)),
        norm_smul, mul_pow, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, sq_abs, hj, pow_succ]
      ring
  simpa only [hmoment k] using hasSum_sq_clockColumnCoeffOn hab hmem

private theorem clockColumnCoefficient_eq_coeffOn {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] [CompleteSpace H] {T : ℝ} (hT : 0 < T) (f : ℝ → H)
    (hab : -T / 2 < T / 2) (n : ℤ) :
    clockColumnCoefficient T hT f n = clockColumnCoeffOn hab f n := by
  unfold clockColumnCoefficient clockColumnCoeffOn
  rw [show T / 2 - (-T / 2) = T by ring]

/-- The order-zero Parseval premise used by the clock-spill estimate. -/
theorem clockColumnParseval_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : ℝ} (hT : 0 < T) {f : ℝ → H}
    (hf : MemLp f 2 (volume.restrict (Ioc (-T / 2) (T / 2)))) :
    clockColumnParseval T hT f f 0 := by
  have hab : -T / 2 < T / 2 := by linarith
  simpa only [clockColumnParseval, clockCoefficientMoment, pow_zero, one_mul,
    clockColumnCoefficient_eq_coeffOn hT f hab] using hasSum_sq_clockColumnCoeffOn hab hf

/-- Discharge the first derivative Parseval premise for a continuously
differentiable mismatch whose endpoint values vanish. -/
theorem clockColumnParseval_first {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : ℝ} (hT : 0 < T) {f d : ℝ → H} (hf : ∀ x, HasDerivAt f (d x) x)
    (hd : Continuous d) (ha : f (-T / 2) = 0) (hb : f (T / 2) = 0)
    (hmem : MemLp d 2 (volume.restrict (Ioc (-T / 2) (T / 2)))) :
    clockColumnParseval T hT f d 1 := by
  have hab : -T / 2 < T / 2 := by linarith
  have hlen : T / 2 - (-T / 2) = T := by ring
  have hnorm (n : ℤ) : ‖clockColumnCoeffOn hab d n‖ ^ 2 =
      dialCenteredFreq T n ^ 2 * ‖clockColumnCoeffOn hab f n‖ ^ 2 := by
    rw [clockColumnCoeffOn_deriv hab hf hd ha hb, hlen, norm_smul, mul_pow, norm_mul,
      Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simpa only [clockColumnParseval, clockCoefficientMoment, pow_one, hnorm,
    clockColumnCoefficient_eq_coeffOn hT f hab] using hasSum_sq_clockColumnCoeffOn hab hmem

/-- Discharge the smooth continuation Parseval premises of the clock-spill
theorem from smoothness and strict support inside the chosen period. -/
theorem clockColumnParseval_smooth_supported {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : ℝ} (hT : 0 < T) {f : ℝ → H}
    (hf : ∀ j : ℕ, ContDiff ℝ j f) (hs : tsupport f ⊆ Ioo (-T / 2) (T / 2)) (k : ℕ) :
    clockColumnParseval T hT f (iteratedDeriv k f) k := by
  have hab : -T / 2 < T / 2 := by linarith
  unfold clockColumnParseval clockCoefficientMoment
  simp_rw [clockColumnCoefficient_eq_coeffOn hT f hab]
  have h := hasSum_clockColumnCoeffOn_derivative_moment hab hf hs k
  rwa [show T / 2 - (-T / 2) = T by ring] at h

end QG.Scalar.Records
