import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingShortFlight
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.Prod

/-! Volume V · Scalar Weyl quantization with a fixed spare collar. -/

noncomputable section

open Filter Function MeasureTheory Set QG.ScalarModel
open scoped ComplexConjugate ContDiff ENNReal FourierTransform InnerProductSpace NNReal Topology

namespace QG.Scalar.Binding.PressureFillingSemiclassical

abbrev Spatial := Lp ℂ 2 (volume : Measure Space3)

private local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private abbrev pairVolume : Measure (Space3 × Space3) :=
  (volume : Measure Space3).prod volume

/-- The weak kernel integrand in the variables `(output, input - output)`.
The output convention is `⟪Tu, v⟫`, conjugate linear in `u`. -/
def kernelIntegrand (k : Space3 × Space3 → ℂ) (u v : Spatial) (q : Space3 × Space3) : ℂ :=
  conj (k q * u (q.1 + q.2)) * v q.1

private theorem shifted_memLp (u : Spatial) (z : Space3) :
    MemLp (fun x => u (x + z)) 2 volume :=
  (Lp.memLp u).comp_measurePreserving (measurePreserving_add_right volume z)

private theorem shifted_mul_norm_bound (u v : Spatial) (z : Space3) :
    (∫ x, ‖u (x + z)‖ * ‖v x‖) ≤ ‖u‖ * ‖v‖ := by
  have hu := shifted_memLp u z
  have he : eLpNorm (fun x => u (x + z)) 2 volume = eLpNorm u 2 volume :=
    eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable u) (measurePreserving_add_right volume z)
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (f := fun x => u (x + z)) (g := fun x => v x)
    (by simpa using hu) (by simpa using Lp.memLp v)
  have hnorm (f : Space3 → ℂ) (hf : MemLp f 2 volume) :
      lpNorm f 2 volume = (∫ x, ‖f x‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable]
    norm_num
  rw [← hnorm _ hu, ← hnorm _ (Lp.memLp v)] at h
  simp only [← toReal_eLpNorm, he] at h
  exact h

/-- An integrable envelope in the displacement gives a weak kernel on
Lebesgue `L²`, with the same constant for all inputs and tests. -/
theorem kernelIntegrand_bound {k : Space3 × Space3 → ℂ} (hk : Measurable k)
    {g : Space3 → ℝ} (hg : Integrable g) (hkg : ∀ x z, ‖k (x,z)‖ ≤ g z)
    (u v : Spatial) : Integrable (kernelIntegrand k u v) pairVolume ∧
      ‖∫ q, kernelIntegrand k u v q ∂pairVolume‖ ≤ (∫ z, g z) * (‖u‖ * ‖v‖) := by
  let f := kernelIntegrand k u v
  have hmeas : AEStronglyMeasurable f pairVolume := by
    have hu := (Lp.aestronglyMeasurable u).comp_quasiMeasurePreserving
      (quasiMeasurePreserving_add (volume : Measure Space3) volume)
    exact (Complex.continuous_conj.comp_aestronglyMeasurable
      (hk.aestronglyMeasurable.mul hu)).mul (Lp.aestronglyMeasurable v).comp_fst
  have hrow (z : Space3) : Integrable (fun x => f (x,z)) ∧
      (∫ x, ‖f (x,z)‖) ≤ g z * (‖u‖ * ‖v‖) := by
    have hgz : 0 ≤ g z := (norm_nonneg _).trans (hkg 0 z)
    have hu := shifted_memLp u z
    have hv := Lp.memLp v
    have hi : Integrable (fun x => ‖u (x + z)‖ * ‖v x‖) := hu.norm.integrable_mul hv.norm (p := 2) (q := 2)
    have hm : AEStronglyMeasurable (fun x => f (x,z)) volume :=
      (Complex.continuous_conj.comp_aestronglyMeasurable
        ((hk.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable.mul
          hu.aestronglyMeasurable)).mul hv.aestronglyMeasurable
    have hb (x : Space3) : ‖f (x,z)‖ ≤ g z * (‖u (x + z)‖ * ‖v x‖) := by
      simp only [f, kernelIntegrand, norm_mul, Complex.norm_conj, mul_assoc]
      exact mul_le_mul_of_nonneg_right (hkg x z) (by positivity)
    have hf := (hi.const_mul (g z)).mono' hm (ae_of_all _ hb)
    refine ⟨hf, (integral_mono hf.norm (hi.const_mul _) hb).trans ?_⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (shifted_mul_norm_bound u v z) hgz
  have houter : Integrable (fun z => ∫ x, ‖f (x,z)‖) := by
    refine (hg.mul_const (‖u‖ * ‖v‖)).mono' hmeas.norm.prod_swap.integral_prod_right' (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact (hrow z).2
  have hf : Integrable f pairVolume := (integrable_prod_iff' hmeas).mpr
    ⟨ae_of_all _ fun z => (hrow z).1, houter⟩
  refine ⟨hf, (norm_integral_le_integral_norm f).trans ?_⟩
  rw [integral_prod_symm _ hf.norm, ← integral_mul_const]
  exact integral_mono houter (hg.mul_const _) fun z => (hrow z).2

private def kernelDual {k : Space3 × Space3 → ℂ} (hk : Measurable k)
    {g : Space3 → ℝ} (hg : Integrable g) (hkg : ∀ x z, ‖k (x,z)‖ ≤ g z)
    (u : Spatial) : StrongDual ℂ Spatial := by
  let T : Spatial →ₗ[ℂ] ℂ := {
    toFun v := ∫ q, kernelIntegrand k u v q ∂pairVolume
    map_add' v w := by
      rw [← integral_add (kernelIntegrand_bound hk hg hkg u v).1 (kernelIntegrand_bound hk hg hkg u w).1]
      apply integral_congr_ae
      filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Space3))
        (ν := (volume : Measure Space3))).ae (Lp.coeFn_add v w)]
        with q hq
      simp only [kernelIntegrand]
      rw [show (v + w) q.1 = v q.1 + w q.1 from hq, mul_add]
    map_smul' c v := by
      simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Space3))
        (ν := (volume : Measure Space3))).ae (Lp.coeFn_smul c v)]
        with q hq
      simp only [kernelIntegrand]
      rw [show (c • v) q.1 = c * v q.1 from hq, mul_left_comm] }
  exact T.mkContinuous ((∫ z, g z) * ‖u‖) fun v => by
    simpa only [T, LinearMap.coe_mk, AddHom.coe_mk, mul_assoc] using
      (kernelIntegrand_bound hk hg hkg u v).2

private theorem kernelDual_apply {k : Space3 × Space3 → ℂ} (hk : Measurable k)
    {g : Space3 → ℝ} (hg : Integrable g) (hkg : ∀ x z, ‖k (x,z)‖ ≤ g z)
    (u v : Spatial) : kernelDual hk hg hkg u v = ∫ q, kernelIntegrand k u v q ∂pairVolume := rfl

private theorem kernelDual_norm {k : Space3 × Space3 → ℂ} (hk : Measurable k)
    {g : Space3 → ℝ} (hg : Integrable g) (hkg : ∀ x z, ‖k (x,z)‖ ≤ g z)
    (u : Spatial) : ‖kernelDual hk hg hkg u‖ ≤ (∫ z, g z) * ‖u‖ := by
  have h : 0 ≤ ∫ z, g z := integral_nonneg fun z => (norm_nonneg _).trans (hkg 0 z)
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg h (norm_nonneg _)) fun v => ?_
  rw [kernelDual_apply, mul_assoc]
  exact (kernelIntegrand_bound hk hg hkg u v).2

/-- The unique bounded operator represented by the weak kernel. -/
def kernelOperator {k : Space3 × Space3 → ℂ} (hk : Measurable k)
    {g : Space3 → ℝ} (hg : Integrable g) (hkg : ∀ x z, ‖k (x,z)‖ ≤ g z) : Spatial →L[ℂ] Spatial := by
  let R := (InnerProductSpace.toDual ℂ Spatial).symm
  let T : Spatial →ₗ[ℂ] Spatial := {
    toFun u := R (kernelDual hk hg hkg u)
    map_add' u w := by
      rw [← map_add]
      congr 1
      ext v
      rw [add_apply, kernelDual_apply, kernelDual_apply, kernelDual_apply,
        ← integral_add (kernelIntegrand_bound hk hg hkg u v).1 (kernelIntegrand_bound hk hg hkg w v).1]
      apply integral_congr_ae
      filter_upwards [(quasiMeasurePreserving_add (volume : Measure Space3) volume).ae (Lp.coeFn_add u w)]
        with q hq
      simp only [kernelIntegrand]
      rw [show (u + w) (q.1 + q.2) = u (q.1 + q.2) + w (q.1 + q.2) from hq,
        mul_add, map_add, add_mul]
    map_smul' c u := by
      simp only [RingHom.id_apply]
      have hscale : kernelDual hk hg hkg (c • u) = conj c • kernelDual hk hg hkg u := by
        ext v
        rw [smul_apply, kernelDual_apply, kernelDual_apply, smul_eq_mul, ← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [(quasiMeasurePreserving_add (volume : Measure Space3) volume).ae (Lp.coeFn_smul c u)]
          with q hq
        simp only [kernelIntegrand]
        rw [show (c • u) (q.1 + q.2) = c * u (q.1 + q.2) from hq]
        simp only [map_mul]
        ring
      rw [hscale, map_smulₛₗ]
      simp }
  refine T.mkContinuous (∫ z, g z) fun u => ?_
  change ‖R (kernelDual hk hg hkg u)‖ ≤ _
  rw [R.norm_map]
  exact kernelDual_norm hk hg hkg u

theorem kernelOperator_inner {k : Space3 × Space3 → ℂ} (hk : Measurable k)
    {g : Space3 → ℝ} (hg : Integrable g) (hkg : ∀ x z, ‖k (x,z)‖ ≤ g z)
    (u v : Spatial) : ⟪kernelOperator hk hg hkg u, v⟫_ℂ = ∫ q, kernelIntegrand k u v q ∂pairVolume :=
  InnerProductSpace.toDual_symm_apply

theorem kernelOperator_norm {k : Space3 × Space3 → ℂ} (hk : Measurable k)
    {g : Space3 → ℝ} (hg : Integrable g) (hkg : ∀ x z, ‖k (x,z)‖ ≤ g z) :
    ‖kernelOperator hk hg hkg‖ ≤ ∫ z, g z := by
  refine ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg fun z => (norm_nonneg _).trans (hkg 0 z))
    fun u => ?_
  change ‖(InnerProductSpace.toDual ℂ Spatial).symm (kernelDual hk hg hkg u)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact kernelDual_norm hk hg hkg u

private def midpointOffset (x z : Space3) : Space3 := x + (1 / 2 : ℝ) • z

/-- The Weyl position kernel, with input `y = x + z` and radian Fourier normalization `(K /
(2π))^3`. -/
def weylKernel (a : Space3 × Space3 → ℂ) (K : ℝ) (q : Space3 × Space3) : ℂ :=
  (K / (2 * Real.pi)) ^ 3 • ∫ ξ : Space3,
    Complex.exp (↑(-K * ⟪ξ, q.2⟫_ℝ) * Complex.I) * a (midpointOffset q.1 q.2, ξ)

theorem weylKernel_fourier (a : Space3 × Space3 → ℂ) (K : ℝ) (q : Space3 × Space3) :
    weylKernel a K q = (K / (2 * Real.pi)) ^ 3 •
      𝓕 (fun ξ => a (midpointOffset q.1 q.2, ξ)) ((K / (2 * Real.pi)) • q.2) := by
  rw [weylKernel, Real.fourier_eq']
  congr 1
  apply integral_congr_ae
  apply ae_of_all
  intro ξ
  dsimp only
  rw [real_inner_smul_right, smul_eq_mul, show -2 * Real.pi *
    (K / (2 * Real.pi) * ⟪ξ,q.2⟫_ℝ) = -K * ⟪ξ,q.2⟫_ℝ by
      field_simp [Real.pi_ne_zero]]

theorem weylKernel_measurable {a : Space3 × Space3 → ℂ} (ha : Continuous a) (K : ℝ) :
    Measurable (weylKernel a K) := by
  have h : Continuous (fun q : (Space3 × Space3) × Space3 =>
      Complex.exp (↑(-K * ⟪q.2, q.1.2⟫_ℝ) * Complex.I) * a (midpointOffset q.1.1 q.1.2, q.2)) := by
    unfold midpointOffset
    fun_prop
  exact (h.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Space3))).measurable.const_smul
    ((K / (2 * Real.pi)) ^ 3)

private theorem slice_contDiff {a : Space3 × Space3 → ℂ} (ha : ContDiff ℝ ∞ a) (x : Space3) :
    ContDiff ℝ ∞ (fun ξ => a (x,ξ)) := ha.comp (contDiff_const.prodMk contDiff_id)

private theorem slice_support {a : Space3 × Space3 → ℂ} {r : ℝ}
    (hfreq : ∀ x ξ, a (x,ξ) ≠ 0 → ‖ξ‖ ≤ r) (x : Space3) :
    tsupport (fun ξ => a (x,ξ)) ⊆ Metric.closedBall 0 r := by
  apply closure_minimal _ Metric.isClosed_closedBall
  exact fun ξ hξ => by simpa [Metric.mem_closedBall] using hfreq x ξ hξ

private theorem slice_derivative_le {a : Space3 × Space3 → ℂ} (ha : ContDiff ℝ ∞ a)
    (x ξ : Space3) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun η => a (x,η)) ξ‖ ≤ ‖iteratedFDeriv ℝ j a (x,ξ)‖ := by
  let L := ContinuousLinearMap.inr ℝ Space3 Space3
  have he : (fun η => a (x,η)) = (fun q => a ((x,0) + q)) ∘ L := by
    ext η
    simp [L]
  have hb : ContDiff ℝ ∞ (fun q => a ((x,0) + q)) := ha.comp (contDiff_const.add contDiff_id)
  rw [he, L.iteratedFDeriv_comp_right hb ξ (by simp), iteratedFDeriv_comp_add_left]
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one ℝ Space3 Space3
  have hh : ∏ _ : Fin j, ‖L‖ ≤ 1 := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _) hL
  exact ((ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hh (norm_nonneg _))).trans_eq
    (by simp [L])

/-- A joint compactly supported smooth symbol has uniformly rapidly
 decaying frequency Fourier slices. All constants are independent of
 the spatial midpoint. -/
theorem symbol_fourier_decay {a : Space3 × Space3 → ℂ} (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) {r : ℝ} (hfreq : ∀ x ξ, a (x,ξ) ≠ 0 → ‖ξ‖ ≤ r)
    (n : ℕ) : ∃ C ≥ 0, ∀ x w : Space3,
      ‖𝓕 (fun ξ => a (x,ξ)) w‖ ≤ C * ((1 + ‖w‖) ^ n)⁻¹ := by
  obtain ⟨B, hB, hb⟩ := hc.exists_bound_iteratedFDeriv ha n
  let D := Metric.closedBall (0 : Space3) r
  let M := B * (volume : Measure Space3).real D
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hInt (x : Space3) (i j : ℕ) : Integrable (fun ξ =>
      ‖ξ‖ ^ i * ‖iteratedFDeriv ℝ j (fun η => a (x,η)) ξ‖) := by
    have hm : HasCompactSupport (fun ξ => ‖ξ‖ ^ i * ‖iteratedFDeriv ℝ j (fun η => a (x,η)) ξ‖) := by
      apply (isCompact_closedBall (0 : Space3) r).of_isClosed_subset isClosed_closure
      apply closure_minimal _ Metric.isClosed_closedBall
      intro ξ hξ
      apply slice_support hfreq x
      apply support_iteratedFDeriv_subset (𝕜 := ℝ) j
      exact fun he => hξ (by simp [he])
    exact ((continuous_norm.pow i).mul ((slice_contDiff ha x).continuous_iteratedFDeriv
      (by simp)).norm).integrable_of_hasCompactSupport hm
  have hMoment (x : Space3) (j : ℕ) (hj : j ≤ n) :
      (∫ ξ, ‖iteratedFDeriv ℝ j (fun η => a (x,η)) ξ‖) ≤ M := by
    have hInt' : Integrable (fun ξ => ‖iteratedFDeriv ℝ j (fun η => a (x,η)) ξ‖) := by
      simpa only [pow_zero, one_mul] using hInt x 0 j
    let bound := D.indicator (fun _ => B)
    have hbound : Integrable bound :=
      (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr
        (integrableOn_const measure_closedBall_lt_top.ne)
    have he (ξ : Space3) : ‖iteratedFDeriv ℝ j (fun η => a (x,η)) ξ‖ ≤ bound ξ := by
      by_cases hξ : ξ ∈ D
      · rw [show bound ξ = B from indicator_of_mem hξ _]
        exact (slice_derivative_le ha x ξ j).trans (hb j hj (x,ξ))
      · have hzero : iteratedFDeriv ℝ j (fun η => a (x,η)) ξ = 0 :=
          notMem_support.mp (fun hm => hξ (slice_support hfreq x (support_iteratedFDeriv_subset j hm)))
        simp [bound, hξ, hzero]
    refine (integral_mono hInt' hbound he).trans_eq ?_
    rw [show (∫ ξ, bound ξ) = ∫ ξ in D, B from integral_indicator Metric.isClosed_closedBall.measurableSet,
      setIntegral_const, smul_eq_mul, mul_comm]
  let C := (2 : ℝ) ^ n * ((2 : ℝ) ^ n * ((n : ℝ) + 1) * M)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro x w
  have hpow (j : ℕ) (hj : j ≤ n) :
      ‖w‖ ^ j * ‖𝓕 (fun ξ => a (x,ξ)) w‖ ≤ (2 : ℝ) ^ j * ((j : ℝ) + 1) * M := by
    have hh := Real.pow_mul_norm_iteratedFDeriv_fourier_le (K := 0) (k := 0) (n := j)
      (slice_contDiff ha x) (fun i j _ _ => hInt x i j) (by simp) (by simp) w
    simp [norm_iteratedFDeriv_zero] at hh
    refine hh.trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      _ ≤ ∑ _ ∈ Finset.range (j + 1), M := by
        apply Finset.sum_le_sum
        intro i hi
        have hji : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        exact hMoment x i (hji.trans hj)
      _ = _ := by simp
  have hp : 0 < (1 + ‖w‖) ^ n := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hp, mul_comm ‖𝓕 (fun ξ => a (x,ξ)) w‖]
  by_cases hw : ‖w‖ ≤ 1
  · have hlarge : (1 + ‖w‖) ^ n ≤ (2 : ℝ) ^ n :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    have hsmall : ‖𝓕 (fun ξ => a (x,ξ)) w‖ ≤ M := by simpa using hpow 0 (Nat.zero_le n)
    calc
      _ ≤ 2 ^ n * M := mul_le_mul hlarge hsmall (norm_nonneg _) (by positivity)
      _ ≤ C := by
        dsimp [C]
        gcongr
        exact le_mul_of_one_le_left hM (one_le_mul_of_one_le_of_one_le
          (one_le_pow₀ (by norm_num)) (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  · have hlarge : (1 + ‖w‖) ^ n ≤ (2 * ‖w‖) ^ n :=
      pow_le_pow_left₀ (by positivity) (by linarith [le_of_not_ge hw]) _
    calc
      _ ≤ (2 * ‖w‖) ^ n * ‖𝓕 (fun ξ => a (x,ξ)) w‖ :=
        mul_le_mul_of_nonneg_right hlarge (norm_nonneg _)
      _ ≤ C := by rw [mul_pow, mul_assoc]; exact mul_le_mul_of_nonneg_left (hpow n le_rfl) (by positivity)


private def decay (n : ℕ) (w : Space3) : ℝ := ((1 + ‖w‖) ^ n)⁻¹

private theorem decay_nonneg (n : ℕ) (w : Space3) : 0 ≤ decay n w := by
  unfold decay
  positivity

private theorem decay_integrable : Integrable (decay 4) := by
  have h := integrable_one_add_norm (E := Space3) (μ := (volume : Measure Space3)) (r := 4)
    (by norm_num [finrank_euclideanSpace])
  convert h using 1
  ext x
  rw [decay, Real.rpow_neg (by positivity)]
  congr 1
  exact (Real.rpow_natCast (1 + ‖x‖) 4).symm

private theorem scaled_decay_integral {R : ℝ} (hR : 0 < R) :
    (∫ z, R ^ 3 * decay 4 (R • z)) = ∫ z, decay 4 z := by
  have hr : Module.finrank ℝ Space3 = 3 := by norm_num [finrank_euclideanSpace]
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume _ R (hR := hR.le), hr,
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hR.ne'), one_mul]

private theorem scaled_weyl_envelope {a : Space3 × Space3 → ℂ} {C K : ℝ} (hK : 0 < K)
    {n : ℕ} (hb : ∀ x w : Space3, ‖𝓕 (fun ξ => a (x,ξ)) w‖ ≤ C * decay n w)
    (q : Space3 × Space3) : ‖weylKernel a K q‖ ≤
      (K / (2 * Real.pi)) ^ 3 * (C * decay n ((K / (2 * Real.pi)) • q.2)) := by
  have hR : 0 < K / (2 * Real.pi) := by positivity
  rw [weylKernel_fourier, norm_smul, Real.norm_of_nonneg (pow_nonneg hR.le _)]
  exact mul_le_mul_of_nonneg_left (hb _ _) (pow_nonneg hR.le _)

/-- Uniform `L²` boundedness of the scalar Weyl operator. The constant
is independent of the dilation and is expressed through fixed symbol
seminorms. The weak formula identifies the unique operator. -/
theorem weylOperator_exists {a : Space3 × Space3 → ℂ} (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) {r : ℝ} (hfreq : ∀ x ξ, a (x,ξ) ≠ 0 → ‖ξ‖ ≤ r) :
    ∃ A ≥ 0, ∀ K > 0, ∃ T : Spatial →L[ℂ] Spatial, ‖T‖ ≤ A ∧
      ∀ u v : Spatial, ⟪T u,v⟫_ℂ = ∫ q, kernelIntegrand (weylKernel a K) u v q ∂pairVolume := by
  obtain ⟨C, hC, hb⟩ := symbol_fourier_decay ha hc hfreq 4
  refine ⟨C * (∫ z, decay 4 z), mul_nonneg hC (integral_nonneg (decay_nonneg 4)), ?_⟩
  intro K hK
  let R : ℝ := K / (2 * Real.pi)
  have hR : 0 < R := by dsimp [R]; positivity
  let g (z : Space3) := C * (R ^ 3 * decay 4 (R • z))
  have hg : Integrable g := ((decay_integrable.comp_smul hR.ne').const_mul (R ^ 3)).const_mul C
  have hkg (x z : Space3) : ‖weylKernel a K (x,z)‖ ≤ g z := by
    apply (scaled_weyl_envelope hK hb (x,z)).trans_eq
    change R ^ 3 * (C * decay 4 (R • z)) = C * (R ^ 3 * decay 4 (R • z))
    ring
  let hk := weylKernel_measurable ha.continuous K
  refine ⟨kernelOperator hk hg hkg, (kernelOperator_norm hk hg hkg).trans_eq ?_,
    kernelOperator_inner hk hg hkg⟩
  rw [show (∫ z, g z) = C * ∫ z, R ^ 3 * decay 4 (R • z) from integral_const_mul _ _,
    scaled_decay_integral hR]

private theorem midpoint_large {x z : Space3} {b ρ : ℝ}
    (hx : b + ρ ≤ ‖x‖) (hz : ‖z‖ < 2 * ρ) : b < ‖midpointOffset x z‖ := by
  have he : x = midpointOffset x z - (1 / 2 : ℝ) • z := by simp [midpointOffset]
  have ht := norm_sub_le (midpointOffset x z) ((1 / 2 : ℝ) • z)
  rw [← he, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
  linarith

private theorem weylKernel_zero_of_midpoint {a : Space3 × Space3 → ℂ} {K b : ℝ}
    (hpos : ∀ x ξ, a (x,ξ) ≠ 0 → ‖x‖ ≤ b) {q : Space3 × Space3}
    (hq : b < ‖midpointOffset q.1 q.2‖) : weylKernel a K q = 0 := by
  have hw (ξ : Space3) : a (midpointOffset q.1 q.2,ξ) = 0 := by
    by_contra hn
    exact (not_le_of_gt hq) (hpos _ _ hn)
  simp [weylKernel, hw]

/-- The Weyl operator restricted to output outside the fixed enlarged
ball has a rapid displacement envelope. The conclusion gives both
operator norm and the literal integral kernel of the restricted map. -/
theorem weylExterior_exists {a : Space3 × Space3 → ℂ} (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) {r b ρ : ℝ} (hfreq : ∀ x ξ, a (x,ξ) ≠ 0 → ‖ξ‖ ≤ r)
    (hpos : ∀ x ξ, a (x,ξ) ≠ 0 → ‖x‖ ≤ b) (hρ : 0 < ρ) (N : ℕ) :
    ∃ A ≥ 0, ∀ K > 0, ∃ T : Spatial →L[ℂ] Spatial, ‖T‖ ≤ A * (K ^ N)⁻¹ ∧
      ∀ u v : Spatial, ⟪T u,v⟫_ℂ = ∫ q,
        kernelIntegrand ({q : Space3 × Space3 | b + ρ ≤ ‖q.1‖}.indicator (weylKernel a K)) u v q
          ∂pairVolume := by
  obtain ⟨C, hC, hb⟩ := symbol_fourier_decay ha hc hfreq (N + 4)
  let D := C * (((2 * Real.pi) / (2 * ρ)) ^ N)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨D * (∫ z, decay 4 z), mul_nonneg hD (integral_nonneg (decay_nonneg 4)), ?_⟩
  intro K hK
  let R : ℝ := K / (2 * Real.pi)
  have hR : 0 < R := by dsimp [R]; positivity
  let O : Set (Space3 × Space3) := {q | b + ρ ≤ ‖q.1‖}
  let k := O.indicator (weylKernel a K)
  have hk : Measurable k := (weylKernel_measurable ha.continuous K).indicator
    ((isClosed_le continuous_const continuous_fst.norm).measurableSet)
  let g (z : Space3) := (D * (K ^ N)⁻¹) * (R ^ 3 * decay 4 (R • z))
  have hg : Integrable g := ((decay_integrable.comp_smul hR.ne').const_mul (R ^ 3)).const_mul _
  have hg₀ (z : Space3) : 0 ≤ g z := by
    exact mul_nonneg (mul_nonneg hD (inv_nonneg.mpr (pow_nonneg hK.le _)))
      (mul_nonneg (pow_nonneg hR.le _) (decay_nonneg 4 _))
  have hkg (x z : Space3) : ‖k (x,z)‖ ≤ g z := by
    by_cases hx : (x,z) ∈ O
    · rw [show k (x,z) = weylKernel a K (x,z) from indicator_of_mem hx _]
      by_cases hz : ‖z‖ < 2 * ρ
      · rw [weylKernel_zero_of_midpoint hpos (midpoint_large hx hz), norm_zero]
        exact hg₀ z
      · apply (scaled_weyl_envelope hK hb (x,z)).trans
        have hsep : R * (2 * ρ) ≤ 1 + ‖R • z‖ := by
          rw [norm_smul, Real.norm_of_nonneg hR.le]
          linarith [mul_le_mul_of_nonneg_left (le_of_not_gt hz) hR.le]
        have hpow : (R * (2 * ρ)) ^ N ≤ (1 + ‖R • z‖) ^ N :=
          pow_le_pow_left₀ (by positivity) hsep _
        have hinv := inv_anti₀ (by positivity : 0 < (R * (2 * ρ)) ^ N) hpow
        have hf : ((R * (2 * ρ)) ^ N)⁻¹ = ((2 * Real.pi) / (2 * ρ)) ^ N * (K ^ N)⁻¹ := by
          rw [← inv_pow, ← inv_pow K, ← mul_pow]
          congr 1
          dsimp [R]
          field_simp [hK.ne', hρ.ne', Real.pi_ne_zero]
        rw [hf] at hinv
        change R ^ 3 * (C * decay (N + 4) (R • z)) ≤ g z
        have hsplit : decay (N + 4) (R • z) = ((1 + ‖R • z‖) ^ N)⁻¹ * decay 4 (R • z) := by
          simp only [decay, pow_add, mul_inv]
        rw [hsplit]
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hinv (decay_nonneg 4 _)) hC) (pow_nonneg hR.le _)).trans_eq ?_
        dsimp [g, D]
        ring
    · rw [show k (x,z) = 0 from indicator_of_notMem hx _, norm_zero]
      exact hg₀ z
  refine ⟨kernelOperator hk hg hkg, (kernelOperator_norm hk hg hkg).trans_eq ?_,
    kernelOperator_inner hk hg hkg⟩
  rw [show (∫ z, g z) = (D * (K ^ N)⁻¹) * ∫ z, R ^ 3 * decay 4 (R • z) from integral_const_mul _ _,
    scaled_decay_integral hR]
  ring


/-- The radial part of the smooth symbol. The annular boundaries and
transition width are fixed in scaled momentum. -/
def radialGate (α β ε s : ℝ) : ℝ :=
  Real.smoothTransition ((s ^ 2 - α ^ 2) / ε) * Real.smoothTransition ((β ^ 2 - s ^ 2) / ε)

/-- A real scalar symbol on the positive half of the compact phase box. The three collars
are fixed before the frequency dilation. -/
def positiveSymbol (b α β δ ε : ℝ) (q : Space3 × Space3) : ℂ :=
  (Real.smoothTransition ((b ^ 2 - ‖q.1‖ ^ 2) / ε) * radialGate α β ε ‖q.2‖ *
    Real.smoothTransition ((⟪q.1,q.2⟫_ℝ - δ) / ε) : ℝ)

theorem positiveSymbol_smooth (b α β δ ε : ℝ) : ContDiff ℝ ∞ (positiveSymbol b α β δ ε) := by
  have h₁ : ContDiff ℝ ∞ (fun q : Space3 × Space3 => ‖q.1‖ ^ 2) := contDiff_fst.norm_sq ℝ
  have h₂ : ContDiff ℝ ∞ (fun q : Space3 × Space3 => ‖q.2‖ ^ 2) := contDiff_snd.norm_sq ℝ
  have h₃ : ContDiff ℝ ∞ (fun q : Space3 × Space3 => ⟪q.1,q.2⟫_ℝ) := contDiff_inner
  have h (f : Space3 × Space3 → ℝ) (hf : ContDiff ℝ ∞ f) :
      ContDiff ℝ ∞ (fun q => Real.smoothTransition (f q / ε)) :=
    Real.smoothTransition.contDiff.comp (hf.div_const ε)
  exact Complex.ofRealCLM.contDiff.comp (((h _ (contDiff_const.sub h₁)).mul
    ((h _ (h₂.sub contDiff_const)).mul (h _ (contDiff_const.sub h₂)))).mul (h _ (h₃.sub contDiff_const)))

private theorem smoothTransition_mem (x : ℝ) : Real.smoothTransition x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem unit_mul {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    a * b ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg ha.1 hb.1, (mul_le_mul ha.2 hb.2 hb.1 zero_le_one).trans_eq (one_mul 1)⟩

theorem radialGate_mem (α β ε s : ℝ) : radialGate α β ε s ∈ Icc (0 : ℝ) 1 :=
  unit_mul (smoothTransition_mem _) (smoothTransition_mem _)

theorem positiveSymbol_mem (b α β δ ε : ℝ) (q : Space3 × Space3) :
    ∃ a ∈ Icc (0 : ℝ) 1, positiveSymbol b α β δ ε q = (a : ℂ) :=
  ⟨_, unit_mul (unit_mul (smoothTransition_mem _) (radialGate_mem ..)) (smoothTransition_mem _), rfl⟩

theorem radialGate_support {α β ε s : ℝ} (hβ : 0 ≤ β) (hε : 0 < ε) (hs : 0 ≤ s)
    (h : radialGate α β ε s ≠ 0) : α < s ∧ s < β := by
  constructor
  · by_contra! hx
    have hle := pow_le_pow_left₀ hs hx 2
    exact h (by simp [radialGate, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hle) hε.le)])
  · by_contra! hx
    have hle := pow_le_pow_left₀ hβ hx 2
    exact h (by simp [radialGate, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hle) hε.le)])

theorem positiveSymbol_support {b α β δ ε : ℝ} (hb : 0 ≤ b) (hβ : 0 ≤ β)
    (hε : 0 < ε) {q : Space3 × Space3} (h : positiveSymbol b α β δ ε q ≠ 0) :
    ‖q.1‖ < b ∧ (α < ‖q.2‖ ∧ ‖q.2‖ < β) ∧ δ < ⟪q.1,q.2⟫_ℝ := by
  refine ⟨?_, radialGate_support hβ hε (norm_nonneg _) (fun hz => h (by simp [positiveSymbol, hz])), ?_⟩
  · by_contra! hx
    have hle := pow_le_pow_left₀ hb hx 2
    exact h (by simp [positiveSymbol, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hle) hε.le)])
  · by_contra! hx
    exact h (by simp [positiveSymbol, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hx) hε.le)])

theorem positiveSymbol_compact {b α β δ ε : ℝ} (hb : 0 ≤ b) (hβ : 0 ≤ β)
    (hε : 0 < ε) : HasCompactSupport (positiveSymbol b α β δ ε) := by
  apply ((isCompact_closedBall (0 : Space3) b).prod (isCompact_closedBall (0 : Space3) β)).of_isClosed_subset
    isClosed_closure
  apply closure_minimal _ (Metric.isClosed_closedBall.prod Metric.isClosed_closedBall)
  intro q hq
  obtain ⟨h₁, ⟨_, h₂⟩, _⟩ := positiveSymbol_support hb hβ hε hq
  exact ⟨by simpa [Metric.mem_closedBall] using h₁.le, by simpa [Metric.mem_closedBall] using h₂.le⟩

private theorem mulMemLp {m : Space3 → ℝ} (hm : Measurable m) (hb : ∀ x, |m x| ≤ 1)
    (u : Spatial) : MemLp (fun x => (m x : ℂ) * u x) 2 volume := by
  refine (Lp.memLp u).norm.mono' ((Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable.mul
    (Lp.aestronglyMeasurable u)) (ae_of_all _ fun x => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)).trans_eq (one_mul _)

/-- Multiplication by a real measurable contraction on Lebesgue `L²`. -/
def realMultiplier {m : Space3 → ℝ} (hm : Measurable m) (hb : ∀ x, |m x| ≤ 1) :
    Spatial →L[ℂ] Spatial := by
  let T : Spatial →ₗ[ℂ] Spatial := {
    toFun u := (mulMemLp hm hb u).toLp _
    map_add' u v := by
      apply Lp.ext
      filter_upwards [(mulMemLp hm hb (u + v)).coeFn_toLp, (mulMemLp hm hb u).coeFn_toLp,
        (mulMemLp hm hb v).coeFn_toLp, Lp.coeFn_add u v,
        Lp.coeFn_add ((mulMemLp hm hb u).toLp _) ((mulMemLp hm hb v).toLp _)] with x h₁ h₂ h₃ h₄ h₅
      simp only [Pi.add_apply] at h₄ h₅
      rw [h₁, h₅, h₂, h₃, h₄, mul_add]
    map_smul' c u := by
      apply Lp.ext
      filter_upwards [(mulMemLp hm hb (c • u)).coeFn_toLp, (mulMemLp hm hb u).coeFn_toLp,
        Lp.coeFn_smul c u, Lp.coeFn_smul c ((mulMemLp hm hb u).toLp _)] with x h₁ h₂ h₃ h₄
      simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at h₃ h₄ ⊢
      rw [h₁, h₄, h₂, h₃, mul_left_comm] }
  refine T.mkContinuous 1 fun u => ?_
  rw [one_mul]
  exact Lp.norm_le_norm_of_ae_le ((mulMemLp hm hb u).coeFn_toLp.mono fun x hx => by
    change ‖(mulMemLp hm hb u).toLp _ x‖ ≤ ‖u x‖
    rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)).trans_eq (one_mul _))

theorem realMultiplier_ae {m : Space3 → ℝ} (hm : Measurable m) (hb : ∀ x, |m x| ≤ 1)
    (u : Spatial) : realMultiplier hm hb u =ᵐ[volume] fun x => (m x : ℂ) * u x :=
  (mulMemLp hm hb u).coeFn_toLp

theorem realMultiplier_norm {m : Space3 → ℝ} (hm : Measurable m) (hb : ∀ x, |m x| ≤ 1) :
    ‖realMultiplier hm hb‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
  rw [one_mul]
  exact Lp.norm_le_norm_of_ae_le ((realMultiplier_ae hm hb u).mono fun x hx => by
    rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)).trans_eq (one_mul _))

theorem realMultiplier_inner {m : Space3 → ℝ} (hm : Measurable m) (hb : ∀ x, |m x| ≤ 1)
    (u v : Spatial) : ⟪realMultiplier hm hb u,v⟫_ℂ = ⟪u,realMultiplier hm hb v⟫_ℂ := by
  simp only [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [realMultiplier_ae hm hb u, realMultiplier_ae hm hb v] with x hu hv
  rw [hu, hv, RCLike.inner_apply', RCLike.inner_apply', map_mul, Complex.conj_ofReal, mul_assoc, mul_left_comm]

private def momentumProfile (α β ε K : ℝ) (k : Space3) : ℝ :=
  radialGate α β ε (‖k‖ / (K / (2 * Real.pi)))

private theorem momentumProfile_measurable (α β ε K : ℝ) : Measurable (momentumProfile α β ε K) := by
  unfold momentumProfile radialGate
  fun_prop (disch := exact Real.smoothTransition.continuous.measurable)

private theorem momentumProfile_bound (α β ε K : ℝ) (k : Space3) : |momentumProfile α β ε K k| ≤ 1 := by
  have h : momentumProfile α β ε K k ∈ Icc (0 : ℝ) 1 := radialGate_mem ..
  exact (abs_of_nonneg h.1).trans_le h.2

private def momentumGate (α β ε K : ℝ) : Spatial →L[ℂ] Spatial :=
  realMultiplier (momentumProfile_measurable α β ε K) (momentumProfile_bound α β ε K)

private theorem momentumGate_norm (α β ε K : ℝ) : ‖momentumGate α β ε K‖ ≤ 1 :=
  realMultiplier_norm (momentumProfile_measurable α β ε K) (momentumProfile_bound α β ε K)

/-- The actual annular gate on spatial waves. The Fourier transform uses
cycles, so the radian momentum window is `‖k‖/(K/(2π))` in its read. -/
def scaledAnnularGate (α β ε K : ℝ) : Spatial →L[ℂ] Spatial :=
  let F := Lp.fourierTransformₗᵢ Space3 ℂ
  F.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((momentumGate α β ε K).comp F.toContinuousLinearEquiv.toContinuousLinearMap)

theorem scaledAnnularGate_norm (α β ε K : ℝ) : ‖scaledAnnularGate α β ε K‖ ≤ 1 := by
  let F := Lp.fourierTransformₗᵢ Space3 ℂ
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
  change ‖F.symm (momentumGate α β ε K (F u))‖ ≤ 1 * ‖u‖
  rw [LinearIsometryEquiv.norm_map, ← F.norm_map u]
  exact (momentumGate α β ε K).le_of_opNorm_le (momentumGate_norm α β ε K) _

theorem scaledAnnularGate_read (α β ε K : ℝ) (u : Spatial) :
    (𝓕 (scaledAnnularGate α β ε K u) : Spatial) =ᵐ[volume]
      fun k => (radialGate α β ε (‖k‖ / (K / (2 * Real.pi))) : ℂ) * (𝓕 u : Spatial) k := by
  let F := Lp.fourierTransformₗᵢ Space3 ℂ
  change F (F.symm (momentumGate α β ε K (F u))) =ᵐ[volume] _
  rw [F.apply_symm_apply]
  exact realMultiplier_ae (momentumProfile_measurable α β ε K) (momentumProfile_bound α β ε K) _


private def exteriorIndicator (r : ℝ) : Space3 → ℝ :=
  {x : Space3 | r ≤ ‖x‖}.indicator (fun _ => 1)

private theorem exteriorIndicator_measurable (r : ℝ) : Measurable (exteriorIndicator r) :=
  measurable_const.indicator (isClosed_le continuous_const continuous_norm).measurableSet

private theorem exteriorIndicator_bound (r : ℝ) (x : Space3) : |exteriorIndicator r x| ≤ 1 := by
  by_cases hx : r ≤ ‖x‖ <;> simp [exteriorIndicator, hx]

/-- Orthogonal spatial exterior cutoff, viewed as an endomorphism on the
original Lebesgue `L²` by extending by zero. -/
def exteriorProjection (r : ℝ) : Spatial →L[ℂ] Spatial :=
  realMultiplier (exteriorIndicator_measurable r) (exteriorIndicator_bound r)

/-- The exterior kernel with an output indicator is the physical
spatial projection of the original Weyl operator. -/
theorem weylExterior_projection_bound {a : Space3 × Space3 → ℂ} (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) {r b ρ : ℝ} (hfreq : ∀ x ξ, a (x,ξ) ≠ 0 → ‖ξ‖ ≤ r)
    (hpos : ∀ x ξ, a (x,ξ) ≠ 0 → ‖x‖ ≤ b) (hρ : 0 < ρ) (N : ℕ) :
    ∃ A ≥ 0, ∀ K > 0, ∀ T : Spatial →L[ℂ] Spatial,
      (∀ u v : Spatial, ⟪T u,v⟫_ℂ = ∫ q, kernelIntegrand (weylKernel a K) u v q ∂pairVolume) →
      ‖(exteriorProjection (b + ρ)).comp T‖ ≤ A * (K ^ N)⁻¹ := by
  obtain ⟨A, hA, h⟩ := weylExterior_exists ha hc hfreq hpos hρ N
  refine ⟨A, hA, ?_⟩
  intro K hK T hT
  obtain ⟨E, hE, hformula⟩ := h K hK
  have he : (exteriorProjection (b + ρ)).comp T = E := by
    ext u : 1
    apply ext_inner_right ℂ
    intro v
    rw [ContinuousLinearMap.comp_apply, exteriorProjection, realMultiplier_inner, hT, hformula]
    apply integral_congr_ae
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Space3))
      (ν := (volume : Measure Space3))).ae
      (realMultiplier_ae (exteriorIndicator_measurable (b + ρ)) (exteriorIndicator_bound (b + ρ)) v)]
      with q hq
    simp only [kernelIntegrand]
    rw [show realMultiplier (exteriorIndicator_measurable (b + ρ))
      (exteriorIndicator_bound (b + ρ)) v q.1 = (exteriorIndicator (b + ρ) q.1 : ℂ) * v q.1 from hq]
    by_cases hx : b + ρ ≤ ‖q.1‖ <;> simp [exteriorIndicator, hx]
  rwa [he]

/-- The literal positive-phase scalar family has a bounded Weyl operator and rapid exterior
in every fixed spare collar. -/
theorem positiveSymbol_operator {b α β δ ε : ℝ} (hb : 0 ≤ b) (hβ : 0 ≤ β)
    (hε : 0 < ε) :
    ∃ A ≥ 0, ∀ K > 0, ∃ T : Spatial →L[ℂ] Spatial, ‖T‖ ≤ A ∧
      ∀ u v : Spatial,
        ⟪T u,v⟫_ℂ = ∫ q, kernelIntegrand (weylKernel (positiveSymbol b α β δ ε) K) u v q ∂pairVolume :=
  weylOperator_exists (positiveSymbol_smooth ..) (positiveSymbol_compact hb hβ hε)
    (fun _ _ h => (positiveSymbol_support hb hβ hε h).2.1.2.le)

theorem positiveSymbol_exterior {b α β δ ε ρ : ℝ} (hb : 0 ≤ b) (hβ : 0 ≤ β)
    (hε : 0 < ε) (hρ : 0 < ρ) (N : ℕ) :
    ∃ A ≥ 0, ∀ K > 0, ∀ T : Spatial →L[ℂ] Spatial,
      (∀ u v : Spatial,
        ⟪T u,v⟫_ℂ = ∫ q, kernelIntegrand (weylKernel (positiveSymbol b α β δ ε) K) u v q ∂pairVolume) →
      ‖(exteriorProjection (b + ρ)).comp T‖ ≤ A * (K ^ N)⁻¹ :=
  weylExterior_projection_bound (positiveSymbol_smooth ..) (positiveSymbol_compact hb hβ hε)
    (fun _ _ h => (positiveSymbol_support hb hβ hε h).2.1.2.le)
    (fun _ _ h => (positiveSymbol_support hb hβ hε h).1.le) hρ N

/-- The two scaled annular gates preserve the uniform norm estimate of
the Weyl operator. -/
theorem scalar_sandwich_norm {T : Spatial →L[ℂ] Spatial} (α β ε K : ℝ) :
    ‖(scaledAnnularGate α β ε K).comp (T.comp (scaledAnnularGate α β ε K))‖ ≤ ‖T‖ := by
  let B := scaledAnnularGate α β ε K
  have hB := scaledAnnularGate_norm α β ε K
  calc
    _ ≤ ‖B‖ * ‖T.comp B‖ := B.opNorm_comp_le _
    _ ≤ ‖T.comp B‖ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hB (norm_nonneg (T.comp B))
    _ ≤ ‖T‖ * ‖B‖ := T.opNorm_comp_le _
    _ ≤ ‖T‖ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hB (norm_nonneg T)

section OutgoingAnnularGate

open FourierTransform QG.Recognition
open scoped Convolution SchwartzMap

set_option maxHeartbeats 350000

private def schwartzKernel (m : 𝓢(Space3, ℂ)) (q : Space3 × Space3) : ℂ := (𝓕 m) q.2

private theorem schwartzKernel_measurable (m : 𝓢(Space3, ℂ)) : Measurable (schwartzKernel m) :=
  (𝓕 m).continuous.measurable.comp measurable_snd

private theorem schwartzKernel_dom (m : 𝓢(Space3, ℂ)) (x z : Space3) :
    ‖schwartzKernel m (x,z)‖ ≤ ‖(𝓕 m) z‖ := le_rfl

private def schwartzOp (m : 𝓢(Space3, ℂ)) : Spatial →L[ℂ] Spatial :=
  kernelOperator (schwartzKernel_measurable m) (𝓕 m).integrable.norm (schwartzKernel_dom m)

private theorem schwartzOp_inner (m : 𝓢(Space3, ℂ)) (u v : Spatial) :
    ⟪schwartzOp m u,v⟫_ℂ = ∫ q, kernelIntegrand (schwartzKernel m) u v q ∂pairVolume :=
  kernelOperator_inner (schwartzKernel_measurable m) (𝓕 m).integrable.norm (schwartzKernel_dom m) u v

private theorem schwartzOp_inner_iterated (m : 𝓢(Space3, ℂ)) (u v : Spatial) :
    ⟪schwartzOp m u,v⟫_ℂ = ∫ x : Space3, ∫ z : Space3, kernelIntegrand (schwartzKernel m) u v (x,z) := by
  exact (schwartzOp_inner m u v).trans (integral_prod (kernelIntegrand (schwartzKernel m) u v)
    (kernelIntegrand_bound (schwartzKernel_measurable m) (𝓕 m).integrable.norm (schwartzKernel_dom m) u v).1)

private abbrev mulℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ := ContinuousLinearMap.mul ℂ ℂ

private def schwartzConv (m u : 𝓢(Space3, ℂ)) : 𝓢(Space3, ℂ) :=
  SchwartzMap.convolution mulℂ (𝓕⁻ m) u

private theorem schwartzConv_eq (m u : 𝓢(Space3, ℂ)) (x : Space3) :
    schwartzConv m u x = ∫ z : Space3, (𝓕 m) z * u (x + z) := by
  rw [schwartzConv, SchwartzMap.convolution_apply]
  let f (z : Space3) := (𝓕⁻ m) z * u (x - z)
  change (∫ z : Space3, f z) = _
  calc
    _ = ∫ z : Space3, f (-z) :=
      (integral_neg_eq_self f (volume : Measure Space3)).symm
    _ = _ := by
      apply integral_congr_ae
      apply ae_of_all
      intro z
      dsimp only [f]
      rw [sub_neg_eq_add, SchwartzMap.fourierInv_coe,
        Real.fourierInv_eq_fourier_neg, neg_neg, SchwartzMap.fourier_coe]

private theorem schwartzConv_weak (m u : 𝓢(Space3, ℂ)) (v : Spatial) :
    (∫ x : Space3, ∫ z : Space3, kernelIntegrand (schwartzKernel m) (u.toLp 2 volume) v (x,z)) =
      ⟪(schwartzConv m u).toLp 2 volume, v⟫_ℂ := by
  let w := schwartzConv m u
  change _ = ∫ x, ⟪(w.toLp 2 volume) x, v x⟫_ℂ
  apply integral_congr_ae
  filter_upwards [w.coeFn_toLp 2 volume, Measure.ae_ae_of_ae_prod
    ((quasiMeasurePreserving_add (volume : Measure Space3) volume).ae (u.coeFn_toLp 2 volume))]
    with x hx hu
  have hc : w x = ∫ z : Space3, (𝓕 m) z * u (x + z) := schwartzConv_eq m u x
  rw [RCLike.inner_apply', hx, hc, ← integral_conj, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [hu] with z hz
  simp only [kernelIntegrand, schwartzKernel, hz]

private theorem schwartzOp_toLp (m u : 𝓢(Space3, ℂ)) :
    schwartzOp m (u.toLp 2 volume) = (schwartzConv m u).toLp 2 volume := by
  apply ext_inner_right ℂ
  intro v
  rw [schwartzOp_inner_iterated m (u.toLp 2 volume) v]
  exact schwartzConv_weak m u v

private theorem schwartzOp_eq_for_multiplier (m : 𝓢(Space3, ℂ)) {B : Spatial →L[ℂ] Spatial}
    (hB : ∀ u : Spatial, (𝓕 (B u) : Spatial) =ᵐ[volume] fun k => m k * (𝓕 u : Spatial) k) :
    B = schwartzOp m := by
  ext u : 1
  have hd : DenseRange (SchwartzMap.toLpCLM ℂ (E := Space3) ℂ 2 volume) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  apply hd.induction_on (p := fun u => B u = schwartzOp m u) u
  · exact isClosed_eq B.continuous (schwartzOp m).continuous
  · intro f
    change B (f.toLp 2) = schwartzOp m (f.toLp 2)
    rw [schwartzOp_toLp]
    apply (Lp.fourierTransformₗᵢ Space3 ℂ).injective
    change (𝓕 (B (f.toLp 2)) : Spatial) = 𝓕 ((schwartzConv m f).toLp 2)
    have he : 𝓕 (schwartzConv m f) = SchwartzMap.pairing mulℂ m (𝓕 f) := by
      unfold schwartzConv
      rw [SchwartzMap.fourier_convolution, fourier_fourierInv_eq]
    rw [SchwartzMap.toLp_fourier_eq, he]
    apply Lp.ext
    filter_upwards [hB (f.toLp 2), (SchwartzMap.pairing mulℂ m (𝓕 f)).coeFn_toLp 2 volume,
      (𝓕 f).coeFn_toLp 2 volume] with k hk hw hf
    rw [hk, hw, SchwartzMap.pairing_apply_apply, SchwartzMap.toLp_fourier_eq]
    rw [hf]
    rfl


private def radialProfile (α β ε : ℝ) (s : ℝ) : ℂ :=
  (Real.smoothTransition (s / α) * radialGate α β ε s : ℝ)

private theorem radialProfile_smooth (α β ε : ℝ) : ContDiff ℝ ∞ (radialProfile α β ε) := by
  have h (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (Real.smoothTransition ∘ f) :=
    Real.smoothTransition.contDiff.comp hf
  unfold radialProfile radialGate
  exact Complex.ofRealCLM.contDiff.comp
    ((h _ (contDiff_id.div_const α)).mul ((h _ (((contDiff_id.pow 2).sub contDiff_const).div_const ε)).mul
      (h _ ((contDiff_const.sub (contDiff_id.pow 2)).div_const ε))))

private theorem radialProfile_eq {α β ε s : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hε : 0 < ε)
    (hs : 0 ≤ s) : radialProfile α β ε s = (radialGate α β ε s : ℂ) := by
  by_cases h : radialGate α β ε s = 0
  · simp [radialProfile, h]
  · have hlt := (radialGate_support hβ hε hs h).1
    rw [radialProfile, Real.smoothTransition.one_of_one_le ((le_div_iff₀ hα).mpr (by simpa using hlt.le)), one_mul]

private theorem radialProfile_support {α β ε : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hε : 0 < ε) :
    support (radialProfile α β ε) ⊆ Icc α β := by
  intro s hs
  have hpos : 0 < s := by
    by_contra! hle
    exact hs (by simp [radialProfile, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg hle hα.le)])
  have hn : radialGate α β ε s ≠ 0 := by
    intro hz
    exact hs (by simp [radialProfile, hz])
  obtain ⟨hl, hu⟩ := radialGate_support hβ hε hpos.le hn
  exact ⟨hl.le, hu.le⟩

private def radialSchwartz {α β ε : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hε : 0 < ε) : 𝓢(ℝ, ℂ) := by
  have hc : HasCompactSupport (radialProfile α β ε) := isCompact_Icc.of_isClosed_subset
    isClosed_closure (closure_minimal (radialProfile_support hα hβ hε) isClosed_Icc)
  exact hc.toSchwartzMap (radialProfile_smooth α β ε)

private def freqProfile (α β ε R : ℝ) (k : Space3) : ℂ := (radialGate α β ε (‖k‖ / R) : ℂ)

private theorem freqProfile_smooth (α β ε R : ℝ) : ContDiff ℝ ∞ (freqProfile α β ε R) := by
  have hn : ContDiff ℝ ∞ (fun k : Space3 => (‖k‖ / R) ^ 2) := by
    simp only [div_pow]
    exact (contDiff_id.norm_sq ℝ).div_const _
  unfold freqProfile radialGate
  exact Complex.ofRealCLM.contDiff.comp
    ((Real.smoothTransition.contDiff.comp ((hn.sub contDiff_const).div_const ε)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub hn).div_const ε)))

private theorem freqProfile_compact {α β ε R : ℝ} (hβ : 0 ≤ β) (hε : 0 < ε) (hR : 0 < R) :
    HasCompactSupport (freqProfile α β ε R) := by
  apply (isCompact_closedBall (0 : Space3) (β * R)).of_isClosed_subset isClosed_closure
  apply closure_minimal _ Metric.isClosed_closedBall
  intro k hk
  have hn : radialGate α β ε (‖k‖ / R) ≠ 0 := fun hz => hk (by simp [freqProfile, hz])
  have hu := (radialGate_support hβ hε (by positivity) hn).2.le
  have hkr := (div_le_iff₀ hR).mp hu
  simpa only [Metric.mem_closedBall, dist_zero_right] using hkr

private def freqSchwartz {α β ε R : ℝ} (hβ : 0 ≤ β) (hε : 0 < ε) (hR : 0 < R) : 𝓢(Space3, ℂ) :=
  (freqProfile_compact (α := α) hβ hε hR).toSchwartzMap (freqProfile_smooth α β ε R)

private theorem scaledGate_schwartz {α β ε K : ℝ} (hβ : 0 ≤ β) (hε : 0 < ε) (hK : 0 < K) :
    scaledAnnularGate α β ε K = schwartzOp (freqSchwartz (α := α) hβ hε (by positivity : 0 < K / (2 * Real.pi))) :=
  schwartzOp_eq_for_multiplier _ (scaledAnnularGate_read α β ε K)

private theorem freqSchwartz_fourier {α β ε R : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hε : 0 < ε) (hR : 0 < R)
    (z : Space3) :
    (𝓕 (freqSchwartz (α := α) hβ hε hR)) z =
      PressureFillingShortFlight.annularKernel (radialSchwartz hα hβ hε) R 0 z := by
  rw [SchwartzMap.fourier_coe, PressureFillingShortFlight.annularKernel_eq_fourier _ hR]
  have he : (freqSchwartz (α := α) hβ hε hR : Space3 → ℂ) = ReceiptFarSpatial.marked (2 * Real.pi * 0)
      (fun k => radialSchwartz hα hβ hε (‖k‖ / R)) := by
    funext k
    have h := radialProfile_eq hα hβ hε (div_nonneg (norm_nonneg k) hR.le)
    change freqProfile α β ε R k = ReceiptFarSpatial.marked (2 * Real.pi * 0)
      (fun k => radialProfile α β ε (‖k‖ / R)) k
    rw [ReceiptFarSpatial.marked, h]
    simp [freqProfile, wave]
  rw [he]


private theorem exterior_ae (r : ℝ) (u : Spatial) :
    exteriorProjection r u =ᵐ[volume] {x : Space3 | r ≤ ‖x‖}.indicator u := by
  refine (realMultiplier_ae (exteriorIndicator_measurable r) (exteriorIndicator_bound r) u).mono fun x h => ?_
  change realMultiplier (exteriorIndicator_measurable r) (exteriorIndicator_bound r) u x = _
  rw [h]
  by_cases hx : r ≤ ‖x‖ <;> simp [exteriorIndicator, hx]

private theorem interior_ae (r : ℝ) (u : Spatial) :
    ((ContinuousLinearMap.id ℂ Spatial - exteriorProjection r) u) =ᵐ[volume]
      {x : Space3 | ‖x‖ < r}.indicator u := by
  change (u - exteriorProjection r u) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_sub u (exteriorProjection r u), exterior_ae r u] with x h₁ h₂
  rw [h₁, Pi.sub_apply, h₂]
  by_cases hx : r ≤ ‖x‖
  · simp [hx, not_lt.mpr hx]
  · simp [hx, lt_of_not_ge hx]

private theorem schwartzOp_separated (m : 𝓢(Space3, ℂ)) {b ρ : ℝ} :
    ‖(exteriorProjection (b + ρ)).comp ((schwartzOp m).comp
      (ContinuousLinearMap.id ℂ Spatial - exteriorProjection b))‖ ≤
      ∫ z in {z : Space3 | ρ ≤ ‖z‖}, ‖(𝓕 m) z‖ := by
  let OI : Set (Space3 × Space3) := {q | b + ρ ≤ ‖q.1‖ ∧ ‖q.1 + q.2‖ < b}
  let S : Set Space3 := {z | ρ ≤ ‖z‖}
  let k := OI.indicator (schwartzKernel m)
  let g := S.indicator fun z => ‖(𝓕 m) z‖
  have hS : MeasurableSet S := (isClosed_le continuous_const continuous_norm).measurableSet
  have hOI : MeasurableSet OI := (isClosed_le continuous_const continuous_fst.norm).measurableSet.inter
    (isOpen_lt (continuous_fst.add continuous_snd).norm continuous_const).measurableSet
  have hk : Measurable k := (schwartzKernel_measurable m).indicator hOI
  have hg : Integrable g := (𝓕 m).integrable.norm.indicator hS
  have hkg (x z : Space3) : ‖k (x,z)‖ ≤ g z := by
    by_cases hq : (x,z) ∈ OI
    · have hz : z ∈ S := by
        have hr := norm_sub_le (x + z) z
        rw [add_sub_cancel_right] at hr
        have hx : b + ρ ≤ ‖x‖ := hq.1
        have hy : ‖x + z‖ < b := hq.2
        change ρ ≤ ‖z‖
        linarith
      simp [k, g, hq, hz, schwartzKernel]
    · have hg₀ : 0 ≤ g z := by by_cases hz : z ∈ S <;> simp [g, hz]
      simpa [k, hq] using hg₀
  have hoperator : (exteriorProjection (b + ρ)).comp ((schwartzOp m).comp
      (ContinuousLinearMap.id ℂ Spatial - exteriorProjection b)) = kernelOperator hk hg hkg := by
    ext u : 1
    apply ext_inner_right ℂ
    intro v
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    change ⟪realMultiplier (exteriorIndicator_measurable (b + ρ)) (exteriorIndicator_bound (b + ρ))
      (schwartzOp m ((ContinuousLinearMap.id ℂ Spatial - exteriorProjection b) u)), v⟫_ℂ = _
    rw [realMultiplier_inner, schwartzOp_inner, kernelOperator_inner hk hg hkg]
    apply integral_congr_ae
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Space3))
        (ν := (volume : Measure Space3))).ae (exterior_ae (b + ρ) v),
      (quasiMeasurePreserving_add (volume : Measure Space3) volume).ae (interior_ae b u)] with q hv hu
    change realMultiplier (exteriorIndicator_measurable (b + ρ)) (exteriorIndicator_bound (b + ρ)) v q.1 = _ at hv
    change (ContinuousLinearMap.id ℂ Spatial - exteriorProjection b) u (q.1 + q.2) = _ at hu
    simp only [kernelIntegrand, hv, hu]
    by_cases ho : b + ρ ≤ ‖q.1‖ <;> by_cases hi : ‖q.1 + q.2‖ < b <;> simp [k, OI, ho, hi]
  rw [hoperator, ← integral_indicator hS]
  exact kernelOperator_norm hk hg hkg

/-- A scaled outgoing annular gate has a rapid operator-norm bound
between separated interior and exterior balls. -/
theorem scaledAnnularGate_separated {α β ε b ρ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hε : 0 < ε)
    (hρ : 0 < ρ) (N : ℕ) : ∃ D ≥ 0, ∀ K ≥ 2 * Real.pi,
      ‖(exteriorProjection (b + ρ)).comp ((scaledAnnularGate α β ε K).comp
        (ContinuousLinearMap.id ℂ Spatial - exteriorProjection b))‖ ≤ D * (K ^ N)⁻¹ := by
  let χ := radialSchwartz hα hβ hε
  have hχ : support χ ⊆ Icc α β := radialProfile_support hα hβ hε
  obtain ⟨C, hC, h⟩ := PressureFillingShortFlight.annularKernel_exteriorL1 χ hα hχ hρ N
  let D := C * (2 * Real.pi) ^ N
  refine ⟨D, by dsimp [D]; positivity, ?_⟩
  intro K hK
  have hK₀ : 0 < K := (by positivity : 0 < 2 * Real.pi).trans_le hK
  let R := K / (2 * Real.pi)
  have hR : 1 ≤ R := (le_div_iff₀ (by positivity)).mpr (by simpa using hK)
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  rw [scaledGate_schwartz hβ hε hK₀]
  apply (schwartzOp_separated _).trans
  simp_rw [freqSchwartz_fourier hα hβ hε hR₀]
  refine (h R 0 hR (by simpa using (half_pos hρ).le)).2.trans_eq ?_
  dsimp [R, D]
  rw [div_pow, div_eq_mul_inv, mul_inv, inv_inv]
  ring


/-- Rapid leakage after the complete two-sided scalar frequency
sandwich, using half the spare collar for each spatial step. -/
theorem scalar_sandwich_exterior {b α β δ ε ρ A : ℝ} (hb : 0 ≤ b) (hα : 0 < α) (hβ : 0 ≤ β)
    (hε : 0 < ε) (hρ : 0 < ρ) (hA : 0 ≤ A) (N : ℕ) :
    ∃ D ≥ 0, ∀ K ≥ 2 * Real.pi, ∀ T : Spatial →L[ℂ] Spatial, ‖T‖ ≤ A →
      (∀ u v : Spatial,
        ⟪T u,v⟫_ℂ = ∫ q, kernelIntegrand (weylKernel (positiveSymbol b α β δ ε) K) u v q ∂pairVolume) →
      ‖(exteriorProjection (b + ρ)).comp
        ((scaledAnnularGate α β ε K).comp (T.comp (scaledAnnularGate α β ε K)))‖ ≤
        D * (K ^ N)⁻¹ := by
  obtain ⟨C, hC, hW⟩ := positiveSymbol_exterior (δ := δ) hb hβ hε (half_pos hρ) N
  obtain ⟨L, hL, hG⟩ := scaledAnnularGate_separated (b := b + ρ / 2) hα hβ hε (half_pos hρ) N
  refine ⟨L * A + C, by positivity, ?_⟩
  intro K hK T hT hformula
  have hK₀ : 0 < K := (by positivity : 0 < 2 * Real.pi).trans_le hK
  let Q := exteriorProjection (b + ρ)
  let P := exteriorProjection (b + ρ / 2)
  let I := ContinuousLinearMap.id ℂ Spatial - P
  let B := scaledAnnularGate α β ε K
  have hB : ‖B‖ ≤ 1 := scaledAnnularGate_norm ..
  have hQ : ‖Q‖ ≤ 1 := realMultiplier_norm (exteriorIndicator_measurable _) (exteriorIndicator_bound _)
  have hsep : ‖Q.comp (B.comp I)‖ ≤ L * (K ^ N)⁻¹ := by
    have he : b + ρ / 2 + ρ / 2 = b + ρ := by ring
    simpa only [Q, B, I, P, he] using hG K hK
  have htail : ‖P.comp T‖ ≤ C * (K ^ N)⁻¹ := hW K hK₀ T hformula
  have he : Q.comp (B.comp (T.comp B)) =
      (Q.comp (B.comp I)).comp (T.comp B) + (Q.comp B).comp ((P.comp T).comp B) := by
    ext u : 1
    simp only [ContinuousLinearMap.comp_apply, add_apply, I, sub_apply, ContinuousLinearMap.id_apply,
      map_sub, sub_add_cancel]
  have hTB : ‖T.comp B‖ ≤ A := (T.opNorm_comp_le B).trans
    (by simpa only [mul_one] using mul_le_mul hT hB (norm_nonneg B) hA)
  have hQB : ‖Q.comp B‖ ≤ 1 := (Q.opNorm_comp_le B).trans
    (by simpa only [one_mul] using mul_le_mul hQ hB (norm_nonneg B) zero_le_one)
  have hPTB : ‖(P.comp T).comp B‖ ≤ C * (K ^ N)⁻¹ := ((P.comp T).opNorm_comp_le B).trans
    (by simpa only [mul_one] using mul_le_mul htail hB (norm_nonneg B) (by positivity))
  rw [he]
  calc
    _ ≤ ‖(Q.comp (B.comp I)).comp (T.comp B)‖ + ‖(Q.comp B).comp ((P.comp T).comp B)‖ := norm_add_le _ _
    _ ≤ (L * (K ^ N)⁻¹) * A + 1 * (C * (K ^ N)⁻¹) := by
      apply add_le_add
      · exact ((Q.comp (B.comp I)).opNorm_comp_le (T.comp B)).trans
          (mul_le_mul hsep hTB (norm_nonneg _) (by positivity))
      · exact ((Q.comp B).opNorm_comp_le ((P.comp T).comp B)).trans
          (mul_le_mul hQB hPTB (norm_nonneg _) zero_le_one)
    _ = _ := by ring

theorem positiveSymbol_eq_one_of_margins {b α β δ ε : ℝ} (hε : 0 < ε) {q : Space3 × Space3}
    (hX : ε ≤ b ^ 2 - ‖q.1‖ ^ 2) (hα : ε ≤ ‖q.2‖ ^ 2 - α ^ 2)
    (hβ : ε ≤ β ^ 2 - ‖q.2‖ ^ 2) (hδ : ε ≤ ⟪q.1,q.2⟫_ℝ - δ) :
    positiveSymbol b α β δ ε q = 1 := by
  have h (x : ℝ) (hx : ε ≤ x) : Real.smoothTransition (x / ε) = 1 :=
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ hε).mpr (by simpa using hx))
  simp [positiveSymbol, radialGate, h _ hX, h _ hα, h _ hβ, h _ hδ]

end OutgoingAnnularGate

end QG.Scalar.Binding.PressureFillingSemiclassical
