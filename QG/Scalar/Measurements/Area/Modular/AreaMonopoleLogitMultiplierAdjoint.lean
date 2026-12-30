import QG.Scalar.Measurements.Area.Modular.AreaMonopoleLogitPolar

/-! A maximal real multiplication graph is characterized by its adjoint pairing. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel Set
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Laboratory

private abbrev Freq (c : Constants) := Lp ℂ 2 (areaMonopoleLogitMeasure c)

open private volume_ac measure_ac_volume from QG.Scalar.Measurements.Area.Modular.AreaMonopoleLogitTomita
open private half_continuous delta_continuous half_pos from QG.Scalar.Measurements.Area.Modular.AreaMonopoleLogitPolar

private theorem lp_inner_integral {μ : Measure ℝ} (u v : Lp ℂ 2 μ) :
    ⟪u, v⟫_ℂ = ∫ p, conj (u p) * v p ∂μ := by
  simp only [L2.inner_def, RCLike.inner_apply']

private theorem lp_integrable_product {μ : Measure ℝ} (u v : Lp ℂ 2 μ) :
    Integrable (fun p => conj (u p) * v p) μ := by
  simpa only [RCLike.inner_apply'] using (L2.integrable_inner (𝕜 := ℂ) u v)

private theorem mul_ae_congr {μ : Measure ℝ} (m : ℝ → ℝ) {u v : ℝ → ℂ} (h : u =ᵐ[μ] v) :
    areaMonopoleLogitMul m u =ᵐ[μ] areaMonopoleLogitMul m v := by
  filter_upwards [h] with p hp
  simp only [areaMonopoleLogitMul, hp]

private theorem mul_memLp_of_bound {μ : Measure ℝ} {m : ℝ → ℝ}
    (hm : Continuous m) {C : ℝ} (hC : ∀ p, |m p| ≤ C) (u : Lp ℂ 2 μ) :
    MemLp (areaMonopoleLogitMul m u) 2 μ := by
  have hMeas : AEStronglyMeasurable (areaMonopoleLogitMul m u) μ :=
    (Complex.continuous_ofReal.comp hm).aestronglyMeasurable.mul (Lp.aestronglyMeasurable u)
  refine (Lp.memLp u).of_le_mul (c := C) hMeas (ae_of_all _ fun p => ?_)
  rw [areaMonopoleLogitMul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hC p) (norm_nonneg _)

private def testDenom (m : ℝ → ℝ) (p : ℝ) : ℝ := 1 + (m p)^2

private theorem testDenom_pos (m : ℝ → ℝ) (p : ℝ) : 0 < testDenom m p :=
  add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)

private theorem testRatios_memLp {μ : Measure ℝ} {m : ℝ → ℝ} (hm : Continuous m)
    (u : Lp ℂ 2 μ) :
    MemLp (areaMonopoleLogitMul (fun p => 1 / testDenom m p) u) 2 μ ∧
      MemLp (areaMonopoleLogitMul (fun p => m p / testDenom m p) u) 2 μ ∧
      MemLp (areaMonopoleLogitMul (fun p => (m p)^2 / testDenom m p) u) 2 μ := by
  have hc : Continuous (testDenom m) := continuous_const.add (hm.pow 2)
  have hh (p : ℝ) : testDenom m p ≠ 0 := (testDenom_pos m p).ne'
  refine ⟨mul_memLp_of_bound (continuous_const.div hc hh) (C := 1) (fun p => ?_) u,
    mul_memLp_of_bound (hm.div hc hh) (C := 1) (fun p => ?_) u,
    mul_memLp_of_bound ((hm.pow 2).div hc hh) (C := 1) (fun p => ?_) u⟩ <;>
    simp only [Pi.div_apply, Pi.pow_apply] <;>
    rw [abs_div, abs_of_pos (testDenom_pos m p), div_le_one (testDenom_pos m p)]
  · rw [abs_one]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · unfold testDenom
    rw [← sq_abs (m p)]
    nlinarith [sq_nonneg (|m p| - 1)]
  · rw [abs_of_nonneg (sq_nonneg _)]
    exact le_add_of_nonneg_left zero_le_one

private theorem regularized_test_memLp {μ : Measure ℝ} {m : ℝ → ℝ}
    (hm : Continuous m) (u z : Lp ℂ 2 μ) :
    let d := fun p => (m p : ℂ) * u p - z p
    let y := fun p => d p / (testDenom m p : ℂ)
    MemLp y 2 μ ∧ MemLp (areaMonopoleLogitMul m y) 2 μ := by
  dsimp only
  obtain ⟨_, hu₁, hu₂⟩ := testRatios_memLp hm u
  obtain ⟨hz₀, hz₁, _⟩ := testRatios_memLp hm z
  constructor
  · apply (hu₁.sub hz₀).ae_eq
    apply ae_of_all
    intro p
    simp only [areaMonopoleLogitMul, Pi.sub_apply, Complex.ofReal_div, Complex.ofReal_one]
    ring
  · apply (hu₂.sub hz₁).ae_eq
    apply ae_of_all
    intro p
    simp only [areaMonopoleLogitMul, Pi.sub_apply, Complex.ofReal_div, Complex.ofReal_pow]
    ring

/-- The maximal multiplier graph is the adjoint graph in the ordinary
inner-product pairing, with no boundedness premise on the multiplier. -/
theorem areaMonopoleLogitMulGraph_adjoint_iff (c : Constants) {m : ℝ → ℝ}
    (hm : Continuous m) (u z : Freq c) :
    (∀ y b : Freq c, (y, b) ∈ areaMonopoleLogitMulGraph c m →
        ⟪b, u⟫_ℂ = ⟪y, z⟫_ℂ) ↔
      (u, z) ∈ areaMonopoleLogitMulGraph c m := by
  let μ := areaMonopoleLogitMeasure c
  constructor
  · intro h
    let d := fun p => (m p : ℂ) * u p - z p
    let f := fun p => d p / (testDenom m p : ℂ)
    have hf : MemLp f 2 μ ∧ MemLp (areaMonopoleLogitMul m f) 2 μ :=
      regularized_test_memLp hm u z
    let y := hf.1.toLp f
    let b := hf.2.toLp (areaMonopoleLogitMul m f)
    have hy : (⇑y : ℝ → ℂ) =ᵐ[μ] f := hf.1.coeFn_toLp
    have hb : (⇑b : ℝ → ℂ) =ᵐ[μ] areaMonopoleLogitMul m f := hf.2.coeFn_toLp
    have hmem : (y, b) ∈ areaMonopoleLogitMulGraph c m :=
      (volume_ac c).ae_eq (hb.trans (mul_ae_congr m hy.symm))
    have hEq := h y b hmem
    rw [lp_inner_integral, lp_inner_integral] at hEq
    have h₁ : (fun p => conj (b p) * u p) =ᵐ[μ] (fun p => conj (f p) * ((m p : ℂ) * u p)) := by
      filter_upwards [hb] with p hp
      rw [hp, areaMonopoleLogitMul, map_mul, Complex.conj_ofReal]
      ring
    have h₂ : (fun p => conj (y p) * z p) =ᵐ[μ] (fun p => conj (f p) * z p) := by
      filter_upwards [hy] with p hp using by rw [hp]
    rw [integral_congr_ae h₁, integral_congr_ae h₂] at hEq
    have hi₁ := (lp_integrable_product b u).congr h₁
    have hi₂ := (lp_integrable_product y z).congr h₂
    let R := fun p => ‖d p‖^2 / testDenom m p
    have he (p : ℝ) : conj (f p) * d p = (R p : ℂ) := by
      dsimp only [f, R]
      rw [map_div₀, Complex.conj_ofReal, Complex.ofReal_div, Complex.ofReal_pow, ← Complex.conj_mul']
      ring
    have hA : (fun p => conj (f p) * ((m p : ℂ) * u p) - conj (f p) * z p) =
        fun p => (R p : ℂ) := by
      funext p
      rw [← mul_sub]
      exact he p
    have hInt : Integrable (fun p => (R p : ℂ)) μ := by
      rw [← hA]
      exact hi₁.sub hi₂
    have hZero : (∫ p, (R p : ℂ) ∂μ) = 0 := by
      rw [← hA, integral_sub hi₁ hi₂, hEq, sub_self]
    have hR : Integrable R μ := Complex.reCLM.integrable_comp hInt
    have hZeroR : ∫ p, R p ∂μ = 0 := by
      simpa only [integral_complex_ofReal, Complex.ofReal_eq_zero] using hZero
    have h0 := (integral_eq_zero_iff_of_nonneg (f := R)
      (fun p => div_nonneg (sq_nonneg _) (testDenom_pos m p).le) hR).1 hZeroR
    apply (volume_ac c).ae_eq
    filter_upwards [h0] with p hp
    change ‖d p‖^2 / testDenom m p = 0 at hp
    have hd : d p = 0 := by
      simpa [div_eq_zero_iff, (testDenom_pos m p).ne'] using hp
    exact (sub_eq_zero.mp hd).symm
  · intro hz y b hb
    rw [lp_inner_integral, lp_inner_integral]
    apply integral_congr_ae
    filter_upwards [(measure_ac_volume c).ae_eq hz, (measure_ac_volume c).ae_eq hb]
      with p hzp hbp
    rw [hbp, hzp, areaMonopoleLogitMul, areaMonopoleLogitMul, map_mul, Complex.conj_ofReal]
    ring

/-- The maximal graph of a continuous real multiplier is closed. -/
theorem areaMonopoleLogitMulGraph_isClosed (c : Constants) {m : ℝ → ℝ} (hm : Continuous m) :
    IsClosed (areaMonopoleLogitMulGraph c m) := by
  have he : areaMonopoleLogitMulGraph c m = ⋂ a : {a : Freq c × Freq c //
      a ∈ areaMonopoleLogitMulGraph c m},
      {z : Freq c × Freq c | ⟪a.val.2, z.1⟫_ℂ = ⟪a.val.1, z.2⟫_ℂ} := by
    ext ⟨u, z⟩
    simp only [mem_iInter, mem_ofPred_eq]
    exact (areaMonopoleLogitMulGraph_adjoint_iff c hm u z).symm.trans
      ⟨fun h a => h _ _ a.property, fun h y b hb => h ⟨(y, b), hb⟩⟩
  rw [he]
  exact isClosed_iInter fun a => isClosed_eq (by fun_prop) (by fun_prop)

/-- The maximal half-power and modular multiplication graphs have dense
domains in the ordinary covariance space. -/
theorem areaMonopoleLogitMulGraph_dense_domain (c : Constants) {m : ℝ → ℝ} (hm : Continuous m) :
    Dense {u : Freq c | ∃ v, (u, v) ∈ areaMonopoleLogitMulGraph c m} := by
  apply (Lp.dense_hasCompactSupport_contDiff (μ := areaMonopoleLogitMeasure c)
    (F := ℂ) (p := 2) ENNReal.ofNat_ne_top).mono
  rintro u ⟨f, hu, hfC, hfS⟩
  apply (areaMonopoleLogitMulGraph_domain c m u).2
  have hC : HasCompactSupport (areaMonopoleLogitMul m f) := hfC.mul_left
  have hM : Continuous (areaMonopoleLogitMul m f) :=
    (Complex.continuous_ofReal.comp hm).mul hfS.continuous
  exact (hM.memLp_of_hasCompactSupport hC).ae_eq (mul_ae_congr m hu.symm)

/-- A nonnegative real multiplier is positive in the quadratic-form sense. -/
theorem areaMonopoleLogitMulGraph_nonneg (c : Constants) {m : ℝ → ℝ}
    (hm : ∀ p, 0 ≤ m p) {u v : Freq c} (h : (u, v) ∈ areaMonopoleLogitMulGraph c m) :
    0 ≤ (⟪u, v⟫_ℂ).re := by
  rw [lp_inner_integral]
  change 0 ≤ RCLike.re (∫ p, conj (u p) * v p ∂areaMonopoleLogitMeasure c)
  rw [← integral_re (lp_integrable_product u v)]
  refine integral_nonneg_of_ae ?_
  filter_upwards [(measure_ac_volume c).ae_eq h] with p hp
  change 0 ≤ (conj (u p) * v p).re
  rw [hp, areaMonopoleLogitMul, ← mul_left_comm, Complex.conj_mul', ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_nonneg (hm p) (sq_nonneg _)

end QG.Scalar.Laboratory
