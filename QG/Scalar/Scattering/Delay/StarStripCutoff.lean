import QG.Scalar.Scattering.Delay.StarStripAssembly

/-! Smooth localization for the constant-width part of the strip construction. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ContDiff ENNReal
namespace QG.Scalar.Scattering
open ScalarModel QG.Canonical.LogMass

private theorem cutoffRadius_exists (ϑ : Cutoff) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ z, ϑ.value z ≠ 0 → |z| < ρ := by
  have hs : IsCompact (tsupport ϑ.value) :=
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).of_isClosed_subset isClosed_closure
      (ϑ.support.trans Ioo_subset_Icc_self)
  have hzero : (0 : ℝ) ∈ tsupport ϑ.value := by
    apply subset_closure
    simp [Function.mem_support, ϑ.near_zero.self_of_nhds]
  obtain ⟨z, hz, hmax⟩ := hs.exists_isMaxOn ⟨0, hzero⟩ continuous_abs.continuousOn
  have hz₁ : |z| < 1 := abs_lt.mpr (ϑ.support hz)
  refine ⟨(|z| + 1) / 2, by linarith [abs_nonneg z], by linarith, fun y hy => ?_⟩
  exact lt_of_le_of_lt (hmax (subset_closure hy)) (by linarith)

/-- The cutoff vanishes beyond this radius, which is strictly below one. -/
def starCutoffRadius (ϑ : Cutoff) : ℝ := (cutoffRadius_exists ϑ).choose

theorem starCutoffRadius_pos (ϑ : Cutoff) : 0 < starCutoffRadius ϑ :=
  (cutoffRadius_exists ϑ).choose_spec.1

theorem starCutoffRadius_lt_one (ϑ : Cutoff) : starCutoffRadius ϑ < 1 :=
  (cutoffRadius_exists ϑ).choose_spec.2.1

theorem kernel_near_of_ne (ϑ : Cutoff) {w : Option ℝ} (hw : WidthValid w)
    {x y : ℝ} (h : kernel ϑ w x y ≠ 0) : |x - y| < starCutoffRadius ϑ := by
  obtain ⟨hpos, hle⟩ := effectiveWidth_bounds hw x y
  have hv : ϑ.value ((x - y) / effectiveWidth w x y) ≠ 0 := by
    intro hz
    exact h (by simp [kernel, hz])
  have harg := (cutoffRadius_exists ϑ).choose_spec.2.2 _ hv
  change |(x - y) / effectiveWidth w x y| < starCutoffRadius ϑ at harg
  rw [abs_div, abs_of_pos hpos, div_lt_iff₀ hpos] at harg
  exact harg.trans_le (mul_le_of_le_one_right (starCutoffRadius_pos ϑ).le hle)

/-- The input cutoff fits in the three enlarged strips and equals one at
every input point coupled by either radial kernel. -/
def starStripCutoff (ϑ : Cutoff) (k : ℤ) (y : ℝ) : ℝ :=
  let ρ := starCutoffRadius ϑ
  Real.smoothTransition ((y - ((k : ℝ) - 1)) / (1 - ρ)) *
    Real.smoothTransition (((k : ℝ) + 2 - y) / (1 - ρ))

theorem starStripCutoff_smooth (ϑ : Cutoff) (k : ℤ) :
    ContDiff ℝ ∞ (starStripCutoff ϑ k) := by
  unfold starStripCutoff
  dsimp only
  fun_prop

theorem starStripCutoff_bounds (ϑ : Cutoff) (k : ℤ) (y : ℝ) :
    starStripCutoff ϑ k y ∈ Icc (0 : ℝ) 1 := by
  unfold starStripCutoff
  dsimp only
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
      (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul _)⟩

theorem starStripCutoff_zero (ϑ : Cutoff) (k : ℤ) (y : ℝ) (hy : y ∉ starStripInput k) :
    starStripCutoff ϑ k y = 0 := by
  have hρ := starCutoffRadius_lt_one ϑ
  change ¬((k : ℝ) - 1 ≤ y ∧ y < (k : ℝ) + 2) at hy
  rw [not_and_or, not_le, not_lt] at hy
  rcases hy with hl | hr
  · rw [starStripCutoff, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), zero_mul]
  · rw [starStripCutoff, Real.smoothTransition.zero_of_nonpos
      (x := (((k : ℝ) + 2 - y) / (1 - starCutoffRadius ϑ)))
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), mul_zero]

theorem starStripCutoff_one (ϑ : Cutoff) {k : ℤ} {x y : ℝ} (hx : x ∈ starStrip k)
    (hxy : |x - y| < starCutoffRadius ϑ) : starStripCutoff ϑ k y = 1 := by
  have hh : 0 < 1 - starCutoffRadius ϑ := sub_pos.mpr (starCutoffRadius_lt_one ϑ)
  obtain ⟨hl, hr⟩ := abs_lt.mp hxy
  have h₁ : 1 ≤ (y - ((k : ℝ) - 1)) / (1 - starCutoffRadius ϑ) := by
    rw [le_div_iff₀ hh, one_mul]
    linarith [hx.1]
  have h₂ : 1 ≤ ((k : ℝ) + 2 - y) / (1 - starCutoffRadius ϑ) := by
    rw [le_div_iff₀ hh, one_mul]
    linarith [hx.2]
  rw [starStripCutoff, Real.smoothTransition.one_of_one_le h₁,
    Real.smoothTransition.one_of_one_le h₂, one_mul]

theorem kernel_mul_starStripCutoff (ϑ : Cutoff) {k : ℤ} {x y : ℝ} {w : Option ℝ}
    (hw : WidthValid w) (hx : x ∈ starStrip k) :
    kernel ϑ w x y * starStripCutoff ϑ k y = kernel ϑ w x y := by
  by_cases h : kernel ϑ w x y = 0
  · simp [h]
  · rw [starStripCutoff_one ϑ hx (kernel_near_of_ne ϑ hw h), mul_one]

private theorem thinner_memLp {μ ν : Measure ℝ} (h : μ ≤ ν) (u : StarFibre ν) : MemLp u 2 μ :=
  MemLp.mono_measure h (Lp.memLp u)

private def starFibreRestrictLinear {μ ν : Measure ℝ} (h : μ ≤ ν) :
    StarFibre ν →ₗ[ℂ] StarFibre μ where
  toFun u := (thinner_memLp h u).toLp _
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(thinner_memLp h (u + v)).coeFn_toLp, (thinner_memLp h u).coeFn_toLp,
      (thinner_memLp h v).coeFn_toLp, (Lp.coeFn_add u v).filter_mono (ae_mono h),
      Lp.coeFn_add ((thinner_memLp h u).toLp _) ((thinner_memLp h v).toLp _)] with x h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₅, Pi.add_apply, h₂, h₃, h₄, Pi.add_apply]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [(thinner_memLp h (c • u)).coeFn_toLp, (thinner_memLp h u).coeFn_toLp,
      (Lp.coeFn_smul c u).filter_mono (ae_mono h), Lp.coeFn_smul c ((thinner_memLp h u).toLp _)]
      with x h₁ h₂ h₃ h₄
    simp only [RingHom.id_apply]
    rw [h₁, h₄, Pi.smul_apply, h₂, h₃, Pi.smul_apply]

/-- Read the same (L^2) representative with a smaller measure. -/
def starFibreRestrict {μ ν : Measure ℝ} (h : μ ≤ ν) :
    StarFibre ν →L[ℂ] StarFibre μ :=
  (starFibreRestrictLinear h).mkContinuous 1 fun u => by
    change ‖(thinner_memLp h u).toLp _‖ ≤ 1 * ‖u‖
    rw [one_mul, Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u) (eLpNorm_mono_measure u h)

theorem starFibreRestrict_ae {μ ν : Measure ℝ} (h : μ ≤ ν) (u : StarFibre ν) :
    starFibreRestrict h u =ᵐ[μ] u :=
  (thinner_memLp h u).coeFn_toLp

theorem starFibreRestrict_norm_le {μ ν : Measure ℝ} (h : μ ≤ ν) (u : StarFibre ν) :
    ‖starFibreRestrict h u‖ ≤ ‖u‖ := by
  rw [show ‖starFibreRestrict h u‖ = (eLpNorm u 2 μ).toReal from Lp.norm_toLp _ (thinner_memLp h u),
    Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u) (eLpNorm_mono_measure u h)

private theorem stripMul_memLp (ϑ : Cutoff) (k : ℤ) (u : StarFibre volume) :
    MemLp (fun x => (starStripCutoff ϑ k x : ℂ) * u x) 2 volume :=
  (Lp.memLp u).of_le_mul
    ((Complex.continuous_ofReal.comp (starStripCutoff_smooth ϑ k).continuous).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable u)) (c := 1) (Eventually.of_forall fun x => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (starStripCutoff_bounds ϑ k x).1]
        exact mul_le_mul_of_nonneg_right (starStripCutoff_bounds ϑ k x).2 (norm_nonneg _))

private def starStripMulLinear (ϑ : Cutoff) (k : ℤ) : StarFibre volume →ₗ[ℂ] StarFibre volume where
  toFun u := (stripMul_memLp ϑ k u).toLp _
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(stripMul_memLp ϑ k (u + v)).coeFn_toLp, (stripMul_memLp ϑ k u).coeFn_toLp,
      (stripMul_memLp ϑ k v).coeFn_toLp, Lp.coeFn_add u v,
      Lp.coeFn_add ((stripMul_memLp ϑ k u).toLp _) ((stripMul_memLp ϑ k v).toLp _)] with x h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₅, Pi.add_apply, h₂, h₃, h₄, Pi.add_apply, mul_add]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [(stripMul_memLp ϑ k (c • u)).coeFn_toLp, (stripMul_memLp ϑ k u).coeFn_toLp,
      Lp.coeFn_smul c u, Lp.coeFn_smul c ((stripMul_memLp ϑ k u).toLp _)] with x h₁ h₂ h₃ h₄
    simp only [RingHom.id_apply]
    rw [h₁, h₄, Pi.smul_apply, h₂, h₃, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]

private theorem starStripMulLinear_bound (ϑ : Cutoff) (k : ℤ) (u : StarFibre volume) :
    ‖starStripMulLinear ϑ k u‖ ≤ ‖starFibreRestrict (μ := starStripInputMeasure k)
      Measure.restrict_le_self u‖ := by
  let s := starStripInput k
  let R := starFibreRestrict (μ := starStripInputMeasure k) Measure.restrict_le_self u
  have h₁ : starMass volume (starStripMulLinear ϑ k u) =
      starMass volume (fun x => (starStripCutoff ϑ k x : ℂ) * u x) := by
    exact lintegral_congr_ae ((stripMul_memLp ϑ k u).coeFn_toLp.mono fun _ hx =>
      congrArg (fun z : ℂ => ENNReal.ofReal (‖z‖ ^ 2)) hx)
  have h₂ : starMass (starStripInputMeasure k) R = starMass (starStripInputMeasure k) u :=
    lintegral_congr_ae ((starFibreRestrict_ae Measure.restrict_le_self u).mono fun _ hx =>
      congrArg (fun z : ℂ => ENNReal.ofReal (‖z‖ ^ 2)) hx)
  have hle : starMass volume (starStripMulLinear ϑ k u) ≤ starMass (starStripInputMeasure k) R := by
    rw [h₁, h₂]
    unfold starMass starStripInputMeasure
    rw [← lintegral_indicator (show MeasurableSet (starStripInput k) from measurableSet_Ico)]
    apply lintegral_mono
    intro x
    change ENNReal.ofReal (‖(starStripCutoff ϑ k x : ℂ) * u x‖ ^ 2) ≤ _
    by_cases hx : x ∈ starStripInput k
    · rw [indicator_of_mem hx]
      apply ENNReal.ofReal_le_ofReal
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (starStripCutoff_bounds ϑ k x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (starStripCutoff_bounds ϑ k x).2
    · rw [indicator_of_notMem hx, starStripCutoff_zero ϑ k x hx]
      simp
  rw [starMass_eq, starMass_eq] at hle
  apply le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
  exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hle

/-- Multiply by the smooth input cutoff for the frozen-width operator. -/
def starStripMul (ϑ : Cutoff) (k : ℤ) : StarFibre volume →L[ℂ] StarFibre volume :=
  (starStripMulLinear ϑ k).mkContinuous 1 fun u => by
    rw [one_mul]
    exact (starStripMulLinear_bound ϑ k u).trans (starFibreRestrict_norm_le _ u)

theorem starStripMul_norm_le (ϑ : Cutoff) (k : ℤ) (u : StarFibre volume) :
    ‖starStripMul ϑ k u‖ ≤ ‖starFibreRestrict (μ := starStripInputMeasure k)
      Measure.restrict_le_self u‖ := starStripMulLinear_bound ϑ k u

theorem starStripMul_ae (ϑ : Cutoff) (k : ℤ) (u : StarFibre volume) :
    starStripMul ϑ k u =ᵐ[volume] fun y => (starStripCutoff ϑ k y : ℂ) * u y :=
  (stripMul_memLp ϑ k u).coeFn_toLp


end QG.Scalar.Scattering
