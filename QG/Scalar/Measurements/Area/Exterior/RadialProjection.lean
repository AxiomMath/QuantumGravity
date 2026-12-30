import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureScreenCoordinates
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! The infrared support cutoff and the polynomial moment space in positive radial measure. -/

noncomputable section

open Filter MeasureTheory Set QG.Scalar.Laboratory
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Measurements.Area.Exterior

local notation "WhiteRadialLp" => Lp ℝ 2 areaRadialMeasure

private def infraredSet (β : ℝ) : Set (Ioi (0 : ℝ)) := Subtype.val ⁻¹' Iic β

private theorem infraredSet_measurable (β : ℝ) : MeasurableSet (infraredSet β) :=
  measurable_subtype_coe measurableSet_Iic

private theorem infraredSet_measure_lt_top (β : ℝ) : areaRadialMeasure (infraredSet β) < ∞ := by
  have e := MeasurableEmbedding.subtype_coe (measurableSet_Ioi (a := (0 : ℝ)))
  rw [Measure.comap_apply _ e.injective e.measurableSet_image' _ (infraredSet_measurable β)]
  change volume (Subtype.val '' infraredSet β) < ∞
  apply (measure_mono (t := Icc (0 : ℝ) β) ?_).trans_lt measure_Icc_lt_top
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨p.property.le, hp⟩

private theorem radialMask_memLp (β : ℝ) (f : WhiteRadialLp) :
    MemLp ((infraredSet β).indicator f) 2 areaRadialMeasure :=
  (Lp.memLp f).indicator (infraredSet_measurable β).nullMeasurableSet

private def radialMask (β : ℝ) (f : WhiteRadialLp) : WhiteRadialLp :=
  (radialMask_memLp β f).toLp ((infraredSet β).indicator f)

private theorem radialMask_ae (β : ℝ) (f : WhiteRadialLp) :
    (radialMask β f : Ioi (0 : ℝ) → ℝ) =ᵐ[areaRadialMeasure]
      (infraredSet β).indicator f :=
  (radialMask_memLp β f).coeFn_toLp

/-- Physical radial cutoff at frequency `β`, with norm at most one. -/
def radialCut (β : ℝ) : WhiteRadialLp →L[ℝ] WhiteRadialLp :=
  LinearMap.mkContinuous
    { toFun := radialMask β
      map_add' f g := by
        apply Lp.ext
        filter_upwards [radialMask_ae β (f+g), radialMask_ae β f, radialMask_ae β g,
          Lp.coeFn_add f g, Lp.coeFn_add (radialMask β f) (radialMask β g)] with p h h₁ h₂ h₃ h₄
        by_cases hp : p ∈ infraredSet β <;> simp_all [indicator_of_mem, indicator_of_notMem]
      map_smul' r f := by
        apply Lp.ext
        filter_upwards [radialMask_ae β (r • f), radialMask_ae β f, Lp.coeFn_smul r f,
          Lp.coeFn_smul r (radialMask β f)] with p h h₁ h₂ h₃
        by_cases hp : p ∈ infraredSet β <;> simp_all [indicator_of_mem, indicator_of_notMem] }
    1 (fun f => by
      rw [one_mul]
      change ‖radialMask β f‖ ≤ ‖f‖
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [radialMask_ae β f] with p hp
      rw [hp]
      by_cases h : p ∈ infraredSet β <;> simp [indicator_of_mem, indicator_of_notMem, h])

theorem radialCut_ae (β : ℝ) (f : WhiteRadialLp) :
    (radialCut β f : Ioi (0 : ℝ) → ℝ) =ᵐ[areaRadialMeasure]
      fun p => if p.val ≤ β then f p else 0 :=
  radialMask_ae β f

theorem radialCut_norm_le (β : ℝ) : ‖radialCut β‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem radialCut_cut (β : ℝ) (f : WhiteRadialLp) :
    radialCut β (radialCut β f) = radialCut β f := by
  apply Lp.ext
  filter_upwards [radialCut_ae β (radialCut β f), radialCut_ae β f] with p h hp
  by_cases hβ : p.val ≤ β <;> simp [h, hp, hβ]

theorem radialCut_inner (β : ℝ) (f g : WhiteRadialLp) :
    ⟪radialCut β f, g⟫_ℝ = ⟪f, radialCut β g⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [radialCut_ae β f, radialCut_ae β g] with p hf hg
  rw [hf, hg]
  split <;> simp

private def momentFunction (k : ℕ) (p : Ioi (0 : ℝ)) : ℝ := p.val ^ k * Real.sqrt p.val

private theorem momentFunction_memLp (β : ℝ) (k : ℕ) :
    MemLp ((infraredSet β).indicator (momentFunction k)) 2 areaRadialMeasure := by
  have hset := infraredSet_measurable β
  let μ := areaRadialMeasure.restrict (infraredSet β)
  let : IsFiniteMeasure μ := ⟨by
    dsimp [μ]
    rw [Measure.restrict_apply_univ]
    exact infraredSet_measure_lt_top β⟩
  rw [memLp_indicator_iff_restrict hset.nullMeasurableSet]
  change MemLp (momentFunction k) 2 μ
  have hmeas : Measurable (momentFunction k) :=
    (measurable_subtype_coe.pow_const k).mul (Real.continuous_sqrt.measurable.comp measurable_subtype_coe)
  apply MemLp.of_bound hmeas.aestronglyMeasurable ((max β 0)^k * Real.sqrt (max β 0))
  filter_upwards [ae_restrict_mem hset] with p hp
  have hpβ : p.val ≤ max β 0 := le_trans (show p.val ≤ β from hp) (le_max_left _ _)
  have hp₀ : 0 ≤ p.val := p.property.le
  rw [momentFunction, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul (pow_le_pow_left₀ hp₀ hpβ k) (Real.sqrt_le_sqrt hpβ) (Real.sqrt_nonneg _) (by positivity)

/-- The manuscript's `p^(-1/2) p^k` in `p² dp`, written in `L²(dp)`
coordinates by multiplying by `p`. -/
def radialMoment (β : ℝ) (k : ℕ) : WhiteRadialLp :=
  (momentFunction_memLp β k).toLp ((infraredSet β).indicator (momentFunction k))

theorem radialMoment_ae (β : ℝ) (k : ℕ) :
    (radialMoment β k : Ioi (0 : ℝ) → ℝ) =ᵐ[areaRadialMeasure]
      fun p => if p.val ≤ β then p.val ^ k * Real.sqrt p.val else 0 :=
  (momentFunction_memLp β k).coeFn_toLp

theorem radialCut_moment (β : ℝ) (k : ℕ) : radialCut β (radialMoment β k) = radialMoment β k := by
  apply Lp.ext
  filter_upwards [radialCut_ae β (radialMoment β k), radialMoment_ae β k] with p h hp
  by_cases hβ : p.val ≤ β <;> simp [h, hp, hβ]

/-- The finite radial polynomial subspace in one retained angular row. -/
def radialMomentSpace (β : ℝ) (M : ℕ) : Submodule ℝ WhiteRadialLp :=
  Submodule.span ℝ (Set.range fun k : Fin (M+1) => radialMoment β k)

instance (β : ℝ) (M : ℕ) : FiniteDimensional ℝ (radialMomentSpace β M) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

theorem radialMomentSpace_finrank (β : ℝ) (M : ℕ) :
    Module.finrank ℝ (radialMomentSpace β M) ≤ M + 1 := by
  unfold radialMomentSpace
  exact (finrank_range_le_card (R := ℝ) (fun k : Fin (M+1) => radialMoment β k)).trans_eq (Fintype.card_fin _)

theorem radialMoment_mem {β : ℝ} {M k : ℕ} (hk : k ≤ M) :
    radialMoment β k ∈ radialMomentSpace β M :=
  Submodule.subset_span (Set.mem_range_self (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (M+1)))

theorem radialCut_eq_self_of_mem {β : ℝ} {M : ℕ} {f : WhiteRadialLp}
    (hf : f ∈ radialMomentSpace β M) : radialCut β f = f := by
  have hh : radialMomentSpace β M ≤ (radialCut β - ContinuousLinearMap.id ℝ _).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    simp [radialCut_moment]
  have h := LinearMap.mem_ker.mp (hh hf)
  change radialCut β f - f = 0 at h
  exact sub_eq_zero.mp h

/-- Orthogonal projection on the retained radial moments of one row. -/
def radialMomentProjection (β : ℝ) (M : ℕ) : WhiteRadialLp →L[ℝ] WhiteRadialLp :=
  (radialMomentSpace β M).starProjection

theorem radialMomentProjection_norm_le (β : ℝ) (M : ℕ) : ‖radialMomentProjection β M‖ ≤ 1 :=
  Submodule.starProjection_norm_le _

theorem radialCut_momentProjection (β : ℝ) (M : ℕ) (f : WhiteRadialLp) :
    radialCut β (radialMomentProjection β M f) = radialMomentProjection β M f :=
  radialCut_eq_self_of_mem ((radialMomentSpace β M).starProjection_apply_mem f)

theorem radialMomentProjection_cut (β : ℝ) (M : ℕ) (f : WhiteRadialLp) :
    radialMomentProjection β M (radialCut β f) = radialMomentProjection β M f := by
  apply (radialMomentSpace β M).eq_starProjection_of_mem_of_inner_eq_zero
    ((radialMomentSpace β M).starProjection_apply_mem f)
  intro g hg
  have hCut := radialCut_eq_self_of_mem hg
  rw [inner_sub_left, radialCut_inner, hCut, ← inner_sub_left]
  exact (radialMomentSpace β M).starProjection_inner_eq_zero f g hg

theorem radialMoment_inner (β : ℝ) (k : ℕ) (f : WhiteRadialLp) :
    ⟪radialMoment β k, f⟫_ℝ =
      ∫ p, if p.val ≤ β then p.val ^ k * (Real.sqrt p.val * f p) else 0 ∂areaRadialMeasure := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [radialMoment_ae β k] with p hp
  rw [hp, RCLike.inner_apply]
  split <;> simp [mul_assoc, mul_comm]

theorem radialCut_moment_inner (β : ℝ) (k : ℕ) (f : WhiteRadialLp) :
    ⟪radialMoment β k, radialCut β f⟫_ℝ = ⟪radialMoment β k, f⟫_ℝ := by
  rw [radialMoment_inner, radialMoment_inner]
  apply integral_congr_ae
  filter_upwards [radialCut_ae β f] with p hp
  by_cases hβ : p.val ≤ β <;> simp [hp, hβ]

theorem radialMomentProjection_residual {β : ℝ} {M k : ℕ} (hk : k ≤ M) (f : WhiteRadialLp) :
    ⟪radialMoment β k, radialCut β f - radialMomentProjection β M f⟫_ℝ = 0 := by
  rw [inner_sub_right, radialCut_moment_inner]
  rw [← inner_sub_right]
  rw [real_inner_comm]
  exact (radialMomentSpace β M).starProjection_inner_eq_zero f _ (radialMoment_mem hk)

end QG.Scalar.Measurements.Area.Exterior
