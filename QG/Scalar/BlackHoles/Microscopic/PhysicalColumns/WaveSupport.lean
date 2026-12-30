import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.WaveTimeProjection
import QG.Scalar.Scattering.Radial.RadialProduct

/-! The time cut is supported on the taper and acts by the same radial
projection in each angular or spectator fibre. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.Scalar.Scattering
open scoped InnerProductSpace

namespace QG.Scalar.Microscopic

theorem sharpWaveCut_null {H : Hilbert} {A : Op H} (hA : IsSelfAdjoint A)
    {a : ℝ} (ha : 0 < a) {v : H.E} (hv : A v = 0) :
    sharpWaveCut A a v = 0 := by
  let P := sharpWaveCut A a
  have he : A (P v) = 0 := by
    have h := DFunLike.congr_fun (sharpWaveCut_commutes hA a).eq v
    change P (A v) = A (P v) at h
    rw [hv, map_zero] at h
    exact h.symm
  have h := sharpWaveCut_right hA a v
  change a * ‖P v‖ ^ 2 ≤ (⟪P v, A (P v)⟫_ℂ).re at h
  rw [he, inner_zero_right, Complex.zero_re] at h
  by_contra hn
  exact (not_lt_of_ge h) (mul_pos ha (pow_pos (norm_pos_iff.mpr hn) _))

theorem timeSelector_null_of_taper {χ : ℝ → ℂ} (hχ : Measurable χ)
    (hbound : ∀ t, ‖χ t‖ ≤ 1) (t : ℝ) {v : LineL2}
    (hv : lineTaper hχ hbound v = 0) : timeSelector hχ hbound t v = 0 := by
  apply sharpWaveCut_null (speedOperator_positive hχ hbound t).isSelfAdjoint (by norm_num)
  unfold speedOperator
  change (timeWindow hχ hbound t).adjoint (timeWindow hχ hbound t v) = 0
  rw [show timeWindow hχ hbound t v = 0 by simp [timeWindow, hv], map_zero]

theorem timeSelector_taper_supported {χ : ℝ → ℂ} (hχ : Measurable χ)
    (hbound : ∀ t, ‖χ t‖ ≤ 1) (t : ℝ) (v : LineL2) :
    ∀ᵐ u ∂volume, χ u = 0 → timeSelector hχ hbound t v u = 0 := by
  let f := timeSelector hχ hbound t v
  let e : Set ℝ := {u | χ u = 0}
  have he : MeasurableSet e := hχ (measurableSet_singleton 0)
  let g := (Lp.memLp f).indicator he.nullMeasurableSet
  let w := g.toLp (e.indicator (f : ℝ → ℂ))
  have hw : (w : ℝ → ℂ) =ᵐ[volume] e.indicator f := MemLp.coeFn_toLp _
  have hz : lineTaper hχ hbound w = 0 := by
    apply Lp.ext
    filter_upwards [lineTaper_ae hχ hbound w, hw, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)]
      with u hq hw₁ h₀
    rw [hq, hw₁, h₀]
    by_cases hu : u ∈ e
    · have hh : χ u = 0 := hu
      simp [hh]
    · simp [Set.indicator_of_notMem hu]
  let P := timeSelector hχ hbound t
  have hn : P w = 0 := timeSelector_null_of_taper hχ hbound t hz
  have hin : ⟪w, f⟫_ℂ = 0 := by
    change ⟪w, P v⟫_ℂ = 0
    rw [← P.adjoint_inner_left,
      (timeSelector_project hχ hbound t).isSelfAdjoint.adjoint_eq, hn, inner_zero_left]
  have hwf : ⟪w, w⟫_ℂ = ⟪w, f⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hw] with u hu
    rw [hu]
    by_cases hu' : u ∈ e
    · rw [Set.indicator_of_mem hu']
    · rw [Set.indicator_of_notMem hu', inner_zero_left, inner_zero_left]
  have hw₀ : w = 0 := inner_self_eq_zero.mp (hwf.trans hin)
  filter_upwards [hw, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with u hu h₀ hχ₀
  rwa [hw₀, h₀, Set.indicator_of_mem (show u ∈ e from hχ₀), eq_comm] at hu

section Fibres

variable {X : Type} [MeasurableSpace X] (μ : Measure X)

private abbrev ProductSpace := Lp ℂ 2 (μ.prod (volume : Measure ℝ))

private theorem radialProductOperator_orthogonal
    (P : LineL2 →L[ℂ] LineL2) (hP : IsStarProjection P) :
    IsStarProjection (radialProductOperator μ P) := by
  let B := radialProductOperator μ P
  have hf (v : ProductSpace μ) :
      radialFubini μ (B v) = P.compLpL 2 μ (radialFubini μ v) :=
    (radialFubini μ).apply_symm_apply _
  refine ⟨?_, ContinuousLinearMap.isSelfAdjoint_iff'.mpr ?_⟩
  · ext v : 1
    apply (radialFubini μ).injective
    change radialFubini μ (B (B v)) = radialFubini μ (B v)
    rw [hf, hf]
    apply Lp.ext
    filter_upwards [P.coeFn_compLpL (p := 2) (μ := μ) (P.compLpL 2 μ (radialFubini μ v)),
      P.coeFn_compLpL (p := 2) (μ := μ) (radialFubini μ v)] with x h₁ h₂
    rw [h₁, h₂]
    exact DFunLike.congr_fun hP.isIdempotentElem.eq _
  · apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_left ℂ
    intro u
    rw [B.adjoint_inner_right]
    change ⟪B u, v⟫_ℂ = ⟪u, B v⟫_ℂ
    rw [← (radialFubini μ).inner_map_map, ← (radialFubini μ).inner_map_map u,
      hf, hf, L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [P.coeFn_compLpL (p := 2) (μ := μ) (radialFubini μ u),
      P.coeFn_compLpL (p := 2) (μ := μ) (radialFubini μ v)] with x h₁ h₂
    rw [h₁, h₂, ← P.adjoint_inner_right, hP.isSelfAdjoint.adjoint_eq]

/-- The same half-threshold time cut on the full product, with arbitrary
spectators and with no truncation to a finite angular list. -/
def timeProductSelector {χ : ℝ → ℂ} (hχ : Measurable χ)
    (hbound : ∀ t, ‖χ t‖ ≤ 1) (t : ℝ) : ProductSpace μ →L[ℂ] ProductSpace μ :=
  radialProductOperator μ (timeSelector hχ hbound t)

theorem timeProductSelector_project {χ : ℝ → ℂ} (hχ : Measurable χ)
    (hbound : ∀ t, ‖χ t‖ ≤ 1) (t : ℝ) :
    IsStarProjection (timeProductSelector μ hχ hbound t) :=
  radialProductOperator_orthogonal μ _ (timeSelector_project hχ hbound t)

theorem timeProductSelector_section {χ : ℝ → ℂ} (hχ : Measurable χ)
    (hbound : ∀ t, ‖χ t‖ ≤ 1) (t : ℝ) (v : ProductSpace μ) :
    ∀ᵐ y ∂μ, radialSection (timeProductSelector μ hχ hbound t v) y =
      timeSelector hχ hbound t (radialSection v y) :=
  ae_radialProductOperator_section _ _

end Fibres

end QG.Scalar.Microscopic
