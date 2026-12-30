import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalWaveProjection
import QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinLineIntensity

/-! Smooth physical line intensities integrated over the Cartesian
one-particle chart with the actual solid-angle measure. -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Driven
open QG.Scalar.Microscopic QG.Scalar.Scattering
open scoped InnerProductSpace ENNReal

namespace QG.Scalar.Evaporation.ClockJoinCartesianIntensity

open ClockJoinLineIntensity
open private physicalTaper_measurable physicalTaper_bound from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalSpeedCut
open private productCut_fubini from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalWaveProjection

private theorem cartesian_diagonal_fubini (T : Op lineHilbert) (u : CartesianCoefficients) :
    let g := radialFubini solid (radialChart u)
    Integrable (fun ω => (⟪g ω, T (g ω)⟫_ℂ).re) solid ∧
      (⟪u, cartesianRadialOperator T u⟫_ℂ).re =
        ∫ ω, (⟪g ω, T (g ω)⟫_ℂ).re ∂solid := by
  let g := radialFubini solid (radialChart u)
  let f := T.compLpL 2 solid g
  have hF : ∀ᵐ ω ∂solid, f ω = T (g ω) :=
    T.coeFn_compLpL (p := 2) (μ := solid) g
  have hInner : (fun ω => ⟪g ω, f ω⟫_ℂ) =ᵐ[solid] fun ω => ⟪g ω, T (g ω)⟫_ℂ :=
    hF.mono fun ω he => congrArg (fun v : LineL2 => ⟪g ω, v⟫_ℂ) he
  have hI := (L2.integrable_inner (𝕜 := ℂ) g f).congr hInner
  refine ⟨hI.re, ?_⟩
  have hCart : ⟪u, cartesianRadialOperator T u⟫_ℂ = ∫ ω, ⟪g ω, T (g ω)⟫_ℂ ∂solid := by
    change ⟪u, radialChart.toContinuousLinearMap.adjoint
      (radialProductOperator solid T (radialChart u))⟫_ℂ = _
    rw [ContinuousLinearMap.adjoint_inner_right, ← (radialFubini solid).inner_map_map,
      productCut_fubini, L2.inner_def]
    exact integral_congr_ae hInner
  rw [hCart]
  exact (integral_re hI).symm

private theorem cartesian_norm_sq_fubini (u : CartesianCoefficients) :
    let g := radialFubini solid (radialChart u)
    Integrable (fun ω => ‖g ω‖ ^ 2) solid ∧
      ‖u‖ ^ 2 = ∫ ω, ‖g ω‖ ^ 2 ∂solid := by
  let g := radialFubini solid (radialChart u)
  refine ⟨(Lp.memLp g).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0), ?_⟩
  have hNorm : ‖g‖ = ‖u‖ :=
    ((radialFubini solid).norm_map (radialChart u)).trans (radialChart.norm_map u)
  rw [← hNorm, norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) g g)]
  exact integral_congr_ae (ae_of_all _ fun ω => (norm_sq_eq_re_inner (𝕜 := ℂ) (g ω)).symm)

private theorem scaled_diagonal {L : ℝ} (hL : 0 < L) (A : Op lineHilbert) (v : LineL2) :
    ⟪v, scaledLineCut hL A v⟫_ℂ =
      ⟪(lineDilation hL).symm v, A ((lineDilation hL).symm v)⟫_ℂ := by
  let D := lineDilation hL
  change ⟪v, D (A (D.symm v))⟫_ℂ = ⟪D.symm v, A (D.symm v)⟫_ℂ
  calc
    _ = ⟪D (D.symm v), D (A (D.symm v))⟫_ℂ := by rw [D.apply_symm_apply]
    _ = _ := D.inner_map_map _ _

variable {χ : ℝ → ℝ}

private abbrev smoothDatedLine (hc : positiveBand (fun k => (χ k : ℂ)))
    (hχ : ∀ k, χ k ∈ Icc 0 1) (a b : ℝ) : Op lineHilbert :=
  datedLineCut (speedOperator (physicalTaper_measurable hc) (physicalTaper_bound hχ) a) b

/-- The real kept Cartesian diagonal is the integral over solid angle
of the kept time tails on the physically scaled radial fibres. -/
theorem cartesian_smooth_kept_intensity {L : ℝ} (hL : 0 < L)
    (hc : positiveBand (fun k => (χ k : ℂ))) (hχ : ∀ k, χ k ∈ Icc 0 1)
    (a b : ℝ) (u : CartesianCoefficients) :
    let f := fun ω => (lineDilation hL).symm (radialFubini solid (radialChart u) ω)
    (⟪u, cartesianRadialOperator (scaledLineCut hL (smoothDatedLine hc hχ a b)) u⟫_ℂ).re =
      ∫ ω, (∫ t in Ioi (a + b), ‖Bplus (fun k => (χ k : ℂ) * f ω k) t‖ ^ 2) ∂solid := by
  let A := smoothDatedLine hc hχ a b
  let T := scaledLineCut hL A
  let g := radialFubini solid (radialChart u)
  calc
    _ = ∫ ω, (⟪g ω, T (g ω)⟫_ℂ).re ∂solid := (cartesian_diagonal_fubini T u).2
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ fun ω =>
        (congrArg Complex.re (scaled_diagonal hL A (g ω))).trans
          (smooth_kept_intensity_dated hc hχ a b ((lineDilation hL).symm (g ω)))

/-- The real complement diagonal is the solid-angle integral of the
frequency taper loss and the complementary time tail on the same fibres. -/
theorem cartesian_smooth_omitted_intensity {L : ℝ} (hL : 0 < L)
    (hc : positiveBand (fun k => (χ k : ℂ))) (hχ : ∀ k, χ k ∈ Icc 0 1)
    (a b : ℝ) (u : CartesianCoefficients) :
    let f := fun ω => (lineDilation hL).symm (radialFubini solid (radialChart u) ω)
    (⟪u, (1 - cartesianRadialOperator (scaledLineCut hL (smoothDatedLine hc hχ a b))) u⟫_ℂ).re =
      ∫ ω, ((∫ k, (1 - χ k ^ 2) * ‖f ω k‖ ^ 2) +
        ∫ t in Iic (a + b), ‖Bplus (fun k => (χ k : ℂ) * f ω k) t‖ ^ 2) ∂solid := by
  let A := smoothDatedLine hc hχ a b
  let T := scaledLineCut hL A
  let g := radialFubini solid (radialChart u)
  calc
    _ = ‖u‖ ^ 2 - (⟪u, cartesianRadialOperator T u⟫_ℂ).re := by
      change (⟪u, u - cartesianRadialOperator T u⟫_ℂ).re = _
      rw [inner_sub_right, Complex.sub_re]
      exact congrArg (fun y : ℝ => y - (⟪u, cartesianRadialOperator T u⟫_ℂ).re)
        (norm_sq_eq_re_inner (𝕜 := ℂ) u).symm
    _ = ∫ ω, (‖g ω‖ ^ 2 - (⟪g ω, T (g ω)⟫_ℂ).re) ∂solid := by
      rw [integral_sub (cartesian_norm_sq_fubini u).1 (cartesian_diagonal_fubini T u).1,
        ← (cartesian_norm_sq_fubini u).2, ← (cartesian_diagonal_fubini T u).2]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with ω
      rw [scaled_diagonal hL A, ← (lineDilation hL).symm.norm_map (g ω)]
      exact smooth_omitted_intensity_dated hc hχ a b ((lineDilation hL).symm (g ω))

end QG.Scalar.Evaporation.ClockJoinCartesianIntensity
