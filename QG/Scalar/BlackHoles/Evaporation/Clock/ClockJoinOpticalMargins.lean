import QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinOpticalModulation

/-! Uniform optical threshold bounds for the smooth Cartesian diagonals,
integrated over the original solid-angle measure. -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Driven
open QG.Scalar.Microscopic QG.Scalar.Scattering
open scoped InnerProductSpace ENNReal

namespace QG.Scalar.Evaporation.ClockJoinOpticalMargins

open ClockJoinCartesianIntensity ClockJoinLineIntensity ClockJoinOpticalModulation
open private cartesian_diagonal_fubini cartesian_norm_sq_fubini scaled_diagonal smoothDatedLine
  from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinCartesianIntensity
open private taperedBplus_sq_integrable_norm from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinLineIntensity
open private shifted_tails taper_loss_lineDate from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinOpticalModulation

variable {χ : ℝ → ℝ}

/-- The kept time-tail kernel at any fixed threshold is integrable in solid angle. -/
theorem cartesian_kept_tail_integrable {L : ℝ} (hL : 0 < L)
    (hc : positiveBand (fun k => (χ k : ℂ))) (hχ : ∀ k, χ k ∈ Icc 0 1)
    (s : ℝ) (u : CartesianCoefficients) :
    let f := fun ω => (lineDilation hL).symm (radialFubini solid (radialChart u) ω)
    Integrable (fun ω => ∫ t in Ioi s, ‖Bplus (fun k => (χ k : ℂ) * f ω k) t‖ ^ 2) solid := by
  let A := smoothDatedLine hc hχ s 0
  let g := radialFubini solid (radialChart u)
  dsimp only
  apply (cartesian_diagonal_fubini (scaledLineCut hL A) u).1.congr
  refine ae_of_all _ fun ω => ?_
  change (⟪g ω, scaledLineCut hL A (g ω)⟫_ℂ).re = _
  rw [scaled_diagonal hL A]
  simpa only [add_zero] using smooth_kept_intensity_dated hc hχ s 0
    ((lineDilation hL).symm (g ω))

/-- The frequency defect plus the early time-tail kernel at any fixed
threshold is integrable in solid angle. -/
theorem cartesian_omitted_kernel_integrable {L : ℝ} (hL : 0 < L)
    (hc : positiveBand (fun k => (χ k : ℂ))) (hχ : ∀ k, χ k ∈ Icc 0 1)
    (s : ℝ) (u : CartesianCoefficients) :
    let f := fun ω => (lineDilation hL).symm (radialFubini solid (radialChart u) ω)
    Integrable (fun ω => (∫ k, (1 - χ k ^ 2) * ‖f ω k‖ ^ 2) +
      ∫ t in Iic s, ‖Bplus (fun k => (χ k : ℂ) * f ω k) t‖ ^ 2) solid := by
  let A := smoothDatedLine hc hχ s 0
  let g := radialFubini solid (radialChart u)
  dsimp only
  apply ((cartesian_norm_sq_fubini u).1.sub
    (cartesian_diagonal_fubini (scaledLineCut hL A) u).1).congr
  refine ae_of_all _ fun ω => ?_
  change ‖g ω‖ ^ 2 - (⟪g ω, scaledLineCut hL A (g ω)⟫_ℂ).re = _
  rw [scaled_diagonal hL A, ← (lineDilation hL).symm.norm_map (g ω)]
  simpa only [add_zero] using smooth_omitted_intensity_dated hc hχ s 0
    ((lineDilation hL).symm (g ω))

private theorem tapered_tail_mono
    (hc : positiveBand (fun k => (χ k : ℂ))) (hχ : ∀ k, χ k ∈ Icc 0 1)
    (f : LineL2) {s t : Set ℝ} (hst : s ⊆ t) :
    (∫ x in s, ‖Bplus (fun k => (χ k : ℂ) * f k) x‖ ^ 2) ≤
      ∫ x in t, ‖Bplus (fun k => (χ k : ℂ) * f k) x‖ ^ 2 :=
  setIntegral_mono_set (taperedBplus_sq_integrable_norm hc hχ f).1.integrableOn
    (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ fun _ hx => hst hx)

/-- The kept diagonal after the Cartesian phase is bounded by the
unmodulated late tail at the earliest allowed threshold. -/
theorem cartesian_smooth_kept_optical_margin {L : ℝ} (hL : 0 < L)
    (hc : positiveBand (fun k => (χ k : ℂ))) (hχ : ∀ k, χ k ∈ Icc 0 1)
    (a b d : ℝ) (X : Space3) (u v : CartesianCoefficients)
    (hPhase : ∀ᵐ p ∂volume, v p = cis (-d * ‖p‖) * cis (-⟪X, p⟫_ℝ) * u p) :
    let f := fun ω => (lineDilation hL).symm (radialFubini solid (radialChart u) ω)
    (⟪v, cartesianRadialOperator (scaledLineCut hL (smoothDatedLine hc hχ a b)) v⟫_ℂ).re ≤
      ∫ ω, (∫ t in Ioi (a + b - (|d| + ‖X‖) / L),
        ‖Bplus (fun k => (χ k : ℂ) * f ω k) t‖ ^ 2) ∂solid := by
  let f := fun ω => (lineDilation hL).symm (radialFubini solid (radialChart u) ω)
  have hShifted : Integrable (fun ω => ∫ t in Ioi (a + b - opticalShift L d X ω),
      ‖Bplus (fun k => (χ k : ℂ) * f ω k) t‖ ^ 2) solid := by
    apply (cartesian_kept_tail_integrable hL hc hχ (a + b) v).congr
    filter_upwards [lineFibre_of_cartesian_phase hL d X u v hPhase] with ω hω
    rw [hω]
    exact (shifted_tails χ (opticalShift L d X ω) (a + b) (f ω)).1
  dsimp only
  rw [cartesian_smooth_kept_after_phase hL hc hχ a b d X u v hPhase]
  refine integral_mono hShifted
    (cartesian_kept_tail_integrable hL hc hχ (a + b - (|d| + ‖X‖) / L) u) (fun ω => ?_)
  have hUpper := (abs_le.mp (opticalShift_abs_le hL d X ω)).2
  exact tapered_tail_mono hc hχ (f ω) (Ioi_subset_Ioi_iff.mpr (sub_le_sub_left hUpper _))

/-- The omitted diagonal after the Cartesian phase is bounded by the
unchanged frequency defect plus the unmodulated early tail at the latest
allowed threshold. -/
theorem cartesian_smooth_omitted_optical_margin {L : ℝ} (hL : 0 < L)
    (hc : positiveBand (fun k => (χ k : ℂ))) (hχ : ∀ k, χ k ∈ Icc 0 1)
    (a b d : ℝ) (X : Space3) (u v : CartesianCoefficients)
    (hPhase : ∀ᵐ p ∂volume, v p = cis (-d * ‖p‖) * cis (-⟪X, p⟫_ℝ) * u p) :
    let f := fun ω => (lineDilation hL).symm (radialFubini solid (radialChart u) ω)
    (⟪v, (1 - cartesianRadialOperator (scaledLineCut hL (smoothDatedLine hc hχ a b))) v⟫_ℂ).re ≤
      ∫ ω, ((∫ k, (1 - χ k ^ 2) * ‖f ω k‖ ^ 2) +
        ∫ t in Iic (a + b + (|d| + ‖X‖) / L),
          ‖Bplus (fun k => (χ k : ℂ) * f ω k) t‖ ^ 2) ∂solid := by
  let f := fun ω => (lineDilation hL).symm (radialFubini solid (radialChart u) ω)
  have hShifted : Integrable (fun ω => (∫ k, (1 - χ k ^ 2) * ‖f ω k‖ ^ 2) +
      ∫ t in Iic (a + b - opticalShift L d X ω),
        ‖Bplus (fun k => (χ k : ℂ) * f ω k) t‖ ^ 2) solid := by
    apply (cartesian_omitted_kernel_integrable hL hc hχ (a + b) v).congr
    filter_upwards [lineFibre_of_cartesian_phase hL d X u v hPhase] with ω hω
    rw [hω, taper_loss_lineDate, (shifted_tails χ (opticalShift L d X ω) (a + b) (f ω)).2]
  dsimp only
  rw [cartesian_smooth_omitted_after_phase hL hc hχ a b d X u v hPhase]
  refine integral_mono hShifted
    (cartesian_omitted_kernel_integrable hL hc hχ (a + b + (|d| + ‖X‖) / L) u)
    (fun ω => ?_)
  have hLower := (abs_le.mp (opticalShift_abs_le hL d X ω)).1
  have hThreshold : a + b - opticalShift L d X ω ≤ a + b + (|d| + ‖X‖) / L := by
    linarith only [hLower]
  exact add_le_add le_rfl (tapered_tail_mono hc hχ (f ω) (Iic_subset_Iic.mpr hThreshold))

end QG.Scalar.Evaporation.ClockJoinOpticalMargins
