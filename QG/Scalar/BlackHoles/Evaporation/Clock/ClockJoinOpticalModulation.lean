import QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinCartesianIntensity

/-! Free time and the spatial momentum phase on the original optical
line fibres. The input is the phase identity on Cartesian coefficients. -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Driven
open QG.Scalar.Microscopic QG.Scalar.Scattering
open scoped InnerProductSpace ENNReal

namespace QG.Scalar.Evaporation.ClockJoinOpticalModulation

open ClockJoinLineIntensity ClockJoinCartesianIntensity
open private smoothDatedLine from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinCartesianIntensity

/-- The time and direction phase in units of the undilated radial line. -/
def opticalShift (L d : ℝ) (X : Space3) (ω : Angle) : ℝ :=
  (d + ⟪X, (ω : Space3)⟫_ℝ) / L

theorem opticalShift_abs_le {L : ℝ} (hL : 0 < L) (d : ℝ) (X : Space3) (ω : Angle) :
    |opticalShift L d X ω| ≤ (|d| + ‖X‖) / L := by
  have hω : ‖(ω : Space3)‖ = 1 := mem_sphere_zero_iff_norm.mp ω.property
  have hX : |⟪X, (ω : Space3)⟫_ℝ| ≤ ‖X‖ := by
    simpa only [hω, mul_one] using abs_real_inner_le_norm X (ω : Space3)
  rw [opticalShift, abs_div, abs_of_pos hL]
  exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add le_rfl hX)) hL.le

private abbrev phase (d : ℝ) (X : Space3) (p : Space3) : ℂ :=
  cis (-d * ‖p‖) * cis (-⟪X, p⟫_ℝ)

private theorem phase_radial (d : ℝ) (X : Space3) (ω : Angle) {r : ℝ} (hr : 0 < r) :
    phase d X (r • (ω : Space3)) = cis (-(d + ⟪X, (ω : Space3)⟫_ℝ) * r) := by
  have hω : ‖(ω : Space3)‖ = 1 := mem_sphere_zero_iff_norm.mp ω.property
  simp only [phase, norm_smul, Real.norm_of_nonneg hr.le, hω, mul_one, real_inner_smul_right]
  have hArg : -d * r + -(r * ⟪X, (ω : Space3)⟫_ℝ) =
      -(d + ⟪X, (ω : Space3)⟫_ℝ) * r := by ring
  unfold cis
  rw [← Complex.exp_add, ← mul_add, ← Complex.ofReal_add, hArg]

private theorem fubini_fibre_ae (u : CartesianCoefficients) :
    ∀ᵐ ω ∂solid, ⇑(radialFubini solid (radialChart u) ω) =ᵐ[volume]
      fun r => radialChart u (ω, r) := by
  filter_upwards [ae_radialFubini (radialChart u),
    ae_radialSection_coe (Lp.memLp (radialChart u))] with ω hF hC
  rw [hF]
  exact hC

/-- The Cartesian free factor and common spatial momentum factor give
the actual inverse-dilated radial fibres the line date shown here. -/
theorem lineFibre_of_cartesian_phase {L : ℝ} (hL : 0 < L) (d : ℝ) (X : Space3)
    (u v : CartesianCoefficients)
    (hPhase : ∀ᵐ p ∂volume, v p = cis (-d * ‖p‖) * cis (-⟪X, p⟫_ℝ) * u p) :
    ∀ᵐ ω ∂solid, (lineDilation hL).symm (radialFubini solid (radialChart v) ω) =
      lineDate (opticalShift L d X ω) ((lineDilation hL).symm (radialFubini solid (radialChart u) ω)) := by
  have hMeas : Measurable (phase d X) := by
    unfold phase cis
    fun_prop
  have hSet : MeasurableSet {p : Space3 | v p = phase d X p * u p} :=
    measurableSet_eq_fun (Lp.stronglyMeasurable v).measurable
      (hMeas.mul (Lp.stronglyMeasurable u).measurable)
  have hPolar := (ae_momentum_radial_iff hSet).mp hPhase
  have hRadial : ∀ᵐ p ∂(RadialMeasure), radialChart v p =
      cis (-(d + ⟪X, (p.1 : Space3)⟫_ℝ) * p.2) * radialChart u p := by
    filter_upwards [radialChart_ae u, radialChart_ae v, hPolar] with p hu hv hp
    rw [hv, hu]
    by_cases hr : 0 < p.2
    · simp only [radialCoefficient, hr, ite_eq_left]
      rw [hp hr, phase_radial d X p.1 hr]
      ring
    · simp [radialCoefficient, hr]
  let g (w : CartesianCoefficients) (ω : Angle) := radialFubini solid (radialChart w) ω
  have hLine : ∀ᵐ ω ∂solid, ∀ᵐ r ∂volume,
      g v ω r = cis (-(d + ⟪X, (ω : Space3)⟫_ℝ) * r) * g u ω r := by
    filter_upwards [fubini_fibre_ae v, fubini_fibre_ae u, Measure.ae_ae_of_ae_prod hRadial]
      with ω hv hu hp
    filter_upwards [hv, hu, hp] with r hvr hur hpr
    exact hvr.trans (hpr.trans (congrArg (cis (-(d + ⟪X, (ω : Space3)⟫_ℝ) * r) * ·) hur.symm))
  filter_upwards [hLine] with ω hω
  apply Lp.ext
  have hScaled := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
    (inv_pos.mpr hL).ne').ae hω
  filter_upwards [lineDilation_symm_ae hL (g v ω), lineDilation_symm_ae hL (g u ω),
    lineDate_ae (opticalShift L d X ω) ((lineDilation hL).symm (g u ω)), hScaled] with k hv hu hd hs
  change g v ω (L⁻¹ * k) = cis (-(d + ⟪X, (ω : Space3)⟫_ℝ) * (L⁻¹ * k)) *
    g u ω (L⁻¹ * k) at hs
  change (lineDilation hL).symm (g v ω) k =
    lineDate (opticalShift L d X ω) ((lineDilation hL).symm (g u ω)) k
  rw [hv, hd, hu, hs]
  have hArg : -(d + ⟪X, (ω : Space3)⟫_ℝ) * (L⁻¹ * k) =
      -opticalShift L d X ω * k := by
    simp only [opticalShift, div_eq_mul_inv]
    ring
  rw [hArg]
  ring

private theorem Bplus_lineDate (χ : ℝ → ℝ) (c t : ℝ) (f : LineL2) :
    Bplus (fun k => (χ k : ℂ) * lineDate c f k) t =
      Bplus (fun k => (χ k : ℂ) * f k) (t - c) := by
  simpa only [neg_neg, sub_eq_add_neg] using Bplus_lineDate_neg χ (-c) t f

private theorem shifted_tails (χ : ℝ → ℝ) (c a : ℝ) (f : LineL2) :
    (∫ t in Ioi a, ‖Bplus (fun k => (χ k : ℂ) * lineDate c f k) t‖ ^ 2) =
      (∫ t in Ioi (a - c), ‖Bplus (fun k => (χ k : ℂ) * f k) t‖ ^ 2) ∧
    (∫ t in Iic a, ‖Bplus (fun k => (χ k : ℂ) * lineDate c f k) t‖ ^ 2) =
      (∫ t in Iic (a - c), ‖Bplus (fun k => (χ k : ℂ) * f k) t‖ ^ 2) := by
  let w := fun t => ‖Bplus (fun k => (χ k : ℂ) * f k) t‖ ^ 2
  have hm (S : Set ℝ) :
      (∫ t in (fun t : ℝ => t - c) ⁻¹' S, w (t - c)) = ∫ t in S, w t :=
    (measurePreserving_sub_right volume c).setIntegral_preimage_emb
      (Homeomorph.subRight c).measurableEmbedding w S
  have hOpen : (fun t : ℝ => t - c) ⁻¹' Ioi (a - c) = Ioi a := by
    ext t
    simp only [mem_preimage, mem_Ioi, sub_lt_sub_iff_right]
  have hClosed : (fun t : ℝ => t - c) ⁻¹' Iic (a - c) = Iic a := by
    ext t
    simp only [mem_preimage, mem_Iic, sub_le_sub_iff_right]
  simp_rw [Bplus_lineDate]
  exact ⟨hOpen ▸ hm (Ioi (a - c)), hClosed ▸ hm (Iic (a - c))⟩

private theorem taper_loss_lineDate (χ : ℝ → ℝ) (c : ℝ) (f : LineL2) :
    (∫ k, (1 - χ k ^ 2) * ‖lineDate c f k‖ ^ 2) = ∫ k, (1 - χ k ^ 2) * ‖f k‖ ^ 2 := by
  apply integral_congr_ae
  filter_upwards [lineDate_ae c f] with k hk
  rw [hk, norm_mul, cis, Complex.norm_exp_I_mul_ofReal, one_mul]

variable {χ : ℝ → ℝ}

/-- After the actual Cartesian phase, the kept tail starts at
the date threshold minus the direction phase. -/
theorem cartesian_smooth_kept_after_phase {L : ℝ} (hL : 0 < L)
    (hc : positiveBand (fun k => (χ k : ℂ))) (hχ : ∀ k, χ k ∈ Icc 0 1)
    (a b d : ℝ) (X : Space3) (u v : CartesianCoefficients)
    (hPhase : ∀ᵐ p ∂volume, v p = cis (-d * ‖p‖) * cis (-⟪X, p⟫_ℝ) * u p) :
    let f := fun ω => (lineDilation hL).symm (radialFubini solid (radialChart u) ω)
    (⟪v, cartesianRadialOperator (scaledLineCut hL (smoothDatedLine hc hχ a b)) v⟫_ℂ).re =
      ∫ ω, (∫ t in Ioi (a + b - opticalShift L d X ω),
        ‖Bplus (fun k => (χ k : ℂ) * f ω k) t‖ ^ 2) ∂solid := by
  dsimp only
  rw [cartesian_smooth_kept_intensity hL hc hχ a b v]
  apply integral_congr_ae
  filter_upwards [lineFibre_of_cartesian_phase hL d X u v hPhase] with ω hω
  rw [hω]
  exact (shifted_tails χ (opticalShift L d X ω) (a + b)
    ((lineDilation hL).symm (radialFubini solid (radialChart u) ω))).1

/-- The same phase shifts the complementary time tail. The frequency
taper loss is evaluated on the unmodulated fibre. -/
theorem cartesian_smooth_omitted_after_phase {L : ℝ} (hL : 0 < L)
    (hc : positiveBand (fun k => (χ k : ℂ))) (hχ : ∀ k, χ k ∈ Icc 0 1)
    (a b d : ℝ) (X : Space3) (u v : CartesianCoefficients)
    (hPhase : ∀ᵐ p ∂volume, v p = cis (-d * ‖p‖) * cis (-⟪X, p⟫_ℝ) * u p) :
    let f := fun ω => (lineDilation hL).symm (radialFubini solid (radialChart u) ω)
    (⟪v, (1 - cartesianRadialOperator (scaledLineCut hL (smoothDatedLine hc hχ a b))) v⟫_ℂ).re =
      ∫ ω, ((∫ k, (1 - χ k ^ 2) * ‖f ω k‖ ^ 2) +
        ∫ t in Iic (a + b - opticalShift L d X ω),
          ‖Bplus (fun k => (χ k : ℂ) * f ω k) t‖ ^ 2) ∂solid := by
  dsimp only
  rw [cartesian_smooth_omitted_intensity hL hc hχ a b v]
  apply integral_congr_ae
  filter_upwards [lineFibre_of_cartesian_phase hL d X u v hPhase] with ω hω
  rw [hω, taper_loss_lineDate, (shifted_tails χ (opticalShift L d X ω) (a + b)
    ((lineDilation hL).symm (radialFubini solid (radialChart u) ω))).2]

end QG.Scalar.Evaporation.ClockJoinOpticalModulation
