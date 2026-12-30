import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.WaveLineTransport
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalRadialPacketTail

/-! Exact smooth one-body intensities on the physical frequency and age
lines, including the literal travelling date conjugation. -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Driven
open QG.Scalar.Microscopic
open scoped ComplexConjugate ENNReal FourierTransform InnerProductSpace

namespace QG.Scalar.Evaporation.ClockJoinLineIntensity

open TerminalRadialPacketTail
open private physicalTaper_measurable physicalTaper_bound taperedIntegrable inverseFourier_Bplus
  from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalSpeedCut
open private taper_memLp from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.WaveTimeProjection
open private norm_line_squared from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.WaveLineTransport

variable {χ : ℝ → ℝ}

private abbrev tapered (χ : ℝ → ℝ) (u : LineL2) : Wave := fun k => (χ k : ℂ) * u k

private theorem taperedBplus_sq_integrable_norm (hc : positiveBand (fun k => (χ k : ℂ)))
    (hχ : ∀ k, χ k ∈ Icc 0 1) (u : LineL2) :
    Integrable (fun t => ‖Bplus (tapered χ u) t‖ ^ 2) ∧
      (∫ t, ‖Bplus (tapered χ u) t‖ ^ 2) =
        ‖lineTaper (physicalTaper_measurable hc) (physicalTaper_bound hχ) u‖ ^ 2 := by
  let T := lineTaper (physicalTaper_measurable hc) (physicalTaper_bound hχ)
  let τ : ℝ := 2 * Real.pi
  have hτ : 0 < τ := by unfold τ; positivity
  let U := (Lp.fourierTransformₗᵢ ℝ ℂ).symm
  let z := lineDilation (inv_pos.mpr hτ) (U (T u))
  have hLp := taper_memLp (physicalTaper_measurable hc) (physicalTaper_bound hχ) u
  have hRep : (U (T u) : Wave) =ᵐ[volume] 𝓕⁻ (tapered χ u) :=
    QG.Scalar.Scattering.fourierInv_Lp_ae (taperedIntegrable hc.2.1 hLp) hLp
  have hDilation := lineDilation_ae (inv_pos.mpr hτ) (U (T u))
  have hShift := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
    (inv_pos.mpr hτ).ne').ae hRep
  have hZ : (z : Wave) =ᵐ[volume] Bplus (tapered χ u) := by
    filter_upwards [hDilation, hShift] with t hz ht
    change U (T u) (τ⁻¹ * t) = (𝓕⁻ (tapered χ u)) (τ⁻¹ * t) at ht
    rw [hz, ht, inverseFourier_Bplus]
    change (Real.sqrt τ⁻¹ : ℂ) * ((Real.sqrt τ : ℂ) *
      Bplus (tapered χ u) (τ * (τ⁻¹ * t))) = _
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.sqrt_mul (inv_pos.mpr hτ).le,
      inv_mul_cancel₀ hτ.ne', Real.sqrt_one, Complex.ofReal_one, one_mul,
      ← mul_assoc τ τ⁻¹ t, mul_inv_cancel₀ hτ.ne', one_mul]
  have hSq := hZ.mono fun _ he => congrArg (fun a : ℂ => ‖a‖ ^ 2) he
  constructor
  · exact ((Lp.memLp z).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).congr hSq
  · rw [← integral_congr_ae hSq, ← norm_line_squared]
    change ‖lineDilation (inv_pos.mpr hτ) (U (T u))‖ ^ 2 = ‖T u‖ ^ 2
    rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]

/-- The diagonal of the smooth line effect is the exact squared
positive-phase tail beyond the physical threshold. -/
theorem smooth_kept_intensity (hc : positiveBand (fun k => (χ k : ℂ)))
    (hχ : ∀ k, χ k ∈ Icc 0 1) (a : ℝ) (u : LineL2) :
    (⟪u, speedOperator (physicalTaper_measurable hc) (physicalTaper_bound hχ) a u⟫_ℂ).re =
      ∫ t in Ioi a, ‖Bplus (tapered χ u) t‖ ^ 2 := by
  let W := timeWindow (physicalTaper_measurable hc) (physicalTaper_bound hχ) a
  change (⟪u, W.adjoint (W u)⟫_ℂ).re = _
  rw [ContinuousLinearMap.adjoint_inner_right, timeWindow_physical_pair hc hχ a u u]
  have hDiag (t : ℝ) : conj (Bplus (tapered χ u) t) * Bplus (tapered χ u) t =
      ((‖Bplus (tapered χ u) t‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  simp_rw [hDiag]
  simpa only [Complex.ofReal_re] using congrArg Complex.re
    (integral_complex_ofReal (μ := volume.restrict (Ioi a))
      (f := fun t => ‖Bplus (tapered χ u) t‖ ^ 2))

private theorem taper_loss (hc : positiveBand (fun k => (χ k : ℂ)))
    (hχ : ∀ k, χ k ∈ Icc 0 1) (u : LineL2) :
    ‖u‖ ^ 2 - ‖lineTaper (physicalTaper_measurable hc) (physicalTaper_bound hχ) u‖ ^ 2 =
      ∫ k, (1 - χ k ^ 2) * ‖u k‖ ^ 2 := by
  let T := lineTaper (physicalTaper_measurable hc) (physicalTaper_bound hχ)
  have hAE : ∀ᵐ k ∂volume, ‖T u k‖ ^ 2 = χ k ^ 2 * ‖u k‖ ^ 2 := by
    filter_upwards [lineTaper_ae (physicalTaper_measurable hc) (physicalTaper_bound hχ) u] with k hk
    change ‖T u k‖ ^ 2 = _
    rw [hk, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hχ k).1, mul_pow]
  have hInput := (Lp.memLp u).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hTaper := ((Lp.memLp (T u)).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).congr hAE
  change ‖u‖ ^ 2 - ‖T u‖ ^ 2 = _
  rw [norm_line_squared, norm_line_squared, integral_congr_ae hAE, ← integral_sub hInput hTaper]
  apply integral_congr_ae
  exact ae_of_all _ fun k => by simp only; ring

/-- The smooth omitted intensity is the taper defect on the frequency
line plus the tapered transform's tail through the threshold. -/
theorem smooth_omitted_intensity (hc : positiveBand (fun k => (χ k : ℂ)))
    (hχ : ∀ k, χ k ∈ Icc 0 1) (a : ℝ) (u : LineL2) :
    ‖u‖ ^ 2 - (⟪u, speedOperator (physicalTaper_measurable hc) (physicalTaper_bound hχ) a u⟫_ℂ).re =
      (∫ k, (1 - χ k ^ 2) * ‖u k‖ ^ 2) +
        ∫ t in Iic a, ‖Bplus (tapered χ u) t‖ ^ 2 := by
  obtain ⟨hInt, hNorm⟩ := taperedBplus_sq_integrable_norm hc hχ u
  have hParts := integral_add_compl (measurableSet_Ioi (a := a)) hInt
  rw [compl_Ioi, hNorm] at hParts
  rw [smooth_kept_intensity hc hχ]
  linarith only [hParts, taper_loss hc hχ u]

/-- The literal inverse date used before a travelling line cut becomes
translation by (+b) on the unmodulated physical time line. -/
theorem Bplus_lineDate_neg (χ : ℝ → ℝ) (b t : ℝ) (u : LineL2) :
    Bplus (tapered χ (lineDate (-b) u)) t = Bplus (tapered χ u) (t + b) := by
  calc
    _ = Bplus (fun k => cis (-(-b) * k) * tapered χ u k) t := by
      unfold Bplus
      congr 1
      apply integral_congr_ae
      filter_upwards [lineDate_ae (-b) u] with k hk
      change cis (t * k) * (↑(χ k) * lineDate (-b) u k) =
        cis (t * k) * (cis (-(-b) * k) * (↑(χ k) * u k))
      rw [hk, mul_left_comm (↑(χ k) : ℂ)]
    _ = _ := by rw [Bplus_modulated, sub_neg_eq_add]

/-- The conjugated smooth line effect reads the unmodulated tail at
the shifted threshold (a+b). -/
theorem smooth_kept_intensity_dated (hc : positiveBand (fun k => (χ k : ℂ)))
    (hχ : ∀ k, χ k ∈ Icc 0 1) (a b : ℝ) (u : LineL2) :
    (⟪u, datedLineCut (speedOperator (physicalTaper_measurable hc) (physicalTaper_bound hχ) a) b u⟫_ℂ).re =
      ∫ t in Ioi (a + b), ‖Bplus (tapered χ u) t‖ ^ 2 := by
  let A := speedOperator (physicalTaper_measurable hc) (physicalTaper_bound hχ) a
  change (⟪u, lineDate b (A (lineDate (-b) u))⟫_ℂ).re = _
  have hAdj : (lineDate (-b)).adjoint = lineDate b := by
    simpa only [neg_neg] using lineDate_adjoint (-b)
  rw [← hAdj, ContinuousLinearMap.adjoint_inner_right, smooth_kept_intensity hc hχ]
  simp_rw [Bplus_lineDate_neg]
  have hPre : (fun t : ℝ => t - (-b)) ⁻¹' Ioi (a + b) = Ioi a := by
    ext t
    simp only [mem_preimage, mem_Ioi, sub_neg_eq_add, add_lt_add_iff_right]
  have hTrans := (measurePreserving_sub_right volume (-b)).setIntegral_preimage_emb
    (Homeomorph.subRight (-b)).measurableEmbedding (fun t => ‖Bplus (tapered χ u) t‖ ^ 2)
    (Ioi (a + b))
  change (∫ t in (fun t : ℝ => t - (-b)) ⁻¹' Ioi (a + b),
    ‖Bplus (tapered χ u) (t - (-b))‖ ^ 2) = _ at hTrans
  rw [hPre] at hTrans
  simpa only [sub_neg_eq_add] using hTrans

/-- Under the prescribed date conjugation only the time-tail threshold
moves. The taper defect is still taken on the unmodulated input. -/
theorem smooth_omitted_intensity_dated (hc : positiveBand (fun k => (χ k : ℂ)))
    (hχ : ∀ k, χ k ∈ Icc 0 1) (a b : ℝ) (u : LineL2) :
    ‖u‖ ^ 2 -
        (⟪u, datedLineCut (speedOperator (physicalTaper_measurable hc) (physicalTaper_bound hχ) a) b u⟫_ℂ).re =
      (∫ k, (1 - χ k ^ 2) * ‖u k‖ ^ 2) +
        ∫ t in Iic (a + b), ‖Bplus (tapered χ u) t‖ ^ 2 := by
  rw [smooth_kept_intensity_dated hc hχ, ← smooth_kept_intensity hc hχ]
  exact smooth_omitted_intensity hc hχ (a + b) u

end QG.Scalar.Evaporation.ClockJoinLineIntensity
