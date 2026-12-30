import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightBeltGraph
import QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalTransportResidual

/-! Rapid forcing on the installed finite radial optical equation,
uniform in the entire signed transport interval. -/

noncomputable section
open Filter MeasureTheory Set
open scoped SchwartzMap

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven
open Canonical.BH.Driven (Refinement)
open private L2_norm_sq_eq_integral from QG.Scalar.Scattering.LateTime.Groups.BoundedKernelColumns
open private opticalSchwartzMomentum opticalSchwartzMomentum_eq from
  QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalGeneratorForm
open private sqrt_le_scaled_rpow from QG.Scalar.BlackHoles.Records.OpticalTransport.FlightBeltCapture

variable {d : Mesh} {R : ℝ} {a : Aperture d R}

private theorem schwartz_sq_norm (f : 𝓢(ℝ, ℂ)) :
    ‖f.toLp 2‖^2 = ∫ p, ‖f p‖^2 := by
  rw [L2_norm_sq_eq_integral]
  exact integral_congr_ae ((f.memLp 2 volume).coeFn_toLp.mono fun _ h =>
    congrArg (fun z : ℂ => ‖z‖^2) h)

private theorem opticalCut_coordinates_error (O : Optics a) (hR : 0 < R) {f : Wave}
    (hf : positiveBand f) (b : ℝ) :
    ‖opticalProjectedTransport O hR hf b - opticalCutCoordinates O hR b hf‖ ≤
      Real.sqrt (∫ p, ‖opticalRejectedSpectrum a b f 0 p‖^2) := by
  let G := opticalTransportSpectrumLp a hR b hf
  let V := radialLp (opticalCutSpectrum_positiveBand a hR b hf)
  have hnorm : ‖G - V‖^2 = ∫ p, ‖opticalRejectedSpectrum a b f 0 p‖^2 := by
    rw [L2_norm_sq_eq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub G V, opticalTransportSpectrumLp_ae a hR b hf,
      radialLp_ae (opticalCutSpectrum_positiveBand a hR b hf)] with p h₀ h₁ h₂
    change (G - V) p = G p - V p at h₀
    have he : (G - V) p = opticalRejectedSpectrum a b f 0 p := by
      rw [h₀, h₁, h₂]
      simp only [opticalCutSpectrum, opticalRejectedSpectrum, pow_one, pow_zero, mul_one,
        Complex.ofReal_sub, Complex.ofReal_one]
      ring
    rw [he]
  rw [opticalProjectedTransport_frequency, opticalCutCoordinates, ← map_sub]
  exact (opticsAnalysis_norm_le O (G - V)).trans_eq
    (((Real.sqrt_sq (norm_nonneg (G - V))).symm).trans (congrArg Real.sqrt hnorm))

private theorem opticalCutDefect_norms (O : Optics a) (hR : 0 < R) {f : Wave}
    (hf : positiveBand f) (b : ℝ) :
    let E := opticalProjectionDefect O hR hf b (opticalCutCoordinates O hR b hf)
    ‖E.toLp 2‖^2 = (∫ p, ‖opticalBeltGraphError O hR b hf 0 p‖^2) ∧
      ‖(opticalSchwartzMomentum E).toLp 2‖^2 =
        ∫ p, ‖opticalBeltGraphError O hR b hf 1 p‖^2 := by
  dsimp only
  rw [schwartz_sq_norm, schwartz_sq_norm]
  constructor
  · congr 1
    funext p
    rw [opticalProjectionDefect_apply, opticalBeltGraphError, pow_zero, one_mul]
  · congr 1
    funext p
    rw [congrFun (opticalSchwartzMomentum_eq _) p, opticalBeltGraphError, pow_one]
    change ‖(p : ℂ) * opticalProjectionDefect O hR hf b (opticalCutCoordinates O hR b hf) p‖^2 = _
    rw [opticalProjectionDefect_apply]

/-- The integrated forcing will use this pointwise bound, valid on the
entire signed interval, with a common constant across ports, dates
and all ranks of the installed finite aperture. -/
theorem eventually_drivenFlight_optical_residual (d : Mesh) (U : Refinement) (B M : ℝ) :
    ∃ C ≥ 0, ∀ᶠ R : ℝ in atTop,
      ∀ {F : Barrier} {s₀ : ℕ} (t : Schedule F d R s₀)
        (hR : 0 < R) (hgap : gap d R ≤ bandwidth R)
        (optics : Optics (drivenAperture d hR hgap)), massLevel d R s₀ ≤ B * R →
        let L := drivenRoute t U hR optics
        ∀ (u : t.Port) (q b : ℝ), |b| ≤ B * R →
          q ∈ Icc (relayLaunchFirst t u) (L.recv u) →
          let hf := packet_positiveBand L hR u q
          ‖opticsSpatialAnalysis L.light (opticalPullbackDerivativeLp L.slit hR hf b) +
            Complex.I • opticsTransport L.light (opticalProjectedTransport L.light hR hf b)‖ ≤
              C * R^(-M) := by
  obtain ⟨C₀, hC₀, h₀⟩ := eventually_drivenFlight_belt_graph_signed d U B (2 * (M+1)) 0
  obtain ⟨C₁, hC₁, h₁⟩ := eventually_drivenFlight_belt_graph_signed d U B (2 * M) 1
  obtain ⟨C₂, hC₂, h₂⟩ := eventually_drivenFlight_frequency_tails_signed d U B (2 * (M+1)) 0
  refine ⟨5 * (3 * Real.sqrt C₀ + Real.sqrt C₁) + 30 * Real.sqrt C₂, by positivity, ?_⟩
  filter_upwards [h₀, h₁, h₂, eventually_ge_atTop (1 : ℝ)] with R h₀ h₁ h₂ hR₁
  intro F s₀ t hR hgap O hmass
  dsimp only
  let L := drivenRoute t U hR O
  intro u q b hb hq
  let hf := packet_positiveBand L hR u q
  let v := opticalCutCoordinates L.light hR b hf
  let w := opticalProjectedTransport L.light hR hf b
  let E := opticalProjectionDefect L.light hR hf b v
  let D := opticsSpatialAnalysis L.light (opticalPullbackDerivativeLp L.slit hR hf b)
  let Z := opticsTransport L.light
  have hE := opticalCutDefect_norms L.light hR hf b
  have hE₀ : ‖E.toLp 2‖ ≤ Real.sqrt C₀ * R^(-(M+1)) := by
    have hh : ‖E.toLp 2‖^2 ≤ C₀ * R^(-(2*(M+1))) :=
      Eq.trans_le hE.1 (h₀ t hR hgap O hmass u q b hb hq).2
    exact Eq.trans_le (Real.sqrt_sq (norm_nonneg _)).symm (sqrt_le_scaled_rpow hC₀ hR hh)
  have hE₁ : ‖(opticalSchwartzMomentum E).toLp 2‖ ≤ Real.sqrt C₁ * R^(-M) := by
    have hh : ‖(opticalSchwartzMomentum E).toLp 2‖^2 ≤ C₁ * R^(-(2*M)) :=
      Eq.trans_le hE.2 (h₁ t hR hgap O hmass u q b hb hq).2
    exact Eq.trans_le (Real.sqrt_sq (norm_nonneg _)).symm (sqrt_le_scaled_rpow hC₁ hR hh)
  have hdiff : ‖w - v‖ ≤ Real.sqrt C₂ * R^(-(M+1)) :=
    (opticalCut_coordinates_error L.light hR hf b).trans
      (sqrt_le_scaled_rpow hC₂ hR (h₂ t hR hgap O hmass u q b hb).2)
  have hband : bandwidth R ≤ R := by
    have hlog : 0 ≤ Real.log R := Real.log_nonneg hR₁
    have hlog' : Real.log R ≤ R := (Real.log_le_sub_one_of_pos hR).trans (by linarith)
    exact (div_le_iff₀ hR).mpr (by
      simpa only [pow_two] using mul_le_mul hlog' hlog' hlog hR.le)
  have hscale : R * R^(-(M+1)) = R^(-M) := by
    calc
      _ = R ^ (1 : ℝ) * R ^ (-(M+1)) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hR]; congr 1; ring
  have hsplit : D + Complex.I • Z w = (D + Complex.I • Z v) + Complex.I • Z (w - v) := by
    rw [map_sub, smul_sub]
    abel
  change ‖D + Complex.I • Z w‖ ≤ _
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have hn : ‖D + Complex.I • Z v‖ ≤
      5 * ((3 * bandwidth R) * ‖E.toLp 2‖ + ‖(opticalSchwartzMomentum E).toLp 2‖) :=
    opticalProjectedTransport_residual_le L.light hR hf b v
  have hZ : ‖Complex.I • Z (w - v)‖ ≤ 30 * bandwidth R * ‖w - v‖ := by
    rw [norm_smul, Complex.norm_I, one_mul]
    exact (Z.le_opNorm (w - v)).trans
      (mul_le_mul_of_nonneg_right (opticsTransport_norm L.light hR) (norm_nonneg _))
  calc
    _ ≤ 5 * ((3 * R) * (Real.sqrt C₀ * R^(-(M+1))) + Real.sqrt C₁ * R^(-M)) +
      30 * R * (Real.sqrt C₂ * R^(-(M+1))) := by
        have hband₃ : 3 * bandwidth R ≤ 3 * R :=
          mul_le_mul_of_nonneg_left hband (by norm_num)
        have hband₃₀ : 30 * bandwidth R ≤ 30 * R :=
          mul_le_mul_of_nonneg_left hband (by norm_num)
        exact (add_le_add hn hZ).trans (add_le_add
          (mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul hband₃ hE₀ (norm_nonneg _) (by positivity)) hE₁) (by norm_num))
          (mul_le_mul hband₃₀ hdiff (norm_nonneg _) (by positivity)))
    _ = _ := by
      linear_combination (5 * 3 * Real.sqrt C₀ + 30 * Real.sqrt C₂) * hscale

end QG.Scalar.Records
