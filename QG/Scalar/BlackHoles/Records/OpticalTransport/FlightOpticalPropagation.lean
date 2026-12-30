import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightOpticalResidual
import QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalSmoothness

/-! Signed-time propagation in the installed finite belt group. -/

noncomputable section
open Filter MeasureTheory Set

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven Recognition
open Canonical.BH.Driven (Refinement)
open private opticalPhase opticalPhase_norm from QG.Scalar.BlackHoles.Records.OpticalTransport.BeltOpticalRegularity
open private phase_hasDerivAt from QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalSmoothness
open private opticalBplusLp opticalBplus_memLp from QG.Scalar.BlackHoles.Records.OpticalTransport.RadialOpticalTransport

variable {d : Mesh} {R : ℝ} {F : Barrier} {s₀ : ℕ} {t : Schedule F d R s₀}

private theorem opticalPhase_add (L : Route t) (r s : ℝ) (v : (Dits L.light.n).E) :
    opticalPhase L r (opticalPhase L s v) = opticalPhase L (r+s) v := by
  unfold opticalPhase
  rw [boundedMul _ (forwardBB _ _) (forwardBB _ _)]
  simp only [forwardWave, neg_add, div_one, waveAdd]

private theorem opticalPhase_zero (L : Route t) (v : (Dits L.light.n).E) :
    opticalPhase L 0 v = v := by
  rw [opticalPhase, forwardWave, neg_zero, zero_div, waveZero, boundedOne]

private theorem opticalProjectedTransport_zero (L : Route t) (hR : 0 < R) {f : Wave}
    (hf : positiveBand f) :
    opticalProjectedTransport L.light hR hf 0 = opticsAnalysis L.light (radialLp hf) := by
  have h : opticalPullbackLp L.slit hR hf 0 = opticalBplusLp hf := by
    apply Lp.ext
    exact (by simpa only [aperturePullback_zero] using
      opticalPullbackLp_ae L.slit hR hf 0 : (opticalPullbackLp L.slit hR hf 0 : Wave) =ᵐ[volume] Bplus f).trans
        (opticalBplus_memLp hf).coeFn_toLp.symm
  rw [opticalProjectedTransport, h, ← opticalFourierSynthesis_radial,
    opticsSpatialAnalysis_frequency]

private theorem opticalRotated_hasDerivAt (L : Route t)
    {u : ℝ → (Dits L.light.n).E} {v : (Dits L.light.n).E} {s : ℝ}
    (hu : HasDerivAt u v s) :
    HasDerivAt (fun r => opticalPhase L (-r) (u r))
      (opticalPhase L (-s) (v + Complex.I • opticsTransport L.light (u s))) s := by
  let K := Dits L.light.n
  let res : Op K →L[ℝ] (K.E →L[ℝ] K.E) := ContinuousLinearMap.restrictScalarsL ℂ _ _ ℝ ℝ
  have hn : HasDerivAt (fun r : ℝ => -r) (-1) s := (hasDerivAt_id' s).neg
  have hp := (phase_hasDerivAt L (-s)).scomp s hn
  have hp' : HasDerivAt (fun r : ℝ => res (opticalPhase L (-r)))
      (res (Complex.I • (opticalPhase L (-s) * opticsTransport L.light))) s := by
    exact res.hasFDerivAt.comp_hasDerivAt s (by
      simpa only [Function.comp_def, neg_smul, one_smul, neg_neg] using hp)
  simpa only [res, ContinuousLinearMap.coe_restrict_scalarsL',
    ContinuousLinearMap.coe_restrictScalars', Function.comp_def, map_add, map_smul,
    smul_apply, mul_apply_eq_comp, add_comm] using hp'.clm_apply hu

/-- Uniform forcing on a signed interval controls the error from the
literal spectral transport without any operator-norm exponential loss. -/
theorem opticalPhase_comparison (L : Route t) (hR : 0 < R) {f : Wave}
    (hf : positiveBand f) {b E : ℝ}
    (hE : ∀ s ∈ uIcc 0 b,
      ‖opticsSpatialAnalysis L.light (opticalPullbackDerivativeLp L.slit hR hf s) +
        Complex.I • opticsTransport L.light (opticalProjectedTransport L.light hR hf s)‖ ≤ E) :
    ‖opticalProjectedTransport L.light hR hf b -
      opticalPhase L b (opticsAnalysis L.light (radialLp hf))‖ ≤ E * |b| := by
  let u := opticalProjectedTransport L.light hR hf
  let g (s : ℝ) := opticalPhase L (-s) (u s)
  have hd (s : ℝ) := opticalRotated_hasDerivAt L
    (opticalProjectedTransport_hasDerivAt L.light hR hf s)
  have hder (s : ℝ) : HasDerivAt g (opticalPhase L (-s)
      (opticsSpatialAnalysis L.light (opticalPullbackDerivativeLp L.slit hR hf s) +
        Complex.I • opticsTransport L.light (u s))) s := hd s
  have he : ‖g b - g 0‖ ≤ E * |b| := by
    have h := (convex_uIcc (0:ℝ) b).norm_image_sub_le_of_norm_deriv_le
      (f := g) (fun s _ => (hder s).differentiableAt) (fun s hs => by
        rw [(hder s).deriv]
        exact ((opticalPhase L (-s)).le_opNorm _).trans
          ((mul_le_of_le_one_left (norm_nonneg _) (opticalPhase_norm L (-s))).trans (hE s hs)))
      left_mem_uIcc right_mem_uIcc
    simpa only [sub_zero, Real.norm_eq_abs] using h
  have hdiff : opticalPhase L b (g b - g 0) =
      u b - opticalPhase L b (opticsAnalysis L.light (radialLp hf)) := by
    rw [map_sub]
    change opticalPhase L b (opticalPhase L (-b) (u b)) -
      opticalPhase L b (opticalPhase L (-0) (u 0)) = _
    rw [opticalPhase_add, add_neg_cancel, opticalPhase_zero, neg_zero, opticalPhase_zero]
    dsimp only [u]
    rw [opticalProjectedTransport_zero]
  rw [← hdiff]
  exact ((opticalPhase L b).le_opNorm _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (opticalPhase_norm L b)).trans he)

/-- For every fixed power, the error of finite optical transport is
uniform over the actual flight dates and the full signed mass interval. -/
theorem eventually_drivenFlight_optical_propagation (d : Mesh) (U : Refinement) (B M : ℝ) :
    ∃ C ≥ 0, ∀ᶠ R : ℝ in atTop,
      ∀ {F : Barrier} {s₀ : ℕ} (t : Schedule F d R s₀)
        (hR : 0 < R) (hgap : gap d R ≤ bandwidth R)
        (optics : Optics (drivenAperture d hR hgap)), massLevel d R s₀ ≤ B * R →
        let L := drivenRoute t U hR optics
        ∀ (u : t.Port) (q b : ℝ), |b| ≤ B * R → q ∈ Icc (relayLaunchFirst t u) (L.recv u) →
          let hf := packet_positiveBand L hR u q
          ‖opticalProjectedTransport L.light hR hf b -
            L.light.Z.bounded (forward 1 b) (opticsAnalysis L.light (radialLp hf))‖ ≤ C * R^(-M) := by
  obtain ⟨C, hC, hres⟩ := eventually_drivenFlight_optical_residual d U B (M+1)
  refine ⟨C * |B|, mul_nonneg hC (abs_nonneg _), ?_⟩
  filter_upwards [hres] with R hres
  intro F s₀ t hR hgap O hmass
  dsimp only
  let L := drivenRoute t U hR O
  intro u q b hb hq
  let hf := packet_positiveBand L hR u q
  have h (s : ℝ) (hs : s ∈ uIcc 0 b) : |s| ≤ B * R := by
    have hp : uIcc (0 : ℝ) b ⊆ Icc (-(B * R)) (B * R) :=
      uIcc_subset_Icc (by have := (abs_nonneg b).trans hb; constructor <;> linarith)
        (abs_le.mp hb)
    exact abs_le.mpr (hp hs)
  change ‖opticalProjectedTransport L.light hR hf b -
    opticalPhase L b (opticsAnalysis L.light (radialLp hf))‖ ≤ _
  calc
    _ ≤ (C * R^(-(M+1))) * |b| :=
      opticalPhase_comparison L hR hf (fun s hs => hres t hR hgap O hmass u q s (h s hs) hq)
    _ ≤ (C * R^(-(M+1))) * (|B| * R) := by
      apply mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_right (le_abs_self B) hR.le))
      positivity
    _ = (C * |B|) * R^(-M) := by
      have hs : R^(-(M+1)) * R = R^(-M) := by
        calc
          _ = R^(-(M+1)) * R^(1:ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hR]; congr 1; ring
      calc
        _ = (C * |B|) * (R^(-(M+1)) * R) := by ring
        _ = _ := by rw [hs]

end QG.Scalar.Records
