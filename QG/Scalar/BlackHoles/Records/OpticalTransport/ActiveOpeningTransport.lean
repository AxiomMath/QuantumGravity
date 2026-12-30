import QG.Scalar.BlackHoles.Records.OpticalTransport.ScheduledFlightOpeningCapture
import QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalFourierCarrier
import QG.Scalar.BlackHoles.Records.OpticalTransport.AperturePullbackIsometry

/-! The actual normalized active direction compared with the transported spectrum. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven QG.Canonical.RelayBank
open private openingBasisLp openingProjection from QG.Scalar.BlackHoles.Records.OpticalTransport.OpeningPacketCapture
open private opticalBplusLp opticalBplusLp_norm from QG.Scalar.BlackHoles.Records.OpticalTransport.RadialOpticalTransport
open private norm_sq_of_wave from QG.Scalar.BlackHoles.Records.OpticalTransport.OpeningWindowLeakage

local notation "WaveL2" => (ℝ →₂[volume] ℂ)

variable {c : Constants} {x : Realized c} {F : Barrier} {d : Mesh} {R : ℝ}
  {s₀ : ℕ} {t : Schedule F d R s₀} {L : Route t} {H : Harmonics}
  {u : t.Port} {q y δ : ℝ}

private theorem radialLp_norm_one {f : Wave} (hf : unitWave f) : ‖radialLp hf.1‖ = 1 := by
  have h := (radialLp_inner hf.1 hf.1).trans hf.2
  have hr := congrArg Complex.re h
  rw [← RCLike.re_to_complex, inner_self_eq_norm_sq, Complex.one_re] at hr
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (hr.trans (one_pow 2).symm)

private theorem radialLp_unitWave {f : Wave} (hf : positiveBand f)
    (h : ‖radialLp hf‖ = 1) : unitWave f := by
  refine ⟨hf, ?_⟩
  rw [← radialLp_inner hf hf, inner_self_eq_norm_sq_to_K, h]
  simp

private theorem starProjection_residual_le (S : Submodule ℂ WaveL2)
    [S.HasOrthogonalProjection] (v w : WaveL2) :
    ‖v - S.starProjection v‖ ≤ ‖v - S.starProjection w‖ := by
  rw [Submodule.starProjection_minimal]
  exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩
    (⟨S.starProjection w, S.starProjection_apply_mem w⟩ : S)

private theorem openingProjection_residual_le (A : Opening x H L u q y δ) (v w : WaveL2) :
    ‖v - openingProjection A v‖ ≤ ‖v - openingProjection A w‖ := by
  let S := Submodule.span ℂ (range (openingBasisLp A))
  let : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (finite_range _)
  exact starProjection_residual_le S v w

/-- Exact full-line norm of the rejected part of the original opening synthesis. -/
theorem opticalOpeningGraphError_zero_sq (A : Opening x H L u q y δ) (hR : 0 < R) (b : ℝ)
    {f : Wave} (hf : positiveBand f) :
    let g := opticalTransportSpectrumLp L.slit hR b hf
    let v := radialLp (opticalCutSpectrum_positiveBand L.slit hR b hf)
    ‖g - openingProjection A v‖^2 =
      ∫ p, ‖opticalOpeningGraphError A hR b hf 0 p‖^2 := by
  dsimp only
  apply norm_sq_of_wave
  refine (Lp.coeFn_sub _ _).trans (((opticalTransportSpectrumLp_ae L.slit hR b hf).sub
    (openingSynthesis_ae A (radialLp (opticalCutSpectrum_positiveBand L.slit hR b hf)))).trans ?_)
  exact ae_of_all _ fun p => by simp only [Pi.sub_apply, opticalOpeningGraphError, pow_zero, one_mul]

private theorem opticalCut_rejected_sq (L : Route t) (hR : 0 < R) (b : ℝ)
    {f : Wave} (hf : positiveBand f) :
    let g := opticalTransportSpectrumLp L.slit hR b hf
    let v := radialLp (opticalCutSpectrum_positiveBand L.slit hR b hf)
    ‖g - v‖^2 = ∫ p, ‖opticalRejectedSpectrum L.slit b f 0 p‖^2 := by
  dsimp only
  apply norm_sq_of_wave
  refine (Lp.coeFn_sub _ _).trans
    (((opticalTransportSpectrumLp_ae L.slit hR b hf).sub
      (radialLp_ae (opticalCutSpectrum_positiveBand L.slit hR b hf))).trans ?_)
  refine ae_of_all _ fun p => ?_
  simp only [Pi.sub_apply, opticalCutSpectrum, opticalRejectedSpectrum, pow_one, pow_zero,
    mul_one, Complex.ofReal_sub, Complex.ofReal_one]
  ring

private theorem transportLp_norm_one (L : Route t) (hR : 0 < R) (b : ℝ)
    {f : Wave} (hf : unitWave f) :
    ‖opticalTransportSpectrumLp L.slit hR b hf.1‖ = 1 := by
  rw [← opticalFourierSynthesis.norm_map, opticalFourierSynthesis_transport,
    ← aperturePullbackIsometry_prepared, LinearIsometry.norm_map, opticalBplusLp_norm]
  exact radialLp_norm_one hf

private theorem activeWave_eq_smul_projection (A : Opening x H L u q y δ) (a : ℝ)
    (hf : positiveBand (openingRadialWave A a)) :
    let hp : positiveBand (projected L u q) := (L.light.unit _ 0).2
    radialLp hf = (a : ℂ) • openingProjection A (radialLp hp) := by
  dsimp only
  let hp : positiveBand (projected L u q) := (L.light.unit _ 0).2
  have he : openingRadialWave A a = (a : ℂ) • openingSynthesis A (radialLp hp) := by
    rw [openingRadialWave, ← algebraMap_smul ℂ]
    congr 1
    unfold openingSynthesis
    apply Finset.sum_congr rfl
    intro j _
    rw [show ⟪openingBasisLp A j, radialLp hp⟫_ℂ = waveGram (A.basis j) (projected L u q)
      from radialLp_inner (A.unit j j).1 hp]
  apply Lp.ext
  have hae : openingRadialWave A a =ᵐ[volume] (a : ℂ) • openingSynthesis A (radialLp hp) :=
    ae_of_all _ (congrFun he)
  exact (radialLp_ae hf).trans (hae.trans
    (((Lp.coeFn_smul _ _).trans ((openingSynthesis_ae A (radialLp hp)).const_smul _)).symm))

private theorem positive_rescale_error (v g : WaveL2) (r : ℝ) (hr : 0 ≤ r)
    (h : ‖(r : ℂ) • v‖ = 1) (hg : ‖g‖ = 1) :
    ‖(r : ℂ) • v - g‖ ≤ 2 * ‖v - g‖ := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr] at h
  have hs : ‖(r : ℂ) • v - v‖ = |‖v‖ - 1| := by
    rw [show (r : ℂ) • v - v = ((r : ℂ) - 1) • v by rw [sub_smul, one_smul],
      norm_smul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    calc
      |r - 1| * ‖v‖ = |(r - 1) * ‖v‖| := by rw [abs_mul, abs_of_nonneg (norm_nonneg v)]
      _ = _ := by rw [sub_mul, one_mul, h, abs_sub_comm]
  have hb := abs_norm_sub_norm_le v g
  rw [hg] at hb
  exact (norm_sub_le_norm_sub_add_norm_sub _ v _).trans (by linarith)

/-- The smooth comparison wave obtained by positively normalizing the
literal band-cut transport. It keeps the full-line transport phase. -/
def normalizedCutTransport (L : Route t) (hR : 0 < R) (b : ℝ) {f : Wave}
    (hf : positiveBand f) : Wave :=
  let hcut := opticalCutSpectrum_positiveBand L.slit hR b hf
  ((‖radialLp hcut‖⁻¹ : ℝ) : ℂ) • opticalCutSpectrum L.slit b f

open private positiveBandSubmodule from QG.Scalar.BlackHoles.Records.OpticalTransport.Optics
open private radialLp_smul from QG.Scalar.BlackHoles.Records.OpticalTransport.OpeningPacketCapture

/-- The normalized comparison is a unit positive-band wave whenever the
rejection norm is strictly below one. Its full-line norm error pays
twice the same rejection norm. -/
theorem normalizedCutTransport_compare (L : Route t) (hR : 0 < R) (b : ℝ)
    {f : Wave} (hf : unitWave f) (hE : Real.sqrt
      (∫ p, ‖opticalRejectedSpectrum L.slit b f 0 p‖^2) < 1) :
    ∃ hn : unitWave (normalizedCutTransport L hR b hf.1),
      ‖radialLp hn.1 - opticalTransportSpectrumLp L.slit hR b hf.1‖ ≤ 2 * Real.sqrt
        (∫ p, ‖opticalRejectedSpectrum L.slit b f 0 p‖^2) := by
  let hcut := opticalCutSpectrum_positiveBand L.slit hR b hf.1
  let v := radialLp hcut
  let g := opticalTransportSpectrumLp L.slit hR b hf.1
  let r := ‖v‖⁻¹
  have hg := transportLp_norm_one L hR b hf
  have he : ‖g - v‖ = Real.sqrt (∫ p, ‖opticalRejectedSpectrum L.slit b f 0 p‖^2) := by
    rw [← opticalCut_rejected_sq L hR b hf.1, Real.sqrt_sq (norm_nonneg _)]
  have hv : ‖v‖ ≠ 0 := by
    intro hn
    rw [norm_eq_zero.mp hn, sub_zero, hg] at he
    linarith
  have hb : positiveBand (normalizedCutTransport L hR b hf.1) :=
    positiveBandSubmodule.smul_mem (r : ℂ) hcut
  have hs : radialLp hb = (r : ℂ) • v := radialLp_smul _ hcut hb
  have hu : ‖radialLp hb‖ = 1 := by
    rw [hs, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ hv]
  refine ⟨radialLp_unitWave hb hu, ?_⟩
  rw [hs, ← he, norm_sub_rev g v]
  exact positive_rescale_error v g r (inv_nonneg.mpr (norm_nonneg _)) (hs ▸ hu) hg

/-- The actual active direction is close to the unit uncut transported
spectrum. The two terms measure the mismatch of the installed belt
evolution and the opening graph at power zero. -/
theorem openingActive_transport_error (A : Opening x H L u q y δ) (hR : 0 < R)
    (a : ℝ) (ha : 0 < a) (hactive : unitWave (openingRadialWave A a)) :
    let hf := packet_positiveBand L hR u q
    let hp : positiveBand (projected L u q) := (L.light.unit _ 0).2
    let b := L.m q
    let g := opticalTransportSpectrumLp L.slit hR b hf
    let O := Real.sqrt (∫ p, ‖opticalOpeningGraphError A hR b hf 0 p‖^2)
    ‖radialLp hactive.1 - g‖ ≤ 2 * (‖g - radialLp hp‖ + O) := by
  dsimp only
  let hf := packet_positiveBand L hR u q
  let b := L.m q
  let g := opticalTransportSpectrumLp L.slit hR b hf
  let v := radialLp (opticalCutSpectrum_positiveBand L.slit hR b hf)
  let hp : positiveBand (projected L u q) := (L.light.unit _ 0).2
  let p := radialLp hp
  let O := Real.sqrt (∫ z, ‖opticalOpeningGraphError A hR b hf 0 z‖^2)
  have hg : ‖g‖ = 1 := transportLp_norm_one L hR b (packet_unitWave L hR u q)
  have hO : ‖g - openingProjection A v‖ = O := by
    dsimp only [O]
    rw [← opticalOpeningGraphError_zero_sq, Real.sqrt_sq (norm_nonneg _)]
  have hpart : ‖openingProjection A p - openingProjection A g‖ ≤ ‖p - g‖ := by
    rw [← map_sub]
    let S := Submodule.span ℂ (range (openingBasisLp A))
    let : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (finite_range _)
    exact Submodule.norm_starProjection_apply_le S (p - g)
  have hproj : ‖openingProjection A p - g‖ ≤ ‖g - p‖ + O := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (openingProjection A g) _).trans ?_
    rw [norm_sub_rev (openingProjection A g) g, norm_sub_rev g p]
    exact add_le_add hpart ((openingProjection_residual_le A g v).trans_eq hO)
  have hz := activeWave_eq_smul_projection A a hactive.1
  dsimp only at hz
  have hn := radialLp_norm_one hactive
  rw [hz] at hn ⊢
  exact (positive_rescale_error _ _ a ha.le hn hg).trans (mul_le_mul_of_nonneg_left hproj (by norm_num))

end QG.Scalar.Records
