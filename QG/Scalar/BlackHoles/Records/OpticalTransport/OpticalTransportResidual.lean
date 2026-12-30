import QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalCompressedTransport

/-! A rank-independent comparison of the exact flow derivative and
the installed finite generator. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace ContDiff SchwartzMap

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven
open private opticalFourierOnSchwartz opticalFourierOnSchwartz_apply
  opticalSchwartzTransform_isometry from QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalFourierCarrier
open private opticalCorrection_joint_smooth from QG.Scalar.BlackHoles.Records.OpticalTransport.ApertureTransportL2
open private opticalBplus_smooth from QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalTransportSpectrum
open private opticalSchwartzMomentum opticalSchwartzMomentum_eq from
  QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalGeneratorForm
open private opticsLp opticsLp_momentum_norm from QG.Scalar.BlackHoles.Records.OpticalTransport.RadialOpticalEnergy
open private opticsSpatialAnalysis_inner from QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalCompressedTransport
open private opticalWeight opticalWeight_continuous opticalZIntegrand optical_z_eq
  optical_momentum_band momentum optical_Bplus_add optical_Bplus_smul from QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalForms
open private boundedWeight_pair opticalWeight_norm from QG.Scalar.BlackHoles.Records.OpticalTransport.RadialOpticalTransport

local notation "Sch" => 𝓢(ℝ, ℂ)

variable {d : Mesh} {R : ℝ} {a : Aperture d R}

private theorem Bplus_schwartz_memLp (f : Sch) : MemLp (Bplus f) 2 volume := by
  rw [← funext (opticalFourierOnSchwartz_apply f)]
  exact (opticalFourierOnSchwartz f).memLp 2 volume

private theorem Bplus_schwartz_norm (f : Sch) :
    ‖(Bplus_schwartz_memLp f).toLp (Bplus f)‖ = ‖f.toLp 2‖ := by
  have he : (Bplus_schwartz_memLp f).toLp (Bplus f) = (opticalFourierOnSchwartz f).toLp 2 :=
    Lp.ext ((Bplus_schwartz_memLp f).coeFn_toLp.trans
      (ae_of_all _ fun x => (opticalFourierOnSchwartz_apply f x).symm) |>.trans
      ((opticalFourierOnSchwartz f).memLp 2 volume).coeFn_toLp.symm)
  rw [he]
  exact opticalSchwartzTransform_isometry f

private theorem aperture_z_bound_schwartz (a : Aperture d R) (f g : Sch) :
    ‖zForm a f g‖ ≤ 5 * (‖(opticalSchwartzMomentum f).toLp 2‖ * ‖g.toLp 2‖ +
      ‖f.toLp 2‖ * ‖(opticalSchwartzMomentum g).toLp 2‖) := by
  let A := opticalSchwartzMomentum f
  let B := opticalSchwartzMomentum g
  obtain ⟨hi₁, h₁⟩ := boundedWeight_pair (Bplus_schwartz_memLp A)
    (Bplus_schwartz_memLp g) (opticalWeight_continuous a) (opticalWeight_norm a)
  obtain ⟨hi₂, h₂⟩ := boundedWeight_pair (Bplus_schwartz_memLp f)
    (Bplus_schwartz_memLp B) (opticalWeight_continuous a) (opticalWeight_norm a)
  simp only [Bplus_schwartz_norm] at h₁ h₂
  have he (x : ℝ) : opticalZIntegrand a f g x =
      opticalWeight a x * (conj (Bplus A x) * Bplus g x) +
        opticalWeight a x * (conj (Bplus f x) * Bplus B x) := by
    simp only [opticalZIntegrand, A, B, opticalSchwartzMomentum_eq, mul_add]
  rw [optical_z_eq]
  simp_rw [he]
  rw [integral_add hi₁ hi₂, norm_div, norm_neg, Complex.norm_two]
  have ht := norm_add_le
    (∫ x, opticalWeight a x * (conj (Bplus A x) * Bplus g x))
    (∫ x, opticalWeight a x * (conj (Bplus f x) * Bplus B x))
  have hh := ht.trans (add_le_add h₁ h₂)
  linarith only [hh]

/-- The difference between the exact transported spectrum and the
spectrum synthesized from its installed finite coefficients. -/
def opticalProjectionDefect (O : Optics a) (hR : 0 < R) {f : Wave} (hf : positiveBand f)
    (b : ℝ) (v : (Dits O.n).E) : Sch :=
  (opticalTransportSpectrum_schwartz a hR b hf).choose -
    (O.unit v v).2.2.1.toSchwartzMap (contDiff_infty.mpr (O.unit v v).2.1)

theorem opticalProjectionDefect_apply (O : Optics a) (hR : 0 < R) {f : Wave} (hf : positiveBand f)
    (b : ℝ) (v : (Dits O.n).E) (p : ℝ) :
    opticalProjectionDefect O hR hf b v p = opticalTransportSpectrum a b f p - O.V v p := by
  unfold opticalProjectionDefect
  rw [sub_apply]
  exact congrArg (fun z => z - O.V v p)
    (congrFun (opticalTransportSpectrum_schwartz a hR b hf).choose_spec p)

/-- Compression of the exact derivative differs from the installed
generator by at most a sum of the unweighted and first frequency
norms of the actual discarded spectrum. -/
theorem opticalProjectedTransport_residual_le (O : Optics a) (hR : 0 < R) {f : Wave}
    (hf : positiveBand f) (b : ℝ) (v : (Dits O.n).E) :
    let E := opticalProjectionDefect O hR hf b v
    ‖opticsSpatialAnalysis O (opticalPullbackDerivativeLp a hR hf b) +
      Complex.I • opticsTransport O v‖ ≤
        5 * ((3 * bandwidth R) * ‖E.toLp 2‖ + ‖(opticalSchwartzMomentum E).toLp 2‖) := by
  dsimp only
  let E := opticalProjectionDefect O hR hf b v
  let D := opticalPullbackDerivativeLp a hR hf b
  let D₀ := opticalPullbackDerivativeLp a hR (O.unit v v).2 0
  let w := opticsSpatialAnalysis O D + Complex.I • opticsTransport O v
  have hw : w = opticsSpatialAnalysis O (D - D₀) := by
    rw [map_sub, opticsSpatialAnalysis_transport_zero]
    simp only [w, D, neg_smul, sub_neg_eq_add]
  have hE : Bplus E = aperturePullback a b (Bplus f) - Bplus (O.V v) := by
    let G := (opticalTransportSpectrum_schwartz a hR b hf).choose
    let V := (O.unit v v).2.2.1.toSchwartzMap (contDiff_infty.mpr (O.unit v v).2.1)
    have hG : Bplus (G : Wave) = aperturePullback a b (Bplus f) := by
      rw [(opticalTransportSpectrum_schwartz a hR b hf).choose_spec,
        (opticalTransportSpectrum_Bplus a hR b hf).2]
    change Bplus (↑(G - V : Sch)) = _
    have hsub : (↑(G - V : Sch) : Wave) = (G : Wave) + (-1 : ℂ) • (V : Wave) := by
      funext x
      change (G - V) x = G x + (-1 : ℂ) * V x
      rw [sub_apply]
      ring
    rw [hsub, optical_Bplus_add G.integrable (V.integrable.smul _),
      optical_Bplus_smul, hG]
    change _ = aperturePullback a b (Bplus f) - Bplus (V : Wave)
    simp only [neg_one_smul, sub_eq_add_neg]
  have hD : ((D - D₀ : _) : Wave) =ᵐ[volume] apertureTransportVector a (Bplus E) := by
    have ha := opticalPullbackDerivativeLp_generator_ae a hR hf b
    have hb := opticalPullbackDerivativeLp_ae a hR (O.unit v v).2 0
    rw [aperturePullback_zero] at hb
    have hF := ((opticalCorrection_joint_smooth a hR hf).comp
      ((contDiff_const (c := b)).prodMk contDiff_id)).add (opticalBplus_smooth hf)
    have hF' : Differentiable ℝ (aperturePullback a b (Bplus f)) := by
      have he : (fun x => opticalTransportCorrection a b f x + Bplus f x) =
          aperturePullback a b (Bplus f) := by
        funext x
        simp [opticalTransportCorrection]
      rw [← he]
      exact hF.differentiable (by simp)
    have hV := (opticalBplus_smooth (O.unit v v).2).differentiable (by simp)
    filter_upwards [Lp.coeFn_sub D D₀, ha, hb] with x h₀ h₁ h₂
    change (D - D₀) x = D x - D₀ x at h₀
    rw [h₀, h₁, h₂, hE]
    unfold apertureTransportVector
    rw [deriv_sub (hF' x) (hV x), Pi.sub_apply]
    ring
  have htest (u : (Dits O.n).E) :
      ‖⟪u, w⟫_ℂ‖ ≤ ‖u‖ * (5 * ((3 * bandwidth R) * ‖E.toLp 2‖ +
        ‖(opticalSchwartzMomentum E).toLp 2‖)) := by
    let U := (O.unit u u).2.2.1.toSchwartzMap (contDiff_infty.mpr (O.unit u u).2.1)
    have hu₀ : ‖U.toLp 2‖ = ‖u‖ := (opticsSynthesis O).norm_map u
    have hu₁ : ‖(opticalSchwartzMomentum U).toLp 2‖ ≤ (3 * bandwidth R) * ‖u‖ := by
      have hm : (opticalSchwartzMomentum U : Wave) =ᵐ[volume] momentum (O.V u) :=
        ae_of_all _ (congrFun (opticalSchwartzMomentum_eq U))
      have he : (opticalSchwartzMomentum U).toLp 2 = radialLp (optical_momentum_band (O.unit u u).2) :=
        Lp.ext (((opticalSchwartzMomentum U).memLp 2 volume).coeFn_toLp.trans
          (hm.trans (radialLp_ae _).symm))
      rw [he]
      exact opticsLp_momentum_norm O u
    have hu := opticsSpatialSynthesis_ae O u
    have hform : Complex.I * ⟪u, w⟫_ℂ = zForm a U E := by
      rw [hw, opticsSpatialAnalysis_inner, L2.inner_def]
      rw [← opticalTransport_zForm_schwartz a hR U E]
      congr 1
      apply integral_congr_ae
      filter_upwards [hu, hD] with x hx hy
      rw [RCLike.inner_apply', hx, hy]
      rfl
    have hnorm := congrArg norm hform
    rw [norm_mul, Complex.norm_I, one_mul] at hnorm
    rw [hnorm]
    exact (aperture_z_bound_schwartz a U E).trans (by
      rw [hu₀]
      calc
        _ ≤ 5 * (((3 * bandwidth R) * ‖u‖) * ‖E.toLp 2‖ +
            ‖u‖ * ‖(opticalSchwartzMomentum E).toLp 2‖) := by
          gcongr
        _ = _ := by ring)
  by_cases hzero : w = 0
  · change ‖w‖ ≤ _
    rw [hzero, norm_zero]
    exact mul_nonneg (by norm_num) (add_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (sq_nonneg _) hR.le)) (norm_nonneg _))
      (norm_nonneg _))
  · have h := htest w
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
      pow_two] at h
    exact le_of_mul_le_mul_left h (norm_pos_iff.mpr hzero)

end QG.Scalar.Records
