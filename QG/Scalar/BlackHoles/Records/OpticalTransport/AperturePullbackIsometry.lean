import QG.Scalar.BlackHoles.Records.OpticalTransport.ApertureTransportL2

/-! The actual half-density flow acts isometrically on the full original
Lebesgue Hilbert space. -/

noncomputable section
open Filter MeasureTheory Set

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven
open private L2_norm_sq_eq_integral from QG.Scalar.Scattering.LateTime.Groups.BoundedKernelColumns
open private opticalBplus_memLp opticalBplusLp from QG.Scalar.BlackHoles.Records.OpticalTransport.RadialOpticalTransport

local notation "WaveL2" => (ℝ →₂[volume] ℂ)

variable {d : Mesh} {R : ℝ}

private theorem apertureFlow_image_null (a : Aperture d R) (hR : 0 < R) (b : ℝ)
    {S : Set ℝ} (hS : MeasurableSet S) (hzero : volume S = 0) : volume (a.G b '' S) = 0 := by
  rw [← lintegral_deriv_eq_volume_image_of_monotoneOn hS
    (fun x _ => (aperture_flow_hasDerivAt_space a hR b x).differentiableAt.hasDerivAt.hasDerivWithinAt)
    ((aperture_flow_strictMono a hR b).monotone.monotoneOn S),
    Measure.restrict_eq_zero.mpr hzero, lintegral_zero_measure]

private theorem apertureFlow_quasiMeasurePreserving (a : Aperture d R) (hR : 0 < R)
    (b : ℝ) : Measure.QuasiMeasurePreserving (a.G b) volume volume := by
  have hc : Continuous (a.G b) :=
    (aperture_flow_continuous_joint a hR).comp (continuous_const.prodMk continuous_id)
  refine ⟨hc.measurable, ?_⟩
  intro S hs
  obtain ⟨T, hST, hT, hT₀⟩ := exists_measurable_superset_of_null hs
  refine measure_mono_null hST ?_
  rw [Measure.map_apply hc.measurable hT]
  have he : a.G b ⁻¹' T = a.G (-b) '' T := by
    ext x
    constructor
    · intro hx
      exact ⟨a.G b x, hx, aperture_flow_inverse a hR b x⟩
    · rintro ⟨y, hy, rfl⟩
      change a.G b (a.G (-b) y) ∈ T
      rwa [show a.G b (a.G (-b) y) = y by
        simpa only [neg_neg] using aperture_flow_inverse a hR (-b) y]
  rw [he]
  exact apertureFlow_image_null a hR (-b) hT hT₀

private theorem aperturePullback_congr_ae (a : Aperture d R) (hR : 0 < R)
    (b : ℝ) {f g : Wave} (h : f =ᵐ[volume] g) :
    aperturePullback a b f =ᵐ[volume] aperturePullback a b g :=
  ((apertureFlow_quasiMeasurePreserving a hR b).ae h).mono fun x hx => by
    rw [aperturePullback, aperturePullback, hx]

private theorem aperturePullbackLp_mem (a : Aperture d R) (hR : 0 < R)
    (b : ℝ) (f : WaveL2) : MemLp (aperturePullback a b f) 2 volume := by
  have hJ : Continuous (fun x => deriv (a.G b) x) := by
    let L := Lw d R
    have hL : L ≠ 0 := (Real.rpow_pos_of_pos hR _).ne'
    have h (x : ℝ) : normalizedApertureJacobian a (b/L, x/L) = deriv (a.G b) x := by
      rw [normalizedApertureJacobian_eq a hR]
      have e (w : ℝ) : L * (w/L) = w := by field_simp [hL]
      rw [e, e]
    simp_rw [← h]
    exact (normalizedApertureJacobian_contDiff a hR).continuous.comp (by fun_prop)
  have hm : AEStronglyMeasurable (aperturePullback a b f) volume := by
    unfold aperturePullback
    exact ((Complex.continuous_ofReal.comp hJ.sqrt).aestronglyMeasurable).mul
      (((Lp.memLp f).aestronglyMeasurable).comp_quasiMeasurePreserving
        (apertureFlow_quasiMeasurePreserving a hR b))
  rw [memLp_two_iff_integrable_sq_norm hm]
  have hI := (memLp_two_iff_integrable_sq_norm ((Lp.memLp f).aestronglyMeasurable)).mp (Lp.memLp f)
  have hr := (integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
    (s := (univ : Set ℝ)) MeasurableSet.univ
    (fun x _ => (aperture_flow_hasDerivAt_space a hR b x).differentiableAt.hasDerivAt.hasDerivWithinAt)
    ((aperture_flow_strictMono a hR b).monotone.monotoneOn univ) (fun x => ‖f x‖^2)).mp
      hI.integrableOn
  rw [integrableOn_univ] at hr
  refine hr.congr (ae_of_all _ fun x => ?_)
  simp only [aperturePullback, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (aperture_flow_jacobian_pos a hR b x).le, smul_eq_mul]

private def aperturePullbackOnLp (a : Aperture d R) (hR : 0 < R) (b : ℝ)
    (f : WaveL2) : WaveL2 :=
  (aperturePullbackLp_mem a hR b f).toLp (aperturePullback a b f)

private theorem aperturePullbackOnLp_ae (a : Aperture d R) (hR : 0 < R) (b : ℝ) (f : WaveL2) :
    (aperturePullbackOnLp a hR b f : Wave) =ᵐ[volume] aperturePullback a b f :=
  (aperturePullbackLp_mem a hR b f).coeFn_toLp

/-- Full Lebesgue isometry of the half-density flow for all signed
times. Every factor of its Jacobian is the one of the installed slit. -/
def aperturePullbackIsometry (a : Aperture d R) (hR : 0 < R) (b : ℝ) :
    WaveL2 →ₗᵢ[ℂ] WaveL2 where
  toLinearMap := {
    toFun := aperturePullbackOnLp a hR b
    map_add' f g := Lp.ext (by
      have ha := aperturePullback_congr_ae a hR b (Lp.coeFn_add f g)
      filter_upwards [aperturePullbackOnLp_ae a hR b (f + g), ha,
        Lp.coeFn_add (aperturePullbackOnLp a hR b f) (aperturePullbackOnLp a hR b g),
        aperturePullbackOnLp_ae a hR b f, aperturePullbackOnLp_ae a hR b g] with x h₀ h₁ h₂ h₃ h₄
      rw [h₀, h₁, h₂, Pi.add_apply, h₃, h₄]
      simp only [aperturePullback, Pi.add_apply, mul_add])
    map_smul' c f := Lp.ext (by
      have hs := aperturePullback_congr_ae a hR b (Lp.coeFn_smul c f)
      filter_upwards [aperturePullbackOnLp_ae a hR b (c • f), hs,
        Lp.coeFn_smul c (aperturePullbackOnLp a hR b f),
        aperturePullbackOnLp_ae a hR b f] with x h₀ h₁ h₂ h₃
      rw [h₀, h₁, RingHom.id_apply, h₂, Pi.smul_apply, h₃]
      simp only [aperturePullback, Pi.smul_apply, smul_eq_mul]
      ring) }
  norm_map' f := by
    have he : ‖aperturePullbackOnLp a hR b f‖^2 = ‖f‖^2 := by
      rw [L2_norm_sq_eq_integral, L2_norm_sq_eq_integral f, ← aperturePullback_mass_univ a hR b f]
      exact integral_congr_ae ((aperturePullbackOnLp_ae a hR b f).mono fun _ h =>
        congrArg (fun z : ℂ => ‖z‖^2) h)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

theorem aperturePullbackIsometry_ae (a : Aperture d R) (hR : 0 < R) (b : ℝ) (f : WaveL2) :
    (aperturePullbackIsometry a hR b f : Wave) =ᵐ[volume] aperturePullback a b f :=
  aperturePullbackOnLp_ae a hR b f

/-- The full isometry agrees with the strongly differentiable prepared-wave flow. -/
theorem aperturePullbackIsometry_prepared (a : Aperture d R) (hR : 0 < R) (b : ℝ)
    {f : Wave} (hf : positiveBand f) :
    aperturePullbackIsometry a hR b (opticalBplusLp hf) = opticalPullbackLp a hR hf b :=
  Lp.ext ((aperturePullbackIsometry_ae a hR b _).trans
    ((aperturePullback_congr_ae a hR b (opticalBplus_memLp hf).coeFn_toLp).trans
      (opticalPullbackLp_ae a hR hf b).symm))

end QG.Scalar.Records
