import QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalSpectrumPlancherel
import QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalWeightedLeakage
import QG.Scalar.BlackHoles.Records.OpticalTransport.BeltPacketTails

/-! Capture by the same installed belt projection, after the exact optical
flow. -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff SchwartzMap

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven
open private belt_profile_ae belt_defect_sq_le belt_spatial_norm_le from
  QG.Scalar.BlackHoles.Records.OpticalTransport.BeltPacketTails
open private opticalBplus_memLp opticalBplusLp opticalBplusLp_norm from
  QG.Scalar.BlackHoles.Records.OpticalTransport.RadialOpticalTransport
open private optical_Bplus_add optical_Bplus_continuous from QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalForms
open private L2_norm_sq_eq_integral from QG.Scalar.Scattering.LateTime.Groups.BoundedKernelColumns

local notation "WaveL2" => (ℝ →₂[volume] ℂ)

private theorem lp_sq_eq {f : Wave} (hf : MemLp f 2 volume) :
    ‖hf.toLp f‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 := by
  rw [L2_norm_sq_eq_integral]
  exact integral_congr_ae (hf.coeFn_toLp.mono fun _ h => by simp only [h])

private theorem lp_of_schwartz_transform (f : 𝓢(ℝ, ℂ)) :
    MemLp (Bplus (f : Wave)) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm]
  · exact (opticalBplus_schwartz_plancherel f).1
  · exact (optical_Bplus_continuous f.integrable).aestronglyMeasurable

private theorem optical_distance_space (G W : 𝓢(ℝ, ℂ)) :
    Bplus (G : Wave) = Bplus (W : Wave) + Bplus (G - W : 𝓢(ℝ, ℂ)) := by
  rw [← optical_Bplus_add W.integrable (G - W).integrable]
  congr 1
  funext z
  simp only [Pi.add_apply, sub_apply]
  abel

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ} {t : Schedule F d R s₀}

/-- An arbitrary Schwartz spectrum with small spatial and frequency losses
is captured by the original threshold projection. The bound uses its actual
norm and allows frequency-weighted spectra. -/
theorem beltSchwartz_projection_sq_le (L : Route t) (hR : 0 < R) (G : 𝓢(ℝ, ℂ))
    (hv : positiveBand (fun p => (L.slit.η p : ℂ) * G p))
    (hw : positiveBand (fun p => (L.slit.η p : ℂ)^2 * G p)) :
    let v := radialLp hv
    let A := ∫ z in (apertureSpatialWindow d R)ᶜ, ‖Bplus (G : Wave) z‖^2
    let E := ∫ p, ‖((1 : ℂ) - (L.slit.η p : ℂ)) * G p‖^2
    ‖v - opticsProjection L.light v‖^2 ≤ 8 * ‖G.toLp 2‖ * (Real.sqrt A + 2 * Real.sqrt E) := by
  dsimp only
  let g : Wave := G
  let η := fun p => (L.slit.η p : ℂ)
  let vf := fun p => η p * g p
  let wf := fun p => η p ^ 2 * g p
  let v := radialLp hv
  let S := apertureSpatialRestriction L.slit
  let X := Bplus (G : Wave)
  let I := apertureSpatialWindow d R
  let A := ∫ z in Iᶜ, ‖X z‖^2
  let RE := fun p => ((1 : ℂ) - (L.slit.η p : ℂ)) * G p
  let E := ∫ p, ‖RE p‖^2
  let P := ‖G.toLp 2‖
  let W : 𝓢(ℝ, ℂ) := hw.2.1.toSchwartzMap (contDiff_infty.mpr hw.1)
  let Z := G - W
  have hG' : (∫ p, ‖G p‖^2) = P^2 := (lp_sq_eq (G.memLp 2 volume)).symm
  have hnormEta (p : ℝ) : ‖η p‖ ≤ 1 := by
    have h := L.slit.band.2.1 p
    simpa only [η, Complex.norm_real, Real.norm_of_nonneg h.1] using h.2
  have hv_ae : (v : Wave) =ᵐ[volume] vf := radialLp_ae hv
  have hvnorm : ‖v‖ ≤ P := by
    have hInt : Integrable (fun p => ‖vf p‖^2) :=
      (memLp_two_iff_integrable_sq_norm (Lp.memLp v).aestronglyMeasurable).mp (Lp.memLp v)
      |>.congr (hv_ae.mono fun _ h => by simp only [h])
    have he : ‖v‖^2 = ∫ p, ‖vf p‖^2 := by
      rw [L2_norm_sq_eq_integral]
      exact integral_congr_ae (hv_ae.mono fun _ h => by simp only [h])
    have hi := integral_mono hInt
      ((memLp_two_iff_integrable_sq_norm G.continuous.aestronglyMeasurable).mp (G.memLp 2 volume))
      (fun p => by
        simp only [vf, g, norm_mul]
        exact pow_le_pow_left₀ (by positivity)
          (mul_le_of_le_one_left (norm_nonneg _) (hnormEta p)) _)
    rw [← he, hG'] at hi
    exact (sq_le_sq₀ (norm_nonneg v) (norm_nonneg _)).mp hi
  have hZbound (p : ℝ) : ‖Z p‖ ≤ 2 * ‖RE p‖ := by
    change ‖G p - wf p‖ ≤ _
    have he : g p - wf p = (1 + η p) * RE p := by
      simp only [wf, RE, η, g]
      ring
    rw [he, norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (norm_add_le _ _).trans (by rw [norm_one]; linarith [hnormEta p])
  have hZI : Integrable (fun p => ‖Z p‖^2) :=
    (memLp_two_iff_integrable_sq_norm Z.continuous.aestronglyMeasurable).mp (Z.memLp 2 volume)
  have hEI : Integrable (fun p => ‖RE p‖^2) := by
    let V : 𝓢(ℝ, ℂ) := hv.2.1.toSchwartzMap (contDiff_infty.mpr hv.1)
    have he : (G - V : 𝓢(ℝ, ℂ)) =ᵐ[volume] RE := by
      refine ae_of_all _ fun p => ?_
      change G p - vf p = RE p
      simp only [RE, vf, η, g]
      ring
    exact ((memLp_two_iff_integrable_sq_norm (G - V).continuous.aestronglyMeasurable).mp
      ((G - V).memLp 2 volume)).congr (he.mono fun _ h => by simp only [h])
  have hZsq : (∫ p, ‖Z p‖^2) ≤ 4 * E := by
    have hle := integral_mono hZI (hEI.const_mul 4) (fun p => by
      have hp := pow_le_pow_left₀ (norm_nonneg _) (hZbound p) 2
      convert hp using 1; ring)
    rwa [integral_const_mul] at hle
  let X₀ : WaveL2 := (lp_of_schwartz_transform G).toLp (Bplus (G : Wave))
  let D₀ : WaveL2 := (lp_of_schwartz_transform Z).toLp (Bplus (Z : Wave))
  have hXm : MemLp X 2 volume := lp_of_schwartz_transform G
  have hI : MeasurableSet I := measurableSet_Ioc
  have hIc : MemLp (Iᶜ.indicator X) 2 volume := hXm.indicator hI.compl.nullMeasurableSet
  let Xc : WaveL2 := hIc.toLp (Iᶜ.indicator X)
  have hD : ‖D₀‖ ≤ 2 * Real.sqrt E := by
    have he : ‖D₀‖^2 = ∫ p, ‖Z p‖^2 :=
      (lp_sq_eq (lp_of_schwartz_transform Z)).trans (opticalBplus_schwartz_plancherel Z).2
    rw [← he] at hZsq
    have hE0 : 0 ≤ E := integral_nonneg fun _ => sq_nonneg _
    apply (sq_le_sq₀ (norm_nonneg D₀) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt hE0]
    norm_num
    exact hZsq
  have hX₀ : ‖X₀‖ = P := by
    have hc := lp_sq_eq (lp_of_schwartz_transform G)
    change ‖X₀‖^2 = ∫ z, ‖Bplus (G : Wave) z‖^2 at hc
    rw [(opticalBplus_schwartz_plancherel G).2, hG'] at hc
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hc
  have hXc : ‖Xc‖ = Real.sqrt A := by
    have hc := lp_sq_eq hIc
    have he : (fun z => ‖Iᶜ.indicator X z‖^2) =
        Iᶜ.indicator (fun z => ‖X z‖^2) := by
      funext z
      by_cases hz : z ∈ Iᶜ <;> simp [hz]
    rw [he, integral_indicator hI.compl] at hc
    exact (Real.sqrt_sq (norm_nonneg Xc)).symm.trans (congrArg Real.sqrt hc)
  have hSv_ae : (S v : Wave) =ᵐ[volume] I.indicator (Bplus (W : Wave)) := by
    have he : (fun p => η p * vf p) = (W : Wave) := by
      funext p
      change η p * (η p * g p) = η p ^ 2 * g p
      ring
    have h := belt_profile_ae L hv
    change (S v : Wave) =ᵐ[volume] I.indicator (Bplus (fun p => η p * vf p)) at h
    rwa [he] at h
  have hsplit : ∀ᵐ z ∂volume, ‖(X₀ - S v - Xc) z‖ ≤ ‖D₀ z‖ := by
    filter_upwards [Lp.coeFn_sub (X₀ - S v) Xc, Lp.coeFn_sub X₀ (S v),
      (lp_of_schwartz_transform G).coeFn_toLp, hSv_ae, hIc.coeFn_toLp,
      (lp_of_schwartz_transform Z).coeFn_toLp] with z h₁ h₂ h₃ h₄ h₅ h₆
    change (X₀ - S v - Xc) z = (X₀ - S v) z - Xc z at h₁
    change (X₀ - S v) z = X₀ z - S v z at h₂
    change X₀ z = Bplus (G : Wave) z at h₃
    change Xc z = Iᶜ.indicator X z at h₅
    change D₀ z = Bplus (Z : Wave) z at h₆
    rw [h₁, h₂, h₃, h₄, h₅, h₆]
    by_cases hz : z ∈ I
    · rw [indicator_of_mem hz, indicator_of_notMem (by simpa using hz)]
      have he : Bplus (G : Wave) z = Bplus (W : Wave) z + Bplus (Z : Wave) z :=
        congrFun (optical_distance_space G W) z
      rw [he, sub_zero, add_sub_cancel_left]
    · rw [indicator_of_notMem hz, indicator_of_mem hz, sub_zero, sub_self, norm_zero]
      exact norm_nonneg _
  have hs : P ≤ ‖S v‖ + (Real.sqrt A + 2 * Real.sqrt E) := by
    let e := X₀ - S v - Xc
    have he : ‖e‖ ≤ ‖D₀‖ := Lp.norm_le_norm_of_ae_le hsplit
    have hsum : X₀ = e + Xc + S v := by dsimp only [e]; abel
    calc
      P = ‖X₀‖ := hX₀.symm
      _ ≤ ‖e‖ + ‖Xc‖ + ‖S v‖ := by
        rw [hsum]
        exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ ‖S v‖ + (Real.sqrt A + 2 * Real.sqrt E) := by linarith
  have hSv : ‖S v‖ ≤ P := (belt_spatial_norm_le L hv).trans hvnorm
  have hdefect := belt_defect_sq_le L hR hv
  have hproj := opticsProjection_error L.light hR v
  have hquad := pow_le_pow_left₀ (norm_nonneg _) hproj 2
  change ‖v - opticsProjection L.light v‖^2 ≤ 8 * P * (Real.sqrt A + 2 * Real.sqrt E)
  refine hquad.trans ?_
  have hd₁ : P - ‖S v‖ ≤ Real.sqrt A + 2 * Real.sqrt E := by linarith
  have hd₂ : P + ‖S v‖ ≤ 2 * P := by linarith
  have hcost := mul_le_mul hd₁ hd₂ (by positivity) (by positivity)
  have h₁ := pow_le_pow_left₀ (norm_nonneg v) hvnorm 2
  nlinarith

set_option maxHeartbeats 1000000 in
/-- The transported packet after the original radial cutoff, using the
actual lost spatial and frequency mass. -/
theorem transportedBelt_projection_sq_le (L : Route t) (hR : 0 < R)
    (b : ℝ) {f : Wave} (hf : positiveBand f) (hunit : ‖radialLp hf‖ = 1) :
    let h := opticalTransportSpectrum_cut_positiveBand L.slit hR b hf (k := 1) (by decide)
    let v := radialLp h
    let X := aperturePullback L.slit b (Bplus f)
    let A := ∫ z in (apertureSpatialWindow d R)ᶜ, ‖X z‖^2
    let E := ∫ p, ‖opticalRejectedSpectrum L.slit b f 0 p‖^2
    ‖v - opticsProjection L.light v‖^2 ≤ 8 * (Real.sqrt A + 2 * Real.sqrt E) := by
  dsimp only
  obtain ⟨G, hG⟩ := opticalTransportSpectrum_schwartz L.slit hR b hf
  have hX : Bplus (G : Wave) = aperturePullback L.slit b (Bplus f) := by
    rw [hG]
    exact (opticalTransportSpectrum_Bplus L.slit hR b hf).2
  have hP : ‖G.toLp 2‖ = 1 := by
    have hF := lp_sq_eq (opticalBplus_memLp hf)
    change ‖opticalBplusLp hf‖^2 = _ at hF
    rw [opticalBplusLp_norm hf, hunit, one_pow] at hF
    have hs : ‖G.toLp 2‖^2 = ∫ p, ‖G p‖^2 := lp_sq_eq (G.memLp 2 volume)
    rw [← (opticalBplus_schwartz_plancherel G).2, hX,
      aperturePullback_mass_univ L.slit hR, ← hF] at hs
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (hs.trans (one_pow 2).symm)
  have hv : positiveBand (fun p => (L.slit.η p : ℂ) * G p) := by
    simpa only [hG, pow_one] using
      opticalTransportSpectrum_cut_positiveBand L.slit hR b hf (k := 1) (by decide)
  have hw : positiveBand (fun p => (L.slit.η p : ℂ)^2 * G p) := by
    simpa only [hG] using
      opticalTransportSpectrum_cut_positiveBand L.slit hR b hf (k := 2) (by decide)
  have eqv : radialLp hv = radialLp
      (opticalTransportSpectrum_cut_positiveBand L.slit hR b hf (k := 1) (by decide)) := by
    apply Lp.ext
    refine (radialLp_ae hv).trans ?_
    have he : (fun p => (L.slit.η p : ℂ) * G p) =ᵐ[volume]
        (fun p => (L.slit.η p : ℂ)^1 * opticalTransportSpectrum L.slit b f p) :=
      ae_of_all _ fun p => by
        dsimp only
        rw [pow_one, ← congrFun hG p]
    exact he.trans (radialLp_ae (opticalTransportSpectrum_cut_positiveBand L.slit hR b hf
      (k := 1) (by decide))).symm
  have h := beltSchwartz_projection_sq_le L hR G hv hw
  dsimp only at h
  rw [eqv, hP, mul_one, hX] at h
  simpa only [hG, opticalRejectedSpectrum, pow_zero, mul_one, one_mul, Complex.ofReal_sub,
    Complex.ofReal_one] using h

end QG.Scalar.Records
