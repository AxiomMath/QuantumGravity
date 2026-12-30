import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightBeltCapture
import QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalGeneratorForm

/-! Spatial rejection of the actual frequency-weighted moving packet. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven
open QG.Canonical.BH.Driven (Refinement)
open private momentum momentum_apply optical_momentum_band optical_band_integrable from
  QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalForms
open private Bplus_hasDerivAt_momentum opticalSchwartzMomentum opticalSchwartzMomentum_eq from QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalGeneratorForm
open private packet_price_bounds from QG.Scalar.BlackHoles.Records.OpticalTransport.FlightPacketProfile
open private sqrt_le_scaled_rpow from QG.Scalar.BlackHoles.Records.OpticalTransport.FlightBeltCapture
open private fourierEnvelopeMoment_integrable from QG.Scalar.BlackHoles.Records.OpticalTransport.FlightPacketTails
open private opticalBplus_memLp opticalBplusLp_norm from QG.Scalar.BlackHoles.Records.OpticalTransport.RadialOpticalTransport
open private opticalTransportCorrection_support from QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalTransportSpectrum

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ} {t : Schedule F d R s₀}

private theorem packet_momentum_Bplus (L : Route t) (hR : 0 < R)
    (u : t.Port) (q z : ℝ) :
    let G := gap d R
    let p := price t u
    let b : Wave := fun a => L.packet a
    let y := G * (z - Lw d R - (q - portTime t u))
    Bplus (momentum (packet L u q)) z =
      (Real.sqrt G : ℂ) * cis (p * (z - Lw d R)) *
        ((p : ℂ) * Bplus b y + (G : ℂ) * Bplus (momentum b) y) := by
  dsimp only
  let G := gap d R
  let p := price t u
  let b : Wave := fun a => L.packet a
  let y (s : ℝ) := G * (s - Lw d R - (q - portTime t u))
  let θ (s : ℝ) := p * (s - Lw d R)
  have bs : ContDiff ℝ ∞ b := Complex.ofRealCLM.contDiff.comp (contDiff_infty.mpr L.shape.1.1)
  have bc : HasCompactSupport b := by
    refine (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).of_isClosed_subset isClosed_closure ?_
    apply closure_minimal _ isClosed_Icc
    intro x hx
    have hp : x ∈ tsupport L.packet := subset_tsupport _ fun h => hx (by simp [b, h])
    exact Ioo_subset_Icc_self (L.shape.1.2.2.2 hp)
  have bi : Integrable b := bs.continuous.integrable_of_hasCompactSupport bc
  have bmi : Integrable (fun a => a * b a) := by
    apply (Complex.continuous_ofReal.mul bs.continuous).integrable_of_hasCompactSupport
    exact bc.mul_left
  have hy : HasDerivAt y G z := by
    simpa only [y, mul_one] using
      (((hasDerivAt_id' z).sub_const (Lw d R)).sub_const (q - portTime t u)).const_mul G
  have hθ : HasDerivAt θ p z := by
    simpa only [θ, mul_one] using ((hasDerivAt_id' z).sub_const (Lw d R)).const_mul p
  have hs := (QG.Scalar.Barriers.hasDerivAt_cis 1 (θ z)).scomp z hθ
  have hs' : HasDerivAt (fun s => cis (θ s)) (p • (Complex.I * cis (θ z))) z := by
    simpa only [Function.comp_def, one_mul, Complex.ofReal_one, mul_one] using hs
  have hB := (Bplus_hasDerivAt_momentum bi bmi (y z)).scomp z hy
  have hprod := ((hs'.const_mul (Real.sqrt G : ℂ)).mul hB)
  have hfun : (fun w => (Real.sqrt G : ℂ) * cis (θ w)) * (Bplus b ∘ y) =
      Bplus (packet L u q) := funext fun w => (packet_Bplus L hR u q w).symm
  rw [hfun] at hprod
  have hpacket := Bplus_hasDerivAt_momentum
    (optical_band_integrable (packet_positiveBand L hR u q))
    (optical_band_integrable (optical_momentum_band (packet_positiveBand L hR u q))) z
  have he := hpacket.unique hprod
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  apply mul_left_cancel₀ hI
  rw [he]
  simp only [y, θ, p, G, b, Function.comp_apply, Complex.real_smul]
  ring

private theorem weighted_packet_outside_belt (L : Route t) (hR : 0 < R)
    (u : t.Port) (q b : ℝ) {G : 𝓢(ℝ, ℂ)}
    (hG : (G : Wave) = opticalTransportSpectrum L.slit b (packet L u q))
    {z : ℝ} (hz : z ∈ (apertureSpatialWindow d R)ᶜ) :
    Bplus (momentum (G : Wave)) z = Bplus (momentum (packet L u q)) z := by
  let f := packet L u q
  let V := Icc (0.6 * Lw d R) (5.4 * Lw d R)
  have hL : 0 < Lw d R := Real.rpow_pos_of_pos hR _
  have hV : z ∉ V := fun h => hz ⟨by linarith [h.1], by linarith [h.2]⟩
  have hz' : Vᶜ ∈ 𝓝 z := isClosed_Icc.isOpen_compl.mem_nhds hV
  have he : Bplus (G : Wave) =ᶠ[𝓝 z] Bplus f := by
    filter_upwards [hz'] with y hy
    have hzero := image_eq_zero_of_notMem_tsupport
      (fun h => hy (opticalTransportCorrection_support L.slit hR b f h))
    have hB := congrFun ((opticalTransportSpectrum_Bplus L.slit hR b
      (packet_positiveBand L hR u q)).2) y
    rw [hG] at *
    exact hB.trans (sub_eq_zero.mp hzero)
  have hp := Bplus_hasDerivAt_momentum
    (optical_band_integrable (packet_positiveBand L hR u q))
    (optical_band_integrable (optical_momentum_band (packet_positiveBand L hR u q))) z
  have hGp : Integrable (fun a : ℝ => (a : ℂ) * G a) := by
    exact (opticalSchwartzMomentum G).integrable.congr
      (ae_of_all _ (congrFun (opticalSchwartzMomentum_eq G)))
  have hder := Bplus_hasDerivAt_momentum G.integrable hGp z
  exact mul_left_cancel₀ Complex.I_ne_zero (hder.unique (hp.congr_of_eventuallyEq he))

private theorem envelope_tail {f : Wave} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    {g r : ℝ} (hg : 0 < g) (hr : 0 < r) (z₀ : ℝ) (N : ℕ)
    {A : Set ℝ} (hA : MeasurableSet A) (hAz : ∀ z ∈ A, r ≤ |z - z₀|) :
    let M := ∫ y, ‖y‖^N * ‖Bplus f y‖^2
    Integrable (fun z => g * ‖Bplus f (g * (z - z₀))‖^2) ∧
      (∫ z in A, g * ‖Bplus f (g * (z - z₀))‖^2) ≤ M / (g * r)^N := by
  dsimp only
  let b z := g * ‖Bplus f (g * (z - z₀))‖^2
  let m y := ‖y‖ ^ N * ‖Bplus f y‖ ^ 2
  have hint (v : ℝ → ℝ) (hv : Integrable v) : Integrable (fun z => v (g * (z - z₀))) := by
    have hv' := (integrable_comp_mul_left_iff v hg.ne').mpr hv
    simpa only [sub_eq_add_neg, Function.comp_def] using
      (measurePreserving_add_right (volume : Measure ℝ) (-z₀)).integrable_comp_of_integrable hv'
  have hb : Integrable b := (hint _ (by simpa using fourierEnvelopeMoment_integrable hf hc 0)).const_mul g
  have hm : Integrable m := fourierEnvelopeMoment_integrable hf hc N
  have hp : 0 < (g * r)^N := pow_pos (mul_pos hg hr) N
  refine ⟨hb, ?_⟩
  have hbound : A.indicator b ≤ fun z => (g / (g*r)^N) * m (g * (z - z₀)) := by
    intro z
    by_cases hz : z ∈ A
    · rw [indicator_of_mem hz]
      have hpow : (g*r)^N ≤ ‖g * (z - z₀)‖^N := by
        rw [norm_mul, Real.norm_of_nonneg hg.le, Real.norm_eq_abs]
        exact pow_le_pow_left₀ (mul_nonneg hg.le hr.le)
          (mul_le_mul_of_nonneg_left (hAz z hz) hg.le) N
      dsimp only [b, m]
      have hone : 1 ≤ ‖g * (z - z₀)‖^N / (g*r)^N :=
        (le_div_iff₀ hp).mpr (by simpa only [one_mul] using hpow)
      calc
        _ = (g * ‖Bplus f (g * (z - z₀))‖^2) * 1 := (mul_one _).symm
        _ ≤ (g * ‖Bplus f (g * (z - z₀))‖^2) * (‖g * (z - z₀)‖^N / (g*r)^N) :=
          mul_le_mul_of_nonneg_left hone (by positivity)
        _ = _ := by ring
    · rw [indicator_of_notMem hz]
      dsimp only [m]
      positivity
  have hi := integral_mono (hb.indicator hA) ((hint _ hm).const_mul _) hbound
  rw [integral_indicator hA, integral_const_mul (g / (g*r)^N)] at hi
  have htranslate : (∫ z : ℝ, m (g * (z - z₀))) = ∫ z : ℝ, m (g * z) := by
    simpa only [sub_eq_add_neg] using integral_add_right_eq_self (fun z => m (g * z)) (-z₀)
  rw [htranslate, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hg),
    smul_eq_mul] at hi
  change (∫ z in A, b z) ≤ (∫ y, m y) / (g*r)^N
  convert hi using 1
  field_simp [hg.ne', hp.ne']

/-- The transported physical spectrum after one frequency multiplication
has rapid spatial leakage outside the original belt. -/
theorem eventually_drivenFlight_momentum_spatial_tail (d : Mesh) (U : Refinement)
    (B M : ℝ) :
    ∃ C ≥ 0, ∀ᶠ R : ℝ in atTop,
      ∀ {F : Barrier} {s₀ : ℕ} (t : Schedule F d R s₀)
        (hR : 0 < R) (hgap : gap d R ≤ bandwidth R)
        (O : Optics (drivenAperture d hR hgap)), massLevel d R s₀ ≤ B * R →
        let L := drivenRoute t U hR O
        ∀ (u : t.Port) (q b : ℝ), q ∈ Icc (relayLaunchFirst t u) (L.recv u) →
          (∫ z in (apertureSpatialWindow d R)ᶜ,
            ‖Bplus (momentum (opticalTransportSpectrum L.slit b (packet L u q))) z‖^2) ≤
              C * R^(-M) := by
  have hζ := d.positive.2.2.1.1
  obtain ⟨N, hN⟩ := exists_nat_ge ((M + 2) / d.ζ)
  have hN' : 2 - d.ζ * N ≤ -M := by
    have h := (div_le_iff₀ hζ).mp hN
    linarith
  let f : Wave := fun y => translatePacket d.v y
  let K₀ := ∫ y, ‖y‖^N * ‖Bplus f y‖^2
  let K₁ := ∫ y, ‖y‖^N * ‖Bplus (momentum f) y‖^2
  let base := (d.δ / 3)^N
  have hbase : 0 < base := pow_pos (div_pos d.positive.2.1 (by norm_num)) _
  have hK₀ : 0 ≤ K₀ := integral_nonneg (fun _ => by positivity)
  have hK₁ : 0 ≤ K₁ := integral_nonneg (fun _ => by positivity)
  refine ⟨2 * (K₀ + K₁) / base, by positivity, ?_⟩
  filter_upwards [eventually_drivenFlight_aperture_margins d U B,
    eventually_ge_atTop (1 : ℝ)] with R h hR₁
  intro F s₀ t hR hgap O hmass
  dsimp only
  let L := drivenRoute t U hR O
  intro u q b hq
  let p := price t u
  let g := gap d R
  let z₀ := Lw d R + (q - portTime t u)
  let r := Lw d R / 3
  let I := (apertureSpatialWindow d R)ᶜ
  have hg : 0 < g := div_pos d.positive.2.1 hR
  have hL : 0 < Lw d R := Real.rpow_pos_of_pos hR _
  have hr : 0 < r := div_pos hL (by norm_num)
  have hlo : 0 ≤ p := hg.le.trans (packet_price_bounds hR u).1
  have hp : p ≤ R := (packet_price_bounds hR u).2.trans (by
    have hl := Real.log_nonneg hR₁
    have hu := (Real.log_le_sub_one_of_pos hR).trans (by linarith : R - 1 ≤ R)
    exact (div_le_iff₀ hR).mpr (by
      simpa only [pow_two] using mul_le_mul hu hu hl hR.le))
  have hgR : g ≤ R := (packet_price_bounds hR u).1.trans hp
  obtain ⟨G, hG⟩ := opticalTransportSpectrum_schwartz L.slit hR b (packet_positiveBand L hR u q)
  have hmarg (z : ℝ) (hz : z ∈ I) : r ≤ |z - z₀| := by
    have hp := (h t hR hgap O hmass u q z).2.2 hq hz
    have hV : z ∉ Icc (0.6 * Lw d R) (5.4 * Lw d R) := fun hV =>
      hz ⟨by linarith [hr, hV.1], by linarith [hr, hV.2]⟩
    have hb : L.slit.G (L.m q) z = z := by
      exact aperture_flow_fixed_off_belt L.slit hR (L.m q) z hV
    change r ≤ |L.slit.G (L.m q) z - z₀| at hp
    rwa [hb] at hp
  have hfs : ContDiff ℝ ∞ f :=
    Complex.ofRealCLM.contDiff.comp (contDiff_infty.mpr L.shape.1.1)
  have hfc : HasCompactSupport f := by
    refine (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).of_isClosed_subset isClosed_closure ?_
    apply closure_minimal _ isClosed_Icc
    intro x hx
    have hp : x ∈ tsupport L.packet := subset_tsupport _ fun h => hx (by
      change translatePacket d.v x = 0 at h
      simp [f, h])
    exact Ioo_subset_Icc_self (L.shape.1.2.2.2 hp)
  obtain ⟨hI₀, hT₀⟩ := envelope_tail hfs hfc hg hr z₀ N measurableSet_Ioc.compl hmarg
  have hfs₁ : ContDiff ℝ ∞ (momentum f) := Complex.ofRealCLM.contDiff.mul hfs
  have hfc₁ : HasCompactSupport (momentum f) := hfc.mul_left
  obtain ⟨hI₁, hT₁⟩ := envelope_tail hfs₁ hfc₁ hg hr z₀ N measurableSet_Ioc.compl hmarg
  have hwave : Set.EqOn (fun z => ‖Bplus (momentum
      (opticalTransportSpectrum L.slit b (packet L u q))) z‖^2)
      (fun z => ‖Bplus (momentum (packet L u q)) z‖^2) I := by
    intro z hz
    dsimp only
    rw [← hG, weighted_packet_outside_belt L hR u q b hG hz]
  change (∫ z in I, ‖Bplus (momentum (opticalTransportSpectrum L.slit b (packet L u q))) z‖^2) ≤ _
  rw [setIntegral_congr_fun (show MeasurableSet I from measurableSet_Ioc.compl) hwave]
  have hi : Integrable (fun z => ‖Bplus (momentum (packet L u q)) z‖^2) := by
    have hi := opticalBplus_memLp (optical_momentum_band (packet_positiveBand L hR u q))
    exact (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mp hi
  have hpoint (z : ℝ) :
      ‖Bplus (momentum (packet L u q)) z‖^2 ≤
        2 * R^2 * (g * ‖Bplus f (g * (z - z₀))‖^2 +
                   g * ‖Bplus (momentum f) (g * (z - z₀))‖^2) := by
    rw [packet_momentum_Bplus L hR u q z, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), cis, Complex.norm_exp_I_mul_ofReal, mul_one,
      mul_pow, Real.sq_sqrt hg.le]
    let w := g * (z - Lw d R - (q - portTime t u))
    have hz : w = g * (z - z₀) := by dsimp [w, z₀]; ring
    change g * ‖(p : ℂ) * Bplus f w + (g : ℂ) * Bplus (momentum f) w‖^2 ≤ _
    rw [← hz]
    have htri := norm_add_le ((p : ℂ) * Bplus f w) ((g : ℂ) * Bplus (momentum f) w)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hlo, Real.norm_of_nonneg hg.le] at htri
    have hbound := htri.trans (add_le_add (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hgR (norm_nonneg _)))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hbound 2
    have hsum : (R * ‖Bplus f w‖ + R * ‖Bplus (momentum f) w‖)^2 ≤
        2 * R^2 * (‖Bplus f w‖^2 + ‖Bplus (momentum f) w‖^2) := by
      nlinarith [mul_nonneg (sq_nonneg R) (sq_nonneg (‖Bplus f w‖ - ‖Bplus (momentum f) w‖))]
    exact (mul_le_mul_of_nonneg_left (hsq.trans hsum) hg.le).trans_eq (by ring)
  have hsum := ((hI₀.add hI₁).const_mul (2 * R^2)).integrableOn (s := I)
  refine (setIntegral_mono hi.integrableOn hsum hpoint).trans ?_
  rw [integral_const_mul]
  change 2 * R^2 * (∫ z in I, g * ‖Bplus f (g * (z-z₀))‖^2 +
    g * ‖Bplus (momentum f) (g * (z-z₀))‖^2) ≤ _
  have hadd := integral_add (μ := volume.restrict I) hI₀.integrableOn hI₁.integrableOn
  rw [hadd]
  have hscale : g * r = (d.δ / 3) * R^d.ζ := by
    change (d.δ / R) * (R^(1 + d.ζ) / 3) = _
    have ht : R ^ (1 + d.ζ) = R * R^d.ζ := by rw [Real.rpow_add hR, Real.rpow_one]
    rw [ht]
    field_simp [hR.ne']
  calc
    _ ≤ 2 * R^2 * (K₀ / (g * r)^N + K₁ / (g * r)^N) :=
      mul_le_mul_of_nonneg_left (add_le_add hT₀ hT₁) (by positivity)
    _ = (2 * (K₀ + K₁) / base) * R^(2 - d.ζ * N) := by
      rw [hscale, mul_pow, ← Real.rpow_natCast (R^d.ζ), ← Real.rpow_mul hR.le,
        sub_eq_add_neg, Real.rpow_add hR, Real.rpow_neg hR.le]
      norm_num
      dsimp only [base]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR₁ hN') (by positivity)

end QG.Scalar.Records
