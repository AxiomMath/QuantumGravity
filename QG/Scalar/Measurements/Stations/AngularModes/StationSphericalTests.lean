import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureScreenCoordinates
import QG.Scalar.Measurements.Area.Traces.Modes
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! Smooth radial tests separate each mode of the screened coordinate. -/

noncomputable section

open Set Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Boson
open QG.Scalar.Laboratory QG.Scalar.Barriers
open scoped Classical ContDiff ComplexConjugate ENNReal InnerProductSpace Topology

open private dialScreenPoint from QG.Scalar.Laboratory.Dials.DialOrderedSector

set_option autoImplicit false

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Records QG.Scalar.Evaporation.TerminalAngularTranslation
open private synth rep rep_pair synth_chart_ae ae_cart_of_ae_polar
  from QG.Scalar.Measurements.Area.Traces.Modes
open private tipChart_factor tipFactor tipFactor_ne_zero from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureScreenPolar
open private polarPoint from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalAngularTranslation
open private tip_polar_radius from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureTipMomentum

local instance stationSphericalRadialSigmaFinite : SigmaFinite areaRadialMeasure :=
  SigmaFinite.of_map _ measurable_subtype_coe.aemeasurable (by
    rw [map_comap_subtype_coe measurableSet_Ioi]
    infer_instance)

private theorem stationSpherical_pair {f : Amp} (hf : Amplitude f) (j : ModeIndex)
    {v : ℝ → ℂ} (hv : MemLp (fun r : Ioi (0 : ℝ) => v r.val) 2 areaRadialMeasure) :
    pairAmp (BH.mode modes j v) f =
      ⟪(-Complex.I) • hv.toLp _, areaEnclosureScreenCoordinates 0 (dialScreenPoint f hf) j⟫_ℂ := by
  let u : AreaRadialLp := hv.toLp _
  let w : AreaRadialLp := (-Complex.I) • u
  have hw : (w : Ioi (0 : ℝ) → ℂ) =ᵐ[areaRadialMeasure] fun r => -Complex.I * v r.val := by
    filter_upwards [Lp.coeFn_smul (-Complex.I) u, hv.coeFn_toLp] with r hr hvr
    change w r = _ at hr ⊢
    rw [hr, Pi.smul_apply, hvr, smul_eq_mul]
  have hMode : rep (synth 0 j w) =ᵐ[volume] BH.mode modes j v := by
    apply ae_cart_of_ae_polar
    have hw' := (Measure.quasiMeasurePreserving_snd (μ := solid) (ν := areaRadialMeasure)).ae hw
    filter_upwards [synth_chart_ae 0 j w, hw'] with q hq hCoeff
    have hRadius := tip_polar_radius q
    have hDirection : ‖polarPoint q‖⁻¹ • polarPoint q = q.1.val := by
      rw [hRadius]
      change q.2.val⁻¹ • (q.2.val • q.1.val) = _
      rw [smul_smul, inv_mul_cancel₀ q.2.property.ne', one_smul]
    have hFactor : tipFactor 0 q = -Complex.I * (q.2.val : ℂ) := by simp [tipFactor]
    have hChart : tipFactor 0 q • packFrame (BH.mode modes j v) (polarPoint q) =
        w q.2 • solidModeVector modes j q.1 := by
      apply PiLp.ext
      intro i
      change tipFactor 0 q * BH.mode modes j v (polarPoint q) i =
        w q.2 * (angularFiber modes j q.1.val i : ℂ)
      change w q.2 = -Complex.I * v q.2.val at hCoeff
      rw [BH.mode, hDirection, hRadius, hFactor, hCoeff]
      field_simp [Complex.ofReal_ne_zero.mpr q.2.property.ne']
    rw [tipChart_factor] at hq
    have hPack := smul_right_injective RealFrameFibre (tipFactor_ne_zero 0 q) (hq.trans hChart.symm)
    exact funext fun i => congrArg (fun z : RealFrameFibre => z i) hPack
  rw [← realFrame_pair_congr hMode (frameRep_ampLp hf)]
  change pairAmp (rep (synth 0 j w)) (rep (dialScreenPoint f hf)) = _
  rw [rep_pair, synth, ← (areaEnclosureScreenCoordinates 0).inner_map_map,
    LinearIsometryEquiv.apply_symm_apply, lp.inner_single_left]

/-- Vanishing of the imaginary pairing against all smooth annular tests in one
angular mode forces that screened radial coordinate to vanish. -/
theorem stationSpherical_tests {f : Amp} (hf : Amplitude f) (j : ModeIndex)
    (h : ∀ v : ℝ → ℂ, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ Ioi 0 →
      (pairAmp (BH.mode modes j v) f).im = 0) :
    areaEnclosureScreenCoordinates 0 (dialScreenPoint f hf) j = 0 := by
  let a : AreaRadialLp := areaEnclosureScreenCoordinates 0 (dialScreenPoint f hf) j
  let F (r : ℝ) : ℂ := if hr : r ∈ Ioi (0 : ℝ) then a ⟨r,hr⟩ else 0
  have hF (r : Ioi (0 : ℝ)) : F r.val = a r := dite_eq_left r.property
  have hLoc : LocallyIntegrableOn F (Ioi 0) := by
    have : LocallyCompactSpace (Ioi (0 : ℝ)) := isOpen_Ioi.locallyCompactSpace
    have : IsFiniteMeasureOnCompacts areaRadialMeasure :=
      .comap' (volume : Measure ℝ) continuous_subtype_val
        (MeasurableEmbedding.subtype_coe measurableSet_Ioi)
    apply (locallyIntegrable_comap measurableSet_Ioi).mp
    simpa only [hF] using (Lp.memLp a).locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hZero : ∀ᵐ r : ℝ ∂volume, r ∈ Ioi (0 : ℝ) → F r = 0 := by
    apply isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero hLoc
    intro g hg hc hs
    let v (r : ℝ) : ℂ := g r
    have hv : ContDiff ℝ ∞ v := Complex.ofRealCLM.contDiff.comp hg
    have hvCompact : HasCompactSupport v := hc.comp_left (g := Complex.ofReal) Complex.ofReal_zero
    have hvSupport : tsupport v ⊆ Ioi (0 : ℝ) := by
      apply (closure_mono (t := Function.support g) ?_).trans hs
      intro r hr hrg
      exact hr (by simp [v, hrg])
    have hImag := h v hv hvCompact hvSupport
    have hReal := h (fun r => Complex.I * v r) (contDiff_const.mul hv) hvCompact.mul_left
      (tsupport_mul_subset_right.trans hvSupport)
    have hRotate : BH.mode modes j (fun r => Complex.I * v r) = Complex.I • BH.mode modes j v := by
      funext k i
      simp only [BH.mode, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hRotate, pair_smul_left, Complex.conj_I] at hReal
    have hPair : pairAmp (BH.mode modes j v) f = 0 :=
      Complex.ext (by simpa [Complex.mul_im] using hReal) hImag
    have hTest : MemLp (fun r : Ioi (0 : ℝ) => v r.val) 2 areaRadialMeasure :=
      ((hv.continuous.memLp_of_hasCompactSupport hvCompact).restrict _).comp_measurePreserving
        (measurePreserving_subtype_coe measurableSet_Ioi)
    have hInner : ⟪hTest.toLp _, a⟫_ℂ = 0 := by
      have he := stationSpherical_pair hf j hTest
      rw [hPair, inner_smul_left, map_neg, Complex.conj_I, neg_neg] at he
      exact (mul_eq_zero.mp he.symm).resolve_left Complex.I_ne_zero
    rw [L2.inner_def] at hInner
    calc
      (∫ r, g r • F r) = ∫ r in Ioi (0 : ℝ), g r • F r := by
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro r hr
        rw [show F r = 0 from dite_eq_right hr, smul_zero]
      _ = ∫ r : Ioi (0 : ℝ), ⟪(hTest.toLp _) r,a r⟫_ℂ ∂areaRadialMeasure := by
        rw [← integral_subtype_comap measurableSet_Ioi (fun r => g r • F r)]
        apply integral_congr_ae
        filter_upwards [hTest.coeFn_toLp] with r hr
        rw [RCLike.inner_apply, hr, hF]
        simp [v, Complex.real_smul, mul_comm]
      _ = 0 := hInner
  have hAe : ∀ᵐ r : Ioi (0 : ℝ) ∂areaRadialMeasure, F r.val = 0 :=
    (ae_restrict_iff_subtype measurableSet_Ioi).mp ((ae_restrict_iff' measurableSet_Ioi).mpr hZero)
  change a = 0
  apply Lp.ext
  filter_upwards [hAe, Lp.coeFn_zero ℂ 2 areaRadialMeasure] with r hr hz
  exact ((hF r).symm.trans hr).trans hz.symm

end QG.Scalar.Measurements.Stations
