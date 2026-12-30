import QG.Scalar.Measurements.Stations.AngularModes.StationSphericalTests

/-! Reconstruction of a screened amplitude from its odd radial modes. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Scalar.Laboratory QG.Scalar.Barriers QG.Scalar.Records
open MeasureTheory Set
open scoped Classical ContDiff ENNReal

set_option autoImplicit false

open private dialScreenPoint dialScreen_valid dialScreen_rep from QG.Scalar.Laboratory.Dials.DialOrderedSector
open private synth rep synth_chart_ae ae_cart_of_ae_polar from QG.Scalar.Measurements.Area.Traces.Modes
open private tipChart_factor tipFactor tipFactor_ne_zero from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureScreenPolar
open private tip_polar_radius from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureTipMomentum
open private polarPoint from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalAngularTranslation
open private amplitude_congr from QG.Scalar.Geometry.Flow.Composition

private def oddSumProfile (u : AreaRadialLp) (t : ℝ) : ℂ :=
  if ht : 0 < t then Complex.I * u ⟨t,ht⟩ else 0

private theorem oddSumProfile_apply (u : AreaRadialLp) (p : Ioi (0 : ℝ)) :
    oddSumProfile u p.val = Complex.I * u p :=
  dite_eq_left p.property

private theorem oddSumProfile_memLp (u : AreaRadialLp) : MemLp (oddSumProfile u) 2 volume := by
  have hPos : MemLp (oddSumProfile u) 2 (volume.restrict (Ioi (0 : ℝ))) := by
    rw [← map_comap_subtype_coe measurableSet_Ioi,
      (MeasurableEmbedding.subtype_coe measurableSet_Ioi).memLp_map_measure_iff]
    change MemLp (fun p : Ioi (0 : ℝ) => oddSumProfile u p.val) 2 areaRadialMeasure
    simp_rw [oddSumProfile_apply]
    exact (Lp.memLp u).const_smul Complex.I
  have hIndicator : (Ioi (0 : ℝ)).indicator (oddSumProfile u) = oddSumProfile u := by
    funext t
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem ht]
    · rw [indicator_of_notMem ht, oddSumProfile, dite_eq_right (show ¬0 < t from ht)]
  rw [← hIndicator, memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet]
  exact hPos

private theorem oddSum_mode_ae (j : ModeIndex) (u : AreaRadialLp) :
    rep (synth 0 j u) =ᵐ[volume] BH.mode modes j (oddSumProfile u) := by
  apply ae_cart_of_ae_polar
  filter_upwards [synth_chart_ae 0 j u] with q hq
  have hRadius := tip_polar_radius q
  have hDirection : ‖polarPoint q‖⁻¹ • polarPoint q = q.1.val := by
    rw [hRadius]
    change q.2.val⁻¹ • (q.2.val • q.1.val) = _
    rw [smul_smul, inv_mul_cancel₀ q.2.property.ne', one_smul]
  have hFactor : tipFactor 0 q = -Complex.I * (q.2.val : ℂ) := by simp [tipFactor]
  have hChart : tipFactor 0 q • packFrame (BH.mode modes j (oddSumProfile u)) (polarPoint q) =
      u q.2 • solidModeVector modes j q.1 := by
    apply PiLp.ext
    intro a
    change tipFactor 0 q * BH.mode modes j (oddSumProfile u) (polarPoint q) a =
      u q.2 * (BH.angularFiber modes j q.1.val a : ℂ)
    rw [BH.mode, hDirection, hRadius, hFactor, oddSumProfile_apply]
    have hI : -Complex.I * Complex.I = 1 := by rw [neg_mul, ← pow_two, Complex.I_sq, neg_neg]
    calc
      _ = (-Complex.I * Complex.I) * ((q.2.val:ℂ) * (q.2.val:ℂ)⁻¹) *
          (u q.2 * (BH.angularFiber modes j q.1.val a : ℂ)) := by rw [div_eq_mul_inv]; ring
      _ = _ := by rw [hI, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr q.2.property.ne'), one_mul, one_mul]
  rw [tipChart_factor] at hq
  have hPack := smul_right_injective RealFrameFibre (tipFactor_ne_zero 0 q) (hq.trans hChart.symm)
  exact funext fun a => congrArg (fun z : RealFrameFibre => z a) hPack

private theorem oddSum_synthesis (j : ModeIndex) (u : AreaRadialLp) :
    ampLp (BH.mode modes j (oddSumProfile u)) = (synth 0 j u : RealFrameAmbient) := by
  have hRep : Amplitude (rep (synth 0 j u)) := dialScreen_valid _
  have hAe := oddSum_mode_ae j u
  exact (ampLp_congr hRep (amplitude_congr hAe hRep) hAe).symm.trans (dialScreen_rep _)

theorem pilotGrazingOddSum {f : Amp} (hf : Amplitude f)
    (h : ∀ j : ModeIndex, j.type ≠ .odd → ∀ v : ℝ → ℂ, MemLp v 2 volume →
      pairAmp (BH.mode modes j v) f = 0) :
    ∃ v : ModeIndex → ℝ → ℂ, (∀ j, MemLp (v j) 2 volume) ∧
      (∀ j, j.type ≠ .odd → v j = 0) ∧
      HasSum (fun j => ampLp (BH.mode modes j (v j))) (ampLp f) := by
  let E := areaEnclosureScreenCoordinates 0
  let w := dialScreenPoint f hf
  let u := E w
  have hZero (j : ModeIndex) (hj : j.type ≠ .odd) : u j = 0 := by
    apply stationSpherical_tests hf j
    intro v hSmooth hCompact _hSupport
    rw [h j hj v (hSmooth.continuous.memLp_of_hasCompactSupport hCompact)]
    rfl
  let v (j : ModeIndex) : ℝ → ℂ := if j.type = .odd then oddSumProfile (u j) else 0
  refine ⟨v, ?_, fun j hj => ite_eq_right hj, ?_⟩
  · intro j
    by_cases hj : j.type = .odd
    · simpa only [v, ite_eq_left hj] using oddSumProfile_memLp (u j)
    · simpa only [v, ite_eq_right hj] using (MemLp.zero : MemLp (0 : ℝ → ℂ) 2 volume)
  let A : AreaScreenCoordinates →L[ℂ] RealFrameAmbient :=
    dialScreen.subtypeL.comp E.symm.toLinearIsometry.toContinuousLinearMap
  have hsum : HasSum (fun j => (synth 0 j (u j) : RealFrameAmbient)) (ampLp f) := by
    have hs := (lp.hasSum_single ENNReal.ofNat_ne_top u).mapL A
    change HasSum (fun j => (synth 0 j (u j) : RealFrameAmbient))
      ((E.symm (E w) : dialScreen) : RealFrameAmbient) at hs
    rw [E.symm_apply_apply] at hs
    exact hs
  refine hsum.congr_fun ?_
  intro j
  by_cases hj : j.type = .odd
  · simpa only [v, ite_eq_left hj] using oddSum_synthesis j (u j)
  · have hMode : BH.mode modes j (0 : ℝ → ℂ) = 0 := by
      funext k a
      simp [BH.mode]
    simp only [v, ite_eq_right hj, hMode, ampLp_zero, hZero j hj, synth, lp.single_zero, map_zero,
      Submodule.coe_zero]

end QG.Scalar.Measurements.Stations
