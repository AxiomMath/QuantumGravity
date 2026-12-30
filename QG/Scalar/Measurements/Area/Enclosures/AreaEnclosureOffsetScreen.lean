import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureAffineOffsets
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureTomitaProfiles

/-! Transport of compact real plane-offset profiles to positive interval
coordinates on the same Cartesian screen. -/

noncomputable section

open Filter Function MeasureTheory Set QG.Boson QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Canonical.Null
open QG.Scalar.Records QG.Scalar.Evaporation.TerminalAngularTranslation
open scoped ContDiff InnerProductSpace ENNReal

namespace QG.Scalar.Laboratory

open private enclosurePhase from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCompactFourier
open private chiralProfileTest chiralProfileTest_pullback from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureChiralDensity
open private chiralLogit chiralLogit_memLp chiralLogitProfile from
  QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureChiralLogitEquiv
open private chiralCompactFourier_eq_transform1 from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureChiralLogitScalar
open private radialMeasure_coe from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureChiralScreen
open private areaOrbit_band from QG.Scalar.Measurements.Area.Modular.AreaSignedMonopoleModularOrbit
open private tip_polar_radius from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureTipMomentum
open private polarPoint from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalAngularTranslation

/-- The change of tip date multiplies every original angular coefficient
by the phase of the same physical radial momentum. -/
theorem areaEnclosureScreenCoordinates_translate (t h : ℝ) (v : dialScreen) (j : ModeIndex) :
    areaEnclosureScreenCoordinates (t+h) v j =ᵐ[areaRadialMeasure] fun p =>
      Complex.exp (enclosurePhase h * p.val) * areaEnclosureScreenCoordinates t v j p := by
  filter_upwards [areaEnclosureScreenCoordinates_apply_ae (t+h) v j,
    areaEnclosureScreenCoordinates_apply_ae t v j] with p hNew hOld
  rw [hNew, hOld]
  let d := Complex.exp (enclosurePhase h * p.val)
  have hPhase (n : Angle) :
      areaEnclosureTipChart (t+h) (frameRep (v : RealFrameAmbient)) (n,p) =
        d • areaEnclosureTipChart t (frameRep (v : RealFrameAmbient)) (n,p) := by
    apply PiLp.ext
    intro i
    rw [PiLp.smul_apply, smul_eq_mul, areaEnclosureTipChart_apply, areaEnclosureTipChart_apply]
    change _ * freeFlight (t+h) _ (polarPoint (n,p)) i =
      d * (_ * freeFlight t _ (polarPoint (n,p)) i)
    have he : -Complex.I * ((h*p.val : ℝ) : ℂ) = enclosurePhase h * p.val := by
      simp only [enclosurePhase, Complex.ofReal_mul]
      ring
    simp only [freeFlight, tip_polar_radius, add_mul, Complex.ofReal_add, mul_add,
      Complex.exp_add, he, d]
    ring
  unfold solidModeCoefficient
  change (∫ n, ⟪solidModeVector _ j n, areaEnclosureTipChart (t+h) _ (n,p)⟫_ℂ ∂solid) =
    d * ∫ n, ⟪solidModeVector _ j n, areaEnclosureTipChart t _ (n,p)⟫_ℂ ∂solid
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun n => by
    dsimp only
    rw [hPhase n, inner_smul_right]

private theorem areaEnclosureProfile_in_realLogit {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band} (B : FlatInverse e H I)
    (t : ℝ) (v : dialScreen) (q : ModeIndex → ℝ → ℝ)
    (hSmooth : ∀ j, ContDiff ℝ ∞ (q j)) (hCompact : ∀ j, HasCompactSupport (q j))
    (hSupport : ∀ j, tsupport (q j) ⊆ I.range)
    (hProfile : ∀ j : ModeIndex,
      areaEnclosureScreenCoordinates t v j =ᵐ[areaRadialMeasure] fun p =>
        (Real.sqrt (2*p.val/c.hbar) : ℂ) *
          areaEnclosureCompactFourier I.A I.B (fun s => (q j s : ℂ)) p.val) :
    (areaEnclosureChiralScreenEquiv B t).symm v ∈ areaAngularLogitReal ModeIndex c := by
  let E := areaEnclosureChiralScreenEquiv B t
  change ∀ j, E.symm v j ∈ areaMonopoleLogitClosedRealSpan c
  intro j
  let f := chiralProfileTest (areaOrbit_band I) (hSmooth j) (hCompact j) (hSupport j)
  have hf : areaInteriorLogitProfile I.A I.B f.1 = q j :=
    chiralProfileTest_pullback (areaOrbit_band I) (hSmooth j) (hCompact j) (hSupport j)
  have hRange : ((areaEnclosureChiralLogitIsometry B (E.symm v j)) : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)]
      (areaEnclosureChiralLogitTest c I f : ℝ → ℂ) := by
    have hMap : ∀ᵐ r ∂Measure.map (Subtype.val : Ioi (0 : ℝ) → ℝ) areaRadialMeasure,
        areaEnclosureChiralLogitIsometry B (E.symm v j) r = areaEnclosureChiralLogitTest c I f r := by
      apply ((MeasurableEmbedding.subtype_coe measurableSet_Ioi).ae_map_iff).2
      filter_upwards [areaEnclosureChiralScreenEquiv_apply_ae B t (E.symm v) j,
        hProfile j, radialMeasure_coe.quasiMeasurePreserving.ae (chiralLogit_memLp c I f).coeFn_toLp]
        with p hE hQ hF
      rw [E.apply_symm_apply] at hE
      change _ = (chiralLogit_memLp c I f).toLp _ p.val
      have hChiral : chiralLogit c I f p.val =
          (Real.sqrt (2*p.val/c.hbar) : ℂ) *
            areaEnclosureCompactFourier I.A I.B (fun s => (q j s : ℂ)) p.val := by
        simp only [chiralLogit, chiralLogitProfile, hf, areaEnclosureChiral, Complex.real_smul]
      exact hE.symm.trans (hQ.trans (hChiral.symm.trans hF.symm))
    rwa [radialMeasure_coe.map_eq] at hMap
  have he : E.symm v j = areaMonopoleLogitTestFrequency c f := by
    apply (areaEnclosureChiralLogitIsometry B).injective
    rw [areaEnclosureChiralLogitIsometry_apply_test]
    exact Lp.ext hRange
  rw [he]
  exact subset_closure ⟨f.1, f.2.1, f.2.2, areaMonopoleLogitTestFrequency_ae c f⟩

/-- Translate an arbitrary real offset interval into the original positive
band by changing the tip date by the same amount. The amplitude and
the physical radial projection are carried on the same Hilbert space. -/
theorem areaEnclosureOffsets_in_realLogit {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band} (B : FlatInverse e H I)
    (t h : ℝ) {a b : ℝ} (hA : I.A = a+h) (hB : I.B = b+h)
    (v : dialScreen) (q : ModeIndex → ℝ → ℝ)
    (hSmooth : ∀ j, ContDiff ℝ ∞ (q j)) (hCompact : ∀ j, HasCompactSupport (q j))
    (hSupport : ∀ j, tsupport (q j) ⊆ Ioo a b)
    (hProfile : ∀ j : ModeIndex,
      areaEnclosureScreenCoordinates t v j =ᵐ[areaRadialMeasure] fun p =>
        (Real.sqrt (2*p.val/c.hbar) : ℂ) *
          areaEnclosureCompactFourier a b (fun s => (q j s : ℂ)) p.val) :
    (areaEnclosureChiralScreenEquiv B (t+h)).symm v ∈ areaAngularLogitReal ModeIndex c := by
  let q' (j : ModeIndex) (s : ℝ) := q j (s-h)
  have hab : a < b := by linarith [areaOrbit_band I]
  apply areaEnclosureProfile_in_realLogit B (t+h) v q'
  · exact fun j => (hSmooth j).comp (by fun_prop)
  · intro j
    exact (hCompact j).comp_homeomorph (Homeomorph.subRight h)
  · intro j
    change tsupport (q j ∘ Homeomorph.subRight h) ⊆ I.range
    rw [tsupport_comp_eq_preimage]
    intro s hs
    have hs' := hSupport j hs
    simp only [Band.range, hA, hB, mem_Ioo]
    change a < s-h ∧ s-h < b at hs'
    exact ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
  · intro j
    filter_upwards [areaEnclosureScreenCoordinates_translate t h v j, hProfile j] with p hp hq
    rw [hp, hq, hA, hB]
    have hShift := areaEnclosureCompactFourier_affine hab.le (r := 1) zero_lt_one h
      (fun s => (q j s : ℂ)) (p.val : ℂ)
    simp only [one_mul, div_one, Complex.ofReal_one, smul_eq_mul] at hShift
    rw [show (fun s => (q' j s : ℂ)) = (fun s => (q j (s-h) : ℂ)) from rfl, hShift]
    ring

end QG.Scalar.Laboratory
