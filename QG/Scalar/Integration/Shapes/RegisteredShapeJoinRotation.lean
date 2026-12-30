import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalMountedLegActions
import QG.Scalar.Scattering.PhaseSpace.PairFibreLorentz

/-! Rest rotations of the actual two-wave merge on the stationary opening. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Scalar.Binding
open QG.Scalar.Binding.BindingSourceRotation (spinEntry transformAmp_rest)
open QG.Scalar.Microscopic
open QG.Scalar.Microscopic.PhysicalMountedLegActions (CombineAction JoinAction)
open QG.Scalar.Scattering
open scoped Classical ENNReal

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open private radialCoefficient_ae from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalRadialChart
open private cartesianAmp cartesianRadialAmplitude_apply from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalWaveProjection
open private openingSelector openingSelector_positive from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalSpeedCut
open private travellingProjection from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalWaveJoin
open private fock_expVec_congr from QG.Scalar.BlackHoles.Barriers.Apertures.ApertureCoherentLiftPhysical

set_option autoImplicit false

local instance : IsFiniteMeasure solid := by
  unfold solid
  infer_instance

private theorem solid_preserving (R : Space3 ≃ₗᵢ[ℝ] Space3) :
    MeasurePreserving (angleIsometry R) solid solid := by
  have h := angleIsometry_measurePreserving R
  refine ⟨h.measurable, Measure.ext fun s hs => ?_⟩
  have he := congrArg (fun μ : Measure Angle => μ s) h.map_eq
  let a := ENNReal.ofReal (32 * Real.pi ^ 2)⁻¹
  change Measure.map (angleIsometry R) (a • solid) s = (a • solid) s at he
  rw [Measure.map_smul _ h.measurable.aemeasurable, Measure.smul_apply, Measure.smul_apply] at he
  exact (ENNReal.mul_right_inj (a := a) (by
    dsimp [a]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))) ENNReal.ofReal_ne_top).mp he

private abbrev cartesianPull (R : Space3 ≃ₗᵢ[ℝ] Space3) :
    CartesianCoefficients →ₗ[ℂ] CartesianCoefficients :=
  Lp.compMeasurePreservingₗ ℂ R R.measurePreserving

private abbrev polarPull (R : Space3 ≃ₗᵢ[ℝ] Space3) : RadialCoefficients → RadialCoefficients :=
  Lp.compMeasurePreserving (Prod.map (angleIsometry R) id)
    ((solid_preserving R).prod (MeasurePreserving.id volume))

private theorem radialSection_pull (R : Space3 ≃ₗᵢ[ℝ] Space3) (u : RadialCoefficients) :
    ∀ᵐ n ∂solid, radialSection (polarPull R u) n = radialSection u (angleIsometry R n) := by
  have hu := Measure.ae_ae_eq_curry_of_prod
    (Lp.coeFn_compMeasurePreserving u ((solid_preserving R).prod (MeasurePreserving.id volume)))
  filter_upwards [hu, ae_radialSection_coe (Lp.memLp (polarPull R u)),
    (solid_preserving R).quasiMeasurePreserving.ae (ae_radialSection_coe (Lp.memLp u))]
    with n hn hout hin
  apply Lp.ext
  exact hout.trans (hn.trans hin.symm)

private theorem productCut_pull (R : Space3 ≃ₗᵢ[ℝ] Space3) (T : Op lineHilbert)
    (u : RadialCoefficients) :
    radialProductOperator solid T (polarPull R u) =
      polarPull R (radialProductOperator solid T u) := by
  let v := radialProductOperator solid T u
  let w := radialProductOperator solid T (polarPull R u)
  apply (radialFubini solid).injective
  apply Lp.ext
  filter_upwards [ae_radialFubini w, ae_radialFubini (polarPull R v),
    ae_radialProductOperator_section T (polarPull R u),
    (solid_preserving R).quasiMeasurePreserving.ae (ae_radialProductOperator_section T u),
    radialSection_pull R u, radialSection_pull R v] with n hw hv hT hT' hu hp
  rw [hw, hv, hp, hT', hT, hu]

private theorem radialChart_pull (R : Space3 ≃ₗᵢ[ℝ] Space3) (u : CartesianCoefficients) :
    radialChart (cartesianPull R u) = polarPull R (radialChart u) := by
  let h := (solid_preserving R).prod (MeasurePreserving.id (volume : Measure ℝ))
  have hp := radialCoefficient_ae
    (Lp.stronglyMeasurable (cartesianPull R u)).measurable
    ((Lp.stronglyMeasurable u).measurable.comp R.continuous.measurable)
    (Lp.coeFn_compMeasurePreserving u R.measurePreserving)
  apply Lp.ext
  filter_upwards [radialChart_ae (cartesianPull R u), hp,
    h.quasiMeasurePreserving.ae (radialChart_ae u),
    Lp.coeFn_compMeasurePreserving (radialChart u) h] with p hcart hrep hpolar hpull
  rw [hcart, hrep, hpull]
  change radialCoefficient (u ∘ R) p = radialChart u (Prod.map (angleIsometry R) id p)
  rw [hpolar]
  simp [radialCoefficient, angleIsometry, map_smul]

private theorem cartesianRadialOperator_pull (R : Space3 ≃ₗᵢ[ℝ] Space3) {T : Op lineHilbert}
    (hT : PositiveFrequencyRange T) (u : CartesianCoefficients) :
    cartesianRadialOperator T (cartesianPull R u) =
      cartesianPull R (cartesianRadialOperator T u) := by
  have hPolar (v : CartesianCoefficients) :
      radialChart (cartesianRadialOperator T v) = radialProductOperator solid T (radialChart v) :=
    cartesianRadialOperator_polar hT v
  apply radialChart.injective
  rw [radialChart_pull, hPolar, hPolar, radialChart_pull, productCut_pull]

private theorem spin_pull_ae (R : Space3 ≃ₗᵢ[ℝ] Space3) (u : Component → CartesianCoefficients)
    (j : Component) :
    ∀ᵐ k ∂volume,
      ((∑ i, spinEntry R j i • cartesianPull R.symm (u i) : CartesianCoefficients)) k =
        ∑ i, spinEntry R j i * u i (R.symm k) := by
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      (fun i => spinEntry R j i • cartesianPull R.symm (u i)),
    ae_all_iff.mpr (fun i => Lp.coeFn_smul (spinEntry R j i) (cartesianPull R.symm (u i))),
    ae_all_iff.mpr (fun i => Lp.coeFn_compMeasurePreserving (u i) R.symm.measurePreserving)]
    with k hsum hsmul hp
  rw [hsum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [hsmul i, Pi.smul_apply, smul_eq_mul]
    exact congrArg (spinEntry R j i * ·) (hp i)

private theorem transformAmp_rest_ae (L : Lorentz) (hL : L.L (1, 0) = (1, 0))
    {a : Amp} (ha : Amplitude a) :
    ∀ᵐ k ∂volume, ∀ j,
      transformAmp L a k j = ∑ i, spinEntry (vacancyLorentzRotation L hL).val j i *
        a ((vacancyLorentzRotation L hL).val.symm k) i := by
  let R := (vacancyLorentzRotation L hL).val
  filter_upwards [QG.Boson.ae_momentum_ne_zero, R.symm.measurePreserving.quasiMeasurePreserving.ae ha.2]
    with k hk hscreen j
  exact transformAmp_rest L hL a hk hscreen j

private theorem cartesianAmp_rest (L : Lorentz) (hL : L.L (1, 0) = (1, 0))
    {a : Amp} (ha : Amplitude a) (j : Component) :
    cartesianAmp (QG.Boson.transform_valid L ha) j =
      ∑ i, spinEntry (vacancyLorentzRotation L hL).val j i •
        cartesianPull (vacancyLorentzRotation L hL).val.symm (cartesianAmp ha i) := by
  let R := (vacancyLorentzRotation L hL).val
  apply Lp.ext
  filter_upwards [((QG.Boson.transform_valid L ha).1 j).coeFn_toLp,
    transformAmp_rest_ae L hL ha, spin_pull_ae R (cartesianAmp ha) j,
    R.symm.measurePreserving.quasiMeasurePreserving.ae
      (ae_all_iff.mpr fun i => (ha.1 i).coeFn_toLp)] with k hrep hrot hmix ha'
  rw [hrep, hrot j, hmix]
  exact Finset.sum_congr rfl fun i _ => by rw [ha' i]

private theorem cartesianRadialAmplitude_rotation (L : Lorentz) (hL : L.L (1, 0) = (1, 0))
    {T : Op lineHilbert} (hT : PositiveFrequencyRange T) {a : Amp} (ha : Amplitude a) :
    cartesianRadialAmplitude T (transformAmp L a) =ᵐ[volume]
      transformAmp L (cartesianRadialAmplitude T a) := by
  let R := (vacancyLorentzRotation L hL).val
  let u := cartesianAmp ha
  rw [cartesianRadialAmplitude_apply T (QG.Boson.transform_valid L ha)]
  refine (ae_all_iff.mpr fun j => ?_).mono fun k hk => funext hk
  simp only [cartesianAmp_rest L hL ha, map_sum, map_smul, cartesianRadialOperator_pull _ hT]
  filter_upwards [spin_pull_ae R (fun i => cartesianRadialOperator T (u i)) j,
    transformAmp_rest_ae L hL (cartesianRadialAmplitude_valid hT ha)] with k hmix hrot
  rw [hmix, hrot j, cartesianRadialAmplitude_apply T ha]

private theorem merge_rotation {χ : ℝ → ℝ}
    (hc : positiveBand (fun k => (χ k : ℂ))) (hχ : ∀ t, χ t ∈ Set.Icc 0 1)
    (B : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) (age : ℝ)
    (L : Lorentz) (hL : L.L (1, 0) = (1, 0)) {a b : Amp} (ha : Amplitude a) (hb : Amplitude b) :
    (travellingProjection hc hχ B hℓ age).merge (transformAmp L a) (transformAmp L b) =ᵐ[volume]
      transformAmp L ((travellingProjection hc hχ B hℓ age).merge a b) := by
  let P := travellingProjection hc hχ B hℓ age
  have hkeep {f : Amp} (hf : Amplitude f) :
      P.keep (transformAmp L f) =ᵐ[volume] transformAmp L (P.keep f) := by
    unfold P travellingProjection physicalWaveProjection
    exact cartesianRadialAmplitude_rotation L hL
      (scaledLineCut_positiveFrequency hℓ (datedLineCut_positiveFrequency
        (openingSelector_positive hc hχ B) age)) hf
  filter_upwards [hkeep ha, hkeep hb, transformAmp_rest_ae L hL hb,
    transformAmp_rest_ae L hL (P.valid a ha), transformAmp_rest_ae L hL (P.valid b hb),
    transformAmp_rest_ae L hL (P.valid_merge ha hb)] with k hka hkb h₂ h₃ h₄ h₅
  funext j
  change P.merge (transformAmp L a) (transformAmp L b) k j = transformAmp L (P.merge a b) k j
  rw [h₅ j]
  simp only [WaveProjection.merge, WaveProjection.reject, Pi.add_apply, Pi.sub_apply,
    hka, hkb, h₂ j, h₃ j, h₄ j, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]

private theorem physicalCombine_rotation {c : Constants} (x : Realized c)
    (H : QG.ScalarModel.Null.Harmonics) (s : IdleLaw.Setting) (χ : ℝ → ℝ)
    (hc : positiveBand (fun k => (χ k : ℂ))) (hχ : ∀ t, χ t ∈ Set.Icc 0 1)
    (L : Lorentz) (hL : L.L (1, 0) = (1, 0)) (age : ℝ) :
    CombineAction (physicalWaveCombine x H s χ hc hχ) (x.F.boost L) age := by
  let C := physicalWaveCombine x H s χ hc hχ
  have hAmp := physicalWaveCombine_amplitude x H s χ hc hχ
  apply PhysicalMountedLegActions.combineAction_of_coherent C (fun t _ _ => hAmp t)
    (x.F.boost L) age (transformAmp L) (fun _ => QG.Boson.transform_valid L) (x.F.helicity L)
  intro a b ha hb
  apply fock_expVec_congr x.F (hAmp age (QG.Boson.transform_valid L ha) (QG.Boson.transform_valid L hb))
    (QG.Boson.transform_valid L (hAmp age ha hb))
  exact merge_rotation hc hχ _ _ age L hL ha hb

/-- The original stationary join commutes with a rest rotation on both
Fock legs, at every age and on the same stationary opening. -/
theorem stationaryOpening_join_rotation {c : Constants} {x : Realized c} {w : Field x}
    {f : Factors x} {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
    {copies : ℕ} (D : PhysicalShapeDyads.Family B copies)
    (i : Fin copies) (key : D.Late) (E : PhysicalStationaryOpening.Inputs B key.val.val)
    (L : Lorentz) (hL : L.L (1, 0) = (1, 0)) (age : ℝ) :
    JoinAction (P := PhysicalStationaryOpening.opening D i key E) (x.F.boost L) age :=
  physicalCombine_rotation x B.H _ _ _ _ L hL age

/-- The same join action on the opening selected at any live key. -/
theorem family_join_rotation {c : Constants} {x : Realized c} {w : Field x}
    {f : Factors x} {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
    (A : PhysicalStationaryOpening.Family B) (key : QG.Canonical.BH.IdleLaw.Live B)
    (L : Lorentz) (hL : L.L (1, 0) = (1, 0)) (age : ℝ) :
    JoinAction (P := A.table.atKey key) (x.F.boost L) age :=
  physicalCombine_rotation x B.H _ _ _ _ L hL age

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
