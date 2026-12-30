import QG.Scalar.Measurements.Area.Resolvent.OrbitalModes
import QG.Scalar.Measurements.Area.Traces.Enclosed

/-! Interior and exterior modular labels on the same marked Cartesian screen. -/

noncomputable section

open Filter MeasureTheory Set QG.Boson QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null QG.Scalar.Laboratory
open QG.Scalar.Measurements.Area.Cone
open scoped ENNReal InnerProductSpace Topology

namespace QG.Scalar.Measurements.Area.Resolvent

open private synth rep rep_pair from QG.Scalar.Measurements.Area.Traces.Modes
open private dialScreen_valid from QG.Scalar.Laboratory.Dials.DialOrderedSector
open private measure_ac_volume from QG.Scalar.Measurements.Area.Modular.AreaMonopoleLogitTomita
open private scalarOrbitFrequency_norm from QG.Scalar.Measurements.Area.Resolvent.AngularGram
open private lp_sq from QG.Scalar.Measurements.Area.Modular.AreaMonopoleInteriorLogitGraphCore
open private phaseLp phaseLp_continuous complement_amp_continuous
  from QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockDualOrbit

private theorem orbitModeCountable : Countable ModeIndex := by
  let : Countable Species := Function.Injective.countable (f := fun s : Species =>
    match s with | .scalar => (0 : ℕ) | .odd => 1 | .polar => 2)
    (fun {s t} h => by cases s <;> cases t <;> simp_all)
  exact Countable.of_equiv _ QG.Scalar.Barriers.modeEquiv

local instance : Countable ModeIndex := orbitModeCountable

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {I : Band} {H : Harmonics}

private def modeOrbitLabel (B : FlatInverse e H I) (t : ℝ) {Y : Profile}
    (hY : smoothList Y I.range) (i : Option (Bool × ℝ)) (j : ModeIndex) : AreaRadialLp :=
  physicalMode j (areaEnclosureChiralLogitIsometry B
    (scalarOrbitFrequency B t (scalarLogitTestLabel B t (modeLogitTest hY j)) i))

private theorem modeOrbitLabel_norm_sq (B : FlatInverse e H I) (t : ℝ) {Y : Profile}
    (hY : smoothList Y I.range) (i : Option (Bool × ℝ)) (j : ModeIndex) :
    ‖modeOrbitLabel B t hY i j‖^2 =
      ∫ p, ‖transform1 (modeLogitTest hY j).1 p‖^2 ∂areaMonopoleLogitMeasure c := by
  let q := modeLogitTest hY j
  let u := scalarLogitTestLabel B t q
  let v := areaMonopoleLogitTestFrequency c q
  rw [modeOrbitLabel, LinearIsometry.norm_map, LinearIsometry.norm_map,
    scalarOrbitFrequency_norm, scalarOrbitFrequency_test_none]
  have hs := lp_sq (Lp.memLp v)
  rw [Lp.toLp_coeFn] at hs
  exact hs.trans (integral_congr_ae ((areaMonopoleLogitTestFrequency_ae c q).mono fun p hp => by
    change v p = _ at hp
    change ‖v p‖^2 = ‖transform1 q.1 p‖^2
    rw [hp]))

private def orbitCoordinates (B : FlatInverse e H I) (t : ℝ) {Y : Profile}
    (hY : smoothList Y I.range) (i : Option (Bool × ℝ)) : AreaScreenCoordinates :=
  ⟨modeOrbitLabel B t hY i, memℓp_gen (by
    have h := modeLogitTest_moment_summable c hY 0
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, modeOrbitLabel_norm_sq,
      pow_zero, mul_one] using h)⟩

/-- The synthesized angular Hilbert sum at the same tip as the marked inverse. -/
def orbitScreen (B : FlatInverse e H I) (t : ℝ) {Y : Profile}
    (hY : smoothList Y I.range) (i : Option (Bool × ℝ)) : dialScreen :=
  (areaEnclosureScreenCoordinates (2*I.center)).symm (orbitCoordinates B t hY i)

/-- The representative of the angular orbit in Cartesian momentum. -/
def physicalOrbit (B : FlatInverse e H I) (t : ℝ) {Y : Profile}
    (hY : smoothList Y I.range) (i : Option (Bool × ℝ)) : Amp :=
  rep (orbitScreen B t hY i)

theorem physicalOrbit_amplitude (B : FlatInverse e H I) (t : ℝ) {Y : Profile}
    (hY : smoothList Y I.range) (i : Option (Bool × ℝ)) :
    Amplitude (physicalOrbit B t hY i) := dialScreen_valid _

theorem physicalOrbit_initial (B : FlatInverse e H I) (t : ℝ) {Y : Profile}
    (hY : smoothList Y I.range) :
    physicalOrbit B t hY none = (markedModeInverse c I).inverse (transformShape Y) := by
  classical
  obtain ⟨v, hv, hsum⟩ := inverseScreen_sum c hY
  change rep (orbitScreen B t hY none) = _
  rw [← hv]
  congr 1
  let E := areaEnclosureScreenCoordinates (2*I.center)
  apply E.injective
  change E (E.symm (orbitCoordinates B t hY none)) = E v
  rw [E.apply_symm_apply]
  have hm : HasSum (fun j => E (modeScreen c I j (transformShape Y j))) (E v) :=
    hsum.map E E.continuous
  have hterm (j : ModeIndex) : E (modeScreen c I j (transformShape Y j)) =
      lp.single 2 j (orbitCoordinates B t hY none j) := by
    change E (modeScreen c I j (transformShape Y j)) = lp.single 2 j (modeOrbitLabel B t hY none j)
    rw [modeOrbitLabel, physicalMode_initial B t hY j]
    simp [E, modeScreen, synth]
  exact (lp.hasSum_single ENNReal.ofNat_ne_top (orbitCoordinates B t hY none)).unique
    (hm.congr_fun fun j => (hterm j).symm)

/-- The full complex Gram on the physical screen agrees with the single
ordinary displacement that has the combined angular spectral density. -/
theorem physicalOrbit_gram (B : FlatInverse e H I) (t : ℝ) {Y : Profile}
    (hY : smoothList Y I.range) (u : areaMonopolePhysicalLogitRealSpan B t)
    (hDensity : (fun p => ‖(areaMonopoleLogitPhysicalEquiv B t).symm
      (u : AreaMonopoleOneBody B t) p‖^2) =ᵐ[volume] angularLogitDensity (modeLogitTest hY))
    (i k : Option (Bool × ℝ)) :
    ⟪ampLp (physicalOrbit B t hY i), ampLp (physicalOrbit B t hY k)⟫_ℂ =
      ⟪ampLp (scalarOrbitLabels B t u i), ampLp (scalarOrbitLabels B t u k)⟫_ℂ := by
  rw [ampLp_inner (physicalOrbit_amplitude B t hY i) (physicalOrbit_amplitude B t hY k)]
  change pairAmp (rep (orbitScreen B t hY i)) (rep (orbitScreen B t hY k)) = _
  rw [rep_pair, orbitScreen, orbitScreen, LinearIsometryEquiv.inner_map_map, lp.inner_eq_tsum]
  simpa only [orbitCoordinates, modeOrbitLabel, LinearIsometry.inner_map_map] using
    (modeLogitOrbit_chiralGram B t hY u hDensity i k).2

/-- Exterior orbit and interior data on the common marked screen have
zero symplectic pairing, for any independent smooth real test. -/
theorem physicalOrbit_exterior_pair (B : FlatInverse e H I) (t r : ℝ) {Y Z : Profile}
    (hY : smoothList Y I.range) (hZ : smoothList Z I.range) :
    (pairAmp (physicalOrbit B t hY (some (true,r)))
      ((markedModeInverse c I).inverse (transformShape Z))).im = 0 := by
  rw [← physicalOrbit_initial B t hZ]
  change (pairAmp (rep (orbitScreen B t hY (some (true,r)))) (rep (orbitScreen B t hZ none))).im = 0
  rw [rep_pair, orbitScreen, orbitScreen, LinearIsometryEquiv.inner_map_map, lp.inner_eq_tsum]
  have hs := (lp.hasSum_inner (𝕜 := ℂ) (orbitCoordinates B t hY (some (true,r)))
    (orbitCoordinates B t hZ none))
  rw [lp.inner_eq_tsum] at hs
  have hIm := Complex.hasSum_im hs
  have hz : ∀ j : ModeIndex, (⟪orbitCoordinates B t hY (some (true,r)) j,
    orbitCoordinates B t hZ none j⟫_ℂ).im = 0 := by
    intro j
    change (⟪modeOrbitLabel B t hY (some (true,r)) j, modeOrbitLabel B t hZ none j⟫_ℂ).im = 0
    rw [modeOrbitLabel, modeOrbitLabel, LinearIsometry.inner_map_map]
    have h0 (q : AreaMonopoleLogitTest) : shiftLogitTest q 0 = q := by
      apply Subtype.ext
      funext z
      simp [shiftLogitTest, areaMonopoleLogitShift]
    have hp := chiralOrbit_mixed_inner_im_zero B t 0 r (modeLogitTest hZ j) (modeLogitTest hY j)
    rw [scalarOrbitFrequency_test_interior, h0] at hp
    rwa [scalarOrbitFrequency_test_none]
  exact hIm.unique (hasSum_zero.congr_fun hz)

private theorem scalarOrbit_continuous (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t) (side : Bool) :
    Continuous fun r => ampLp (scalarOrbitLabels B t u (some (side,r))) := by
  cases side
  · let U := areaMonopoleLogitPhysicalEquiv B t
    let a (r : ℝ) : AreaMonopoleOneBody B t := areaMonopoleFockRealOrbit B t u r
    change Continuous fun r => ampLp (frameRep (a r))
    have hRep (r : ℝ) : ampLp (frameRep (a r)) = (a r : RealFrameAmbient) :=
      frameRep_ext (frameRep_ampLp (areaMonopoleFockAmp_valid B t (a r)))
    simp_rw [hRep]
    exact continuous_subtype_val.comp (U.continuous.comp (phaseLp_continuous (U.symm u)))
  · exact complement_amp_continuous B t u

/-- Strong continuity follows from equality of the two-time Gram with the
ordinary scalar orbit, for each sign of the physical construction. -/
theorem physicalOrbit_continuous (B : FlatInverse e H I) (t : ℝ) {Y : Profile}
    (hY : smoothList Y I.range) (side : Bool) :
    Continuous fun r => ampLp (physicalOrbit B t hY (some (side,r))) := by
  obtain ⟨u,hDensity,_,_,_,_,_⟩ := exists_modeLogitDisplacement B t hY
  let f (r : ℝ) := ampLp (physicalOrbit B t hY (some (side,r)))
  let g (r : ℝ) := ampLp (scalarOrbitLabels B t u (some (side,r)))
  have hInner (r s : ℝ) : ⟪f r,f s⟫_ℂ = ⟪g r,g s⟫_ℂ :=
    physicalOrbit_gram B t hY u hDensity _ _
  have hDist (r s : ℝ) : dist (f r) (f s) = dist (g r) (g s) := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    simp only [dist_eq_norm, norm_sub_sq (𝕜 := ℂ),
      InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), hInner]
  rw [continuous_iff_continuousAt]
  intro s
  apply tendsto_iff_dist_tendsto_zero.mpr
  change Tendsto (fun r => dist (f r) (f s)) (𝓝 s) (𝓝 0)
  simp_rw [hDist]
  exact tendsto_iff_dist_tendsto_zero.mp ((scalarOrbit_continuous B t u side).tendsto s)

end QG.Scalar.Measurements.Area.Resolvent
