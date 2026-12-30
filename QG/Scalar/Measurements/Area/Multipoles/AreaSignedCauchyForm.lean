import QG.Canonical.EnergyLabels
import QG.Scalar.Fields.Peierls.PeierlsBoundarySpatial
import QG.Scalar.Fields.Returns.Closing.RareReturnFreeWait
import QG.Scalar.Fields.Operators.Restart
import QG.Scalar.Measurements.Area.Multipoles.FlatWaveKirchhoff

/-! The spatial Cauchy form of two literal labels at any signed free-flight date. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ComplexConjugate

namespace QG.Scalar.Laboratory

open ScalarModel Boson QG.Scalar.Fields QG.Geometry.Hamiltonian
open QG.Boson.Labels (sliceComponent transformSchwartz fourierSlice_component)

open private energyData_apply_ne realMate_energyData_ne sqrt_two_sq from QG.Canonical.EnergyLabels
open private positionFourier velocityFourier positionFourier_free
  positionFourier_integrable velocityFourier_integrable cosineDensity sineDensity waveSine_abs from
  QG.Scalar.Measurements.Area.Multipoles.FlatWaveKirchhoff
open private waveSine from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderFreeWave
open private realInverseAngular realInverseAngular_toLp_ae from QG.Scalar.Geometry.Dirichlet.Plancherel
open private flight_pair from QG.Scalar.Fields.Returns.Closing.RareReturnFreeWait

private theorem fourierSlice_memLp (s : Slice) (i : Component) :
    MemLp (fun k => fourierSlice s k i) 2 volume := by
  simpa only [fourierSlice_component] using (transformSchwartz (sliceComponent i s)).memLp 2

private theorem initialPosition_ae (c : Constants) (z : Label) (i : Component) :
    positionFourier (energyData c z) i =ᵐ[volume] fun k => fourierSlice z.1 k i := by
  filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
  have hK : (‖k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk)
  rw [positionFourier, energyData_apply_ne c z hk i, realMate_energyData_ne c z hk i,
    ← add_div, div_div, Complex.ofReal_mul, ← mul_assoc, ← pow_two, sqrt_two_sq]
  field_simp [hK]
  ring

private theorem initialVelocity_ae (c : Constants) (z : Label) (i : Component) :
    velocityFourier (energyData c z) i =ᵐ[volume] fun k => fourierSlice z.2 k i := by
  filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
  rw [velocityFourier, energyData_apply_ne c z hk i, realMate_energyData_ne c z hk i,
    ← sub_div, ← mul_div_assoc, div_div, ← pow_two, sqrt_two_sq]
  apply (div_eq_iff (by norm_num : (2 : ℂ) ≠ 0)).mpr
  linear_combination (-2 * fourierSlice z.2 k i) * Complex.I_sq

private theorem flownPosition_memLp (c : Constants) (z : Label) (t : ℝ) (i : Component) :
    MemLp (positionFourier (freeFlight t (energyData c z)) i) 2 volume := by
  let q := positionFourier (energyData c z) i
  let p := velocityFourier (energyData c z) i
  have hq : MemLp q 2 volume := (fourierSlice_memLp z.1 i).ae_eq (initialPosition_ae c z i).symm
  have hp : MemLp p 2 volume := (fourierSlice_memLp z.2 i).ae_eq (initialVelocity_ae c z i).symm
  have hC : MemLp (cosineDensity t q) 2 volume := by
    have hc : Continuous (fun k : Space3 => (Real.cos (‖k‖ * t) : ℂ)) := by fun_prop
    refine hq.norm.mono' (hc.aestronglyMeasurable.mul hq.aestronglyMeasurable) (.of_forall fun k => ?_)
    rw [cosineDensity, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr
      ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)
  have hS : MemLp (sineDensity t p) 2 volume := by
    have hs : Measurable (fun k : Space3 => (waveSine ‖k‖ t : ℂ)) := by
      unfold waveSine
      fun_prop
    refine (hp.norm.const_mul |t|).mono'
      (hs.aestronglyMeasurable.mul hp.aestronglyMeasurable) (.of_forall fun k => ?_)
    rw [sineDensity, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (waveSine_abs _ _) (norm_nonneg (p k))
  refine (hC.add hS).ae_eq ?_
  filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
  exact (positionFourier_free t (energyData c z) i hk).symm

private theorem flownSmooth (c : Constants) (z : Label) (t : ℝ) :
    SmoothEnergy (freeFlight t (energyData c z)) :=
  fun m => freeFlight_X t (QG.Canonical.CarrierLabels.smoothLabels c z m)

private theorem flownPositionSpectrum (c : Constants) (z : Label) (t : ℝ) :
    BoundarySpectrumL2 (boundaryPositionSpectrum (freeFlight t (energyData c z))) := by
  intro i
  refine ⟨positionFourier_integrable (flownSmooth c z t) i, flownPosition_memLp c z t i,
    .of_forall fun k => ?_⟩
  simp [boundaryPositionSpectrum, realMate, add_comm]

private theorem flownMomentumSpectrum (c : Constants) (z : Label) (t : ℝ) :
    BoundarySpectrumL2 (boundaryMomentumSpectrum (freeFlight t (energyData c z))) := by
  let w := freeFlight t (energyData c z)
  have hw : Amplitude w := X_zero_iff.mp (flownSmooth c z t 0)
  intro i
  refine ⟨velocityFourier_integrable (flownSmooth c z t) i, ?_, .of_forall fun k => ?_⟩
  · refine (((hw.1 i).sub ((mate_valid hw).1 i)).const_mul
      (-Complex.I / (Real.sqrt 2 : ℂ))).ae_eq (.of_forall fun k => ?_)
    change (-Complex.I / (Real.sqrt 2 : ℂ)) * (w k i - realMate w k i) =
      -Complex.I * (w k i - realMate w k i) / (Real.sqrt 2 : ℂ)
    ring
  · simp only [boundaryMomentumSpectrum, realMate, map_div₀, map_mul, map_neg, map_sub,
      Complex.conj_I, Complex.conj_ofReal, neg_neg, starRingEnd_self_apply]
    ring

private theorem toAmp_flight (c : Constants) (t : ℝ) (w : Amp) :
    toAmp c (freeFlight t w) = freeFlight t (toAmp c w) := by
  funext k i
  simp only [toAmp, weightedAmp, Pi.smul_apply, freeFlight, Complex.real_smul]
  ring

/-- The spatial cross-product of the configuration of `v` with the momentum of `u`
is Lebesgue integrable at every signed free-flight date. -/
theorem areaSignedCauchyProduct_integrable (c : Constants) (u v : Label) (t : ℝ) :
    Integrable (fun x : Space3 => ∑ i, position (freeFlight t (energyData c v)) i x *
      velocity (freeFlight t (energyData c u)) i x) := by
  refine integrable_finsetSum _ fun i _ => ?_
  obtain ⟨hq₁, hq₂, _⟩ := flownPositionSpectrum c v t i
  obtain ⟨hp₁, hp₂, _⟩ := flownMomentumSpectrum c u t i
  have hq := (Lp.memLp (realInverseAngular (hq₂.toLp _))).ae_eq
    (realInverseAngular_toLp_ae hq₁ hq₂)
  have hp := (Lp.memLp (realInverseAngular (hp₂.toLp _))).ae_eq
    (realInverseAngular_toLp_ae hp₁ hp₂)
  exact hq.integrable_mul hp

/-- The spatial Cauchy form, with `v` in the first slot, is the ordinary label
pairing with the factor `2 * c.hbar`. The identity holds for all real dates. -/
theorem areaSignedCauchyForm (c : Constants) (u v : Label) (t : ℝ) :
    (∫ x : Space3, ∑ i, (position (freeFlight t (energyData c v)) i x *
      velocity (freeFlight t (energyData c u)) i x -
      position (freeFlight t (energyData c u)) i x *
        velocity (freeFlight t (energyData c v)) i x)) =
      2 * c.hbar * (pairAmp (amplitude c.hbar v) (amplitude c.hbar u)).im := by
  let U := freeFlight t (energyData c u)
  let V := freeFlight t (energyData c v)
  let dir (w : Amp) := boundaryInverseDirection (boundaryPositionSpectrum w) (boundaryMomentumSpectrum w)
  have hU : Amplitude (toAmp c U) := by
    change Amplitude (toAmp c (freeFlight t (energyData c u)))
    rw [toAmp_flight]
    exact freeFlight_valid t (energy_toAmp c u)
  have hV : Amplitude (toAmp c V) := by
    change Amplitude (toAmp c (freeFlight t (energyData c v)))
    rw [toAmp_flight]
    exact freeFlight_valid t (energy_toAmp c v)
  calc
    _ = fullCanonicalForm (dir V) (dir U) := by
      apply integral_congr_ae
      refine .of_forall fun x => ?_
      simp only [Finset.sum_sub_distrib, pairing, dir, boundaryInverseDirection, position, velocity,
        boundaryPositionSpectrum, boundaryMomentumSpectrum, dot3, Fintype.sum_sum_type,
        Fintype.sum_prod_type, Fintype.sum_unique, tt, sc, Matrix.of_apply]
      simp only [mul_comm]
      ring
    _ = spectralBoundaryForm (boundaryPositionSpectrum V) (boundaryMomentumSpectrum V)
          (boundaryPositionSpectrum U) (boundaryMomentumSpectrum U) :=
      fullCanonicalForm_plancherel (flownPositionSpectrum c v t) (flownMomentumSpectrum c v t)
        (flownPositionSpectrum c u t) (flownMomentumSpectrum c u t)
    _ = 2 * c.hbar * (pairAmp (toAmp c V) (toAmp c U)).im :=
      (spectralBoundaryForm_free c hV hU).2
    _ = _ := by
      dsimp only [V, U]
      rw [toAmp_flight, toAmp_flight, flight_pair,
        realFrame_pair_congr (energy_toAmp_ae c v) (energy_toAmp_ae c u)]

end QG.Scalar.Laboratory
