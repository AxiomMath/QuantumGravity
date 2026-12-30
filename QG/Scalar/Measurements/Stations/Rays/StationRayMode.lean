import QG.Scalar.Measurements.Stations.Rays.StationRayFourier
import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatWeightInverse

/-! A marked angular mode of an arbitrary real line packet. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped Classical ContDiff Interval Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory Area.Cone

open private radialWave radialWave_memLp radialWave_inner coefficientLp coefficientLp_ae
  synth rep synth_pair energyWave_memLp synth_energy_ae synth_energy_integral
  from QG.Scalar.Measurements.Area.Traces.Modes
open private stationFlatMultiplier_synth_ae stationFlatMultiplier_wave_norm_sq
  from QG.Scalar.Measurements.Stations.QuantumFields.StationFlatMultiplier
open private stationFlatWeight_inverseRadial from QG.Scalar.Measurements.Stations.QuantumFields.StationFlatWeightInverse
open private stationFlatSum_normScaled from QG.Scalar.Measurements.Stations.QuantumFields.StationFlatSum
open private tip_norm_sq_integral from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureTipMomentum
open private dialScreen_valid from QG.Scalar.Laboratory.Dials.DialOrderedSector
open private amplitude_congr norm_congr from QG.Scalar.Geometry.Flow.Composition

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000


private def rayScalar : ModeIndex := ⟨.scalar,0,0,fun h => (h rfl).elim⟩

/-- The angular row retains j. Only the radial Fourier coefficient has
already been lowered. Its line variable can extend across the origin. -/
def stationRayMode (c : Constants) (I : Band) (j : ModeIndex) (f : ℝ → ℝ) : Amp :=
  Real.sqrt c.hbar • rep (synth (2*I.center) j (coefficientLp c rayScalar f))

theorem stationRayMode_lower (c : Constants) (I : Band) (j : ModeIndex) (f : ℝ → ℝ) :
    stationRayMode c I j (lowerAll j.degree f) = Real.sqrt c.hbar • modeAmp c I j f := by
  rfl

theorem stationRayMode_valid (c : Constants) (I : Band) (j : ModeIndex) (f : ℝ → ℝ) :
    Amplitude (stationRayMode c I j f) :=
  amplitude_smul (Real.sqrt c.hbar : ℂ) (dialScreen_valid _)

variable {f g : ℝ → ℝ}

theorem stationRayMode_pair (c : Constants) (I : Band) (i j : ModeIndex)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (hd : HasCompactSupport g) :
    (pairAmp (stationRayMode c I i f) (stationRayMode c I j g)).im =
      if i = j then ∫ x, deriv f x * g x else 0 := by
  unfold stationRayMode
  change (pairAmp ((Real.sqrt c.hbar : ℂ) • _) ((Real.sqrt c.hbar : ℂ) • _)).im = _
  rw [pair_smul_left,pair_smul_right,Complex.conj_ofReal,← mul_assoc,
    ← Complex.ofReal_mul,Real.mul_self_sqrt c.quantum.le,synth_pair]
  split
  · have hF := gramData_of_smooth_compact hf hc
    have hG := gramData_of_smooth_compact hg hd
    have hf' : MemLp (modeCoefficient c rayScalar f) 2 areaRadialMeasure := radialWave_memLp c hF
    have hg' : MemLp (modeCoefficient c rayScalar g) 2 areaRadialMeasure := radialWave_memLp c hG
    simp only [coefficientLp,dite_eq_left hf',dite_eq_left hg']
    erw [radialWave_inner c hF hG,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr c.quantum.ne')]
    simpa using (stationRayFourier hf hc).2.2 g hg hd
  · simp

private theorem rayWeightedMode (c : Constants) (I : Band) (j : ModeIndex)
    {W : ℝ → ℝ} {v : AreaRadialLp} (hf : GramData f)
    (hv : (v : Ioi (0:ℝ) → ℂ) =ᵐ[areaRadialMeasure]
      fun p => (W p.val : ℂ) * radialWave c f p.val) :
    weightAmp (fun k => W ‖k‖) (stationRayMode c I j f) =ᵐ[volume]
      Real.sqrt c.hbar • rep (synth (2*I.center) j v) := by
  have hrep : rep (synth (2*I.center) j v) =ᵐ[volume]
      weightAmp (fun k => W ‖k‖) (rep (synth (2*I.center) j (coefficientLp c rayScalar f))) := by
    apply stationFlatMultiplier_synth_ae
    have hm : MemLp (modeCoefficient c rayScalar f) 2 areaRadialMeasure := radialWave_memLp c hf
    filter_upwards [hv,coefficientLp_ae c rayScalar hm] with p hp hu
    rw [hp,hu]
    rfl
  filter_upwards [hrep] with k hk
  simp only [Pi.smul_apply,hk,stationRayMode,weightAmp]
  exact smul_comm _ _ _

theorem stationRayMode_energy (c : Constants) (I : Band) (j : ModeIndex)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Amplitude (toEnergy c (stationRayMode c I j f)) ∧
      normAmp (toEnergy c (stationRayMode c I j f))^2 =
        c.hbar / 2 * ∫ x, (deriv f x)^2 := by
  have hF := gramData_of_smooth_compact hf hc
  have h := stationRayFourier hf hc
  have he := energyWave_memLp c hF.integrable h.1
  have hr := rayWeightedMode c I j hF (W := fun p => Real.sqrt (c.hbar*p)) he.coeFn_toLp
  change toEnergy c (stationRayMode c I j f) =ᵐ[volume] _ at hr
  have hv : Amplitude (rep (synth (2*I.center) j (he.toLp _))) := dialScreen_valid _
  refine ⟨amplitude_congr hr.symm (amplitude_smul (Real.sqrt c.hbar : ℂ) hv),?_⟩
  rw [norm_congr hr,stationFlatSum_normScaled c hv,synth_energy_integral c _ _ he.coeFn_toLp,h.2.1]
  ring

private theorem rayInverseMode (c : Constants) (I : Band) (j : ModeIndex)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ v : AreaRadialLp, toAmp c (stationRayMode c I j f) =ᵐ[volume]
      Real.sqrt c.hbar • rep (synth (2*I.center) j v) ∧
      ‖v‖^2 = (2/c.hbar^2) * ∫ x, (f x)^2 := by
  let W (p : ℝ) := (Real.sqrt (c.hbar*p))⁻¹
  have hF := gramData_of_smooth_compact hf hc
  have h := stationFlatWeight_inverseRadial c hF (hf.continuous.memLp_of_hasCompactSupport hc)
  have hW : Measurable W := by fun_prop
  have hm : MemLp (fun p : Ioi (0:ℝ) => (W p.val : ℂ) * radialWave c f p.val)
      2 areaRadialMeasure := by
    have ha := (radialWave_memLp c hF).aestronglyMeasurable
    apply (memLp_two_iff_integrable_sq_norm
      ((Complex.measurable_ofReal.comp (hW.comp measurable_subtype_coe)).aestronglyMeasurable.mul ha)).2
    refine ((integrableOn_iff_comap_subtypeVal measurableSet_Ioi).1 h.1).congr ?_
    exact ae_of_all _ fun p => (stationFlatMultiplier_wave_norm_sq c W f p.property).symm
  refine ⟨hm.toLp _,rayWeightedMode c I j hF (W := W) hm.coeFn_toLp,?_⟩
  rw [← h.2,tip_norm_sq_integral,← integral_subtype_comap measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards [hm.coeFn_toLp] with p hp
  rw [hp]
  exact stationFlatMultiplier_wave_norm_sq c W f p.property

theorem stationRayMode_inverse (c : Constants) (I : Band) (j : ModeIndex)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Amplitude (toAmp c (stationRayMode c I j f)) ∧
      normAmp (toAmp c (stationRayMode c I j f))^2 = (2/c.hbar) * ∫ x, (f x)^2 := by
  obtain ⟨v,hv,h⟩ := rayInverseMode c I j hf hc
  have ha : Amplitude (rep (synth (2*I.center) j v)) := dialScreen_valid _
  refine ⟨amplitude_congr hv.symm (amplitude_smul (Real.sqrt c.hbar : ℂ) ha),?_⟩
  have hn : (⟪v,v⟫_ℂ).re = ‖v‖^2 := (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) v).symm
  rw [norm_congr hv,stationFlatSum_normScaled c ha,normAmp,synth_pair,ite_eq_left rfl,hn,
    Real.sq_sqrt (sq_nonneg _),h]
  field_simp [c.quantum.ne']

theorem stationRayMode_orthogonal (c : Constants) (I : Band) {i j : ModeIndex}
    (hij : i ≠ j) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (hd : HasCompactSupport g) :
    pairAmp (toEnergy c (stationRayMode c I i f)) (toEnergy c (stationRayMode c I j g)) = 0 ∧
    pairAmp (toAmp c (stationRayMode c I i f)) (toAmp c (stationRayMode c I j g)) = 0 := by
  have aux {a b : Amp} {u v : AreaRadialLp}
      (hu : a =ᵐ[volume] Real.sqrt c.hbar • rep (synth (2*I.center) i u))
      (hv : b =ᵐ[volume] Real.sqrt c.hbar • rep (synth (2*I.center) j v)) :
      pairAmp a b = 0 := by
    rw [realFrame_pair_congr hu hv]
    change pairAmp ((Real.sqrt c.hbar : ℂ) • _) ((Real.sqrt c.hbar : ℂ) • _) = 0
    rw [pair_smul_left,pair_smul_right,synth_pair,ite_eq_right hij,mul_zero,mul_zero]
  constructor
  · have hF := gramData_of_smooth_compact hf hc
    have hG := gramData_of_smooth_compact hg hd
    have hf' := energyWave_memLp c hF.integrable (stationRayFourier hf hc).1
    have hg' := energyWave_memLp c hG.integrable (stationRayFourier hg hd).1
    exact aux (rayWeightedMode c I i hF (W := fun p => Real.sqrt (c.hbar*p)) hf'.coeFn_toLp)
      (rayWeightedMode c I j hG (W := fun p => Real.sqrt (c.hbar*p)) hg'.coeFn_toLp)
  · obtain ⟨_,hu,_⟩ := rayInverseMode c I i hf hc
    obtain ⟨_,hv,_⟩ := rayInverseMode c I j hg hd
    exact aux hu hv

end QG.Scalar.Measurements.Stations
