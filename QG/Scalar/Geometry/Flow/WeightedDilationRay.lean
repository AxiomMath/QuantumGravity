import QG.Scalar.Integration.Calibration.StationaryScaleDerivative
import QG.Scalar.Geometry.Flow.ScaleCalculus

/-! The physical amplitude scale orbit in the order-six Fourier completion. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology Interval
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Composite QG.Boson QG.Canonical.BH.RegularFlow

set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 140000

open private coordinates_dilate_continuous native_orbit_hasDerivAt
  orbit_energy_eq energy_dilate_of_amp energySide amplitudeSide energySide_eq energySide_injective
  from QG.Scalar.Integration.Calibration.StationaryScaleDerivative
open private dilatedEnergy_eq_weighted from QG.Scalar.Geometry.Radial.Evolution.RadialStationaryDilation
open private real_amplitude_smul from QG.Scalar.Geometry.Radial.Mesh.RadialNativeQualification
open private phaseRatio phaseRatio_measurable phaseRatio_bound from QG.Scalar.Geometry.Flow.ScaleCalculus

private theorem scaleBase_injective : Function.Injective scaleBase := by
  intro z w h
  funext i
  apply Lp.ext
  have hb : ∀ k : Space3, |(1 : ℝ)| ≤ bracket k := fun k => by
    rw [abs_one, ScalarModel.bracket]
    exact Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  let hm := phaseRatio_measurable (w := fun _ : Space3 => 1) (c := 1) (by fun_prop)
  let hn := phaseRatio_bound hb (by simp : ‖(1 : ℂ)‖ ≤ 1)
  filter_upwards [mulPhase_ae hm hn z i, mulPhase_ae hm hn w i] with k hz hw
  have he := congrArg (fun p : Phase => p i k) h
  change mulPhase hm hn z i k = mulPhase hm hn w i k at he
  rw [hz, hw] at he
  have hne : phaseRatio (fun _ => 1) 1 k ≠ 0 := by
    simp [phaseRatio, ne_of_gt (zero_lt_one.trans_le (by simpa using hb k))]
  exact mul_left_cancel₀ hne he

private def lowerSix : Phase →L[ℝ] Phase :=
  scaleBase ∘L scaleBase ∘L scaleBase ∘L scaleBase

private theorem lowerSix_injective : Function.Injective lowerSix :=
  scaleBase_injective.comp (scaleBase_injective.comp (scaleBase_injective.comp scaleBase_injective))

private theorem lowerSix_coordinates {z : Amp} (hz : SmoothEnergy z) :
    lowerSix (coordinates 6 z) = coordinates 2 z := by
  change scaleBase (scaleBase (scaleBase (scaleBase (coordinates 6 z)))) = coordinates 2 z
  rw [← coordinates_lower (hz 6), ← coordinates_lower (hz 5),
    ← coordinates_lower (hz 4), ← coordinates_lower (hz 3)]

private theorem weighted_dilatedEnergy_six {L : ℝ} (hL : 0 < L) (z : Amp) :
    let a := 1 - L⁻¹^2
    let b := L⁻¹^2
    xWeight 6 (dilatedEnergy L z) = Real.sqrt L •
      (a^3 • dilate L z + (3*a^2*b) • dilate L (xWeight 2 z) +
        (3*a*b^2) • dilate L (xWeight 4 z) + b^3 • dilate L (xWeight 6 z)) := by
  rw [dilatedEnergy_eq_weighted hL]
  funext k i
  simp only [xWeight, weightedAmp, ScalarModel.bracket, dilate, Pi.smul_apply, Pi.add_apply,
    Complex.real_smul, norm_smul, Real.norm_of_nonneg hL.le]
  simp only [show (6 : ℕ) = 2*3 by decide, show (4 : ℕ) = 2*2 by decide, pow_mul,
    Real.sq_sqrt (by positivity : 0 ≤ 1 + ‖k‖^2),
    Real.sq_sqrt (by positivity : 0 ≤ 1 + (L*‖k‖)^2)]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hL.ne']
  ring

private theorem sixOrbit_xWeight_zero (f : Amp) : xWeight 0 f = f := by
  funext k
  simp [xWeight,weightedAmp]

private theorem coordinates_dilatedEnergy_six_continuous {z : Amp} (hz : SmoothEnergy z) :
    Continuous (fun L : Ioi (0 : ℝ) => coordinates 6 (dilatedEnergy L z)) := by
  let B (L : Ioi (0 : ℝ)) := (L : ℝ)⁻¹^2
  let D (L : Ioi (0 : ℝ)) := 1-B L
  have hB : Continuous B := (continuous_subtype_val.inv₀ fun L => L.property.ne').pow 2
  have hD : Continuous D := continuous_const.sub hB
  have hP (f : Amp) (hf : Amplitude f) (L : Ioi (0 : ℝ)) : X 0 (dilate L f) := by
    simpa only [X, sixOrbit_xWeight_zero] using dilate_valid L.property hf
  have hA := (amplitude_norm_of_order (hz 0)).1
  have hL (L : Ioi (0 : ℝ)) :
      coordinates 6 (dilatedEnergy L z) = Real.sqrt L •
        (D L^3 • coordinates 0 (dilate L z) + (3*(D L)^2*B L) • coordinates 0 (dilate L (xWeight 2 z)) +
          (3*D L*(B L)^2) • coordinates 0 (dilate L (xWeight 4 z)) +
          (B L)^3 • coordinates 0 (dilate L (xWeight 6 z))) := by
    have hEq (f : Amp) : coordinates 6 f = coordinates 0 (xWeight 6 f) := by
      unfold coordinates
      rw [sixOrbit_xWeight_zero (xWeight 6 f)]
    rw [hEq, weighted_dilatedEnergy_six L.property]
    let f₀ := x_smul (D L^3) (hP _ hA L)
    let f₂ := x_smul (3*(D L)^2*B L) (hP _ (hz 2) L)
    let f₄ := x_smul (3*D L*(B L)^2) (hP _ (hz 4) L)
    let f₆ := x_smul ((B L)^3) (hP _ (hz 6) L)
    rw [coordinates_smul _ (x_add (x_add (x_add f₀ f₂) f₄) f₆),
      coordinates_add (x_add (x_add f₀ f₂) f₄) f₆, coordinates_add (x_add f₀ f₂) f₄,
      coordinates_add f₀ f₂, coordinates_smul _ (hP _ hA L),
      coordinates_smul _ (hP _ (hz 2) L), coordinates_smul _ (hP _ (hz 4) L),
      coordinates_smul _ (hP _ (hz 6) L)]
  simp_rw [hL]
  exact continuous_subtype_val.sqrt.smul
    ((((hD.pow 3).smul (coordinates_dilate_continuous hA)).add
      (((continuous_const.mul (hD.pow 2)).mul hB).smul (coordinates_dilate_continuous (hz 2)))).add
      (((continuous_const.mul hD).mul (hB.pow 2)).smul (coordinates_dilate_continuous (hz 4))) |>.add
      ((hB.pow 3).smul (coordinates_dilate_continuous (hz 6))))

/-- The ordinary physical scale generator is the actual tangent of the
dilation orbit in order-six coordinates, provided its energy is smooth. -/
theorem selectedScaleOrbit_hasDerivAt_six {y v : Amp} (hy : SmoothEnergy y)
    (hf : Amplitude (toAmp units y)) (hgen : scaleGen (toAmp units y) v)
    (hv : SmoothEnergy (toEnergy units v)) :
    HasDerivAt (fun t => coordinates 6 (dilatedEnergy (1+t) y))
      (coordinates 6 (toEnergy units v)) 0 := by
  let F (L : ℝ) := coordinates 6 (dilatedEnergy L y)
  let G (L : ℝ) := L⁻¹ • coordinates 6 (dilatedEnergy L (toEnergy units v))
  let U (L : ℝ) := coordinates 0 (L • dilate L (toAmp units y))
  let lower := energySide ∘L lowerSix
  have hLower : Function.Injective lower := energySide_injective.comp lowerSix_injective
  have hGc : ContinuousOn G (Ioi 0) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (continuous_subtype_val.inv₀ fun L => L.property.ne').smul
      (coordinates_dilatedEnergy_six_continuous hv)
  let I := Icc (1/4 : ℝ) 4
  have hPos {L : ℝ} (hL : L ∈ I) : 0 < L := (by norm_num : (0 : ℝ) < 1/4).trans_le hL.1
  have hOne : (1 : ℝ) ∈ I := by constructor <;> norm_num
  have hSmooth (z : Amp) (hz : SmoothEnergy z) (L : ℝ) (hL : L ∈ I) :
      SmoothEnergy (dilatedEnergy L z) := fun n => (dilatedEnergy_X_active hL (hz n)).1
  have hMatch (L : ℝ) (hL : L ∈ I) : lower (F L) = amplitudeSide (U L) := by
    change energySide (lowerSix (coordinates 6 (dilatedEnergy L y))) = _
    rw [lowerSix_coordinates (hSmooth y hy L hL)]
    exact energySide_eq (real_amplitude_smul L (dilate_valid (hPos hL) hf))
      (hSmooth y hy L hL 2) (orbit_energy_eq (hPos hL) y)
  have hMatch' (L : ℝ) (hL : L ∈ I) :
      lower (G L) = amplitudeSide (coordinates 0 (dilate L v)) := by
    change energySide (lowerSix (L⁻¹ • coordinates 6 (dilatedEnergy L (toEnergy units v)))) = _
    rw [map_smul, lowerSix_coordinates (hSmooth _ hv L hL), ← coordinates_smul _ (hSmooth _ hv L hL 2)]
    exact energySide_eq (dilate_valid (hPos hL) hgen.1) (x_smul _ (hSmooth _ hv L hL 2))
      (EventuallyEq.of_eq (energy_dilate_of_amp (hPos hL) v))
  have hOrbit (L : ℝ) (hL : L ∈ I) : F L - F 1 = ∫ s in 1..L, G s := by
    have hsub : [[(1 : ℝ), L]] ⊆ I := uIcc_subset_Icc hOne hL
    have hGc' : ContinuousOn G [[(1 : ℝ), L]] := hGc.mono fun _ ht => hPos (hsub ht)
    have hd (s : ℝ) (hs : s ∈ [[(1 : ℝ), L]]) :
        HasDerivAt (fun t => amplitudeSide (U t)) (lower (G s)) s := by
      rw [hMatch' s (hsub hs)]
      exact amplitudeSide.hasFDerivAt.comp_hasDerivAt s (native_orbit_hasDerivAt hf hgen (hPos (hsub hs)))
    apply hLower
    rw [map_sub, hMatch L hL, hMatch 1 hOne, ← lower.intervalIntegral_comp_comm hGc'.intervalIntegrable]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (lower.continuous.comp_continuousOn hGc').intervalIntegrable).symm
  have hDer : HasDerivAt F (G 1) 1 := by
    have hN : I ∈ 𝓝 (1 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
    have hOnePos : (1 : ℝ) ∈ Ioi 0 := mem_Ioi.mpr (by norm_num)
    have h := intervalIntegral.integral_hasDerivAt_right (IntervalIntegrable.refl (f := G) (a := 1))
      (hGc.stronglyMeasurableAtFilter isOpen_Ioi 1 hOnePos)
      (hGc.continuousAt (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)))
    refine (h.const_add (F 1)).congr_of_eventuallyEq ?_
    filter_upwards [hN] with L hL
    rw [← hOrbit L hL]
    abel
  have hD : G 1 = coordinates 6 (toEnergy units v) := by
    have he : dilatedEnergy 1 (toEnergy units v) = toEnergy units v := by
      funext k i
      simp [dilatedEnergy]
    simp [G, he]
  rw [hD] at hDer
  simpa only [Function.comp_def, F, one_smul] using
    hDer.scomp_of_eq 0 ((hasDerivAt_id' (0 : ℝ)).const_add 1) (add_zero 1).symm

end QG.Scalar.Geometry.Dirichlet
