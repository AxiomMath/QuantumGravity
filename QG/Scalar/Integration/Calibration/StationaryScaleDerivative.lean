import QG.Scalar.Geometry.Radial.Evolution.RadialStationaryDilation
import QG.Scalar.Geometry.Radial.Mesh.RadialNativeMesh
import QG.Scalar.Geometry.Flow.CutFlowMultiplier
import QG.Scalar.Geometry.Normalization.ContinuationScaleLabelWeights
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The original scale generator determines the physical energy derivative. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Canonical.BH.RegularFlow
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open private energy_orbit from QG.Scalar.Geometry.Normalization.ContinuationScaleLabelWeights
open private dilatedEnergy_eq_weighted from QG.Scalar.Geometry.Radial.Evolution.RadialStationaryDilation
open private real_amplitude_smul from QG.Scalar.Geometry.Radial.Mesh.RadialNativeQualification
open private coordinates_ae from QG.Scalar.Geometry.Flow.CutFlowMultiplier

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

private theorem xWeight_zero (f : Amp) : xWeight 0 f = f := by
  funext k
  simp [xWeight, weightedAmp]

private theorem x_zero {f : Amp} (hf : Amplitude f) : X 0 f := by
  simpa only [X, xWeight_zero] using hf

private theorem coordinates_of_L2Limit {ι : Type} {l : Filter ι} {f : ι → Amp} {g : Amp}
    (h : L2Limit l f g) : Tendsto (fun t => coordinates 0 (f t)) l (𝓝 (coordinates 0 g)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h.2.2
  filter_upwards [h.2.1] with t ht
  rw [dist_eq_norm, ← coordinates_sub (x_zero ht) (x_zero h.1)]
  simpa only [xNorm, xWeight_zero] using
    coordinates_norm_le_xNorm (x_sub (x_zero ht) (x_zero h.1))

private theorem dilate_sub (L : ℝ) (f g : Amp) :
    dilate L (f - g) = dilate L f - dilate L g := by
  funext k i
  simp only [dilate, Pi.sub_apply, mul_sub]

private theorem dilate_real_smul (L a : ℝ) (f : Amp) :
    dilate L (a • f) = a • dilate L f := by
  funext k i
  simp only [dilate, Pi.smul_apply, Complex.real_smul, mul_left_comm]

private theorem dilate_mul {L M : ℝ} (hL : 0 < L) (hM : 0 < M) (f : Amp) :
    dilate L (dilate M f) = dilate (L * M) f := by
  funext k i
  simp only [dilate, smul_smul, Real.mul_rpow hL.le hM.le, Complex.ofReal_mul, mul_assoc,
    mul_comm M L]

private theorem native_orbit_hasDerivAt {f v : Amp} (hf : Amplitude f)
    (hgen : scaleGen f v) {L : ℝ} (hL : 0 < L) :
    HasDerivAt (fun M => coordinates 0 (M • dilate M f)) (coordinates 0 (dilate L v)) L := by
  let u (M : ℝ) := M / L - 1
  have hu : Tendsto u (𝓝[≠] L) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have h : ContinuousAt u L := ((continuous_id.div_const L).sub continuous_const).continuousAt
      simpa only [u, div_self hL.ne', sub_self] using h.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin (a := L) (s := ({L}ᶜ : Set ℝ))] with M hM
      change M / L - 1 ≠ 0
      intro he
      apply hM
      exact Set.mem_singleton_iff.mpr ((div_eq_iff hL.ne').mp (sub_eq_zero.mp he) |>.trans (one_mul L))
  let q (h : ℝ) := h⁻¹ • ((1 + h) • dilate (1 + h) f - f)
  have ha : ∀ᶠ M in 𝓝[≠] L, Amplitude (q (u M)) := hu.eventually hgen.2.1
  have hp : ∀ᶠ M in 𝓝[≠] L, 0 < M :=
    (show ∀ᶠ M in 𝓝 L, 0 < M from Ioi_mem_nhds hL).filter_mono nhdsWithin_le_nhds
  have hv : Amplitude (dilate L v) := dilate_valid hL hgen.1
  have hq : L2Limit (𝓝[≠] L) (fun M => dilate L (q (u M))) (dilate L v) := by
    refine ⟨hv, ha.mono fun _ h => dilate_valid hL h, (hgen.2.2.comp hu).congr fun M => ?_⟩
    change normAmp (q (u M) - v) = normAmp (dilate L (q (u M)) - dilate L v)
    simp only [← dilate_sub, normAmp, dilate_pair hL]
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply (coordinates_of_L2Limit hq).congr'
  filter_upwards [ha, hp] with M hqM hM
  have hScale : 1 + u M = M / L := by dsimp only [u]; ring
  have hCoeff : (u M)⁻¹ = (M - L)⁻¹ * L := by
    dsimp only [u]
    rw [div_sub_one hL.ne', inv_div, div_eq_mul_inv, mul_comm]
  have hD : dilate L (dilate (M / L) f) = dilate M f := by
    rw [dilate_mul hL (div_pos hM hL), mul_div_cancel₀ _ hL.ne']
  have hId : dilate L (q (u M)) = (M - L)⁻¹ • (M • dilate M f - L • dilate L f) := by
    simp only [q, dilate_real_smul, dilate_sub, hScale, hD, hCoeff]
    rw [mul_smul, smul_sub, smul_smul, mul_div_cancel₀ _ hL.ne']
  have hML : X 0 (M • dilate M f) := x_smul _ (x_zero (dilate_valid hM hf))
  have hLL : X 0 (L • dilate L f) := x_smul _ (x_zero (dilate_valid hL hf))
  rw [hId, coordinates_smul _ (x_sub hML hLL), coordinates_sub hML hLL]
  rfl

private theorem coordinates_dilate_continuous {f : Amp} (hf : Amplitude f) :
    Continuous (fun L : Ioi (0 : ℝ) => coordinates 0 (dilate L f)) := by
  apply continuous_iff_continuousAt.mpr
  intro L
  apply coordinates_of_L2Limit
  have hL (M : Ioi (0 : ℝ)) := dilate_valid M.property hf
  exact ⟨hL L, Eventually.of_forall hL,
    (ampLp_tendsto hL (hL L)).mp (ampLp_dilate_continuous hf).continuousAt⟩

private theorem xWeight_dilatedEnergy_two {L : ℝ} (hL : 0 < L) (z : Amp) :
    xWeight 2 (dilatedEnergy L z) = Real.sqrt L •
      (dilate L z + L⁻¹ ^ 2 • dilate L (xWeight 2 z - z)) := by
  rw [dilatedEnergy_eq_weighted hL]
  funext k i
  simp only [xWeight, weightedAmp, bracket, dilate, Pi.smul_apply,
    Pi.add_apply, Pi.sub_apply, Complex.real_smul, norm_smul, Real.norm_of_nonneg hL.le,
    Real.sq_sqrt (by positivity : 0 ≤ 1 + ‖k‖ ^ 2),
    Real.sq_sqrt (by positivity : 0 ≤ 1 + (L * ‖k‖) ^ 2)]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hL.ne']
  ring

private theorem coordinates_dilatedEnergy_two_continuous {z : Amp} (hz : X 2 z) :
    Continuous (fun L : Ioi (0 : ℝ) => coordinates 2 (dilatedEnergy L z)) := by
  have hA := (amplitude_norm_of_order hz).1
  have hD : Amplitude (xWeight 2 z - z) := amplitude_sub hz hA
  have hL (L : Ioi (0 : ℝ)) :
      coordinates 2 (dilatedEnergy L z) = Real.sqrt (L : ℝ) •
        (coordinates 0 (dilate L z) + (L : ℝ)⁻¹ ^ 2 • coordinates 0 (dilate L (xWeight 2 z - z))) := by
    have hEq (s : Amp) : coordinates 2 s = coordinates 0 (xWeight 2 s) := by
      unfold coordinates
      rw [xWeight_zero]
    have hv := x_zero (dilate_valid L.property hA)
    have hw := x_zero (dilate_valid L.property hD)
    rw [hEq, xWeight_dilatedEnergy_two L.property, coordinates_smul _ (x_add hv (x_smul _ hw)),
      coordinates_add hv (x_smul _ hw), coordinates_smul _ hw]
  simp_rw [hL]
  exact continuous_subtype_val.sqrt.smul ((coordinates_dilate_continuous hA).add
    (((continuous_subtype_val.inv₀ fun L => L.property.ne').pow 2).smul (coordinates_dilate_continuous hD)))

private theorem energy_dilate_of_amp {L : ℝ} (hL : 0 < L) (v : Amp) :
    toEnergy units (dilate L v) = L⁻¹ • dilatedEnergy L (toEnergy units v) := by
  have hs (k : Space3) : Real.sqrt (units.hbar * ‖L • k‖) =
      Real.sqrt L * Real.sqrt (units.hbar * ‖k‖) := by
    rw [norm_smul, Real.norm_of_nonneg hL.le, mul_left_comm, Real.sqrt_mul hL.le]
  funext k i
  simp only [toEnergy, weightedAmp, dilatedEnergy, dilate, Pi.smul_apply, Complex.real_smul, hs]
  have hThreeHalves : L ^ (3 / 2 : ℝ) = L * Real.sqrt L := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hL,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [hThreeHalves]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hL.ne']

private def energyWeight (k : Space3) : ℝ := bracket k ^ 2 * Real.sqrt (units.hbar * ‖k‖)

private theorem energyWeight_nonneg (k : Space3) : 0 ≤ energyWeight k := by
  unfold energyWeight
  positivity

private def energySide : Phase →L[ℝ] Phase :=
  mulPhase (w := fun k => ((1 + energyWeight k)⁻¹ : ℝ))
    (by unfold energyWeight bracket; fun_prop) (fun k => by
      rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith [energyWeight_nonneg k]))]
      exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (energyWeight_nonneg k)))

private def amplitudeSide : Phase →L[ℝ] Phase :=
  mulPhase (w := fun k => (energyWeight k / (1 + energyWeight k) : ℝ))
    (by unfold energyWeight bracket; fun_prop) (fun k => by
      have hp : 0 < 1 + energyWeight k := by linarith [energyWeight_nonneg k]
      rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (energyWeight_nonneg k) hp.le)]
      exact (div_le_one hp).2 (le_add_of_nonneg_left zero_le_one))

private theorem energySide_ae (p : Phase) (i : Component) :
    ⇑(energySide p i) =ᵐ[volume] fun k => ((1 + energyWeight k)⁻¹ : ℝ) * p i k :=
  mulPhase_ae _ _ p i

private theorem amplitudeSide_ae (p : Phase) (i : Component) :
    ⇑(amplitudeSide p i) =ᵐ[volume] fun k => (energyWeight k / (1 + energyWeight k) : ℝ) * p i k :=
  mulPhase_ae _ _ p i

private theorem energySide_injective : Function.Injective energySide := by
  intro p q hp
  funext i
  apply Lp.ext
  filter_upwards [energySide_ae p i, energySide_ae q i] with k hpk hqk
  have he : (energySide p i) k = (energySide q i) k := congrArg (fun r : Phase => r i k) hp
  rw [hpk, hqk] at he
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (inv_ne_zero
    (by linarith [energyWeight_nonneg k] : 1 + energyWeight k ≠ 0))) he

private theorem energySide_eq {f y : Amp} (hf : Amplitude f) (hy : X 2 y)
    (he : toEnergy units f =ᵐ[volume] y) :
    energySide (coordinates 2 y) = amplitudeSide (coordinates 0 f) := by
  funext i
  apply Lp.ext
  filter_upwards [energySide_ae (coordinates 2 y) i, amplitudeSide_ae (coordinates 0 f) i,
    coordinates_ae hy i, coordinates_ae (x_zero hf) i, he] with k hyk hfk hyc hfc heK
  rw [hyk, hfk, hyc, hfc, xWeight_zero]
  have hi : xWeight 2 y k i = (energyWeight k : ℂ) * f k i := by
    simp only [xWeight, weightedAmp, ← heK, toEnergy, Pi.smul_apply, Complex.real_smul,
      energyWeight, Complex.ofReal_mul, mul_assoc]
  rw [hi, div_eq_mul_inv, Complex.ofReal_mul]
  ring

private theorem orbit_energy_eq {L : ℝ} (hL : 0 < L) (y : Amp) :
    toEnergy units (L • dilate L (toAmp units y)) =ᵐ[volume] dilatedEnergy L y := by
  filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
  funext i
  exact energy_orbit y hL hk i

/-- The original ordinary-amplitude scale direction gives the derivative
of the physical dilation in the order-two Fourier coordinates. -/
theorem stationaryScaleOrbit_hasDerivAt {y v : Amp} (hy : SmoothEnergy y)
    (hf : Amplitude (toAmp units y)) (hgen : scaleGen (toAmp units y) v)
    (hv : SmoothEnergy (toEnergy units v)) :
    HasDerivAt (fun t => coordinates 2 (dilatedEnergy (1 + t) y))
      (coordinates 2 (toEnergy units v)) 0 := by
  let F (L : ℝ) := coordinates 2 (dilatedEnergy L y)
  let G (L : ℝ) := L⁻¹ • coordinates 2 (dilatedEnergy L (toEnergy units v))
  let U (L : ℝ) := coordinates 0 (L • dilate L (toAmp units y))
  have hGc : ContinuousOn G (Ioi 0) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (continuous_subtype_val.inv₀ fun L => L.property.ne').smul
      (coordinates_dilatedEnergy_two_continuous (hv 2))
  let I := Icc (1 / 4 : ℝ) 4
  have hPos {L : ℝ} (hL : L ∈ I) : 0 < L := (by norm_num : (0 : ℝ) < 1 / 4).trans_le hL.1
  have hOne : (1 : ℝ) ∈ I := by constructor <;> norm_num
  have hMatch (L : ℝ) (hL : L ∈ I) : energySide (F L) = amplitudeSide (U L) :=
    energySide_eq (real_amplitude_smul L (dilate_valid (hPos hL) hf))
      (dilatedEnergy_X_active hL (hy 2)).1 (orbit_energy_eq (hPos hL) y)
  have hMatch' (L : ℝ) (hL : L ∈ I) :
      energySide (G L) = amplitudeSide (coordinates 0 (dilate L v)) := by
    have hX := (dilatedEnergy_X_active hL (hv 2)).1
    change energySide (L⁻¹ • coordinates 2 (dilatedEnergy L (toEnergy units v))) = _
    rw [← coordinates_smul _ hX]
    exact energySide_eq (dilate_valid (hPos hL) hgen.1) (x_smul _ hX)
      (EventuallyEq.of_eq (energy_dilate_of_amp (hPos hL) v))
  have hOrbit (L : ℝ) (hL : L ∈ I) : F L - F 1 = ∫ s in 1..L, G s := by
    have hsub : [[(1 : ℝ), L]] ⊆ I := uIcc_subset_Icc hOne hL
    have hGc' : ContinuousOn G [[(1 : ℝ), L]] := hGc.mono fun _ ht => hPos (hsub ht)
    have hd (s : ℝ) (hs : s ∈ [[(1 : ℝ), L]]) :
        HasDerivAt (fun t => amplitudeSide (U t)) (energySide (G s)) s := by
      rw [hMatch' s (hsub hs)]
      exact amplitudeSide.hasFDerivAt.comp_hasDerivAt s (native_orbit_hasDerivAt hf hgen (hPos (hsub hs)))
    apply energySide_injective
    rw [map_sub, hMatch L hL, hMatch 1 hOne, ← energySide.intervalIntegral_comp_comm hGc'.intervalIntegrable]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (energySide.continuous.comp_continuousOn hGc').intervalIntegrable).symm
  have hDer : HasDerivAt F (G 1) 1 := by
    have hN : I ∈ 𝓝 (1 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
    have hOnePos : (1 : ℝ) ∈ Ioi 0 := Set.mem_Ioi.mpr (by norm_num)
    have h := intervalIntegral.integral_hasDerivAt_right (IntervalIntegrable.refl (f := G) (a := 1))
      (hGc.stronglyMeasurableAtFilter isOpen_Ioi 1 hOnePos)
      (hGc.continuousAt (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)))
    refine (h.const_add (F 1)).congr_of_eventuallyEq ?_
    filter_upwards [hN] with L hL
    rw [← hOrbit L hL]
    abel
  have hD : G 1 = coordinates 2 (toEnergy units v) := by
    have he : dilatedEnergy 1 (toEnergy units v) = toEnergy units v := by
      funext k i
      simp [dilatedEnergy]
    simp [G, he]
  rw [hD] at hDer
  simpa only [Function.comp_def, F, one_smul] using
    hDer.scomp_of_eq 0 ((hasDerivAt_id' (0 : ℝ)).const_add 1) (add_zero 1).symm

end QG.Scalar.Integration
