import QG.Scalar.Laboratory.Newton.Shear.NewtonStrongCentre
import QG.Scalar.Geometry.CalibrationNative.NativePositiveDilation
import QG.Scalar.Scattering.DatedPackets.FastShearScale
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShearOriginal
import QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
import QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude

/-! Dilation of the uncut quadratic shear in physical energy amplitudes. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Laboratory

open ScalarModel Boson Boson.WhiteSymbol Scattering Canonical.BH.RegularFlow
open QG.Scalar.Geometry (dilatedEnergy)
open QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Geometry.NativeCoefficientPlacedCover (dilatedEnergy_X_of_pos)
open private weighted_amp_of_bound weighted_amp_pair
  from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude
open private strongWeight strongWeight_pos shearShell
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShearKernel
open private trialEinsteinStrongSymbol from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShear
open private fastShear_coefficient_scale from QG.Scalar.Scattering.DatedPackets.FastShearScale
open private trialPlane_nonzero from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShearOriginal
open private weight_shiftAmp from QG.Boson.Removal.Spin

set_option autoImplicit false
set_option maxHeartbeats 1000000

private def dilationRatio (s : ℝ) (k : Space3) : ℝ :=
  strongWeight (s⁻¹ • k) / strongWeight k

private theorem dilationRatio_even (s : ℝ) (k : Space3) :
    dilationRatio s (-k) = dilationRatio s k := by
  simp only [dilationRatio, strongWeight, smul_neg, norm_neg]

private theorem dilationRatio_section (s : ℝ) (u : realFrameSpace) :
    RealSection (weightedAmp (frameRep u) (dilationRatio s)) := by
  have hm : Measurable (dilationRatio s) := by
    unfold dilationRatio strongWeight
    fun_prop
  have hb (k : Space3) : |dilationRatio s k| ≤ max 1 (s⁻¹ ^ 2) := by
    unfold dilationRatio
    rw [abs_of_nonneg (div_nonneg (strongWeight_pos _).le (strongWeight_pos _).le),
      div_le_iff₀ (strongWeight_pos _)]
    simp only [strongWeight, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hOne : 1 ≤ max 1 (s⁻¹ ^ 2) := le_max_left _ _
    have hMul := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) (s⁻¹ ^ 2)) (sq_nonneg ‖k‖)
    nlinarith only [hOne, hMul]
  refine ⟨weighted_amp_of_bound (frameRep_real u).1 hm
    (zero_le_one.trans (le_max_left _ _)) hb, ?_⟩
  filter_upwards [(frameRep_real u).2] with k hk
  funext i
  simp only [realMate, weightedAmp, Pi.smul_apply, Complex.real_smul, map_mul,
    Complex.conj_ofReal, dilationRatio_even]
  rw [show conj (frameRep u (-k) i) = frameRep u k i from congrFun hk i]

private def ratioFrame (s : ℝ) (u : realFrameSpace) : realFrameSpace :=
  realFrameOfAmp _ (dilationRatio_section s u)

private theorem ratioFrame_rep (s : ℝ) (u : realFrameSpace) :
    frameRep (ratioFrame s u) =ᵐ[volume] weightedAmp (frameRep u) (dilationRatio s) :=
  realFrameOfAmp_rep _ _

private theorem ratioFrame_inner (s : ℝ) (u v : realFrameSpace) :
    ⟪ratioFrame s u, v⟫_ℝ = ⟪u, ratioFrame s v⟫_ℝ := by
  rw [realFrame_inner_rep, realFrame_inner_rep,
    realFrame_pair_congr (ratioFrame_rep s u) EventuallyEq.rfl,
    realFrame_pair_congr EventuallyEq.rfl (ratioFrame_rep s v), weighted_amp_pair]

private def energyDilationFrame {s : ℝ} (hs : 0 < s) (u : realFrameSpace) : realFrameSpace :=
  Real.sqrt s • dilationFrame hs (ratioFrame s u)

private theorem dilation_power {s : ℝ} (hs : 0 < s) :
    s ^ (3 / 2 : ℝ) = s * Real.sqrt s := by
  calc
    _ = s ^ (1 + 1 / 2 : ℝ) := by norm_num
    _ = _ := by rw [Real.rpow_add hs, Real.rpow_one, Real.sqrt_eq_rpow]

private theorem energyDilationFrame_rep {s : ℝ} (hs : 0 < s) (u : realFrameSpace) :
    frameRep (energyDilationFrame hs u) =ᵐ[volume]
      dilatedEnergy s (weightedAmp (frameRep u) (dilationRatio s)) := by
  let w := ratioFrame s u
  let v := dilationFrame hs w
  filter_upwards [frameRep_smul (Real.sqrt s : ℂ) (v : RealFrameAmbient),
    dilationFrame_rep hs w,
    (Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hs.ne').ae
      (ratioFrame_rep s u)] with k hScale hDil hWeight
  funext i
  change frameRep ((Real.sqrt s : ℂ) • (v : RealFrameAmbient)) k i = _
  rw [congrFun hScale i]
  change (Real.sqrt s : ℂ) * frameRep (dilationFrame hs w) k i = _
  rw [congrFun hDil i, dilate]
  change (Real.sqrt s : ℂ) * ((s ^ (3 / 2 : ℝ) : ℝ) *
    frameRep (ratioFrame s u) (s • k) i) = _
  rw [congrFun hWeight i, dilation_power hs, dilatedEnergy]
  push_cast
  have hSq : (Real.sqrt s : ℂ) ^ 2 = (s : ℂ) := by exact_mod_cast Real.sq_sqrt hs.le
  linear_combination (s : ℂ) * weightedAmp (frameRep u) (dilationRatio s) (s • k) i * hSq

private theorem dilation_symbol (c : Constants) {s : ℝ} (hs : 0 < s)
    (k : Shell 3) (hk : k ∈ shearShell) (a : Spins 3) :
    trialEinsteinStrongSymbol c k a * (dilationRatio s (s • k 0) : ℂ) *
        (dilationRatio s (s • k 1) : ℂ) =
      (s : ℂ) * trialEinsteinStrongSymbol c (s • k) a *
        (dilationRatio s (s • k 2) : ℂ) := by
  have hks : s • k ∈ shearShell := by
    refine ⟨?_, fun j => smul_ne_zero hs.ne' (hk.2 j)⟩
    change s • k 0 + s • k 1 + s • k 2 = 0
    rw [← smul_add, ← smul_add, hk.1, smul_zero]
  have hRatio (i : Fin 3) :
      dilationRatio s (s • k i) = strongWeight (k i) / strongWeight (s • k i) := by
    rw [dilationRatio, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  have hC := fastShear_coefficient_scale c hs k hk.2 a
  unfold trialEinsteinStrongSymbol trialStrongShearSymbol
  simp only [indicator_of_mem hk, indicator_of_mem hks, Pi.smul_apply,
    norm_smul, Real.norm_of_nonneg hs.le, hRatio]
  rw [← hC]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr (strongWeight_pos (k 0)).ne',
    Complex.ofReal_ne_zero.mpr (strongWeight_pos (k 1)).ne',
    Complex.ofReal_ne_zero.mpr (strongWeight_pos (s • k 0)).ne',
    Complex.ofReal_ne_zero.mpr (strongWeight_pos (s • k 1)).ne',
    Complex.ofReal_ne_zero.mpr (strongWeight_pos (s • k 2)).ne']

private theorem dilation_spin_integral (c : Constants) {s : ℝ} (hs : 0 < s)
    (u v w : realFrameSpace) (a : Spins 3) :
    (∫ p, spinTriple (a 0) (a 1) (a 2) (fun k => trialEinsteinStrongSymbol c k a)
      (frameRep (energyDilationFrame hs u)) (frameRep (energyDilationFrame hs v))
      (frameRep (dilationFrame hs w)) p) =
    (Real.sqrt s : ℝ) • ∫ p, spinTriple (a 0) (a 1) (a 2)
      (fun k => trialEinsteinStrongSymbol c k a)
      (frameRep u) (frameRep v) (frameRep (ratioFrame s w)) p := by
  let E := spinTriple (a 0) (a 1) (a 2) (fun k => trialEinsteinStrongSymbol c k a)
    (frameRep u) (frameRep v) (weightedAmp (frameRep w) (dilationRatio s))
  let μ : Measure (Space3 × Space3) := volume
  let _ : μ.IsAddHaarMeasure := by
    dsimp [μ]
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure _ _
  have hDim : Module.finrank ℝ (Space3 × Space3) = 6 := by
    norm_num [Module.finrank_prod, finrank_euclideanSpace_fin]
  calc
    _ = ∫ p : Space3 × Space3, (s ^ 6 : ℝ) • ((Real.sqrt s : ℝ) • E (s • p)) := by
      apply integral_congr_ae
      filter_upwards [trialPlane_nonzero,
        plane_leg_congr (energyDilationFrame_rep hs u) 0,
        plane_leg_congr (energyDilationFrame_rep hs v) 1,
        plane_leg_congr (dilationFrame_rep hs w) 2] with p hp hu hv hw
      let k := planeTriple p
      have hk : k ∈ shearShell :=
        ⟨by change p.1 + p.2 + (-p.1 - p.2) = 0; abel, hp⟩
      have hPlane : planeTriple (s • p) = s • k := by
        funext j
        fin_cases j <;> simp [planeTriple, k, smul_sub, smul_neg]
      change trialEinsteinStrongSymbol c k a *
        frameRep (energyDilationFrame hs u) (k 0) (a 0) *
        frameRep (energyDilationFrame hs v) (k 1) (a 1) *
        frameRep (dilationFrame hs w) (k 2) (a 2) =
        (s ^ 6 : ℝ) • (Real.sqrt s •
          (trialEinsteinStrongSymbol c (planeTriple (s • p)) a *
            frameRep u (planeTriple (s • p) 0) (a 0) *
            frameRep v (planeTriple (s • p) 1) (a 1) *
            weightedAmp (frameRep w) (dilationRatio s) (planeTriple (s • p) 2) (a 2)))
      rw [hPlane, congrFun hu (a 0), congrFun hv (a 1), congrFun hw (a 2)]
      simp only [dilatedEnergy, weightedAmp, dilate, Pi.smul_apply,
        Complex.real_smul, dilation_power hs]
      push_cast
      calc
        _ = ((s : ℂ) ^ 5 * (Real.sqrt s : ℂ)) *
            (trialEinsteinStrongSymbol c k a * (dilationRatio s (s • k 0) : ℂ) *
              (dilationRatio s (s • k 1) : ℂ)) *
            (frameRep u (s • k 0) (a 0) * frameRep v (s • k 1) (a 1) *
              frameRep w (s • k 2) (a 2)) := by ring
        _ = _ := by rw [dilation_symbol c hs k hk a]; ring
    _ = Real.sqrt s • ∫ p, E p := by
      change (∫ p, (s ^ 6 : ℝ) • (Real.sqrt s • E (s • p)) ∂μ) = _
      rw [integral_smul, integral_smul, Measure.integral_comp_smul_of_nonneg μ E s (hR := hs.le), hDim]
      rw [smul_comm (s ^ 6 : ℝ) (Real.sqrt s)]
      congr 1
      rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hs.ne'), one_smul]
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [plane_leg_congr (ratioFrame_rep s w) 2] with p hp
      change frameRep (ratioFrame s w) (-p.1 - p.2) =
        weightedAmp (frameRep w) (dilationRatio s) (-p.1 - p.2) at hp
      simp only [E, spinTriple, hp]

private theorem strong_riesz_dilation (c : Constants) {s : ℝ} (hs : 0 < s)
    (u v : realFrameSpace) :
    trialEinsteinStrongRiesz c (energyDilationFrame hs u) (energyDilationFrame hs v) =
      energyDilationFrame hs (trialEinsteinStrongRiesz c u v) := by
  apply ext_inner_right ℝ
  intro w
  obtain ⟨z, rfl⟩ := (dilationFrame hs).surjective w
  have hRight : ⟪energyDilationFrame hs (trialEinsteinStrongRiesz c u v),
      dilationFrame hs z⟫_ℝ =
      Real.sqrt s * ⟪trialEinsteinStrongRiesz c u v, ratioFrame s z⟫_ℝ := by
    calc
      _ = Real.sqrt s * ⟪dilationFrame hs (ratioFrame s (trialEinsteinStrongRiesz c u v)),
          dilationFrame hs z⟫_ℝ :=
        real_inner_smul_left (dilationFrame hs (ratioFrame s (trialEinsteinStrongRiesz c u v)))
          (dilationFrame hs z) (Real.sqrt s)
      _ = _ := congrArg (Real.sqrt s * ·)
        (((dilationFrame hs).inner_map_map (ratioFrame s (trialEinsteinStrongRiesz c u v)) z).trans
          (ratioFrame_inner s (trialEinsteinStrongRiesz c u v) z))
  rw [hRight, trialEinsteinStrongRiesz_inner, trialEinsteinStrongRiesz_inner]
  simp_rw [dilation_spin_integral c hs, ← Finset.smul_sum]
  simp only [Complex.real_smul, Complex.re_ofReal_mul]
  ring

private theorem dilated_shift (s : ℝ) (f : Amp) :
    shiftAmp (dilatedEnergy s f) = dilatedEnergy s (shiftAmp f) := by
  funext k i
  by_cases hi : i = sc <;>
    simp [shiftAmp, dilatedEnergy, rotateScalar, signAmp, undoScalar, realMate, hi, smul_neg] <;> ring

private theorem weight_dilation {s : ℝ} (hs : 0 < s) (y : Amp) :
    xWeight 2 (dilatedEnergy s y) =
      dilatedEnergy s (weightedAmp (xWeight 2 y) (dilationRatio s)) := by
  funext k i
  have h (k' : Space3) : bracket k' ^ 2 = strongWeight k' := Real.sq_sqrt (by positivity)
  simp only [xWeight, dilatedEnergy, weightedAmp, Pi.smul_apply, Complex.real_smul, h,
    dilationRatio, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr (strongWeight_pos (s • k)).ne']

private theorem strong_white_dilation {s : ℝ} (hs : 0 < s) {y : Amp} (hy : X 2 y) :
    trialStrongWhiteInput (coordinates 2 (dilatedEnergy s y)) =
      energyDilationFrame hs (trialStrongWhiteInput (coordinates 2 y)) := by
  rw [trialStrongWhiteInput_coordinates (dilatedEnergy_X_of_pos hs hy).1,
    trialStrongWhiteInput_coordinates hy]
  apply Subtype.ext
  apply frameRep_ext
  refine (shift_rep (dilatedEnergy_X_of_pos hs hy).1).trans ?_
  rw [weight_dilation hs, dilated_shift]
  have hShift : shiftAmp (weightedAmp (xWeight 2 y) (dilationRatio s)) =
      weightedAmp (shiftAmp (xWeight 2 y)) (dilationRatio s) :=
    (weight_shiftAmp (dilationRatio s) (dilationRatio_even s) (xWeight 2 y)).symm
  rw [hShift]
  have hWeighted : weightedAmp (shiftAmp (xWeight 2 y)) (dilationRatio s) =ᵐ[volume]
      weightedAmp (frameRep (shift (xWeight 2 y))) (dilationRatio s) := by
    filter_upwards [(shift_rep hy).symm] with k hk
    simp only [weightedAmp, hk]
  have hDilated := (Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hs.ne').ae hWeighted
  refine EventuallyEq.trans ?_ (energyDilationFrame_rep hs _).symm
  filter_upwards [hDilated] with k hk
  funext i
  simp only [dilatedEnergy, congrFun hk i]

private theorem configuration_dilation {s : ℝ} (hs : 0 < s) (w : realFrameSpace) :
    trialEnergyConfiguration (energyDilationFrame hs w) =ᵐ[volume]
      dilatedEnergy s (trialEnergyConfiguration w) := by
  filter_upwards [undo_congr (energyDilationFrame_rep hs w)] with k hk
  funext i
  have h (k' : Space3) : bracket k' ^ 2 = strongWeight k' := Real.sq_sqrt (by positivity)
  have hConfig := congrFun hk i
  change configuration (energyDilationFrame hs w) k i = _ at hConfig
  simp only [trialEnergyConfiguration, weightedAmp, dilatedEnergy, Pi.smul_apply,
    Complex.real_smul, h]
  rw [hConfig]
  by_cases hi : i = sc <;>
    simp only [undoScalar, configuration, dilatedEnergy, weightedAmp, Pi.smul_apply,
      Complex.real_smul, dilationRatio, smul_smul, inv_mul_cancel₀ hs.ne', one_smul,
      hi, ite_true, ite_false] <;>
    push_cast <;>
    field_simp [Complex.ofReal_ne_zero.mpr (strongWeight_pos k).ne']

/-- The forward uncut strong shear commutes with physical energy dilation. -/
theorem newton_shear_dilation (c : Constants) {s : ℝ} (hs : 0 < s)
    {y : Amp} (hy : X 2 y) :
    newtonStrongCentre c (dilatedEnergy s y) =ᵐ[volume]
      dilatedEnergy s (newtonStrongCentre c y) := by
  unfold newtonStrongCentre
  dsimp only
  rw [strong_white_dilation hs hy, strong_riesz_dilation c hs]
  filter_upwards [configuration_dilation hs
    (trialEinsteinStrongRiesz c (trialStrongWhiteInput (coordinates 2 y))
      (trialStrongWhiteInput (coordinates 2 y)))] with k hk
  funext i
  simp only [Pi.add_apply, congrFun hk i, dilatedEnergy, mul_add]

end QG.Scalar.Laboratory
