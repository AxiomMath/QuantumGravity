import QG.Scalar.Fields.Energy.Traces.SignedCorrectionFreeEnergyColumns
import QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalWickShear

/-! The signed centered Wick shear on the original native energy coordinates. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel Boson
open private band_valid rawForm rawForm_pair scaledDilation_add scaledDilation_smul
  factor_column_bound from QG.Scalar.Fields.Energy.Traces.SignedCorrectionFreeEnergyColumns
open private dilate_congr_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private wickConfiguration wickRiesz wickShift from QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalWickShear
open private hasSum_coordinate_sq from QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceNormal

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

local instance : NormedAddCommGroup (screenSpace →L[ℝ] screenSpace) := inferInstance
local instance : NormedSpace ℝ (screenSpace →L[ℝ] screenSpace) := inferInstance

private theorem nativeShear_shift_congr {L : ℝ} (hL : 0 < L) (strength : ℝ)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) (h : f =ᵐ[volume] g) :
    shift (dilate L ((strength : ℂ) • f)) = shift (dilate L ((strength : ℂ) • g)) :=
  shift_congr (dilate_valid hL (amplitude_smul _ hf))
    (dilate_valid hL (amplitude_smul _ hg))
    (dilate_congr_amp hL (h.const_smul (strength : ℂ)))

/-- The exact deterministic centered form with the coherent strength inside
the native shift and the original dilation-frame pullback. -/
def signedFreeNativeWickForm {c : Constants} (A : Shear c) {L : ℝ} (hL : 0 < L)
    (strength : ℝ) (f : Amp) : WickForm :=
  ((A.form (shift (dilate L ((strength : ℂ) • f)))).quadraticPart).pullback (dilationFrame hL)

private def nativeShear {c : Constants} (A : Shear c) {b L : ℝ} (hL : 0 < L)
    (strength t : ℝ) : SignedFreeNativeBand b →ₗ[ℝ] screenSpace →L[ℝ] screenSpace where
  toFun x := t • physicalWickShear (signedFreeNativeWickForm A hL strength (frameRep x))
  map_add' x y := by
    have hv := dilate_valid hL (amplitude_smul (strength : ℂ) (band_valid x))
    have hw := dilate_valid hL (amplitude_smul (strength : ℂ) (band_valid y))
    have he := nativeShear_shift_congr hL strength (band_valid (x + y))
      (amplitude_add (band_valid x) (band_valid y)) (frameRep_add (x : RealFrameAmbient) y)
    change shift (dilate L ((strength : ℂ) • frameRep ((x : RealFrameAmbient) + y))) = _ at he
    have hB (u : realFrameSpace) :
        (rawForm A hL strength (frameRep (x + y))).B u =
          (rawForm A hL strength (frameRep x)).B u + (rawForm A hL strength (frameRep y)).B u := by
      apply ContinuousLinearMap.ext
      intro v
      simp only [add_apply, rawForm_pair]
      rw [he, scaledDilation_add, shift_add hv hw]
      simp only [map_add, add_apply]
      ring
    apply ContinuousLinearMap.ext
    intro w
    change (t • physicalWickShear (rawForm A hL strength (frameRep (x + y)))) w =
      (t • physicalWickShear (rawForm A hL strength (frameRep x)) +
        t • physicalWickShear (rawForm A hL strength (frameRep y))) w
    simp only [physicalWickShear, smul_apply, comp_apply, hB, add_apply, map_add, smul_add]
  map_smul' r x := by
    have hv := dilate_valid hL (amplitude_smul (strength : ℂ) (band_valid x))
    have he := nativeShear_shift_congr hL strength (band_valid (r • x))
      (amplitude_smul (r : ℂ) (band_valid x)) (frameRep_smul (r : ℂ) (x : RealFrameAmbient))
    change shift (dilate L ((strength : ℂ) • frameRep (r • (x : RealFrameAmbient)))) = _ at he
    have hB (u : realFrameSpace) : (rawForm A hL strength (frameRep (r • x))).B u =
        r • (rawForm A hL strength (frameRep x)).B u := by
      apply ContinuousLinearMap.ext
      intro v
      simp only [smul_apply, rawForm_pair]
      rw [he, scaledDilation_smul, shift_smul r hv]
      simp only [map_smul, smul_apply, smul_eq_mul]
      ring
    apply ContinuousLinearMap.ext
    intro w
    change (t • physicalWickShear (rawForm A hL strength (frameRep (r • x)))) w =
      (r • (t • physicalWickShear (rawForm A hL strength (frameRep x)))) w
    simp only [physicalWickShear, smul_apply, comp_apply, hB, map_smul]
    rw [smul_comm (-2 : ℝ) r, smul_comm t r]

private theorem signedWickShear_rep (P : WickForm) (t : ℝ) (w : screenSpace) :
    frameRep ((t • physicalWickShear P) w) =ᵐ[volume]
      (t : ℂ) • P.quadraticVelocity (frameRep w) := by
  exact (frameRep_smul (t : ℂ) (physicalWickShear P w : RealFrameAmbient)).trans
    ((physicalWickShear_rep P w).const_smul (t : ℂ))

private theorem signedWickShear_rep_congr (P : WickForm) (t : ℝ) (w : screenSpace)
    {g : Amp} (hg : Amplitude g) (h : frameRep w =ᵐ[volume] g) :
    frameRep ((t • physicalWickShear P) w) =ᵐ[volume]
      (t : ℂ) • P.quadraticVelocity g := by
  have hs := shift_congr (screen_valid w) hg h
  simpa only [WickForm.quadraticVelocity, hs] using signedWickShear_rep P t w

private theorem signedWickShear_white_zero (P : WickForm) (t : ℝ) (B : WhiteBasis) (i : ℕ) :
    (t • physicalWickShear P) (normalTraceWhiteBasis B (i, false)) = 0 := by
  apply Subtype.ext
  apply frameRep_ext
  refine (signedWickShear_rep_congr P t _ (config_valid (B i)) (normalTrace_white_rep B i)).trans ?_
  refine EventuallyEq.trans ?_ realFrame_rep_zero.symm
  simpa only [smul_zero] using (signedFree_configuration_killed P (B i)).const_smul (t : ℂ)

private theorem signedWickShear_white_column {c : Constants} (A : Shear c) (B : WhiteBasis)
    {L : ℝ} (hL : 0 < L) (strength t : ℝ) (f : Amp) (i : ℕ) :
    ((t • physicalWickShear (signedFreeNativeWickForm A hL strength f))
      (normalTraceWhiteBasis B (i, true)) : RealFrameAmbient) =
      ampLp (signedFreeNativeColumn A B hL strength t (fun _ => 1) f i) := by
  have h :
      frameRep (normalTraceWhiteBasis B (i, true)) =ᵐ[volume] Complex.I • configuration (B i) := by
    rw [normalTrace_white_apply]
    exact (normalTrace_quarterTurn_rep _).trans ((normalTrace_white_rep B i).const_smul Complex.I)
  have hv : signedFreeNativeColumn A B hL strength t (fun _ => 1) f i =
      (t : ℂ) • (signedFreeNativeWickForm A hL strength f).quadraticVelocity
        (Complex.I • configuration (B i)) := by
    funext k
    simp [signedFreeNativeColumn, weightAmp, signedFreeNativeWickForm, rawForm]
  rw [hv]
  apply frameRep_ext
  exact (signedWickShear_rep_congr _ _ _ (amplitude_smul _ (config_valid (B i))) h).trans
    (frameRep_ampLp (amplitude_smul _ (WickForm.quadraticVelocity_valid _ _))).symm

private theorem nativeShear_norm_le (B : WhiteBasis) (U : screenSpace →L[ℝ] screenSpace)
    (v : SignedFreeColumnSpace)
    (hzero : ∀ i, U (normalTraceWhiteBasis B (i, false)) = 0)
    (hcol : ∀ i, (U (normalTraceWhiteBasis B (i, true)) : RealFrameAmbient) = v i) :
    ‖U‖ ≤ ‖v‖ := by
  rw [← adjoint.norm_map U]
  apply opNorm_le_bound _ (norm_nonneg _)
  intro y
  let e := normalTraceWhiteBasis B
  have hs : HasSum (fun a => ⟪y, U (e a)⟫_ℝ ^ 2) (‖U.adjoint y‖ ^ 2) := by
    have h (a : ℕ × Bool) : ⟪e a, U.adjoint y⟫_ℝ = ⟪y, U (e a)⟫_ℝ :=
      (real_inner_comm _ _).trans (adjoint_inner_left U (e a) y)
    simpa only [h] using hasSum_coordinate_sq e (U.adjoint y)
  have hpair : HasSum (fun i => ⟪y, U (e (i, true))⟫_ℝ ^ 2) (‖U.adjoint y‖ ^ 2) := by
    apply hs.prod_fiberwise
    intro i
    have hz : U (e (i, false)) = 0 := hzero i
    convert hasSum_fintype (fun a : Bool => ⟪y, U (e (i, a))⟫_ℝ ^ 2) using 1
    rw [Fintype.sum_bool, hz, inner_zero_right]
    norm_num
  have hsum : Summable (fun i => ‖v i‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp v)
  have hnorm : (∑' i, ‖v i‖ ^ 2) = ‖v‖ ^ 2 := by
    simpa using (lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) v).symm
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← hpair.tsum_eq, mul_pow, ← hnorm, ← tsum_mul_right]
  refine hpair.summable.tsum_le_tsum (fun i => ?_) (hsum.mul_right _)
  have hcolNorm : ‖U (e (i, true))‖ = ‖v i‖ := congrArg norm (hcol i)
  calc
    _ = |⟪y, U (e (i, true))⟫_ℝ| ^ 2 := (sq_abs _).symm
    _ ≤ (‖y‖ * ‖U (e (i, true))‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm y _) 2
    _ = _ := by rw [hcolNorm, mul_pow, mul_comm]

/-- Construct the actual bounded real-linear shear family on the native energy
range, uniformly in the shear and white basis, with exact Wick and Fourier readback. -/
theorem signedFreeNativeShear_exists (c : Constants) :
    ∃ C > (0 : ℝ), ∀ (A : Shear c) (_B : WhiteBasis) {b L : ℝ}
      (_hb : 1 ≤ b) (hL : 1 ≤ L) (strength t : ℝ),
      ∃ U : SignedFreeNativeEnergy b →L[ℝ] screenSpace →L[ℝ] screenSpace,
        ‖U‖ ≤ 2 * Real.sqrt (signedFreeNativeTracePrice C b L strength t) ∧
        ∀ x : SignedFreeNativeBand b,
          U ((signedFreeNativeEnergyRead b).rangeRestrict x) =
            t • physicalWickShear (signedFreeNativeWickForm A (zero_lt_one.trans_le hL) strength
              (frameRep x)) ∧
          ∀ w : screenSpace,
            frameRep (U ((signedFreeNativeEnergyRead b).rangeRestrict x) w) =ᵐ[volume]
              (t : ℂ) • (signedFreeNativeWickForm A (zero_lt_one.trans_le hL) strength
                (frameRep x)).quadraticVelocity (frameRep w) := by
  obtain ⟨C, hC, hT⟩ := signedFreeNativeColumnMap_exists c
  refine ⟨C, hC, fun A B b L hb hL strength t => ?_⟩
  obtain ⟨T, hTnorm, hTapp⟩ := hT A B hb hL strength t
    (w := fun _ => 1) measurable_const (fun _ => by simpa using hb)
  let hL₀ : 0 < L := zero_lt_one.trans_le hL
  let F := nativeShear A (b := b) hL₀ strength t
  let E := signedFreeNativeEnergyRead b
  let P := signedFreeNativeTracePrice C b L strength t
  have hP : 0 ≤ P := by unfold P signedFreeNativeTracePrice; positivity
  have hBoundT : ‖T‖ ≤ 2 * Real.sqrt P := by
    apply (sq_le_sq₀ (norm_nonneg T) (show 0 ≤ 2 * Real.sqrt P by positivity)).mp
    rw [mul_pow, Real.sq_sqrt hP]
    simpa only [show (2 : ℝ)^2 = 4 by norm_num] using hTnorm
  have hBound (x : SignedFreeNativeBand b) : ‖F x‖ ≤ (2 * Real.sqrt P) * ‖E x‖ := by
    refine (nativeShear_norm_le B (F x) (T (E.rangeRestrict x)) ?_ ?_).trans ?_
    · exact signedWickShear_white_zero _ t B
    · intro i
      exact (signedWickShear_white_column A B hL₀ strength t (frameRep x) i).trans (hTapp x i).symm
    · exact (T.le_opNorm (E.rangeRestrict x)).trans
        (mul_le_mul_of_nonneg_right hBoundT (norm_nonneg _))
  obtain ⟨U, hU, hApp⟩ := factor_column_bound E F (K := 2 * Real.sqrt P) (by positivity) hBound
  refine ⟨U, hU, fun x => ⟨hApp x, fun w => ?_⟩⟩
  rw [hApp x]
  exact signedWickShear_rep _ t w

end QG.Scalar.Fields
