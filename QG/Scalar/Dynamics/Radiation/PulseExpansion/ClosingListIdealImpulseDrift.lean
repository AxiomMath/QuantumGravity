import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealImpulseDriftAlgebra
import QG.Scalar.Dynamics.Radiation.SoftModes.PulseRegion
import QG.Scalar.Fields.Returns.Closing.RareReturnWickLinearBand
import QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost
import QG.Scalar.Fields.Returns.Gap.RareReturnScheduledClosingBoundary

/-! Annular bounds for the full translated shear drift. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields
open private idealImpulseDrift_linear idealImpulseDrift_sub from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealImpulseDriftAlgebra
open private riesz riesz_smul from QG.Scalar.Fields.Returns.Closing.RareReturnWickSplit
open private shift_support from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost
open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights
open private drift_support norm_drift_le from QG.Scalar.Fields.Returns.Closing.RareReturnWickDrift
open private configuration_support normAmp_configuration from QG.Scalar.Fields.Returns.Closing.RareReturnWickLinearBand
open private radialSubpower_const radialSubpower_mul radialSubpower_rpow
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants}

private theorem idealImpulseDrift_six_riesz_norm {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (F : E →L[ℝ] ℝ) :
    ‖riesz ((6 : ℝ) • F)‖ = 6 * ‖F‖ := by
  rw [riesz_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
  exact congrArg (6 * ·) ((InnerProductSpace.toDual ℝ E).symm.norm_map F)

private theorem idealImpulseDrift_enlarged_region {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) :
    ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧
      {k : Space3 | δ/(2*L*rareReturn_annularLog δ L) ≤ ‖k‖ ∧
        ‖k‖ ≤ 2*(1+M)*rareReturn_annularLog δ L/L} ⊆ pulseRegion L 2 := by
  let a := 3+2/δ
  let b := 2+Real.log a
  have ha : 1 ≤ a := by dsimp only [a]; linarith [div_nonneg (by norm_num : 0 ≤ (2 : ℝ)) hδ.le]
  have hb : 1 ≤ b := by dsimp only [b]; linarith [Real.log_nonneg ha]
  have hWTop : Tendsto pulseWidth atTop atTop :=
    tendsto_atTop_add_const_left atTop 1000 (Real.tendsto_log_atTop.const_mul_atTop (by norm_num))
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    hWTop (eventually_ge_atTop (max (2*b/δ) (2*(1+M)*b)))] with L hL hW
  refine ⟨hL, ?_⟩
  let H := rareReturn_annularLog δ L
  let W := pulseWidth L
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hH₀ : 0 < H := zero_lt_one.trans_le (le_max_left _ _)
  have hW₁ : 1 ≤ W := pulseWidth_one hL
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL
  have hlog₀ : 0 ≤ Real.log (2 + (1+2/δ)*L) :=
    Real.log_nonneg (by nlinarith [mul_nonneg (div_nonneg (by norm_num : 0 ≤ (2 : ℝ)) hδ.le) hL₀.le])
  have hlog₁ : Real.log (2 + (1+2/δ)*L) ≤ Real.log a + Real.log L := by
    rw [← Real.log_mul (zero_lt_one.trans_le ha).ne' hL₀.ne']
    apply Real.log_le_log (by positivity)
    dsimp only [a]
    linarith
  have hSqrt (x : ℝ) (hx : 0 ≤ x) : Real.sqrt x ≤ 1+x :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith [sq_nonneg x]⟩
  have hHB : H ≤ b*W := by
    apply max_le
    · exact (by norm_num : (1 : ℝ) ≤ 1*1).trans (mul_le_mul hb hW₁ zero_le_one (zero_le_one.trans hb))
    · calc
        _ ≤ 1 + Real.log (2 + (1+2/δ)*L) := hSqrt _ hlog₀
        _ ≤ b + Real.log L := by dsimp only [b]; linarith
        _ ≤ b*W := by
          have hBW : 1+Real.log L ≤ W := by dsimp only [W, pulseWidth]; linarith
          calc
            _ ≤ b*(1+Real.log L) := by nlinarith [mul_nonneg (sub_nonneg.mpr hb) hlog]
            _ ≤ _ := mul_le_mul_of_nonneg_left hBW (zero_le_one.trans hb)
  have hLower : 2*H ≤ δ*W^2 := by
    have hWB : 2*b ≤ δ*W := by
      have h : 2*b/δ ≤ W := (le_max_left _ _).trans hW
      exact ((div_le_iff₀ hδ).mp h).trans_eq (mul_comm _ _)
    calc
      _ ≤ 2*(b*W) := mul_le_mul_of_nonneg_left hHB (by norm_num)
      _ = (2*b)*W := by ring
      _ ≤ (δ*W)*W := mul_le_mul_of_nonneg_right hWB (zero_le_one.trans hW₁)
      _ = _ := by ring
  have hUpper : 2*(1+M)*H ≤ W^2 := by
    have hWB : 2*(1+M)*b ≤ W := (le_max_right _ _).trans hW
    calc
      _ ≤ 2*(1+M)*(b*W) := mul_le_mul_of_nonneg_left hHB (by positivity)
      _ = (2*(1+M)*b)*W := by ring
      _ ≤ W*W := mul_le_mul_of_nonneg_right hWB (zero_le_one.trans hW₁)
      _ = _ := (pow_two W).symm
  intro k hk
  change ‖k‖ ∈ Icc (1/(L*W^2)) (W^2/L)
  refine ⟨le_trans ?_ hk.1, hk.2.trans (div_le_div_of_nonneg_right hUpper hL₀.le)⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = L*(2*H) := by ring
    _ ≤ L*(δ*W^2) := mul_le_mul_of_nonneg_left hLower hL₀.le
    _ = _ := by ring

/-- With the incident label in the fixed (1/L) annulus, the full translated
drift lies a.e. in `pulseRegion L 2`. Its norm and its Lipschitz constant
in the translating label have the same subpower inverse-dilation price. -/
theorem idealImpulseDrift_annular (A : Shear c) (B : WhiteBasis)
    {δ M : ℝ} (hδ : 0 < δ) (hM : δ ≤ M) :
    ∃ G : ℝ → ℝ, subpower atTop id G 0 ∧
      ∀ᶠ L : ℝ in atTop, ∀ {e X : Amp}, Amplitude e → Amplitude X →
        (∀ᵐ k ∂volume, ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L) → e k = 0) →
        normAmp (idealImpulseDrift A e X) ≤ |G L|/L*normAmp e*(normAmp e + normAmp X) ∧
        (∀ᵐ k ∂volume, k ∉ pulseRegion L 2 → idealImpulseDrift A e X k = 0) ∧
        ∀ {Y : Amp}, Amplitude Y →
          normAmp (idealImpulseDrift A e X - idealImpulseDrift A e Y) ≤
            |G L|/L*normAmp e*normAmp (X-Y) := by
  have hM₀ : 0 ≤ M := hδ.le.trans hM
  obtain ⟨C, hC, hContraction⟩ := rareReturn_annular_linear_contraction A hδ hM₀
  let τ : ℝ := -1/c.hbar
  let H := rareReturn_annularLog δ
  let G (L : ℝ) : ℝ := (24*C*|τ|)*(H L)^4
  have hH (L : ℝ) : 0 < H L := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨G, ?_, ?_⟩
  · apply radialSubpower_mul (radialSubpower_const (24*C*|τ|))
    simp only [← Real.rpow_natCast]
    exact radialSubpower_rpow (by norm_num) (rareReturn_scheduledClosing_annularLog_subpower hδ)
      (Eventually.of_forall fun L => (hH L).le)
  filter_upwards [idealImpulseDrift_enlarged_region hδ hM₀] with L hL e X he hX heBand
  obtain ⟨hL₁,hRegion⟩ := hL
  have hL₀ : 0 < L := zero_lt_one.trans_le hL₁
  let d := shift e
  let u := shift X
  let J := C*(H L)^4/L
  let P (v : realFrameSpace) := (A.form d).translated v
  have hdBand : ∀ᵐ k ∂volume, ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L) → frameRep d k = 0 := by
    let E : Set Space3 := {k | δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L}
    let e' := E.indicator e
    have hE : MeasurableSet E := measurableSet_Icc.preimage measurable_norm
    have he' : Amplitude e' := amplitude_indicator he hE
    have hRep : e' =ᵐ[volume] e := by
      filter_upwards [heBand] with k hk
      by_cases h : k ∈ E
      · exact indicator_of_mem h e
      · exact (indicator_of_notMem h e).trans (hk h).symm
    change ∀ᵐ k ∂volume, k ∉ E → frameRep (shift e) k = 0
    rw [← shift_congr he' he hRep]
    exact shift_support he' (fun k hk => indicator_of_notMem (show k ∉ E from hk) e)
  obtain ⟨hCost, hZero⟩ := hContraction hL₀ d B hdBand
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hG : |G L|/L = 24*|τ| * J := by
    rw [abs_of_nonneg (by dsimp only [G]; positivity)]
    dsimp only [G, J]
    ring
  have hOp (v : realFrameSpace) : ‖A.A d v‖ ≤ J*‖d‖*‖v‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    exact hCost v
  have hd : ‖d‖ ≤ 2*normAmp e := shift_bound he
  have hu : ‖u‖ ≤ 2*normAmp X := shift_bound hX
  have hdJ : 0 ≤ J*(2*normAmp e) :=
    mul_nonneg hJ (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  have hShiftBound (v : realFrameSpace) (D : ℝ) (hv : ‖v‖ ≤ 2*D) :
      J*‖d‖*‖v‖ ≤ J*(2*normAmp e)*(2*D) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hd hJ) hv (norm_nonneg _) hdJ
  have hOp₁ : ‖(P u).L‖ ≤ 24*J*normAmp e*(normAmp e + normAmp X) := by
    dsimp only [P]
    rw [idealImpulseDrift_linear]
    calc
      _ ≤ ‖(3 : ℝ) • A.A d d‖ + ‖(6 : ℝ) • A.A d u‖ := norm_add_le _ _
      _ = 3*‖A.A d d‖ + 6*‖A.A d u‖ := by simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
      _ ≤ 3*(J*‖d‖*‖d‖) + 6*(J*‖d‖*‖u‖) := by gcongr <;> apply hOp
      _ ≤ 3*(J*(2*normAmp e)*(2*normAmp e)) + 6*(J*(2*normAmp e)*(2*normAmp X)) :=
        add_le_add (mul_le_mul_of_nonneg_left (hShiftBound d _ hd) (by norm_num))
          (mul_le_mul_of_nonneg_left (hShiftBound u _ hu) (by norm_num))
      _ ≤ _ := by
        have hNonneg : 0 ≤ J * normAmp e ^ 2 := mul_nonneg hJ (sq_nonneg _)
        nlinarith
  refine ⟨?_, ?_, ?_⟩
  · change normAmp (configuration ((P u).drift τ)) ≤ _
    rw [normAmp_configuration, hG]
    exact (norm_drift_le (P u) τ).trans ((mul_le_mul_of_nonneg_left hOp₁ (abs_nonneg _)).trans_eq (by ring))
  · have hSupp := configuration_support (drift_support (P u) τ (fun v hv => by
      have h₁ := hZero d v hv
      have h₂ := hZero u v hv
      change ((A.form d).translated u).L v = 0
      rw [idealImpulseDrift_linear]
      simp only [add_apply, smul_apply, smul_eq_mul, h₁, h₂, mul_zero, add_zero]))
    filter_upwards [hSupp] with k hk hOut
    exact hk (fun h => hOut (hRegion h))
  · intro Y hY
    let v := shift Y
    have hv : ‖u-v‖ ≤ 2*normAmp (X-Y) := by
      change ‖shift X - shift Y‖ ≤ _
      rw [← shift_sub hX hY]
      exact shift_bound (amplitude_sub hX hY)
    have hConfig (x y : realFrameSpace) :
        normAmp (configuration x - configuration y) = ‖x-y‖ := by
      rw [← ampLp_norm (amplitude_sub (config_valid x) (config_valid y)),
        ampLp_sub (config_valid x) (config_valid y), ← dist_eq_norm, config_isometry.dist_eq, dist_eq_norm]
    change normAmp (configuration ((P u).drift τ) - configuration ((P v).drift τ)) ≤ _
    rw [hConfig, idealImpulseDrift_sub, hG, norm_smul, Real.norm_eq_abs, abs_neg]
    calc
      _ = |τ| * (6*‖A.A d (u-v)‖) :=
        congrArg (|τ| * ·) (idealImpulseDrift_six_riesz_norm (E := realFrameSpace) (A.A d (u-v)))
      _ ≤ |τ| * (6*(J*‖d‖*‖u-v‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hOp (u-v)) (by norm_num))
          (abs_nonneg τ)
      _ ≤ |τ| * (6*(J*(2*normAmp e)*(2*normAmp (X-Y)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hShiftBound (u-v) _ hv) (by norm_num)) (abs_nonneg τ)
      _ = _ := by ring

end QG.Scalar.Dynamics.Radiation
