import QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalWickShear
import QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceNormalNative
import QG.Scalar.Fields.Energy.Traces.SignedCorrectionFreeTrace

/-! The free Hessian trace of the installed quadratic Wick velocity. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH.FractionSymbol
open ScalarModel.BH (Schedule units)
open private wickShift wickShift_congr wickConfiguration wickRiesz from
  QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalWickShear
open private shift_imaginary_configuration from QG.Scalar.Fields.Energy.Traces.SignedCorrectionFreeTrace
open private riesz from QG.Scalar.Fields.Returns.Closing.RareReturnWickSplit
open private nativeWeight nativeWeight_bound nativeWeight_measurable from
  QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceNormalNative

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

private theorem wickConfiguration_norm (u : realFrameSpace) : ‖wickConfiguration u‖ = ‖u‖ := by
  change ‖ampLp (configuration u)‖ = ‖u‖
  have h := config_isometry.dist_eq u 0
  rwa [ampLp_congr (config_valid 0) zero_amplitude config_zero, ampLp_zero,
    dist_zero_right, dist_zero_right] at h

private theorem wickShift_white_false (B : WhiteBasis) (i : ℕ) :
    wickShift (normalTraceWhiteBasis B (i, false)) = 0 := by
  change shift (frameRep (normalTraceWhiteBasis B (i, false))) = 0
  rw [wickShift_congr (screen_valid _) (config_valid _) (normalTrace_white_rep B i), shift_config]

private theorem wickShift_white_true (B : WhiteBasis) (i : ℕ) :
    wickShift (normalTraceWhiteBasis B (i, true)) = (2 : ℝ) • B i := by
  have h : frameRep (normalTraceWhiteBasis B (i, true)) =ᵐ[volume]
      Complex.I • configuration (B i) := by
    rw [normalTrace_white_apply]
    apply (normalTrace_quarterTurn_rep _).trans
    filter_upwards [normalTrace_white_rep B i] with k hk
    simp only [Pi.smul_apply, hk]
  change shift (frameRep (normalTraceWhiteBasis B (i, true))) = _
  rw [wickShift_congr (screen_valid _) (amplitude_smul _ (config_valid _)) h,
    shift_imaginary_configuration]

/-- The physical Wick velocity has square-summable columns on both
quadratures in the full screened space. -/
theorem physicalWickShear_white_summable (P : WickForm) (B : WhiteBasis) (t : ℝ) :
    Summable (fun a : ℕ × Bool => ‖(t • physicalWickShear P) (normalTraceWhiteBasis B a)‖ ^ 2) := by
  let f (a : ℕ × Bool) := ‖(t • physicalWickShear P) (normalTraceWhiteBasis B a)‖ ^ 2
  have h₀ (i : ℕ) : f (i, false) = 0 := by
    simp [f, physicalWickShear, wickShift_white_false]
  have h₁ (i : ℕ) : f (i, true) = (16 * t^2) * ‖riesz (P.B (B i))‖ ^ 2 := by
    simp only [f, physicalWickShear, smul_apply, ContinuousLinearMap.comp_apply,
      wickShift_white_true, map_smul, norm_smul, wickConfiguration_norm]
    change (‖t‖ * (‖(-2 : ℝ)‖ * (‖(2 : ℝ)‖ * ‖riesz (P.B (B i))‖))) ^ 2 = _
    rw [Real.norm_eq_abs, mul_pow, sq_abs]
    norm_num
    ring
  apply (summable_prod_of_nonneg (f := f) fun a => by exact sq_nonneg _).mpr
  refine ⟨fun i => (hasSum_fintype (fun a : Bool => f (i, a))).summable, ?_⟩
  have h (i : ℕ) : (∑' a : Bool, f (i, a)) = (16 * t^2) * ‖riesz (P.B (B i))‖ ^ 2 := by
    rw [tsum_fintype, Fintype.sum_bool, h₀, h₁]
    simp
  change Summable (fun i : ℕ => ∑' a : Bool, f (i, a))
  simp_rw [h]
  exact (signedFree_unweightedColumns P B).1.mul_left _

/-- A fixed real scaling of the installed velocity preserves the
infinitesimal symplectic identity. -/
theorem physicalWickShear_scaled_symplectic (P : WickForm) (t : ℝ)
    (x y : screenSpace) :
    (pairAmp (frameRep ((t • physicalWickShear P) x)) (frameRep y)).im +
      (pairAmp (frameRep x) (frameRep ((t • physicalWickShear P) y))).im = 0 := by
  simp only [smul_apply]
  have h (a : screenSpace) : frameRep ((t • a : screenSpace) : RealFrameAmbient) =ᵐ[volume]
      (t : ℂ) • frameRep a := frameRep_smul _ _
  rw [realFrame_pair_congr (h (physicalWickShear P x)) EventuallyEq.rfl,
    realFrame_pair_congr EventuallyEq.rfl (h (physicalWickShear P y)), pair_smul_left, pair_smul_right]
  simpa only [Complex.conj_ofReal, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, mul_add, mul_zero] using congrArg (t * ·) (physicalWickShear_symplectic P x y)

variable {s : Schedule} {j : ℕ}

private theorem physicalWickShear_native_columns_summable (S : Stage s j) (P : WickForm)
    (B : WhiteBasis) (t : ℝ) :
    let U := t • physicalWickShear P
    let W := normalTraceNativeWeight S
    Summable (fun a : ℕ × Bool => ‖W (U (normalTraceWhiteBasis B a))‖ ^ 2) := by
  intro U W
  let M := Real.sqrt (units.hbar * s.band j)
  have h := (physicalWickShear_white_summable P B t).mul_left (M ^ 2)
  apply h.of_nonneg_of_le (fun a => sq_nonneg ‖W (U (normalTraceWhiteBasis B a))‖)
  intro a
  change ‖W (U (normalTraceWhiteBasis B a))‖ ^ 2 ≤ M ^ 2 * ‖U (normalTraceWhiteBasis B a)‖ ^ 2
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (normalTrace_native_weight_bound S _) 2

/-- The complete paired free Hessian trace on the actual stage; Wick
symmetry and its square-summable matrix discharge both trace premises. -/
theorem physicalWickShear_native_trace (S : Stage s j) (P : WickForm) (B : WhiteBasis) (t : ℝ) :
    let U := t • physicalWickShear P
    let W := normalTraceNativeWeight S
    HasSum (normalTracePairDiagonal U (nativeWeight_measurable S) (Real.sqrt_nonneg _)
      (nativeWeight_bound S) B) ((1 / 4 : ℝ) * ∑' a : ℕ × Bool, ‖W (U (normalTraceWhiteBasis B a))‖ ^ 2) := by
  intro U W
  apply normalTrace_hasSum U (physicalWickShear_scaled_symplectic P t)
  exact physicalWickShear_native_columns_summable S P B t

end QG.Scalar.Fields
