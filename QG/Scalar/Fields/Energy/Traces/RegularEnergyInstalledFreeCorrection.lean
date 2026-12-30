import QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalWickTrace
import QG.Scalar.Fields.Energy.Traces.SignedCorrectionFreeEnergyDerivative
import QG.Scalar.Fields.Energy.Traces.PhysicalTraceInstalledShear

/-! The native energy extension of the free part of the installed correction. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH.FractionSymbol
open ScalarModel.BH (Schedule units)
open private nativeWeight nativeWeight_bound nativeWeight_measurable from
  QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceNormalNative
open private rawForm from QG.Scalar.Fields.Energy.Traces.SignedCorrectionFreeEnergyColumns
open private signedWickShear_rep_congr signedWickShear_white_zero from
  QG.Scalar.Fields.Energy.Traces.PhysicalTraceInstalledShear
open private physicalWickShear_native_columns_summable from
  QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalWickTrace
open private weight_ae from QG.Scalar.Fields.Energy.Traces.SignedCorrectionFreeTrace

open private squareTraceDerivative squareTraceDerivative_apply squareTrace_hasFDerivAt
  squareTraceDerivative_norm from QG.Scalar.Fields.Energy.Traces.SignedCorrectionFreeEnergyDerivative
open scoped ENNReal

set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {s : Schedule} {j : ℕ} {c : Constants}

private theorem physicalWickShear_true_column (S : Stage s j) (A : Shear c) (B : WhiteBasis)
    {L : ℝ} (hL : 0 < L) (strength t : ℝ) (f : Amp) (i : ℕ) :
    let P := rawForm A hL strength f
    let u := (t • physicalWickShear P) (normalTraceWhiteBasis B (i, true))
    frameRep (normalTraceNativeWeight S u) =ᵐ[volume]
      signedFreeNativeColumn A B hL strength t (nativeWeight S) f i := by
  intro P u
  let w := normalTraceWhiteBasis B (i, true)
  have hw : frameRep w =ᵐ[volume] Complex.I • configuration (B i) := by
    rw [show w = normalTraceQuarterTurn (normalTraceWhiteBasis B (i, false)) from
      normalTrace_white_apply B i]
    exact (normalTrace_quarterTurn_rep _).trans ((normalTrace_white_rep B i).const_smul Complex.I)
  have hu := signedWickShear_rep_congr P t w (amplitude_smul _ (config_valid _)) hw
  exact (normalTrace_weight_rep (nativeWeight_measurable S) (Real.sqrt_nonneg _)
    (nativeWeight_bound S) u).trans (weight_ae (nativeWeight S) hu)

private theorem norm_frameRep (u : screenSpace) : normAmp (frameRep u) = ‖u‖ :=
  (ampLp_norm (screen_valid u)).symm.trans (congrArg norm (screen_rep u))

/-- The paired output trace of the tapered free Hessian equals the admissible
input-column sum in the same undilated native coordinates. -/
theorem physicalWickShear_native_trace_columns (S : Stage s j) (A : Shear c) (B : WhiteBasis)
    {L : ℝ} (hL : 0 < L) (strength t : ℝ) (f : Amp) :
    let P := rawForm A hL strength f
    let U := t • physicalWickShear P
    HasSum (normalTracePairDiagonal U (nativeWeight_measurable S) (Real.sqrt_nonneg _)
      (nativeWeight_bound S) B)
      (∑' i, (1 / 4 : ℝ) * normAmp
        (signedFreeNativeColumn A B hL strength t (nativeWeight S) f i)^2) := by
  intro P U
  let W := normalTraceNativeWeight S
  let g (a : ℕ × Bool) := ‖W (U (normalTraceWhiteBasis B a))‖ ^ 2
  have hTrace := physicalWickShear_native_trace S P B t
  have hg : Summable g := by
    exact physicalWickShear_native_columns_summable S P B t
  have hgFalse (i : ℕ) : g (i, false) = 0 := by
    change ‖W ((t • physicalWickShear P) (normalTraceWhiteBasis B (i, false)))‖ ^ 2 = 0
    rw [signedWickShear_white_zero, W.map_zero, norm_zero]
    norm_num
  have hgTrue (i : ℕ) : g (i, true) = normAmp
      (signedFreeNativeColumn A B hL strength t (nativeWeight S) f i)^2 := by
    change ‖W (U (normalTraceWhiteBasis B (i, true)))‖ ^ 2 = _
    rw [← norm_frameRep]
    exact congrArg (fun z : ℂ => (Real.sqrt z.re)^2) <|
      realFrame_pair_congr (physicalWickShear_true_column S A B hL strength t f i)
        (physicalWickShear_true_column S A B hL strength t f i)
  have hFibres := hg.hasSum.prod_fiberwise (fun i => hasSum_fintype (fun a : Bool => g (i, a)))
  have hFibre (i : ℕ) : (∑ a : Bool, g (i, a)) = normAmp
      (signedFreeNativeColumn A B hL strength t (nativeWeight S) f i)^2 := by
    rw [Fintype.sum_bool, hgFalse, hgTrue, add_zero]
  simp_rw [hFibre] at hFibres
  have hEq := (hFibres.mul_left (1/4 : ℝ)).tsum_eq
  exact hEq.symm ▸ hTrace


/-- The paired free Hessian contraction has a smooth extension on native energy
coordinates. The value, gradient and second derivative retain the uniform
price of the physical weighted Wick columns. -/
theorem physicalWickShear_native_energyExtension (c : Constants) :
    ∃ C > (0 : ℝ), ∀ (S : Stage s j) (A : Shear c) (B : WhiteBasis)
      {b L : ℝ} (_hb : 1 ≤ b) (hL : 1 ≤ L) (_hBand : s.band j ≤ b^2) (strength t : ℝ),
      let hL₀ := zero_lt_one.trans_le hL
      let price := signedFreeNativeTracePrice C b L strength t
      ∃ F : SignedFreeNativeEnergy b → ℝ, ContDiff ℝ 2 F ∧
        (∀ z, ‖F z‖ ≤ price * ‖z‖^2 ∧
          ‖fderiv ℝ F z‖ ≤ 2 * price * ‖z‖ ∧
          ‖iteratedFDeriv ℝ 2 F z‖ ≤ 2 * price) ∧
        ∀ x : SignedFreeNativeBand b,
          let P := rawForm A hL₀ strength (frameRep x)
          let U := t • physicalWickShear P
          HasSum (normalTracePairDiagonal U (nativeWeight_measurable S) (Real.sqrt_nonneg _)
            (nativeWeight_bound S) B) (F ((signedFreeNativeEnergyRead b).rangeRestrict x)) := by
  obtain ⟨C, hC, hMap⟩ := signedFreeNativeColumnMap_exists c
  refine ⟨C, hC, fun S A B b L hb hL hBand strength t => ?_⟩
  let hL₀ := zero_lt_one.trans_le hL
  let price := signedFreeNativeTracePrice C b L strength t
  have hPrice : 0 ≤ price := by unfold price signedFreeNativeTracePrice; positivity
  have hw : ∀ k, |nativeWeight S k| ≤ b := fun k =>
    (nativeWeight_bound S k).trans (Real.sqrt_le_iff.mpr ⟨zero_le_one.trans hb, by
      change 1 * s.band j ≤ b^2
      simpa using hBand⟩)
  obtain ⟨T, hT, hApp⟩ := hMap A B hb hL strength t (nativeWeight_measurable S) hw
  let F (z : SignedFreeNativeEnergy b) := (1/4 : ℝ) * ‖T z‖^2
  let D := (1/2 : ℝ) • (innerSL ℝ).bilinearComp T T
  have hD (z : SignedFreeNativeEnergy b) : fderiv ℝ F z = D z := by
    rw [(squareTrace_hasFDerivAt T z).fderiv]
    ext u
    simp only [squareTraceDerivative_apply, D, smul_apply, smul_eq_mul,
      bilinearComp_apply, innerSL_apply_apply]
  have hH (z : SignedFreeNativeEnergy b) : fderiv ℝ (fderiv ℝ F) z = D := by
    rw [funext hD, D.fderiv]
  have hQ : ContDiff ℝ 2 (fun z : SignedFreeNativeEnergy b => ‖T z‖^2) :=
    T.contDiff.norm_sq ℝ
  refine ⟨F, hQ.const_smul (1/4 : ℝ), ?_, ?_⟩
  · intro z
    constructor
    · rw [Real.norm_of_nonneg (by unfold F; positivity)]
      have hz := pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm z) 2
      rw [mul_pow] at hz
      calc
        _ ≤ (1/4 : ℝ) * (‖T‖ ^ 2 * ‖z‖^2) := mul_le_mul_of_nonneg_left hz (by norm_num)
        _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hT (sq_nonneg ‖z‖)]
    · constructor
      · rw [(squareTrace_hasFDerivAt T z).fderiv]
        exact (squareTraceDerivative_norm T z).trans (by
          linarith only [mul_le_mul_of_nonneg_right hT (norm_nonneg z)])
      · apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
        intro m
        rw [iteratedFDeriv_two_apply, hH, Fin.prod_univ_two]
        simp only [D, smul_apply, smul_eq_mul, bilinearComp_apply, innerSL_apply_apply,
          norm_mul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1/2 : ℝ))]
        calc
          _ ≤ (1/2 : ℝ) * (‖T (m 0)‖ * ‖T (m 1)‖) :=
            mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by norm_num)
          _ ≤ (1/2 : ℝ) * ((‖T‖ * ‖m 0‖) * (‖T‖ * ‖m 1‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (T.le_opNorm _) (T.le_opNorm _) (norm_nonneg _) (by positivity))
              (by norm_num)
          _ = (‖T‖ ^ 2 / 2) * (‖m 0‖ * ‖m 1‖) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hT]) (by positivity)
  · intro x P U
    let z := (signedFreeNativeEnergyRead b).rangeRestrict x
    have hSum : (∑' i, (1 / 4 : ℝ) * normAmp
        (signedFreeNativeColumn A B hL₀ strength t (nativeWeight S) (frameRep x) i)^2) = F z := by
      have hNorm : ‖T z‖^2 = ∑' i, ‖T z i‖^2 := by
        simpa using lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (T z)
      change _ = (1/4 : ℝ) * ‖T z‖^2
      rw [hNorm, ← tsum_mul_left]
      apply tsum_congr
      intro i
      rw [hApp x i, ampLp_norm (signedFreeNativeColumn_valid A B hL₀ strength t
        (nativeWeight_measurable S) (zero_le_one.trans hb) hw (frameRep x) i)]
    exact hSum ▸ physicalWickShear_native_trace_columns S A B hL₀ strength t (frameRep x)

end QG.Scalar.Fields
