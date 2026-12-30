import QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeCorrection
import QG.Scalar.Fields.Energy.Traces.PhysicalTraceRegisteredDualSeed
import QG.Scalar.Fields.Energy.Traces.PhysicalTraceRegisteredJetPrice
import QG.Scalar.Integration.Operations.InstalledDyadicClockSchedule
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Value and first differential prices for the literal signed native correction. -/

noncomputable section

open Filter Set ContinuousLinearMap
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Geometry

open QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry QG.Scalar.Integration
open private nativeCollarEnergyMap_injective from QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeCollarEnergy
open private gateProfile gateProfile_smooth gateProfile_zero_low gateProfile_zero_high
  from QG.Scalar.Integration.Operations.DyadicSquareGates
open private physicalTraceNativeCorrection_contDiff
  from QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeCorrection
open private tubeRatio_subpower_const tubeRatio_subpower_add tubeRatio_subpower_mul
  tubeRatio_subpower_pow from
  QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioGrowth

set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

local instance symbolPriceEnergyDualAddGroup {b : ℝ} : NormedAddCommGroup (SignedFreeNativeEnergy b →L[ℝ] ℝ) := inferInstance
local instance symbolPriceEnergyDualNormedSpace {b : ℝ} : NormedSpace ℝ (SignedFreeNativeEnergy b →L[ℝ] ℝ) := inferInstance

/-- In native energy coordinates the actual registered gate is the common fixed profile
above the floor. Its derivatives do not acquire a dyadic loss. -/
theorem correction_dyadicGate_native (floor : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ j, let χ (e : ℝ) := QG.Scalar.Integration.dyadicGate floor j (r j * e)
      ContDiff ℝ 4 χ ∧ (∀ e > 2, χ e = 0) ∧
      ∀ k ≤ 3, ∀ e, |iteratedDeriv k χ e| ≤ K := by
  have hComp : HasCompactSupport gateProfile := by
    apply (isCompact_Icc (a := (1/2 : ℝ)) (b := 2)).of_isClosed_subset isClosed_closure
    apply closure_minimal _ isClosed_Icc
    intro x hx
    change gateProfile x ≠ 0 at hx
    exact ⟨le_of_not_gt fun h => hx (gateProfile_zero_low h.le),
      le_of_not_gt fun h => hx (gateProfile_zero_high h.le)⟩
  obtain ⟨K, hK, hKbound⟩ := hComp.exists_bound_iteratedFDeriv gateProfile_smooth 3
  refine ⟨K, hK, fun j => ?_⟩
  intro χ
  by_cases hj : floor ≤ j
  · have hr : r j ≠ 0 := by unfold r; positivity
    have hχ : χ = gateProfile := by
      funext e
      simp only [χ, QG.Scalar.Integration.dyadicGate, ite_eq_left hj, mul_div_cancel_left₀ e hr]
    rw [hχ]
    refine ⟨gateProfile_smooth.of_le (by decide), fun _ he => gateProfile_zero_high he.le, ?_⟩
    intro k hk e
    simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] using hKbound k hk e
  · have hχ : χ = 0 := by funext e; simp [χ, QG.Scalar.Integration.dyadicGate, hj]
    rw [hχ]
    refine ⟨contDiff_const, fun _ _ => rfl, fun k _ e => ?_⟩
    simpa only [iteratedDeriv_const_zero, abs_zero] using hK

/-- Both the correction and its differential vanish off the native energy
ball of the same cutoff, including both of its differentiated terms. -/
theorem physicalTrace_nativeCorrection_eq_zero_of_radius {b : ℝ} (hb : 0 ≤ b)
    (χ : ℝ → ℝ) (F H : SignedFreeNativeEnergy b → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hχ : ∀ e > R ^ 2, χ e = 0) {z : SignedFreeNativeEnergy b} (hz : R < ‖z‖) :
    physicalTraceNativeCorrection hb χ F H z = 0 ∧
      fderiv ℝ (physicalTraceNativeCorrection hb χ F H) z = 0 := by
  have hzero : ∀ w : SignedFreeNativeEnergy b, R < ‖w‖ →
      physicalTraceNativeCorrection hb χ F H w = 0 := by
    intro w hw
    have hw' : R ^ 2 < ‖w‖ ^ 2 := pow_lt_pow_left₀ hw hR (by decide : (2 : ℕ) ≠ 0)
    have hχ' : χ =ᶠ[𝓝 (‖w‖ ^ 2)] (0 : ℝ → ℝ) :=
      (lt_mem_nhds hw').mono fun e he => hχ e he
    have h1 : deriv χ (‖w‖ ^ 2) = 0 := hχ'.deriv_eq.trans (by simp)
    have h2 : iteratedDeriv 2 χ (‖w‖ ^ 2) = 0 := hχ'.iteratedDeriv_eq 2 |>.trans (by
      exact iteratedDeriv_const_zero)
    unfold physicalTraceNativeCorrection signedFreeNativeCutoffTerms
    simp only [id_apply, hχ _ hw', h1, h2, zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero]
  have hEq : physicalTraceNativeCorrection hb χ F H =ᶠ[𝓝 z] 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
    exact hzero w hw
  exact ⟨hzero z hz, hEq.fderiv_eq.trans (by simp)⟩

private theorem firstJet_mul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {z : E} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    {a a' b b' : ℝ} (hF : ‖f z‖ ≤ a ∧ ‖fderiv ℝ f z‖ ≤ a')
    (hG : ‖g z‖ ≤ b ∧ ‖fderiv ℝ g z‖ ≤ b') :
    ‖(f * g) z‖ ≤ a * b ∧ ‖fderiv ℝ (f * g) z‖ ≤ a * b' + b * a' := by
  have ha : 0 ≤ a := (norm_nonneg _).trans hF.1
  have hb : 0 ≤ b := (norm_nonneg _).trans hG.1
  refine ⟨?_, ?_⟩
  · rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul hF.1 hG.1 (norm_nonneg _) ha
  · rw [(hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_smul]
    exact add_le_add (mul_le_mul hF.1 hG.2 (norm_nonneg _) ha)
      (mul_le_mul hG.1 hF.2 (norm_nonneg _) hb)

private theorem firstJet_add {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {z : E} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    {a a' b b' : ℝ} (hF : ‖f z‖ ≤ a ∧ ‖fderiv ℝ f z‖ ≤ a')
    (hG : ‖g z‖ ≤ b ∧ ‖fderiv ℝ g z‖ ≤ b') :
    ‖(f + g) z‖ ≤ a + b ∧ ‖fderiv ℝ (f + g) z‖ ≤ a' + b' := by
  refine ⟨(norm_add_le _ _).trans (add_le_add hF.1 hG.1), ?_⟩
  rw [(hf.hasFDerivAt.add hg.hasFDerivAt).fderiv]
  exact (norm_add_le _ _).trans (add_le_add hF.2 hG.2)

private theorem norm_sq_firstJet {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (L : E →L[ℝ] V)
    {z : E} {C R : ℝ} (hC : 0 ≤ C) (hL : ‖L‖ ≤ C) (hz : ‖z‖ ≤ R) :
    ‖‖L z‖ ^ 2‖ ≤ C ^ 2 * R ^ 2 ∧
      ‖fderiv ℝ (fun y : E => ‖L y‖ ^ 2) z‖ ≤ 2 * C ^ 2 * R := by
  have hR : 0 ≤ R := (norm_nonneg _).trans hz
  have hv : ‖L z‖ ≤ C * R :=
    (L.le_opNorm z).trans (mul_le_mul hL hz (norm_nonneg _) hC)
  constructor
  · rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hv 2
  · rw [L.hasFDerivAt.norm_sq.fderiv, two_nsmul]
    have hcomp : ‖(innerSL ℝ (L z)).comp L‖ ≤ (C * R) * C :=
      (opNorm_comp_le _ _).trans (mul_le_mul ((((innerSL ℝ).le_opNorm (L z)).trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (norm_innerSL_le ℝ) (norm_nonneg (L z)))).trans hv) hL
        (norm_nonneg _) (mul_nonneg hC hR))
    refine (opNorm_add_le _ _).trans ((add_le_add hcomp hcomp).trans_eq ?_)
    ring

/-- A value and slope bound on the radial support for the actual correction.
The hypotheses price the scalar cutoff through order three, the literal
fitted scalar through order two, and the two white contractions together
through order one. -/
theorem physicalTrace_nativeCorrection_value_slope {b : ℝ} (hb : 0 ≤ b)
    (χ : ℝ → ℝ) (F H : SignedFreeNativeEnergy b → ℝ)
    (hχ : ContDiff ℝ 4 χ) (hF : ContDiff ℝ 3 F) (hH : ContDiff ℝ 2 H)
    {R K D W : ℝ} (hR : 0 ≤ R) (hK : 0 ≤ K) (hD : 0 ≤ D) (hW : 0 ≤ W)
    (hSupport : ∀ e > R ^ 2, χ e = 0)
    (hCut : ∀ k ≤ 3, ∀ e, |iteratedDeriv k χ e| ≤ K)
    (hFit : ∀ z : SignedFreeNativeEnergy b, ‖z‖ ≤ R → ∀ k ≤ 2,
      ‖iteratedFDeriv ℝ k F z‖ ≤ D)
    (hWhite : ∀ z : SignedFreeNativeEnergy b, ‖z‖ ≤ R → ‖H z‖ ≤ W ∧ ‖fderiv ℝ H z‖ ≤ W) :
    let C₀ := K ^ 2 * (W + (2 * b ^ 2 * R ^ 2 + b ^ 2 * R) * D)
    let C₁ := K ^ 2 * ((1 + 4 * R) * W +
      b ^ 2 * ((6 + 8 * R) * R ^ 2 + 5 * R + 1) * D)
    let U := physicalTraceNativeCorrection hb χ F H
    ContDiff ℝ 2 U ∧ (∀ z, R < ‖z‖ → U z = 0) ∧
      (∀ z, |U z| ≤ C₀) ∧ (∀ z, ‖fderiv ℝ U z‖ ≤ C₁) := by
  intro C₀ C₁ U
  have hBound (z : SignedFreeNativeEnergy b) : |U z| ≤ C₀ ∧ ‖fderiv ℝ U z‖ ≤ C₁ := by
    by_cases hz : ‖z‖ ≤ R
    · let e (w : SignedFreeNativeEnergy b) := ‖w‖ ^ 2
      let χ₀ : SignedFreeNativeEnergy b → ℝ := χ ∘ e
      let χ₁ : SignedFreeNativeEnergy b → ℝ := deriv χ ∘ e
      let χ₂ : SignedFreeNativeEnergy b → ℝ := iteratedDeriv 2 χ ∘ e
      let A := signedFreeNativeOmegaAmplitude hb
      let B := signedFreeNativeOmegaEnergy b
      let d (w : SignedFreeNativeEnergy b) := fderiv ℝ F w (B w)
      let q (w : SignedFreeNativeEnergy b) := ‖A w‖ ^ 2
      have he : DifferentiableAt ℝ e z := (contDiff_id.norm_sq ℝ (n := 1)).differentiable (by decide) z
      have heb : ‖fderiv ℝ e z‖ ≤ 2 * R := by
        rw [show fderiv ℝ e z = _ from fderiv_norm_sq_apply z, two_nsmul]
        exact (opNorm_add_le _ _).trans (by linarith [((innerSL ℝ).le_opNorm z).trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (norm_innerSL_le ℝ) (norm_nonneg z)), hz])
      have hdχ₁ : Differentiable ℝ (deriv χ) := by
        simpa only [iteratedDeriv_one] using hχ.differentiable_iteratedDeriv 1 (by decide)
      have hdχ₂ : Differentiable ℝ (iteratedDeriv 2 χ) := hχ.differentiable_iteratedDeriv 2 (by decide)
      have h0 := (hχ.differentiable (by decide) (e z)).hasDerivAt.comp_hasFDerivAt z he.hasFDerivAt
      have h1 := (hdχ₁ (e z)).hasDerivAt.comp_hasFDerivAt z he.hasFDerivAt
      have h2 := (hdχ₂ (e z)).hasDerivAt.comp_hasFDerivAt z he.hasFDerivAt
      have iter₂ : iteratedDeriv 2 χ = deriv (deriv χ) := by
        rw [show (2 : ℕ) = 1 + 1 by decide, iteratedDeriv_succ, iteratedDeriv_one]
      have iter₃ : iteratedDeriv 3 χ = deriv (iteratedDeriv 2 χ) := by
        rw [show (3 : ℕ) = 2 + 1 by decide, iteratedDeriv_succ]
      have hn₀ : ‖χ₀ z‖ ≤ K ∧ ‖fderiv ℝ χ₀ z‖ ≤ K * (2*R) := by
        refine ⟨?_, ?_⟩
        · simpa only [Real.norm_eq_abs, iteratedDeriv_zero, χ₀, Function.comp_apply] using hCut 0 (by decide) (e z)
        · rw [h0.fderiv, norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (by simpa only [iteratedDeriv_one] using hCut 1 (by decide) (e z)) heb
            (norm_nonneg _) hK
      have hn₁ : ‖χ₁ z‖ ≤ K ∧ ‖fderiv ℝ χ₁ z‖ ≤ K * (2*R) := by
        refine ⟨?_, ?_⟩
        · simpa only [Real.norm_eq_abs, iteratedDeriv_one, χ₁, Function.comp_apply] using hCut 1 (by decide) (e z)
        · rw [h1.fderiv, norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (by simpa only [iter₂] using hCut 2 (by decide) (e z)) heb
            (norm_nonneg _) hK
      have hn₂ : ‖χ₂ z‖ ≤ K ∧ ‖fderiv ℝ χ₂ z‖ ≤ K * (2*R) := by
        refine ⟨hCut 2 (by decide) (e z), ?_⟩
        rw [h2.fderiv, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (by simpa only [iter₃] using hCut 3 (by decide) (e z)) heb (norm_nonneg _) hK
      have hdF := hF.differentiable (by decide) z
      have hdH := hH.differentiable (by decide) z
      have hFz : ‖F z‖ ≤ D ∧ ‖fderiv ℝ F z‖ ≤ D := by
        constructor
        · simpa only [norm_iteratedFDeriv_zero] using hFit z hz 0 (by decide)
        · simpa only [norm_iteratedFDeriv_one] using hFit z hz 1 (by decide)
      have hF₂ : ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ D := by
        simpa only [← norm_iteratedFDeriv_one (fderiv ℝ F), norm_iteratedFDeriv_fderiv]
          using hFit z hz 2 (by decide)
      have hDF := (hF.fderiv_right (show (2 : ℕ∞ω) + 1 ≤ 3 by decide)).differentiable (by decide) z
      have hdz := hDF.hasFDerivAt.clm_apply B.hasFDerivAt
      have hBnorm : ‖B‖ ≤ b ^ 2 := signedFreeNativeOmegaEnergy_norm b
      have hBz : ‖B z‖ ≤ b ^ 2 * R := (B.le_opNorm z).trans (by gcongr)
      have hdBound : ‖d z‖ ≤ D * (b ^ 2 * R) ∧ ‖fderiv ℝ d z‖ ≤ D * b ^ 2 + D * (b ^ 2 * R) := by
        refine ⟨((fderiv ℝ F z).le_opNorm (B z)).trans
          (mul_le_mul hFz.2 hBz (norm_nonneg _) hD), ?_⟩
        rw [hdz.fderiv]
        refine (opNorm_add_le _ _).trans (add_le_add ((opNorm_comp_le _ _).trans
          (mul_le_mul hFz.2 hBnorm (norm_nonneg _) hD)) ?_)
        exact (((fderiv ℝ (fderiv ℝ F) z).flip).le_opNorm (B z)).trans (by
          rw [opNorm_flip]; exact mul_le_mul hF₂ hBz (norm_nonneg _) hD)
      have hq := norm_sq_firstJet A hb (signedFreeNativeOmegaAmplitude_norm hb) hz
      have hdq : DifferentiableAt ℝ q z := (A.hasFDerivAt (x := z)).norm_sq.differentiableAt
      have h00 := firstJet_mul h0.differentiableAt h0.differentiableAt hn₀ hn₀
      have h11 := firstJet_mul h1.differentiableAt h1.differentiableAt hn₁ hn₁
      have h02 := firstJet_mul h0.differentiableAt h2.differentiableAt hn₀ hn₂
      have h01 := firstJet_mul h0.differentiableAt h1.differentiableAt hn₀ hn₁
      have hcoef := firstJet_add (h1.differentiableAt.mul h1.differentiableAt)
        (h0.differentiableAt.mul h2.differentiableAt) h11 h02
      have hcoefF := firstJet_mul ((h1.differentiableAt.mul h1.differentiableAt).add
        (h0.differentiableAt.mul h2.differentiableAt)) hdF hcoef hFz
      have hterm₁ := firstJet_mul (h0.differentiableAt.mul h0.differentiableAt) hdH h00 (hWhite z hz)
      have hterm₂ := firstJet_mul (((h1.differentiableAt.mul h1.differentiableAt).add
        (h0.differentiableAt.mul h2.differentiableAt)).mul hdF) hdq hcoefF hq
      have hterm₃ := firstJet_mul (h0.differentiableAt.mul h1.differentiableAt) hdz.differentiableAt h01 hdBound
      have hEq : U = (χ₀ * χ₀) * H + (((χ₁ * χ₁ + χ₀ * χ₂) * F) * q + (χ₀ * χ₁) * d) := by
        funext w
        simp only [U, physicalTraceNativeCorrection, signedFreeNativeCutoffTerms, id_apply,
          Pi.add_apply, Pi.mul_apply, Function.comp_apply, χ₀, χ₁, χ₂, e, A, B, d, q, pow_two]
      have hterms := firstJet_add ((h0.differentiableAt.mul h0.differentiableAt).mul hdH)
        ((((h1.differentiableAt.mul h1.differentiableAt).add
          (h0.differentiableAt.mul h2.differentiableAt)).mul hdF).mul hdq |>.add
            ((h0.differentiableAt.mul h1.differentiableAt).mul hdz.differentiableAt)) hterm₁
        (firstJet_add (((h1.differentiableAt.mul h1.differentiableAt).add
          (h0.differentiableAt.mul h2.differentiableAt)).mul hdF |>.mul hdq)
          ((h0.differentiableAt.mul h1.differentiableAt).mul hdz.differentiableAt) hterm₂ hterm₃)
      rw [hEq, ← Real.norm_eq_abs]
      exact ⟨hterms.1.trans_eq (by dsimp only [C₀]; ring),
        hterms.2.trans_eq (by dsimp only [C₁]; ring)⟩
    · obtain ⟨h0, h1⟩ := physicalTrace_nativeCorrection_eq_zero_of_radius hb χ F H hR hSupport
        (lt_of_not_ge hz)
      change U z = 0 at h0
      change fderiv ℝ U z = 0 at h1
      rw [h0, h1, abs_zero, opNorm_zero]
      exact ⟨by dsimp only [C₀]; positivity, by dsimp only [C₁]; positivity⟩
  exact ⟨physicalTraceNativeCorrection_contDiff hb χ F H hχ hF hH,
    fun z hz => (physicalTrace_nativeCorrection_eq_zero_of_radius hb χ F H hR hSupport hz).1,
    fun z => (hBound z).1, fun z => (hBound z).2⟩

private theorem nativeCollarEnergySpace_eq_of_modes {s : Schedule} {j : ℕ}
    {S T : Stage s j} (h : S.modes = T.modes) :
    NativeCollarEnergySpace S = NativeCollarEnergySpace T := by
  unfold NativeCollarEnergySpace
  rw [nativeCollarEnergyCoordinates_rank S, nativeCollarEnergyCoordinates_rank T, h]

def registeredCorrectionCollar {s : Schedule} {J : ℝ} {a : QG.Canonical.BH.Pair J}
    (V : RegisteredFractionInstallation a s) {F : ℕ → ScalarModel.Amp → ℝ} {order : ℕ}
    (B : NativeCollarInstallationThrough order a V F) (j : ℕ) :
    NativeCollarEnergySpace (nativeRadialScalarStage (V.stage j)) → ℝ :=
  let h := nativeCollarEnergySpace_eq_of_modes (S := V.stage j) (T := nativeRadialScalarStage (V.stage j)) (V.modes j)
  B.extension j ∘ Equiv.cast h.symm

private theorem nativeCollar_cast_price {s : Schedule} {j order : ℕ}
    {S T : Stage s j} (h : S.modes = T.modes) (β : NativeCollarEnergySpace S → ℝ)
    (hβ : ContDiff ℝ order β) (P : ℕ → ℝ)
    (hP : ∀ n ≤ order, ∀ x, ‖iteratedFDeriv ℝ n β x‖ ≤ P n) :
    let γ := β ∘ Equiv.cast (nativeCollarEnergySpace_eq_of_modes h).symm
    ContDiff ℝ order γ ∧ ∀ n ≤ order, ∀ x, ‖iteratedFDeriv ℝ n γ x‖ ≤ P n := by
  cases S
  cases T
  change _ = _ at h
  cases h
  exact ⟨hβ, hP⟩

private theorem registeredCorrectionCollar_price {s : Schedule} {J : ℝ}
    {a : QG.Canonical.BH.Pair J} (V : RegisteredFractionInstallation a s)
    {F : ℕ → ScalarModel.Amp → ℝ} {order : ℕ} (B : NativeCollarInstallationThrough order a V F) (j : ℕ) :
    ContDiff ℝ order (registeredCorrectionCollar V B j) ∧
      ∀ n ≤ order, ∀ x, ‖iteratedFDeriv ℝ n (registeredCorrectionCollar V B j) x‖ ≤ B.price j n :=
  nativeCollar_cast_price (S := V.stage j) (T := nativeRadialScalarStage (V.stage j))
    (V.modes j) (B.extension j) (B.smooth j) (B.price j) (B.bound j)

private theorem nativeCollar_coeff_heq {s : Schedule} {j : ℕ} {S T : Stage s j}
    (h : S.modes = T.modes) (p : NativeAperture.Coeff S) (q : NativeAperture.Coeff T)
    (hA : NativeAperture.amplitude S p = NativeAperture.amplitude T q) : HEq p q := by
  have hinj := nativeCollarEnergyMap_injective S
  cases S
  cases T
  change _ = _ at h
  cases h
  apply heq_of_eq
  exact hinj (congrArg (fun u => ampLp (toEnergy units u)) hA)

private theorem nativeCollar_cast_coordinates {s : Schedule} {j : ℕ} {S T : Stage s j}
    (h : S.modes = T.modes) (p : NativeAperture.Coeff S) (q : NativeAperture.Coeff T)
    (hpq : HEq p q) :
    Equiv.cast (nativeCollarEnergySpace_eq_of_modes h).symm (nativeCollarEnergyCoordinates T q) =
      nativeCollarEnergyCoordinates S p := by
  cases S
  cases T
  change _ = _ at h
  cases h
  cases eq_of_heq hpq
  rfl

private theorem nativeCollar_cast_projectedLabel {s : Schedule} {j : ℕ}
    {S T : Stage s j} (h : S.modes = T.modes) (hProject : S.project = T.project) (z : ScalarModel.Amp) :
    Equiv.cast (nativeCollarEnergySpace_eq_of_modes h).symm (nativeCollarProjectedLabel T z) =
      nativeCollarProjectedLabel S z :=
  nativeCollar_cast_coordinates h _ _ (nativeCollar_coeff_heq h _ _ (congrFun hProject z))

/-- The transported collar keeps the exact value on each registered native
projected label. -/
theorem registeredCorrectionCollar_projectedLabel {s : Schedule} {J : ℝ}
    {a : QG.Canonical.BH.Pair J} (V : RegisteredFractionInstallation a s)
    {F : ℕ → ScalarModel.Amp → ℝ} {order : ℕ} (B : NativeCollarInstallationThrough order a V F)
    (j : ℕ) (z : ScalarModel.Amp) :
    registeredCorrectionCollar V B j (nativeCollarProjectedLabel (nativeRadialScalarStage (V.stage j)) z) =
      B.extension j (nativeCollarProjectedLabel (V.stage j) z) := by
  simp only [registeredCorrectionCollar, Function.comp_apply]
  rw [nativeCollar_cast_projectedLabel (S := V.stage j) (T := nativeRadialScalarStage (V.stage j)) (V.modes j)
    ((V.project j).trans (nativeRadialScalarStage_project (V.stage j)).symm)]

/-- The paid fitted collar and common dyadic cutoff supply the literal
registered correction's two subpower seed prices once the *same* white
contraction has its value and derivative paid on the fixed energy ball. -/
theorem physicalTrace_registeredCorrection_symbol_prices {s : Schedule} {J : ℝ}
    {a : QG.Canonical.BH.Pair J} (V : RegisteredFractionInstallation a s)
    {F : ℕ → ScalarModel.Amp → ℝ} {order : ℕ} (B : NativeCollarInstallationThrough order a V F)
    (hOrder : 3 ≤ order) (hGate : s.χ = dyadicGate s.floor)
    (H : ∀ j, SignedFreeNativeEnergy (s.band j) → ℝ)
    (hH : ∀ j, ContDiff ℝ 2 (H j))
    (W : ℕ → ℝ) (hSlow : subpower atTop r W 0)
    (hWhite : ∀ j (z : SignedFreeNativeEnergy (s.band j)), ‖z‖ ≤ 2 →
      ‖H j z‖ ≤ W j ∧ ‖fderiv ℝ (H j) z‖ ≤ W j) :
    let U (j : ℕ) := physicalTraceNativeCorrection ((s.slow s.band (by simp)).2.2 j).le
      (fun e => s.χ j (r j * e)) (physicalTraceNativeFitSymbol (V.stage j) (registeredCorrectionCollar V B j)) (H j)
    (∀ j, ContDiff ℝ 2 (U j)) ∧ (∀ j z, 2 < ‖z‖ → U j z = 0) ∧
      ∃ C₀ C₁ : ℕ → ℝ, subpower atTop r C₀ 0 ∧ subpower atTop r C₁ 0 ∧
        (∀ j z, |U j z| ≤ C₀ j) ∧ (∀ j z, ‖fderiv ℝ (U j) z‖ ≤ C₁ j) := by
  intro U
  obtain ⟨K, hK, hKbound⟩ := correction_dyadicGate_native s.floor
  let D j := physicalTraceNativeFitPrice (V.stage j) (B.price j) 2
  have hD := physicalTrace_registered_fit_price_subpower V B (tubeRatio_subpower_const 2)
  have hF (j : ℕ) := physicalTraceNativeFitSymbol_jets (b := s.band j) (V.stage j)
    (registeredCorrectionCollar V B j) ((registeredCorrectionCollar_price V B j).1.of_le
      (by exact_mod_cast hOrder)) (B.price j)
    (fun m hm => (registeredCorrectionCollar_price V B j).2 m (hm.trans hOrder))
  have hPrice (j : ℕ) (z : SignedFreeNativeEnergy (s.band j)) (hz : ‖z‖ ≤ 2)
      (m : ℕ) (hm : m ≤ 2) :
      ‖iteratedFDeriv ℝ m (physicalTraceNativeFitSymbol (V.stage j) (registeredCorrectionCollar V B j)) z‖ ≤ D j := by
    apply ((hF j).2 m (hm.trans (by decide)) z).trans
    dsimp only [D, physicalTraceNativeFitPrice]
    have hR : 0 ≤ 1 + ‖z‖ := by positivity
    gcongr
  have hCore (j : ℕ) := physicalTrace_nativeCorrection_value_slope ((s.slow s.band (by simp)).2.2 j).le
    (fun e => s.χ j (r j * e)) _ (H j) (by rw [hGate]; exact (hKbound j).1)
    (hF j).1 (hH j) (R := 2) (by norm_num) hK
    ((norm_nonneg _).trans (hPrice j 0 (by simp) 0 (by decide)))
    ((norm_nonneg _).trans (hWhite j 0 (by simp)).1)
    (fun e he => by rw [hGate]; exact (hKbound j).2.1 e (by norm_num at he ⊢; linarith))
    (by rw [hGate]; exact (hKbound j).2.2) (hPrice j) (hWhite j)
  let C₀ j := K ^ 2 * (W j + (10 * (s.band j)^2) * D j)
  let C₁ j := K ^ 2 * (9 * W j + ((s.band j)^2 * 99) * D j)
  have hBand := tubeRatio_subpower_pow (s.slow s.band (by simp)).2.1 2
  refine ⟨fun j => (hCore j).1, fun j => (hCore j).2.1, C₀, C₁, ?_, ?_, ?_, ?_⟩
  · exact tubeRatio_subpower_mul (tubeRatio_subpower_const _) (tubeRatio_subpower_add hSlow
      (tubeRatio_subpower_mul (tubeRatio_subpower_mul (tubeRatio_subpower_const _) hBand) hD))
  · exact tubeRatio_subpower_mul (tubeRatio_subpower_const _) (tubeRatio_subpower_add
      (tubeRatio_subpower_mul (tubeRatio_subpower_const _) hSlow)
      (tubeRatio_subpower_mul (tubeRatio_subpower_mul hBand (tubeRatio_subpower_const _)) hD))
  · intro j z
    exact ((hCore j).2.2.1 z).trans_eq (by dsimp only [C₀]; ring)
  · intro j z
    exact ((hCore j).2.2.2 z).trans_eq (by dsimp only [C₁]; ring)

end QG.Scalar.Geometry
