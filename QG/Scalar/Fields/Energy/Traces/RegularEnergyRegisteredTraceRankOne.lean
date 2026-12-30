import QG.Scalar.Fields.Energy.Traces.RegularEnergyRegisteredTraceWhite
import QG.Scalar.Fields.Energy.Traces.RegularEnergyRegisteredTraceProduct
import QG.Scalar.Fields.Energy.Traces.RegularEnergyRegisteredTraceCoefficient

/-! A translated Hessian summand with its full covariance and native differential. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Fields

variable {Y E H : Type*} [MeasurableSpace Y] {μ : Measure Y}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem registeredTrace_covariance_LInf {p q : Y → H}
    (hp : AEStronglyMeasurable p μ) (hq : AEStronglyMeasurable q μ)
    {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N) (hpM : ∀ y, ‖p y‖ ≤ M) (hqN : ∀ y, ‖q y‖ ≤ N) :
    ∃ C : (H →L[ℝ] H) →L[ℝ] Lp ℝ ⊤ μ, ‖C‖ ≤ M * N ∧
      ∀ A, ⇑(C A) =ᵐ[μ] fun y => ⟪p y, A (q y)⟫_ℝ := by
  let D (y : Y) := (innerSL ℝ (p y)).comp (ContinuousLinearMap.apply ℝ H (q y))
  have hd (y : Y) : ‖D y‖ ≤ M * N := by
    refine opNorm_le_bound _ (mul_nonneg hM hN) fun A => ?_
    change ‖⟪p y, A (q y)⟫_ℝ‖ ≤ _
    calc
      _ ≤ ‖p y‖ * ‖A (q y)‖ := norm_inner_le_norm _ _
      _ ≤ M * (‖A‖ * N) := by
        exact mul_le_mul (hpM y)
          ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hqN y) (norm_nonneg A)))
          (norm_nonneg _) hM
      _ = _ := by ring
  exact registeredTrace_LInf_clm D (mul_nonneg hM hN)
    (fun A => hp.inner (A.continuous.comp_aestronglyMeasurable hq)) hd

/-- The spatial contraction of one rank-one Hessian term, with the original
white covariance. The two moving profiles are in L²; the remaining scalar
coefficient and its derivative are in L∞. -/
theorem registeredTrace_rankOne (f g : E →L[ℝ] Lp ℝ 2 μ)
    (a : E → Lp ℝ ⊤ μ) (U : E →L[ℝ] H →L[ℝ] H) {p q : Y → H}
    (hp : AEStronglyMeasurable p μ) (hq : AEStronglyMeasurable q μ)
    {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N) (hpM : ∀ y, ‖p y‖ ≤ M) (hqN : ∀ y, ‖q y‖ ≤ N)
    (b : HilbertBasis ℕ ℝ H) (z : E) (A : E →L[ℝ] Lp ℝ ⊤ μ) (hA : HasFDerivAt a A z) :
    let I (w : E) := ∫ y, f w y * g w y * a w y * ⟪p y, signedLocalCovariance (U w) (q y)⟫_ℝ ∂μ
    let C₀ := (2 * ‖U z‖ + ‖U z‖ ^ 2) / 4
    let C₁ := (1 + ‖U z‖) * ‖U‖ / 2
    HasSum (fun i => ∫ y, f z y * g z y * a z y * registeredTraceWhite_column b (U z) (p y) (q y) i ∂μ)
      (I z) ∧
    ‖I z‖ ≤ ‖f‖ * ‖g‖ * ‖z‖ ^ 2 * (M * N) * ‖a z‖ * C₀ ∧
    ∃ L : E →L[ℝ] ℝ, HasFDerivAt I L z ∧
      ‖L‖ ≤ ‖f‖ * ‖g‖ * (M * N) *
        (2 * ‖z‖ * ‖a z‖ * C₀ + ‖z‖ ^ 2 * (‖A‖ * C₀ + ‖a z‖ * C₁)) := by
  intro I C₀ C₁
  let F (y : Y) := f z y * g z y * a z y
  have hF : Integrable F μ := registeredTrace_pair_integrable μ (f z) (g z) (a z)
  obtain ⟨C, hC, hCv⟩ := registeredTrace_covariance_LInf hp hq hM hN hpM hqN
  let θ (w : E) := C (signedLocalCovariance (U w))
  let P := (mul ℝ ℝ).holderL μ ⊤ ⊤ ⊤
  let c (w : E) := P (a w) (θ w)
  have hP (u v : Lp ℝ ⊤ μ) : ‖P u v‖ ≤ ‖u‖ * ‖v‖ := by
    change ‖(mul ℝ ℝ).holder ⊤ u v‖ ≤ _
    refine (norm_holder_apply_apply_le _ _ _).trans ?_
    simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right registeredTrace_mul_norm_le
        (norm_nonneg u)) (norm_nonneg v))
  have he (w : E) : I w = ∫ y, f w y * g w y * c w y ∂μ := by
    apply integral_congr_ae
    filter_upwards [coeFn_holder (r := ⊤) (mul ℝ ℝ) (a w) (θ w), hCv (signedLocalCovariance (U w))]
      with y hy hy'
    change c w y = a w y * θ w y at hy
    change θ w y = _ at hy'
    rw [hy, hy', mul_assoc (f w y * g w y)]
  have hθ : ‖θ z‖ ≤ (M * N) * C₀ :=
    (C.le_opNorm _).trans (mul_le_mul hC (signedLocalCovariance_norm_le (U z)) (norm_nonneg _)
      (mul_nonneg hM hN))
  have hc : ‖c z‖ ≤ ‖a z‖ * ((M * N) * C₀) :=
    (hP _ _).trans (mul_le_mul_of_nonneg_left hθ (norm_nonneg _))
  refine ⟨registeredTraceWhite_integral_sum b (U z) hF.aestronglyMeasurable hp hq hF.norm
    (.of_forall fun _ => le_rfl) (.of_forall hpM) (.of_forall hqN), ?_, ?_⟩
  · rw [he]
    calc
      _ ≤ ‖f z‖ * ‖g z‖ * ‖c z‖ := registeredTrace_pairIntegral_bound μ _ _ _
      _ ≤ (‖f‖ * ‖z‖) * (‖g‖ * ‖z‖) * (‖a z‖ * ((M * N) * C₀)) :=
        mul_le_mul (mul_le_mul (f.le_opNorm _) (g.le_opNorm _) (norm_nonneg _) (by positivity))
          hc (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · obtain ⟨D, hD, hDNorm⟩ := signedLocalCovariance_hasFDerivAt_bound U z
    have hθD : HasFDerivAt θ (C.comp D) z := C.hasFDerivAt.comp z hD
    have hCD : ‖C.comp D‖ ≤ (M * N) * C₁ :=
      (opNorm_comp_le _ _).trans (mul_le_mul hC hDNorm (norm_nonneg _) (mul_nonneg hM hN))
    let B := (P (a z)).comp (C.comp D) + (P.comp A).flip (θ z)
    have hB : HasFDerivAt c B z := (P.hasFDerivAt.comp z hA).clm_apply hθD
    have hBn : ‖B‖ ≤ (M * N) * (‖A‖ * C₀ + ‖a z‖ * C₁) := by
      refine opNorm_le_bound _ (by dsimp [C₀, C₁]; positivity) fun h => ?_
      simp only [B, add_apply, comp_apply, flip_apply]
      calc
        _ ≤ ‖P (a z) ((C.comp D) h)‖ + ‖P (A h) (θ z)‖ := norm_add_le _ _
        _ ≤ ‖a z‖ * (((M * N) * C₁) * ‖h‖) + (‖A‖ * ‖h‖) * ((M * N) * C₀) := by
          exact add_le_add ((hP _ _).trans (mul_le_mul_of_nonneg_left
            (((C.comp D).le_opNorm h).trans (mul_le_mul_of_nonneg_right hCD (norm_nonneg _)))
            (norm_nonneg _))) ((hP _ _).trans
              (mul_le_mul (A.le_opNorm _) hθ (norm_nonneg _) (by positivity)))
        _ = _ := by ring
    obtain ⟨L, hL, _, hLn⟩ := registeredTrace_pairIntegral_hasFDerivAt μ f g z hB
    refine ⟨L, ?_, hLn.trans ?_⟩
    · rw [show I = fun w => ∫ y, f w y * g w y * c w y ∂μ from funext he]
      exact hL
    · calc
        _ ≤ ‖f‖ * ‖g‖ * (2 * ‖z‖ * (‖a z‖ * ((M * N) * C₀)) +
            ‖z‖ ^ 2 * ((M * N) * (‖A‖ * C₀ + ‖a z‖ * C₁))) := by
          gcongr
        _ = _ := by ring

end QG.Scalar.Fields
