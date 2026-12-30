import QG.Scalar.Fields.Energy.Traces.RegularEnergyRegisteredTraceRankOne
import QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeCollarCovarianceThrough

/-! An ordered trace summand with full white covariance and two energy derivatives. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal InnerProductSpace

namespace QG.Scalar.Fields

open private registeredTrace_covariance_LInf from QG.Scalar.Fields.Energy.Traces.RegularEnergyRegisteredTraceRankOne

variable {Y E H : Type*} [MeasurableSpace Y] {μ : Measure Y}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem physicalTrace_LInf_product_jets (a c : E → Lp ℝ ⊤ μ)
    (ha : ContDiff ℝ 2 a) (hc : ContDiff ℝ 2 c) (z : E) :
    let P := (mul ℝ ℝ).holderL μ ⊤ ⊤ ⊤
    let d (w : E) := P (a w) (c w)
    ContDiff ℝ 2 d ∧
      ‖d z‖ ≤ ‖a z‖ * ‖c z‖ ∧
      ‖fderiv ℝ d z‖ ≤ ‖a z‖ * ‖fderiv ℝ c z‖ + ‖fderiv ℝ a z‖ * ‖c z‖ ∧
      ‖iteratedFDeriv ℝ 2 d z‖ ≤ ‖a z‖ * ‖iteratedFDeriv ℝ 2 c z‖ +
        2 * ‖fderiv ℝ a z‖ * ‖fderiv ℝ c z‖ + ‖iteratedFDeriv ℝ 2 a z‖ * ‖c z‖ := by
  intro P d
  have hP : ‖P‖ ≤ 1 := (norm_holderL_le (mul ℝ ℝ)).trans registeredTrace_mul_norm_le
  have hNorm (m : ℕ) (hm : m ≤ 2) :=
    P.norm_iteratedFDeriv_le_of_bilinear_of_le_one ha hc z (n := m) (by exact_mod_cast hm) hP
  refine ⟨(P.contDiff.comp ha).clm_apply hc, ?_, ?_, ?_⟩
  · simpa [d, Finset.sum_range_succ, norm_iteratedFDeriv_zero] using hNorm 0 (by decide)
  · simpa [d, Finset.sum_range_succ, norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one]
      using hNorm 1 (by decide)
  · simpa [d, Finset.sum_range_succ, norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one]
      using hNorm 2 le_rfl

/-- The full three-term covariance contraction of one summand has the
original white-basis sum and two deterministic Fréchet differentials. -/
theorem physicalTrace_rankOne (f g : E →L[ℝ] Lp ℝ 2 μ)
    (a : E → Lp ℝ ⊤ μ) (ha : ContDiff ℝ 2 a)
    (U : E →L[ℝ] H →L[ℝ] H) {p q : Y → H}
    (hp : AEStronglyMeasurable p μ) (hq : AEStronglyMeasurable q μ)
    {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N) (hpM : ∀ y, ‖p y‖ ≤ M) (hqN : ∀ y, ‖q y‖ ≤ N)
    (b : HilbertBasis ℕ ℝ H) (z : E) :
    let I (w : E) := ∫ y, f w y * g w y * a w y *
      ⟪p y, signedLocalCovariance (U w) (q y)⟫_ℝ ∂μ
    let C₀ := (2 * ‖U z‖ + ‖U z‖ ^ 2) / 4
    let C₁ := (1 + ‖U z‖) * ‖U‖ / 2
    let C₂ := ‖U‖ ^ 2 / 2
    let A₀ := ‖a z‖
    let A₁ := ‖fderiv ℝ a z‖
    let A₂ := ‖iteratedFDeriv ℝ 2 a z‖
    ContDiff ℝ 2 I ∧
    HasSum (fun i => ∫ y, f z y * g z y * a z y * registeredTraceWhite_column b (U z) (p y) (q y) i ∂μ)
      (I z) ∧
    ‖I z‖ ≤ ‖f‖ * ‖g‖ * ‖z‖ ^ 2 * (M * N) * A₀ * C₀ ∧
    ‖fderiv ℝ I z‖ ≤ ‖f‖ * ‖g‖ * (M * N) *
      (2 * ‖z‖ * A₀ * C₀ + ‖z‖ ^ 2 * (A₁ * C₀ + A₀ * C₁)) ∧
    ‖iteratedFDeriv ℝ 2 I z‖ ≤ ‖f‖ * ‖g‖ * (M * N) *
      (2 * A₀ * C₀ + 4 * ‖z‖ * (A₁ * C₀ + A₀ * C₁) +
        ‖z‖ ^ 2 * (A₂ * C₀ + 2 * A₁ * C₁ + A₀ * C₂)) := by
  intro I C₀ C₁ C₂ A₀ A₁ A₂
  obtain ⟨hSum, hVal, L, hL, hLn⟩ := registeredTrace_rankOne f g a U hp hq
    hM hN hpM hqN b z _ ((ha.differentiable (by decide) z).hasFDerivAt)
  obtain ⟨C, hC, hCRep⟩ := registeredTrace_covariance_LInf hp hq hM hN hpM hqN
  let Θ (w : E) := signedLocalCovariance (U w)
  let θ (w : E) := C (Θ w)
  let P := (mul ℝ ℝ).holderL μ ⊤ ⊤ ⊤
  let c (w : E) := P (a w) (θ w)
  have hI : I = fun w => ∫ y, f w y * g w y * c w y ∂μ := by
    funext w
    apply integral_congr_ae
    filter_upwards [coeFn_holder (r := ⊤) (mul ℝ ℝ) (a w) (θ w), hCRep (Θ w)]
      with y hy hy'
    change c w y = a w y * θ w y at hy
    change θ w y = _ at hy'
    rw [hy, hy', mul_assoc (f w y * g w y)]
  obtain ⟨hΘ, hΘ₂⟩ := signedLocalCovariance_second U z
  have hθ : ContDiff ℝ 2 θ := C.contDiff.comp hΘ
  have hθ₀ : ‖θ z‖ ≤ (M * N) * C₀ :=
    (C.le_opNorm _).trans (mul_le_mul hC (signedLocalCovariance_norm_le (U z))
      (norm_nonneg _) (mul_nonneg hM hN))
  have hθ₁ : ‖fderiv ℝ θ z‖ ≤ (M * N) * C₁ := by
    obtain ⟨D, hD, hDNorm⟩ := signedLocalCovariance_hasFDerivAt_bound U z
    have hD' : HasFDerivAt θ (C.comp D) z := C.hasFDerivAt.comp z hD
    rw [hD'.fderiv]
    exact (opNorm_comp_le _ _).trans (mul_le_mul hC hDNorm (norm_nonneg _) (mul_nonneg hM hN))
  have hθ₂ : ‖iteratedFDeriv ℝ 2 θ z‖ ≤ (M * N) * C₂ := by
    exact (C.norm_iteratedFDeriv_comp_left hΘ.contDiffAt (n := 2) le_rfl).trans
      (mul_le_mul hC hΘ₂ (norm_nonneg _) (mul_nonneg hM hN))
  obtain ⟨hc, hC₀, hC₁, hC₂⟩ := physicalTrace_LInf_product_jets a θ ha hθ z
  obtain ⟨hSmooth, hSecond⟩ := registeredTrace_pairIntegral_second μ f g c hc z
  refine ⟨hI.symm ▸ hSmooth, hSum, hVal, hL.fderiv.symm ▸ hLn, ?_⟩
  rw [hI]
  apply hSecond.trans
  calc
    _ ≤ ‖f‖ * ‖g‖ *
      (2 * (A₀ * ((M * N) * C₀)) +
        4 * ‖z‖ * (A₀ * ((M * N) * C₁) + A₁ * ((M * N) * C₀)) +
        ‖z‖ ^ 2 * (A₀ * ((M * N) * C₂) + 2 * A₁ * ((M * N) * C₁) + A₂ * ((M * N) * C₀))) := by
      have hb₀ : ‖c z‖ ≤ A₀ * ((M * N) * C₀) := hC₀.trans
        (mul_le_mul_of_nonneg_left hθ₀ (norm_nonneg _))
      have hb₁ : ‖fderiv ℝ c z‖ ≤ A₀ * ((M * N) * C₁) + A₁ * ((M * N) * C₀) :=
        hC₁.trans (add_le_add (mul_le_mul_of_nonneg_left hθ₁ (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hθ₀ (norm_nonneg _)))
      have hb₂ : ‖iteratedFDeriv ℝ 2 c z‖ ≤
        A₀ * ((M * N) * C₂) + 2 * A₁ * ((M * N) * C₁) + A₂ * ((M * N) * C₀) :=
        hC₂.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hθ₂ (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hθ₁ (mul_nonneg (by norm_num) (norm_nonneg _))))
          (mul_le_mul_of_nonneg_left hθ₀ (norm_nonneg _)))
      dsimp [C₀, C₁, C₂, A₀, A₁, A₂] at hb₀ hb₁ hb₂ ⊢
      gcongr
    _ = _ := by ring

end QG.Scalar.Fields
