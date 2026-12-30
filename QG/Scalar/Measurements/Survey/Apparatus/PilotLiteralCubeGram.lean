import QG.Scalar.Measurements.Survey.Apparatus.PilotRealPhaseGram
import QG.Scalar.Measurements.Survey.Apparatus.PilotSubprincipalSynthesis

/-! Combine the literal unit-bump Cartesian profile, the uniform
subprincipal bound, and the reciprocal-cell Gram consumer. -/

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel
set_option autoImplicit false

private theorem literal_profile {I : Type} [Fintype I]
    (χ : ContDiffBump (0 : Space3)) (b : Test) (z : Space3)
    (n : I → Fin 3 → ℤ) (c : I × Bool → ℝ)
    (a : Fin 3 → ℝ) {d K w : ℝ} (hd : 0 < d)
    (u : GrazingCubeTensor a d) (low : Axis × Axis → List GrazingPlaneWaveTerm)
    (lowerProfile : ∀ v : Axis × Axis, ∀ (b : Test) (z ξ y : Space3) (d K w : ℝ) (sine : Bool),
      χ.rOut ≤ ‖y‖ → (fun x => b (d⁻¹ • (x - z))) =ᶠ[𝓝 y] (fun _ => 1) →
      grazingRawRealTensorComponent χ v.1 v.2 b z ξ d K w sine y =
        (((d * Real.sqrt d)⁻¹ : ℝ) : ℂ) * ((w⁻¹ : ℝ) : ℂ) * (((K ^ 3)⁻¹ : ℝ) : ℂ) *
          ∑ s : Bool, grazingPhaseCoefficient sine s * grazingCarrierPhase (grazingSignedCarrier ξ s) y *
            (grazingCubicSymbol y (grazingSignedCarrier ξ s) v.1 v.2 +
              grazingPlaneWavePolynomial (low v) y (grazingSignedCarrier ξ s)))
    (annulus : ∀ᵐ x ∂(volume : Measure Space3).restrict (grazingOriginalCube a d), χ.rOut ≤ ‖x‖)
    (bump : ∀ᵐ x ∂(volume : Measure Space3).restrict (grazingOriginalCube a d),
      (fun y => b (d⁻¹ • (y - z))) =ᶠ[𝓝 x] (fun _ => 1))
    (raw : ∀ v, ∀ᵐ x ∂(volume : Measure Space3).restrict (grazingOriginalCube a d),
      u v x = ∑ p : I × Bool, (c p : ℂ) * grazingRawRealTensorComponent χ v.1 v.2
        b z (grazingReciprocalSite (2 * Real.pi / d) (n p.1)) d K w p.2 x) :
    ∀ v, ∀ᵐ x ∂(volume : Measure Space3).restrict (grazingOriginalCube a d),
      u v x = ∑ p : I × Bool, (grazingSignedCoefficient c p *
        (grazingCubeFrozenSymbol z K w
          (grazingReciprocalSite (2 * Real.pi / d) (grazingSignedSite n p)) v +
          grazingCubeErrorSymbol z K w
            (grazingReciprocalSite (2 * Real.pi / d) (grazingSignedSite n p)) v (low v) x)) *
        grazingCubeWave d (grazingSignedSite n p) x := by
  classical
  intro v
  filter_upwards [annulus, bump, raw v] with x hx hb hu
  rw [hu]
  simp_rw [Fintype.sum_prod_type, lowerProfile v b z _ x d K w _ hx hb, grazingCubeWave_formula hd,
    grazingReciprocalSite_signed, grazingSignedCoefficient, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun phase _ => ?_
  simp only [grazingCubeFrozenSymbol, grazingCubeErrorSymbol, mul_inv, Complex.ofReal_mul]
  ring

/-- The action expansion supplies the lower-order terms. Assume the separated budget for
the variation of the cubic symbol. -/
theorem grazingLiteralCubeGram_of_cubicBudget
    (χ : ContDiffBump (0 : Space3)) {H : Set Space3} (hH : IsCompact H) (V : ℝ) :
    ∃ L ≥ 0, ∀ {I : Type} [Fintype I] (n : I → Fin 3 → ℤ)
      (_hn : Function.Injective n) (_hopp : ∀ i j, n i ≠ -n j)
      (a : Fin 3 → ℝ) {d K w : ℝ}, 0 < d → 1 ≤ K → 0 < w →
      let μ := (volume : Measure Space3).restrict (grazingOriginalCube a d)
      let ξ := fun p : I × Bool => grazingReciprocalSite (2 * Real.pi / d) (grazingSignedSite n p)
      ∀ (b : Test) (z : Space3) (c : I × Bool → ℝ) (u : GrazingCubeTensor a d)
        {g C : ℝ}, 0 ≤ g → (∀ p, ‖ξ p‖ ≤ V * K) →
        (∀ᵐ x ∂μ, x ∈ H) → (∀ᵐ x ∂μ, χ.rOut ≤ ‖x‖) →
        (∀ᵐ x ∂μ, (fun y => b (d⁻¹ • (y - z))) =ᶠ[𝓝 x] (fun _ => 1)) →
        (∀ p, g ^ 2 ≤ ∑ v : Axis × Axis, ‖grazingCubeFrozenSymbol z K w (ξ p) v‖ ^ 2) →
        (∀ v : Axis × Axis, GrazingSeparatedBound μ
          (fun x p => grazingCubicSymbol x (ξ p) v.1 v.2 - grazingCubicSymbol z (ξ p) v.1 v.2)
          (C * (K ^ 3 * w) * Real.sqrt w)) →
        (∀ v, ∀ᵐ x ∂μ, u v x = ∑ p : I × Bool,
          (c p : ℂ) * grazingRawRealTensorComponent χ v.1 v.2
            b z (grazingReciprocalSite (2 * Real.pi / d) (n p.1)) d K w p.2 x) →
        (g - 3 * (C * Real.sqrt w + L / (K * w))) * (grazingSlotNorm c / Real.sqrt 2) ≤ ‖u‖ := by
  classical
  choose low hLow hProfile using fun v : Axis × Axis =>
    grazingRawRealTensorComponent_on_unit χ v.1 v.2
  choose M hM hMbound using fun v => grazingPlaneWavePolynomial_budget (low v) (hLow v) hH V
  let L := ∑ v, M v
  refine ⟨L, Finset.sum_nonneg fun v _ => hM v, ?_⟩
  intro I _ n hn hopp a d K w hd hK hw μ ξ b z c u g C hg hξ hμ hy hb hFrozen hC hRaw
  have hK0 : 0 < K := by linarith
  refine grazingRealCubeGram_of_errorBudget n hn hopp a hd z K w c u low hg hFrozen ?_
    (literal_profile χ b z n c a hd u low hProfile hy hb hRaw)
  intro v
  have hRem := (hMbound v μ hμ ξ hK hξ).mono
    (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun v _ => hM v) (Finset.mem_univ v)) (sq_nonneg K))
  have he := ((hC v).add hRem).smul (((K ^ 3 * w)⁻¹ : ℝ) : ℂ)
  change GrazingSeparatedBound μ
    (fun x p => ((↑(K ^ 3 * w)⁻¹ : ℂ)) *
      (grazingCubicSymbol x (ξ p) v.1 v.2 - grazingCubicSymbol z (ξ p) v.1 v.2 +
        grazingPlaneWavePolynomial (low v) x (ξ p))) _
  convert he using 1
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  field_simp [hK0.ne', hw.ne']; ring


end QG.Scalar.Laboratory.NativePilotAdmission
