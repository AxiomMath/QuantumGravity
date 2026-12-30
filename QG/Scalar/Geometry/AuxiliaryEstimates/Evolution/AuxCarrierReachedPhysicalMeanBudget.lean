import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierPhysicalMeanClosure
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledSourceComparison

/-! Physical mean forcing for the attained uncompressed Einstein--scalar
carrier and the common Fourier price of its ordinary envelope jets. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Canonical
open scoped ContDiff ENNReal Interval

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxRecDepth 3500
set_option maxHeartbeats 1400000

/-- A fixed tenth-order rescaled energy prices every unscaled ordinary
envelope jet of order at most six. The spatial factor is a coarse
ε⁻¹⁰ for all these orders, uniform in phase, carrier and position. -/
theorem exists_evalMode_unscaled_jet_le_of_orderTen :
    ∃ K : ℝ≥0∞, K < (∞ : ℝ≥0∞) ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
        ∀ {f : ModeDensity}, (∀ l, Measurable (f l)) →
          ∀ {d : ℕ}, d ≤ 6 → ∀ (I : Fin d → Option Index) Q θ x,
          ‖evalMode Q (cylinderEnvelopeDifferentiated 1 I f) θ x‖ₑ ≤
            K * ENNReal.ofReal ((ε ^ (10 : ℕ))⁻¹) *
              eLpNorm (cylinderRescaledMode ε 5 f) 2 phaseFrequencyMeasure := by
  obtain ⟨K,hK,hTrace⟩ := exists_cylinderRescaled_derivative_sup_bound
  refine ⟨K,hK,?_⟩
  intro ε hε hε₁ f hf d hd I Q θ x
  have hEmb := hTrace (by norm_num : 0 < (1 : ℝ)) hf (m := 5) (by omega) I Q θ x
  have hEq : cylinderRescaledMode 1 5 f = cylinderWeightedMode 5 f := by
    ext p
    simp only [cylinderRescaledMode,cylinderWeightedMode,one_pow,one_mul]
  rw [Real.one_rpow, ENNReal.ofReal_one, mul_one, hEq] at hEmb
  calc
    _ ≤ K * (ENNReal.ofReal ((ε ^ (10 : ℕ))⁻¹) *
              eLpNorm (cylinderRescaledMode ε 5 f) 2 phaseFrequencyMeasure) :=
      hEmb.trans (mul_le_mul' le_rfl (eLpNorm_cylinderWeightedMode_le_rescaled hε hε₁ 5 2 hf))
    _ = _ := by rw [mul_assoc]

/-- The angular column of the reached configuration is the physical
longitudinal rate minus its ordinary spatial derivative, plus the
discarded gradient of the unprojected entrance. The same identity
holds for each first ordinary derivative. -/
theorem norm_envelope_angular_column_of_compatibility
    (V G₃ X₃ R₃ : Space3 × ℝ → ReducedComponent → ℝ) (p : Space3 × ℝ) (i : Axis)
    (he : ∀ q, V q = G₃ q - X₃ q + R₃ q)
    (hG : DifferentiableAt ℝ G₃ p) (hX : DifferentiableAt ℝ X₃ p) (hR : DifferentiableAt ℝ R₃ p)
    {μ G L W : ℝ}
    (hG₀ : ‖G₃ p‖ ≤ G * μ) (hX₀ : ‖X₃ p‖ ≤ L * μ) (hR₀ : ‖R₃ p‖ ≤ L * μ)
    (hGi : ‖envelopeLineD G₃ p i‖ ≤ W)
    (hXi : ‖envelopeLineD X₃ p i‖ ≤ L * μ) (hRi : ‖envelopeLineD R₃ p i‖ ≤ L * μ) :
    ‖V p‖ ≤ (G + 2 * L) * μ ∧ ‖envelopeLineD V p i‖ ≤ W + (2 * L) * μ := by
  have hD : envelopeLineD V p i =
      envelopeLineD G₃ p i - envelopeLineD X₃ p i + envelopeLineD R₃ p i := by
    rw [show V = G₃ - X₃ + R₃ from funext he]
    unfold envelopeLineD
    rw [((hG.hasFDerivAt.sub hX.hasFDerivAt).add hR.hasFDerivAt).fderiv]
    rfl
  constructor
  · rw [he p]
    calc
      _ ≤ ‖G₃ p‖ + ‖X₃ p‖ + ‖R₃ p‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ G * μ + L * μ + L * μ := add_le_add (add_le_add hG₀ hX₀) hR₀
      _ = _ := by ring
  · rw [hD]
    calc
      _ ≤ ‖envelopeLineD G₃ p i‖ + ‖envelopeLineD X₃ p i‖ + ‖envelopeLineD R₃ p i‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ W + L * μ + L * μ := add_le_add (add_le_add hGi hXi) hRi
      _ = _ := by ring

/-- The physical majorant for the exact uncompressed reached forcing,
with no supplied phase-mean identity. The ordinary physical jets are
on the unshifted real readouts of the same cutoff slice. Continuity
and compatibility in the angular direction are stated explicitly. -/
theorem exists_carrierMeanReadout_reachedFlatForcing_majorant (c : Constants) :
    ∃ δ K₀ : ℝ, 0 < δ ∧ 0 ≤ K₀ ∧
      ∀ (P : ReducedTaylorData c) (s n : ℕ) (Q : ℝ)
        (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState)
        (j : ReducedComponent) (x : Space3)
        (z dz xz : Space3 × ℝ → ReducedComponent → ℝ)
        (w : Space3 × ℝ → ReducedRate → ℝ) (m : Space3 × ℝ → Axis → Index → ℝ)
        (dw : Space3 × ℝ → Index → ℝ) {μ L G W : ℝ},
      0 ≤ μ → 1 ≤ L → L ^ 2 * μ ≤ 1 → 0 ≤ G → 0 ≤ W →
      P.Fits s (configurationSources s n a u) →
      ContDiff ℝ 1 z → ContDiff ℝ 1 xz → ContDiff ℝ 1 w → ContDiff ℝ 1 m →
      (∀ p, ‖z p‖ < δ) →
      (∀ y θ i, z (y,θ) ∈ eball (0 : ReducedComponent → ℝ) (P.radius i)) →
      (∀ y θ k, evalMode 0 (sourceDensity s (configurationSources s n a u k)) θ y = (z (y,θ) k : ℂ)) →
      (∀ y θ k, evalMode 0 (intersectionDensity s (sourceRate s n u k)) θ y = (w (y,θ) k : ℂ)) →
      (∀ y θ i b, evalMode 0 (intersectionDensity s (sourceRateDerivative s n Q u i (b,j))) θ y =
        ((m (y,θ) i b + if i = 2 then Q * dw (y,θ) b else 0 : ℝ) : ℂ)) →
      (∀ y θ, HasDerivAt (fun φ => z (y,φ)) (dz (y,θ)) θ) →
      (∀ y θ b, HasDerivAt (fun φ => w (y,φ) (b,j)) (dw (y,θ) b) θ) →
      (∀ y θ k, Q * dz (y,θ) k = w (y,θ) (((2 : Axis).succ),k) - xz (y,θ) k) →
      (∀ y θ b, DifferentiableAt ℝ (fun q => reducedPrincipalPerturbation q 2 b) (z (y,θ))) →
      (∀ y b, Continuous (fun θ => fderiv ℝ (fun q => reducedPrincipalPerturbation q 2 b) (z (y,θ)) (dz (y,θ)))) →
      (∀ y b, Continuous (fun θ => dw (y,θ) b)) →
      (∀ y, Continuous (fun θ => reducedFlatForcing c (z (y,θ)) j (w (y,θ)) (m (y,θ)))) →
      let V := fun (p : Space3 × ℝ) k => w p (((2 : Axis).succ),k) - xz p k
      (∀ θ, ‖z (x,θ)‖ ≤ L * μ ^ 2) →
      (∀ θ i, ‖envelopeLineD z (x,θ) i‖ ≤ L * μ ^ 2) →
      (∀ θ k, |w (x,θ) k| ≤ G * μ) →
      (∀ θ i k, |envelopeLineD w (x,θ) i k| ≤ W) →
      (∀ θ i b, |m (x,θ) i b| ≤ W) →
      (∀ θ i a b, |envelopeLineD m (x,θ) i a b| ≤ L * μ) →
      (∀ θ, ‖V (x,θ)‖ ≤ G * μ) →
      (∀ θ i, ‖envelopeLineD V (x,θ) i‖ ≤ W + G * μ) →
      let f := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a u j)
      let U := f - ∑ i : Axis, cylinderCutDerivative Q n i (u (.inr (i.succ,j)))
      eLpNorm (cylinderWeightedMode 4 (fun l k => U (l,k))) 2 phaseFrequencyMeasure < (∞ : ℝ≥0∞) →
      let K := max K₀ G
      let C := 3 * (12 * K + 9256 * K ^ 2 + 4632 * K ^ 3)
      |(carrierMeanReadout (fun l k => U (l,k)) x).re| ≤ C * (μ ^ 2 + μ * W) ∧
        ‖fderiv ℝ (fun y => (carrierMeanReadout (fun l k => U (l,k)) y).re) x‖ ≤
          C * (μ ^ 2 + μ * W) := by
  obtain ⟨δ,K₀,hδ,hK₀,hBudget⟩ := exists_carrierMeanReadout_value_and_gradient_of_envelopeJets c
  refine ⟨δ,K₀,hδ,hK₀,?_⟩
  intro P s n Q a u j x z dz xz w m dw μ L G W hμ hL hScale hG hW hFit hz hxz hw hm hSmall hRad
    hval hrate hLift hzθ hwθ hCompat hDiff hD hDw hBase V hZ hZd hWval hWder hMval hMder hV hVder f U hU
  refine hBudget U j x z xz w m hμ hL hScale hG hW hU hz hxz hw hm hSmall (fun y => ?_)
    hZ hZd hWval hWder hMval hMder hV hVder
  exact carrierMeanReadout_reachedFlatForcing_integrated_eq P s n Q y a u j
    (fun θ => z (y,θ)) (fun θ => dz (y,θ)) (fun θ => xz (y,θ)) (fun θ => w (y,θ))
    (fun θ => m (y,θ)) (fun θ => dw (y,θ)) hFit (hRad y) (hval y) (hrate y) (hLift y)
    (hzθ y) (hwθ y) (hCompat y) (hDiff y) (hD y) (hDw y) (hBase y)

end QG.Scalar.Geometry.AuxiliaryPrice
