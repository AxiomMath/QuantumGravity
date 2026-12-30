import QG.Scalar.Geometry.Dirichlet.VariationForcing

/-! Quantitative Cauchy control for the first difference quotient. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Boson QG.Canonical QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 3000000

private theorem normAmp_real_smul (a : ℝ) {f : Amp} (hf : Amplitude f) :
    normAmp (a • f) = |a| * normAmp f := by
  change normAmp ((a : ℂ) • f) = _
  rw [← ampLp_norm (amplitude_smul _ hf), ampLp_smul _ hf, norm_smul,
    Complex.norm_real, Real.norm_eq_abs, ampLp_norm hf]

namespace PhaseGradient
variable {c : Constants} {B : StationaryEnergy c} (G : PhaseGradient B)

/-- Difference quotients along the same reference trajectory differ by their
initial discrepancy and the two scaled quadratic Taylor errors. -/
theorem variation_quotient_bound :
    ∃ r > 0, r ≤ G.radius ∧ ∀ T M : ℝ, 0 ≤ T → 0 ≤ M → ∃ C > 0,
      ∀ {s} {x x₁ x₂ : Amp} {y u v : ℝ → Amp}, s ≤ r →
        solves s G.grad x y T → solves s G.grad x₁ u T → solves s G.grad x₂ v T →
        (∀ t, |t| ≤ T → ‖coordinates 2 (vectorField (G.grad (y t)))‖ ≤ M) →
        ∀ (a b A D : ℝ), 0 ≤ A → 0 ≤ D →
          (∀ t, |t| ≤ T → ‖coordinates 2 (u t) - coordinates 2 (y t)‖ ≤ A ∧
            ‖coordinates 2 (v t) - coordinates 2 (y t)‖ ≤ D) →
          ∀ t, |t| ≤ T →
            normAmp (variationQuotient a (u t) (y t) - variationQuotient b (v t) (y t)) ≤
              C * (normAmp (variationQuotient a x₁ x - variationQuotient b x₂ x) +
                |a|⁻¹ * A ^ 2 + |b|⁻¹ * D ^ 2) := by
  obtain ⟨rE, hrE, hrEG, hE⟩ := G.variation_estimate_full
  obtain ⟨rR, hrR, _, K, hK, hR⟩ := G.variation_residual_bound
  let r := min rE rR
  refine ⟨r, lt_min hrE hrR, (min_le_left _ _).trans hrEG, ?_⟩
  intro T M hT hM
  obtain ⟨C₀, hC₀, hbound⟩ := hE T M hT hM
  let C := C₀ * max 1 K
  have hC : 0 < C := mul_pos hC₀ (zero_lt_one.trans_le (le_max_left _ _))
  refine ⟨C, hC, ?_⟩
  intro s x x₁ x₂ y u v hs hy hu hv hspeed a b A D hA hD hdiff t ht
  let W (q : ℝ) := variationQuotient a (u q) (y q) - variationQuotient b (v q) (y q)
  let V (f : ℝ → Amp) (q : ℝ) := vectorField (G.grad (f q))
  let E (f : ℝ → Amp) (q : ℝ) := vectorField (G.variationResidual (f q) (y q))
  let F (q : ℝ) := a⁻¹ • E u q - b⁻¹ • E v q
  let Rₐ := |a|⁻¹ * A ^ 2
  let Rᵦ := |b|⁻¹ * D ^ 2
  have hRₐ : 0 ≤ Rₐ := mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (sq_nonneg _)
  have hRᵦ : 0 ≤ Rᵦ := mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (sq_nonneg _)
  have hball {z : Amp} {ρ : ℝ} (hz : inBall s z) (hρ : r ≤ ρ) : inBall ρ z :=
    ⟨hz.1, hz.2.trans_le (hs.trans hρ)⟩
  have hV : G.FullVariation rE T M y W (V y) F := by
    intro q hq
    have hq' := abs_le.mp hq
    obtain ⟨hyq, hyS, hyL⟩ := hy.2 q hq'
    obtain ⟨huq, huS, huL⟩ := hu.2 q hq'
    obtain ⟨hvq, hvS, hvL⟩ := hv.2 q hq'
    have hyE := hball hyq (min_le_left rE rR)
    have hyG : inBall G.radius (y q) := ⟨hyE.1, hyE.2.trans_le hrEG⟩
    have hWS : SmoothEnergy (W q) := fun m => x_sub (variationQuotient_X a (huS m) (hyS m))
      (variationQuotient_X b (hvS m) (hyS m))
    have hyJ : X 2 (V y q) := (hyL 2).1
    have huJ : X 2 (V u q) := (huL 2).1
    have hvJ : X 2 (V v q) := (hvL 2).1
    have hE₁ : X 2 (E u q) := G.variation_residual_generator_X hyG huS hyS huJ hyJ
    have hE₂ : X 2 (E v q) := G.variation_residual_generator_X hyG hvS hyS hvJ hyJ
    have hFq : X 2 (F q) := x_sub (x_smul _ hE₁) (x_smul _ hE₂)
    have hSJ := G.variation_generator_X hyG hyS hWS
    refine ⟨hyE, hWS 2, hyJ, x_add hSJ hFq, hFq, solves_coordinates_hasDerivAt hy 2 q hq', ?_, hspeed q hq⟩
    let b₀ := variationQuotient a (V u q) (V y q) - variationQuotient b (V v q) (V y q)
    have hb₀ : X 2 b₀ := x_sub (variationQuotient_X a huJ hyJ) (variationQuotient_X b hvJ hyJ)
    have hsplit : b₀ =ᵐ[volume] vectorField (G.linearization (y q) (W q)) + F q := by
      filter_upwards [G.variation_quotient_velocity_ae hyG huq.1 a,
        G.variation_quotient_velocity_ae hyG hvq.1 b,
        G.linearization_sub_ae hyG (variationQuotient_X a huq.1 hyq.1)
          (variationQuotient_X b hvq.1 hyq.1)] with k h₁ h₂ h₃
      funext i
      have he₁ := congrFun h₁ i
      have he₂ := congrFun h₂ i
      have he₃ := congrFun h₃ i
      change variationQuotient a (V u q) (V y q) k i - variationQuotient b (V v q) (V y q) k i =
        -Complex.I * ‖k‖ * G.linearization (y q) (W q) k i + F q k i
      change G.linearization (y q) (W q) k i = _ at he₃
      change variationQuotient a (V u q) (V y q) k i = _ at he₁
      change variationQuotient b (V v q) (V y q) k i = _ at he₂
      rw [he₁, he₂, he₃]
      simp only [E, F, variationResidual, vectorField, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
      ring
    rw [← SmallBranch.coordinates_congr hb₀ (x_add hSJ hFq) hsplit,
      show coordinates 2 b₀ = _ from coordinates_sub (variationQuotient_X a huJ hyJ) (variationQuotient_X b hvJ hyJ)]
    apply ((variationQuotient_hasDerivAt hu hy a hq').sub
      (variationQuotient_hasDerivAt hv hy b hq')).congr_of_eventuallyEq
    filter_upwards [solves_eventually_X hu 2 hq', solves_eventually_X hy 2 hq',
      solves_eventually_X hv 2 hq'] with p hup hyp hvp
    exact coordinates_sub (variationQuotient_X a hup hyp) (variationQuotient_X b hvp hyp)
  have hforce (q : ℝ) (hq : |q| ≤ T) : normAmp (F q) ≤ K * (Rₐ + Rᵦ) := by
    have hq' := abs_le.mp hq
    have hyR := hball (hy.2 q hq').1 (min_le_right rE rR)
    have huR := hball (hu.2 q hq').1 (min_le_right rE rR)
    have hvR := hball (hv.2 q hq').1 (min_le_right rE rR)
    have hEu : Amplitude (E u q) := (vectorField_amplitude_bound (G.variationResidual_X _ _)).1
    have hEv : Amplitude (E v q) := (vectorField_amplitude_bound (G.variationResidual_X _ _)).1
    have huB := (hR (u q) (y q) huR hyR).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hdiff q hq).1 2) hK.le)
    have hvB := (hR (v q) (y q) hvR hyR).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hdiff q hq).2 2) hK.le)
    calc
      _ ≤ normAmp (a⁻¹ • E u q) + normAmp (b⁻¹ • E v q) :=
        normAmp_sub_le_add (amplitude_smul (a⁻¹ : ℝ) hEu) (amplitude_smul (b⁻¹ : ℝ) hEv)
      _ = |a|⁻¹ * normAmp (E u q) + |b|⁻¹ * normAmp (E v q) := by
        rw [normAmp_real_smul _ hEu, normAmp_real_smul _ hEv, abs_inv, abs_inv]
      _ ≤ |a|⁻¹ * (K * A ^ 2) + |b|⁻¹ * (K * D ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left huB (inv_nonneg.mpr (abs_nonneg _)))
          (mul_le_mul_of_nonneg_left hvB (inv_nonneg.mpr (abs_nonneg _)))
      _ = K * (Rₐ + Rᵦ) := by dsimp only [Rₐ, Rᵦ]; ring
  let N := normAmp (variationQuotient a x₁ x - variationQuotient b x₂ x)
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  have hinit : normAmp (W 0) = N := by
    have h₀ : W 0 =ᵐ[volume] variationQuotient a x₁ x - variationQuotient b x₂ x := by
      filter_upwards [hy.1, hu.1, hv.1] with k h₁ h₂ h₃
      simp only [W, variationQuotient, Pi.sub_apply, Pi.smul_apply, h₁, h₂, h₃]
    exact congrArg Real.sqrt (congrArg Complex.re (realFrame_pair_congr h₀ h₀))
  change normAmp (W t) ≤ C * (N + Rₐ + Rᵦ)
  calc
    _ ≤ C₀ * (normAmp (W 0) + K * (Rₐ + Rᵦ)) :=
      hbound y W (V y) F hV _ (mul_nonneg hK.le (add_nonneg hRₐ hRᵦ)) hforce t ht
    _ ≤ C₀ * (max 1 K * (N + Rₐ + Rᵦ)) := by
      rw [hinit, mul_add K]
      apply mul_le_mul_of_nonneg_left _ hC₀.le
      rw [mul_add, mul_add, ← add_assoc]
      exact add_le_add (add_le_add
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 K) hN)
        (mul_le_mul_of_nonneg_right (le_max_right 1 K) hRₐ))
        (mul_le_mul_of_nonneg_right (le_max_right 1 K) hRᵦ)
    _ = _ := (mul_assoc _ _ _).symm

end PhaseGradient
end QG.Scalar.Geometry.Dirichlet
