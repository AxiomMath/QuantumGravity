import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenEnergyRows

/-! Scale arithmetic for the fixed and developed commutators. -/

noncomputable section
open MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxHeartbeats 3500000 in
/-- Uniform configuration derivative and time-rate scales turn the
three exact forcing prices into the symmetric energy integrand. -/
theorem exists_norm_carrierReachedEnergyForcing_atFortyFour_frozen_le_of_scaled_prices
    {c : Constants} (P : ReducedTaylorData c) (M : ReducedMassTaylor) {C : ℝ} (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ (s n : ℕ) {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ (Q : ℝ), 0 ≤ Q → ε⁻¹ ≤ Q → ∀
    (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState) (j : ReducedComponent)
    {E H μ F₁₀ V₀ V₉ B₁ B₁₀ F₀ : ℝ} (A₁ A₁₀ W₀ : Axis → ℝ),
    0 ≤ E → 0 ≤ H → 0 ≤ μ → μ ≤ 1 → 0 ≤ F₁₀ → 0 ≤ V₀ → 0 ≤ B₁ → 0 ≤ B₁₀ → 0 ≤ F₀ →
    (∀ i, 0 ≤ A₁ i) → (∀ i, 0 ≤ A₁₀ i) → (∀ i, 0 ≤ W₀ i) →
    F₁₀ ≤ C*(E+Q*μ*H) → F₀ ≤ C*μ^2 → V₀ ≤ C*Q*μ → V₉ ≤ C*((ε⁻¹+|Q|)*E+F₁₀) →
    B₁*(ε⁻¹+|Q|) ≤ C*(1+Q*μ^2) → B₁₀ ≤ C*H →
    (∀ i, A₁ i*(ε⁻¹+|Q|) ≤ C*(1+Q*μ^2)) → (∀ i, A₁₀ i ≤ C*H) → (∀ i, W₀ i ≤ C*Q*μ) →
    let Z := configurationSources s n a u
    let B := cylinderUndividedTimeTail P M s Z
    let A := cylinderUndividedSpaceTail P M s Z
    let BF := cylinderUndividedTimeTail P M s a
    let AF := cylinderUndividedSpaceTail P M s a
    let BD b k := B b k - BF b k
    let AD i b k := A i b k - AF i b k
    let w (k : Index) := u (.inr (k,j))
    let v (k : Index) := cylinderCompressedField P M s n Q a u (.inr (k,j))
    let R (k l : ReducedRate) := accelerationToCylinder s
      (rateProductL2 s (sourceRate s n u k) (sourceRate s n u l))
    let F := cylinderCut n (∑ k : ReducedRate, ∑ l : ReducedRate,
      ((reducedQuadratic c 0 j k l : ℂ) • R k l + cylinderConvolution
        (normalizedCylinderCoefficient s (undividedCoefficientTail P M s Z (.inr (j,k,l)))) (R k l)))
    (∀ k, eLpNorm (cylinderRescaledMode ε 22 (fun l ξ => cylinderCut n (w k) (l,ξ))) 2
      phaseFrequencyMeasure ≤ ENNReal.ofReal E) →
    eLpNorm (cylinderRescaledMode ε 22 (fun l ξ => F (l,ξ))) 2 phaseFrequencyMeasure ≤ ENNReal.ofReal F₁₀ →
    cylinderRescaledCutJetMax ε n 43 v ≤ V₉ →
    (∀ b k, eLpNorm (cylinderRescaledMode ε 22 (fun l ξ => BF b k (l,ξ))) 1 phaseFrequencyMeasure ≤
      ENNReal.ofReal F₀) →
    (∀ i b k, eLpNorm (cylinderRescaledMode ε 22 (fun l ξ => AF i b k (l,ξ))) 1 phaseFrequencyMeasure ≤
      ENNReal.ofReal F₀) →
    (∀ b k d θ x, ‖(evalMode 0 (cylinderEnvelopeDifferentiated ε (fun _ : Fin 1 => some d)
      (fun l ξ => BD b k (l,ξ))) θ x).re‖ ≤ B₁) →
    (∀ k θ x, ‖(evalMode 0 (fun l ξ => cylinderCut n (v k) (l,ξ)) θ x).re‖ ≤ V₀) →
    (∀ b k, ModeConjugateSymmetric (fun l ξ => BD b k (l,ξ))) →
    (∀ k, ModeConjugateSymmetric (fun l ξ => cylinderCut n (v k) (l,ξ))) →
    (∀ b k, eLpNorm (cylinderRescaledMode ε 22 (fun l ξ => BD b k (l,ξ))) 2 phaseFrequencyMeasure ≤
      ENNReal.ofReal B₁₀) →
    (∀ i b k d θ x, ‖(evalMode 0 (cylinderEnvelopeDifferentiated ε (fun _ : Fin 1 => some d)
      (fun l ξ => AD i b k (l,ξ))) θ x).re‖ ≤ A₁ i) →
    (∀ i k θ x, ‖(evalMode 0 (fun l ξ => cylinderCutDerivative Q n i (w k) (l,ξ)) θ x).re‖ ≤ W₀ i) →
    (∀ i b k, ModeConjugateSymmetric (fun l ξ => AD i b k (l,ξ))) →
    (∀ i k, ModeConjugateSymmetric (fun l ξ => cylinderCutDerivative Q n i (w k) (l,ξ))) →
    (∀ i b k, eLpNorm (cylinderRescaledMode ε 22 (fun l ξ => AD i b k (l,ξ))) 2 phaseFrequencyMeasure ≤
      ENNReal.ofReal (A₁₀ i)) →
    ∀ (I : Fin 44 → Option Index) (b : Index),
    let J := cylinderRescaledCutJet ε I n
    let comm (p : CylinderL1) (x : CylinderL2) :=
      J (cylinderCut n (cylinderConvolution p x)) - cylinderCut n (cylinderConvolution p (J x))
    ‖J (if b = 0 then F else 0) +
      (∑ i, ∑ k, comm (A i b k) (cylinderCutDerivative Q n i (cylinderCut n (w k)))) -
      (∑ k, comm (B b k) (cylinderCut n (v k)))‖ ≤
      K * ((1+Q*μ^2)*E+Q*μ*H) := by
  obtain ⟨K,hK,hRows⟩ := exists_norm_carrierReachedEnergyForcing_atFortyFour_frozen_le P M
  let D := (Fintype.card Axis : ℝ) + 1
  refine ⟨K*(C+D*(C+C^2+2*C^3)+2*C+2*C^2+C^3),by dsimp [D]; positivity,?_⟩
  intro s n ε hε hε₁ Q hQ hInv a u j E H μ F₁₀ V₀ V₉ B₁ B₁₀ F₀ A₁ A₁₀ W₀
    hE hH hμ hμ₁ hF₁₀ hV₀ hB₁ hB₁₀ hF₀ hA₁ hA₁₀ hW₀
    hFPrice hF₀Price hV₀Price hV₉Price hB₁Price hB₁₀Price hA₁Price hA₁₀Price hW₀Price
    Z B A BF AF BD AD w v R F hw hF hV₉ hBF hAF hBsup hVsup hBr hVr hBH hAsup hWsup hAr hWr hAH I b J comm
  have h := hRows s n hε hε₁ Q a u j A₁ A₁₀ W₀ hE hF₁₀ hV₀ hB₁ hB₁₀ hF₀
    hA₁ hA₁₀ hW₀ hw hF hV₉ hBF hAF hBsup hVsup hBr hVr hBH hAsup hWsup hAr hWr hAH I b
  refine h.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hK
  let X := (1+Q*μ^2)*E+Q*μ*H
  let q := ε⁻¹+|Q|
  have hQH : 0 ≤ Q*μ*H := by positivity
  have hqμE : 0 ≤ Q*μ^2*E := by positivity
  have hXE : E+Q*μ*H ≤ X := by dsimp [X]; linarith
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hF₁ := hFPrice.trans (mul_le_mul_of_nonneg_left hXE hC)
  have hq : 1 ≤ q :=
    (by simpa using (inv_le_inv₀ zero_lt_one hε).mpr hε₁ : 1 ≤ ε⁻¹).trans
      (le_add_of_nonneg_right (abs_nonneg _))
  have hQq : Q ≤ q := by dsimp only [q]; rw [abs_of_nonneg hQ]; exact le_add_of_nonneg_left (inv_nonneg.mpr hε.le)
  have hqQ : q ≤ 2*Q := by dsimp only [q]; rw [abs_of_nonneg hQ]; linarith
  have hμ₂ : μ^2 ≤ 1 := by nlinarith only [mul_le_mul_of_nonneg_right hμ₁ hμ,hμ₁]
  have hprod : Q*μ^2 ≤ q := (by simpa using mul_le_mul_of_nonneg_left hμ₂ hQ : Q*μ^2 ≤ Q).trans hQq
  have hB₁C : B₁ ≤ 2*C := by
    have hB' : B₁*q ≤ (2*C)*q := hB₁Price.trans (by
      have h := mul_le_mul_of_nonneg_left (add_le_add hq hprod) hC
      linarith)
    exact le_of_mul_le_mul_right hB' (zero_lt_one.trans_le hq)
  have hE' : (1+Q*μ^2)*E ≤ X := le_add_of_nonneg_right hQH
  have hHE : Q*μ*H ≤ X := le_add_of_nonneg_left (by positivity)
  have hTime : B₁*V₉+B₁₀*V₀ ≤ (C+C^2+2*C^3)*X := by
    have hV := mul_le_mul_of_nonneg_left hV₉Price hB₁
    have hb := mul_le_mul_of_nonneg_right hB₁Price hE
    have hF := mul_le_mul hB₁C hF₁ hF₁₀ (by positivity : 0 ≤ 2*C)
    have hc := mul_le_mul hB₁₀Price hV₀Price hV₀ (mul_nonneg hC hH)
    have hBoth := mul_le_mul_of_nonneg_left (show (1+Q*μ^2)*E+Q*μ*H ≤ X from le_rfl) (sq_nonneg C)
    nlinarith only [hV,mul_le_mul_of_nonneg_left hb hC,mul_le_mul_of_nonneg_left hF hC,
      hc,hBoth,mul_nonneg hC hX]
  have hSpace (i : Axis) : A₁ i*(q*E)+A₁₀ i*W₀ i ≤ (C+C^2+2*C^3)*X := by
    have ha := mul_le_mul_of_nonneg_right (hA₁Price i) hE
    have ha' := mul_le_mul_of_nonneg_left hE' hC
    have hb := mul_le_mul (hA₁₀Price i) (hW₀Price i) (hW₀ i) (mul_nonneg hC hH)
    have hb' := mul_le_mul_of_nonneg_left hHE (sq_nonneg C)
    nlinarith only [ha,ha',hb,hb',mul_nonneg (pow_nonneg hC 3) hX]
  have hFrozen : F₀*(q*E+V₉) ≤ (2*C+2*C^2+C^3)*X := by
    have hVnonneg : 0 ≤ V₉ := (norm_nonneg _).trans ((norm_cylinderRescaledCutJet_le_max ε n 43 v
      (fun _ => none) 0).trans hV₉)
    have hqE := mul_le_mul_of_nonneg_right hqQ hE
    have hFinal : Q*μ^2*E ≤ X := by dsimp [X]; linarith
    have hTerm := mul_le_mul hF₀Price (add_le_add le_rfl hV₉Price) (by positivity : 0 ≤ q*E+V₉)
      (by positivity : 0 ≤ C*μ^2)
    have hTerm1 := mul_le_mul_of_nonneg_left hqE (by positivity : 0 ≤ C*μ^2)
    have hTerm2 := mul_le_mul_of_nonneg_left hqE (by positivity : 0 ≤ C^2*μ^2)
    have hTerm3 := mul_le_mul_of_nonneg_right hμ₂ (by positivity : 0 ≤ C^2*F₁₀)
    nlinarith only [hTerm,hTerm1,hTerm2,hTerm3,mul_le_mul_of_nonneg_left hF₁ (sq_nonneg C),
      mul_le_mul_of_nonneg_left hFinal (by positivity : 0 ≤ 2*C),
      mul_le_mul_of_nonneg_left hFinal (by positivity : 0 ≤ 2*C^2)]
  have hSum := Finset.sum_le_sum (s := (Finset.univ : Finset Axis)) (fun i _ => hSpace i)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hSum
  dsimp only [D,X,q] at hFrozen hF₁ hSum hTime ⊢
  nlinarith only [hF₁,hSum,hTime,hFrozen]

end QG.Scalar.Geometry.AuxiliaryPrice
